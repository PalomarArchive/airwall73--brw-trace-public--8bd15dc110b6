module

public import BRW.SimplifiedDimerExchangeLimit

@[expose] public section

/-! Identify the selected and resampled sides with the physical free edges of the infinite contracted genealogy, using its public names. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- The actual directed bond on the contracted ray at an external spine step, including the two genuine colony names. -/
def namedRayBond (Z : MarkedInput d) (n : ℕ) : Name × Name × Site d × Site d :=
  (wordName Z (spine Z.1.1 n), wordName Z (spine Z.1.1 (n+1)),spatialSpine 0 Z.1 n,spatialSpine 0 Z.1 (n+1))

/-- At a bounded free cut, the named bond read in the spatial record is the actual bond of the contracted ray. -/
theorem windowBond_ray (hd : 2≤d) (Z : MarkedInput d) (n t : ℕ)
    (_free : freeRayStep hd Z n) (fin : (rayRootKeys Z.1 n).Finite) (bound : (rayRootKeys Z.1 n).ncard≤t) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    windowBond (kestenWindow (cutWindow Q) Z.1) Z.2.1 (raySlot Z.1.1 n)=namedRayBond Z n := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let u := spine Z.1.1 n
  let v := spine Z.1.1 (n+1)
  have out : ¬v <+: u := by intro h; have le := h.length_le; simp [v,u] at le
  have hu := spine_mem_kestenTree Z.1.1 n
  have hv := spine_mem_kestenTree Z.1.1 (n+1)
  have core := rayRootKeys_box Z.1 n t fin bound u hu out _ rfl
  have vis := endpoints_mem_withNeighbours Q (position_child_adj 0 Z.1.2 u (Z.1.1.1 n).2.val) (.inl core)
  have r₁ := (windowSpine_iff B Z.1 u _).mpr ⟨by simp [u],rfl,mem_union_left _ vis.1⟩
  have r₂ := (windowSpine_iff B Z.1 v _).mpr ⟨by simp [v],rfl,mem_union_left _ vis.2⟩
  have o₁ := windowOwner_kesten B Z.1 u hu (dimer_visible Q vis.1)
  have o₂ := windowOwner_kesten B Z.1 v hv (dimer_visible Q vis.2)
  change (Z.2.1 (windowOwner (kestenWindow B Z.1) u),Z.2.1 (windowOwner (kestenWindow B Z.1) v),(windowSite (kestenWindow B Z.1) u).getD 0,(windowSite (kestenWindow B Z.1) v).getD 0)=_
  simp only [o₁,o₂,windowSite,r₁,r₂,Option.getD_some]
  rfl

/-- Expectation of a score over true free ray edges with bounded root-side colony count. -/
def selectedRayIntegral (p : CriticalOffspring) (hd : 2≤d) (t : ℕ)
    (Φ : MarkedInput d → ℕ → Name × Name × Site d × Site d → ℝ≥0∞) :=
  ∫⁻ Z, ∑' i : ℕ, if freeRayStep hd Z i ∧ (rayRootKeys Z.1 i).ncard≤t then Φ Z i (namedRayBond Z i) else 0 ∂markedInputLaw p hd

/-- Expectation of the same score after uniformly resampling each bounded cut's full physical boundary. -/
def resampledRayIntegral (p : CriticalOffspring) (hd : 2≤d) (t : ℕ)
    (Φ : MarkedInput d → ℕ → Name × Name × Site d × Site d → ℝ≥0∞) :=
  ∫⁻ Z, ∑' i : ℕ, if freeRayStep hd Z i ∧ (rayRootKeys Z.1 i).ncard≤t then
    ((rayBoundary hd Z i).ncard : ℝ≥0∞)⁻¹ * ∑' e : rayBoundary hd Z i, Φ Z i e.val else 0 ∂markedInputLaw p hd

/-- Both actual infinite ray integrals are read from a single deterministic box whenever the score has this local reader at eligible cuts. -/
theorem ray_integral_readout (p : CriticalOffspring) (hd : 5≤d) (t : ℕ)
    (φ : MarkedWindowRecord d → List ℕ × ℕ → Name × Name × Site d × Site d → ℝ≥0∞)
    (Φ : MarkedInput d → ℕ → Name × Name × Site d × Site d → ℝ≥0∞)
    (read : let hdim : 2≤d := by omega
      let Q := latticeCube (0 : Site d) (2*(t:ℝ))
      ∀ᵐ Z ∂markedInputLaw p hdim, ∀ n, freeRayStep hdim Z n → (rayRootKeys Z.1 n).ncard≤t →
        ∀ e, φ (kestenView (cutWindow Q) Z) (raySlot Z.1.1 n) e=Φ Z n e) :
    let hdim : 2≤d := by omega
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    let B := cutWindow Q
    (∫⁻ Z, freeSlotSum hdim Q t (windowSelected φ) (kestenView B Z) ∂markedInputLaw p hdim)=selectedRayIntegral p hdim t Φ ∧
    (∫⁻ Z, freeSlotSum hdim Q t (windowResample Q φ) (kestenView B Z) ∂markedInputLaw p hdim)=resampledRayIntegral p hdim t Φ := by
  let hdim : 2≤d := by omega
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let μ := markedInputLaw p hdim
  let _ : IsProbabilityMeasure (seedLaw p hdim) := by unfold seedLaw; infer_instance
  have inj : ∀ᵐ Z ∂μ, Function.Injective Z.2.1 := Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (names_injective_ae (List ℕ)))
  have eqs : ∀ᵐ Z ∂μ, ∀ f : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞,
      freeSlotSum hdim Q t f (kestenView B Z)=∑' n, if freeRayStep hdim Z n ∧ (rayRootKeys Z.1 n).ncard≤t then f (kestenView B Z) (raySlot Z.1.1 n) else 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Recurrence.spatial_spine_root_sides_finite_ae p d)] with Z side f
    unfold freeSlotSum
    change (∑' u : List ℕ × ℕ, if windowFreeCut hdim Q t (fullRead B (kestenWindow (withNeighbours B) Z.1)).1 _ _ _ then _ else 0)=_
    rw [kesten_fullRead_sites]; exact windowFreeCut_sum hdim Z t _ (fun i ↦ (side i).image _)
  constructor <;> apply lintegral_congr_ae <;>
    filter_upwards [read,eqs,inj,finite_ray_boundary p hd,Measure.quasiMeasurePreserving_fst.ae (Recurrence.spatial_spine_root_sides_finite_ae p d)] with Z test sumEq names boundary sides
  · rw [sumEq]; apply tsum_congr; intro n
    split
    next yes =>
      change φ _ _ (windowBond (fullRead B (kestenWindow (withNeighbours B) Z.1)).1 _ _)=_
      rw [kesten_fullRead_sites]
      exact (congrArg (φ (kestenView B Z) (raySlot Z.1.1 n)) (windowBond_ray hdim Z n t yes.1 ((sides n).image _) yes.2)).trans (test n yes.1 yes.2 _)
    next => rfl
  · rw [sumEq]; apply tsum_congr; intro n
    split
    next yes =>
      change keyedBoundaryAverage Q (fullRead B (kestenWindow (withNeighbours B) Z.1)).1 (spine Z.1.1 (n+1)) _=_
      rw [kesten_fullRead_sites]
      apply (ray_boundary_average hdim Z n t yes.1.1 names ((sides n).image _) yes.2 (boundary n t yes.1.1 yes.2) (φ (kestenView B Z) (raySlot Z.1.1 n))).trans
      exact congrArg (_ * ·) (tsum_congr fun e : rayBoundary hdim Z n ↦ test n yes.1 yes.2 e.val)
    next => rfl

end BRW.Simplified.Dimer
