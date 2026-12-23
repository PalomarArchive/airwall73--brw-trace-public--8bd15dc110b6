module

public import BRW.SimplifiedDimerLocalExchange

@[expose] public section

/-! Transfer the joint selected and uniformly resampled free-cut measures from real annuli to bounded portions of the actual Kesten ray. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- Measurability of the two names and physical sites in an addressed window slot. -/
theorem measurable_windowBond (u : List ℕ × ℕ) : Measurable (fun Y : MarkedWindowRecord d ↦ windowBond Y.1.1 Y.2.1 u) := by
  have mw : Measurable (fun Y : MarkedWindowRecord d ↦ Y.1.1) := measurable_fst.comp measurable_fst
  have get (w : List ℕ) : Measurable (fun Y : MarkedWindowRecord d ↦ Y.2.1 (windowOwner Y.1.1 w)) :=
    (measurable_from_prod_countable_right (f := fun q : List ℕ × (List ℕ → Name) ↦ q.2 q.1) (fun k ↦ measurable_pi_apply k)).comp
      (((measurable_windowOwner w).comp mw).prodMk (measurable_fst.comp measurable_snd))
  have pos (w : List ℕ) : Measurable (fun Y : MarkedWindowRecord d ↦ (windowSite Y.1.1 w).getD 0) := by
    let loc (z : Unit ⊕ (Site d × Bool)) : Site d := z.elim (fun _ ↦ 0) Prod.fst
    have hloc : Measurable loc := measurable_fun_sum measurable_const measurable_fst
    have same : (fun Y : MarkedWindowRecord d ↦ (windowSite Y.1.1 w).getD 0) = (fun Y ↦ loc (Y.1.1 w)) := by
      funext Y; cases e : Y.1.1 w <;> simp [windowSite,loc,e]
    rw [same]; exact hloc.comp ((measurable_pi_apply w).comp mw)
  exact (get _).prodMk ((get _).prodMk ((pos _).prodMk (pos _)))

/-- Finite endpoint and infinite Kesten readers of the joint named and marked spatial record. -/
def endpointView (B : Finset (Site d)) : EndpointDraw d → MarkedWindowRecord d :=
  Prod.map (fullRead B ∘ finiteWindow (withNeighbours B)) id

/-- Spatial reader on the original Kesten sample, using the same auxiliary fields at every cut. -/
def kestenView (B : Finset (Site d)) : MarkedInput d → MarkedWindowRecord d :=
  Prod.map (fullRead B ∘ kestenWindow (withNeighbours B)) id

/-- Every unit-bounded integrand summed over eligible cuts of the actual
infinite ray has mass at most the root-size cutoff. -/
theorem kesten_freeSlotSum_le (p : CriticalOffspring) (hd : 2≤d) (t : ℕ)
    (φ : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞) (bound : ∀ Y u, φ Y u≤1) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    ∀ᵐ Z ∂markedInputLaw p hd, freeSlotSum hd Q t φ (kestenView (cutWindow Q) Z)≤t := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Recurrence.spatial_spine_root_sides_finite_ae p d),bounded_free_ray_cuts p hd] with Z sides finite
  let A := {n : ℕ | freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard≤t}
  let g (n : ℕ) := φ (kestenView B Z) (raySlot Z.1.1 n)
  have rhs : freeSlotSum hd Q t φ (kestenView B Z)=∑' n, A.indicator g n := by
    unfold freeSlotSum
    change (∑' u : List ℕ × ℕ, if windowFreeCut hd Q t (fullRead B (kestenWindow (withNeighbours B) Z.1)).1 Z.2.2 u.1 u.2 then _ else 0)=_
    rw [kesten_fullRead_sites]
    simpa only [A,g,B,Q,Set.indicator_apply,Set.mem_ofPred_eq] using windowFreeCut_sum hd Z t (φ (kestenView B Z)) (fun n ↦ (sides n).image _)
  rw [rhs,←_root_.tsum_subtype A g]
  let _ := (finite t).1.fintype
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : A, (1:ℝ≥0∞) := Finset.sum_le_sum fun i _ ↦ bound _ _
    _ = (A.ncard : ℝ≥0∞) := by simp
    _ ≤ _ := by exact_mod_cast (finite t).2

/-- An equality of the two whole annular slot integrals passes to the
Kesten law for any two measurable unit-bounded readers in the same window. -/
theorem kesten_slot_integral_eq (p : CriticalOffspring) (hd : 5≤d) (t : ℕ)
    (f g : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞)
    (mf : ∀ u, Measurable (fun Y ↦ f Y u)) (mg : ∀ u, Measurable (fun Y ↦ g Y u))
    (bf : ∀ Y u, f Y u≤1) (bg : ∀ Y u, g Y u≤1)
    (annulus : let hdim : 2≤d := by omega
      let Q := latticeCube (0 : Site d) (2*(t:ℝ))
      let B := cutWindow Q
      ∀ᶠ R : ℝ in Filter.atTop,
        (∫⁻ Y, freeSlotSum hdim Q t f (endpointView B Y) ∂(realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hdim)))=
          ∫⁻ Y, freeSlotSum hdim Q t g (endpointView B Y) ∂(realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hdim))) :
    let hdim : 2≤d := by omega
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    let B := cutWindow Q
    (∫⁻ Z, freeSlotSum hdim Q t f (kestenView B Z) ∂markedInputLaw p hdim)=
      ∫⁻ Z, freeSlotSum hdim Q t g (kestenView B Z) ∂markedInputLaw p hdim := by
  let hdim : 2≤d := by omega
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let μ := markedInputLaw p hdim
  let ν (R : ℝ) : Measure (EndpointDraw d) := (realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hdim))
  let _ : IsProbabilityMeasure μ := by unfold μ markedInputLaw seedLaw; infer_instance
  let F (h : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞) := freeSlotSum hdim Q t h
  let m (h : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞) := ∫⁻ Z, F h (kestenView B Z) ∂μ
  let mR (h : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞) (R : ℝ) := ∫⁻ Y, F h (endpointView B Y) ∂ν R
  have finite (h) (bh : ∀ Y u, h Y u≤1) : m h<⊤ :=
    (lintegral_mono_ae (kesten_freeSlotSum_le p hdim t h bh)).trans_lt (by simp [μ])
  have limit (h) (mh : ∀ u, Measurable (fun Y ↦ h Y u)) (bh : ∀ Y u, h Y u≤1) {ε : ℝ} (pos : 0<ε) :
      ∀ᶠ R : ℝ in Filter.atTop, |(mR h R).toReal-(m h).toReal|<ε := by
    have meas := measurable_freeSlotSum hdim Q t h mh
    let read (Y : MarkedWindowRecord d) := (min (t:ℝ≥0∞) (F h Y)).toReal
    have mr : Measurable read := (measurable_const.min meas).ennreal_toReal
    have hread (Y) : read Y∈Icc (0:ℝ) t := ⟨ENNReal.toReal_nonneg,by
      have v := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top t) (min_le_left (t:ℝ≥0∞) (F h Y))) (ENNReal.natCast_ne_top t)).mpr (min_le_left _ _)
      simpa [read] using v⟩
    filter_upwards [marked_window_integral p hd B t (Nat.cast_nonneg t) pos] with R close
    have near := close read mr hread
    have eqR : (∫ Y, read (endpointView B Y) ∂ν R)=(mR h R).toReal := by
      have leR (Y : EndpointDraw d) := finite_freeSlotSum_le hdim Q B t h bh Y
      have view : Measurable (endpointView B) := (((measurable_fullRead B).comp (measurable_finiteWindow _)).prodMap measurable_id)
      calc
        _ = ∫ Y, (F h (endpointView B Y)).toReal ∂ν R := integral_congr_ae (.of_forall fun Y ↦ congrArg ENNReal.toReal (min_eq_right (leR Y)))
        _ = _ := integral_toReal (meas.comp view).aemeasurable (.of_forall fun Y ↦ (leR Y).trans_lt (ENNReal.natCast_lt_top t))
    have eqK : (∫ Z, read (kestenView B Z) ∂μ)=(m h).toReal := by
      have leK := kesten_freeSlotSum_le p hdim t h bh
      have view : Measurable (kestenView B) := (((measurable_fullRead B).comp (measurable_kestenWindow _)).prodMap measurable_id)
      calc
        _ = ∫ Z, (F h (kestenView B Z)).toReal ∂μ := integral_congr_ae (leK.mono fun _ v ↦ congrArg ENNReal.toReal (min_eq_right v))
        _ = _ := integral_toReal (meas.comp view).aemeasurable (leK.mono fun _ v ↦ v.trans_lt (ENNReal.natCast_lt_top t))
    change |(∫ Y, read (endpointView B Y) ∂ν R)-(∫ Z, read (kestenView B Z) ∂μ)|<ε at near
    rwa [eqR,eqK] at near
  change m f=m g
  apply (ENNReal.toReal_eq_toReal_iff' (finite f bf).ne (finite g bg).ne).mp
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  let ε := |(m f).toReal-(m g).toReal|/3
  have ep : 0<ε := by dsimp [ε]; positivity
  obtain ⟨R,closeF,closeG,same⟩ := ((limit f mf bf ep).and ((limit g mg bg ep).and annulus)).exists
  change mR f R=mR g R at same
  rw [same] at closeF
  have tri := abs_sub_le (m f).toReal (mR g R).toReal (m g).toReal
  rw [abs_sub_comm (m f).toReal (mR g R).toReal] at tri
  dsimp [ε] at closeF closeG
  linarith

end BRW.Simplified.Dimer
