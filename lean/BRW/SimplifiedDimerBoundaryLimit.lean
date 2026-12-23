module

public import BRW.SimplifiedDimerBoundaryAverage

@[expose] public section

/-! The uniformly resampled side of the free-edge identity has a
fixed-window limit on the original Kesten ray, with the true public
boundary and its physical cardinal at each actual cut. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset Set
open scoped Classical ENNReal Topology
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

/-- Read the same uniform physical resampling at every eligible child
slot of a single spatial observation. -/
def windowResample (Q : Finset (Site d))
    (φ : MarkedWindowRecord d → List ℕ × ℕ → Name × Name × Site d × Site d → ℝ≥0∞)
    (Y : MarkedWindowRecord d) (u : List ℕ × ℕ) : ℝ≥0∞ :=
  keyedBoundaryAverage Q Y.1.1 (u.1++[u.2]) (φ Y u ∘ nameBond Y.2.1)

/-- Convergence of the resampled sums over the original finite window
to the actual random ray. Every root side up to size t is retained,
and every physical boundary alternative has mass one over its cardinal. -/
theorem marked_boundary_integrals (p : CriticalOffspring) (hd : 5≤d) (t : ℕ) {ε : ℝ} (hε : 0<ε) :
    let hdim : 2≤d := by omega
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    let B := cutWindow Q
    let record := Prod.map (fullRead B ∘ kestenWindow (withNeighbours B)) (id : ((List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)) → _)
    ∀ᶠ R : ℝ in atTop, ∀ φ : MarkedWindowRecord d → List ℕ × ℕ → Name × Name × Site d × Site d → ℝ≥0∞,
      (∀ u e, Measurable (fun Y ↦ φ Y u (nameBond Y.2.1 e))) → (∀ Y u e, φ Y u e≤1) →
      |(∫ x, (freeSlotSum hdim Q t (windowResample Q φ) (Prod.map (fullRead B ∘ finiteWindow (withNeighbours B)) id x)).toReal
          ∂(realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hdim))) -
       (∫ Z, (∑' i : ℕ, if freeRayStep hdim Z i ∧ (rayRootKeys Z.1 i).ncard≤t then
          ((rayBoundary hdim Z i).ncard : ℝ≥0∞)⁻¹ * ∑' e : rayBoundary hdim Z i, φ (record Z) (raySlot Z.1.1 i) e.val
          else 0).toReal ∂markedInputLaw p hdim)| < ε := by
  let hdim : 2≤d := by omega
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let kv := Prod.map (fullRead B ∘ kestenWindow (withNeighbours B)) (id : ((List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)) → _)
  let _ : IsProbabilityMeasure (seedLaw p hdim) := by unfold seedLaw; infer_instance
  have inj : ∀ᵐ Z ∂markedInputLaw p hdim, Function.Injective Z.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (names_injective_ae (List ℕ)))
  dsimp only
  filter_upwards [marked_free_cut_integrals p hd t hε] with R estimate φ measurable bound
  have h := estimate (windowResample Q φ) (fun u ↦ measurable_boundary_average Q _ _ (measurable u))
    (fun Y u ↦ keyedBoundaryAverage_le Q _ _ _ (fun e ↦ bound Y u _))
  convert h using 3
  apply integral_congr_ae
  filter_upwards [inj,finite_ray_boundary p hd,Measure.quasiMeasurePreserving_fst.ae (Recurrence.spatial_spine_root_sides_finite_ae p d)] with Z names finite sides
  apply congrArg ENNReal.toReal
  apply tsum_congr; intro i
  split
  next yes =>
    have real := ray_boundary_average hdim Z i t yes.1.1 names ((sides i).image _) yes.2 (finite i t yes.1.1 yes.2) (φ (kv Z) (raySlot Z.1.1 i))
    change _=keyedBoundaryAverage Q (fullRead B (kestenWindow (withNeighbours B) Z.1)).1 (spine Z.1.1 (i+1)) _
    rw [kesten_fullRead_sites]
    exact real.symm
  next => rfl

end BRW.Simplified.Dimer
