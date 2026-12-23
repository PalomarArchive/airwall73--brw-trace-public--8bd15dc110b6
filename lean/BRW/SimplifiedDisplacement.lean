module

public import BRW.ProofTelescopeEstimate
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import all BRW.ProofTelescopeEstimate

@[expose] public section

/-! Geometry and coordinate probabilities of the single random displacement
in §5 of the simplified paper. The missing-bond set is read from the
observation before sampling the vector shared by all sites. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Simplified

/-- Exponent of the radial displacement cap in Section 6 of Dec23.
The same exponent is used at all sites and all shell radii. -/
class ShiftExponent where
  value : ℝ
  pos : 0 < value
  lt_one : value < 1

/-- The balancing exponent used in the final five-dimensional flow. -/
abbrev balancedExponent : ShiftExponent := ⟨3/4,by norm_num,by norm_num⟩
attribute [instance low] balancedExponent

variable [shiftPower : ShiftExponent]
open Five
open BRW.Five (observedBond)
open private observedBond_iff from BRW.ProofTelescopeEstimate

/-- Endpoints of missing lattice bonds, including all bonds outside the trace. -/
def missingEndpoints (D : Observations 5) : Set (Site 5) :=
  {x | ∃ y, (lattice 5).Adj x y ∧ ¬ observedBond D x y}

/-- On a draw from a spatial tree the missing endpoints read from terminals
are exactly the endpoints of missing bonds of the actual simple trace. -/
theorem missingEndpoints_observed (ω : SpatialSample 5) (u : Draw ω) (x : Site 5) :
    x ∈ missingEndpoints (observed ω u) ↔ ∃ y, (lattice 5).Adj x y ∧ ¬ presentBond 0 ω x y := by
  simp only [missingEndpoints, Set.mem_ofPred_eq, observedBond_iff, presentBond]

/-- The radial cap of the displacement height. -/
def heightCap (x : Site 5) : ℕ := ⌊(dist x 0)^(shiftPower.value)⌋₊

/-- Minimum of the cap and the lattice distances to missing endpoints. The
inserted cap handles an empty missing set. Lattice sup distances are integral. -/
def shiftHeight (D : Observations 5) (x : Site 5) : ℕ :=
  sInf (insert (heightCap x) ((fun u ↦ ⌊dist x u⌋₊) '' missingEndpoints D))

private theorem height_le_cap (D : Observations 5) (x : Site 5) : shiftHeight D x ≤ heightCap x :=
  Nat.sInf_le (Set.mem_insert _ _)

private theorem height_le_dist (D : Observations 5) (x : Site 5) {u : Site 5}
    (hu : u ∈ missingEndpoints D) : shiftHeight D x ≤ ⌊dist x u⌋₊ :=
  Nat.sInf_le (Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩)

/-- Every lattice bond starting strictly inside the height ball is present. -/
theorem present_inside_height (D : Observations 5) {x u v : Site 5}
    (hu : dist x u < shiftHeight D x) (huv : (lattice 5).Adj u v) : observedBond D u v := by
  by_contra hm
  have h := height_le_dist D x (show u ∈ missingEndpoints D from ⟨v, huv, hm⟩)
  have h' : (shiftHeight D x : ℝ) ≤ (⌊dist x u⌋₊ : ℕ) := by exact_mod_cast h
  exact hu.not_ge (h'.trans (Nat.floor_le dist_nonneg))

/-- The height changes by at most one over a nearest-neighbour step. -/
theorem height_le_add_one (D : Observations 5) {x y : Site 5} (hxy : dist x y ≤ 1) :
    shiftHeight D x ≤ shiftHeight D y + 1 := by
  have htri (z : Site 5) : dist x z ≤ dist y z + 1 := by linarith [dist_triangle x y z]
  have hy := Nat.sInf_mem (Set.insert_nonempty (heightCap y)
    ((fun u : Site 5 ↦ ⌊dist y u⌋₊) '' missingEndpoints D))
  change shiftHeight D y ∈ _ at hy
  rcases hy with hc | ⟨u, hu, he⟩
  · rw [hc]
    apply (height_le_cap D x).trans
    unfold heightCap
    rw [← Nat.floor_add_one (Real.rpow_nonneg dist_nonneg _)]
    apply Nat.floor_mono
    refine (Real.rpow_le_rpow dist_nonneg (htri 0) shiftPower.pos.le).trans ?_
    simpa only [Real.one_rpow] using
      Real.rpow_add_le_add_rpow (p := shiftPower.value) (dist_nonneg (x := y) (y := 0))
        zero_le_one shiftPower.pos.le shiftPower.lt_one.le
  · rw [← he, ← Nat.floor_add_one dist_nonneg]
    exact (height_le_dist D x hu).trans (Nat.floor_mono (htri u))

def coordLaw : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure coordLaw := by
  constructor
  simp [coordLaw, Real.volume_Ico]

/-- Law of one five-dimensional vector with independent uniform coordinates in [0,1). -/
def shiftLaw : Measure (Fin 5 → ℝ) := Measure.pi fun _ ↦ coordLaw

/-- Sampling the single displacement vector has total mass one. -/
instance shiftLaw_probability : IsProbabilityMeasure shiftLaw :=
  Measure.pi.instIsProbabilityMeasure _

/-- Coordinatewise shift of a site by the same vector used for the whole path. -/
def shiftedSite (D : Observations 5) (Z : Fin 5 → ℝ) (x : Site 5) : Site 5 :=
  fun i ↦ x i + ⌊(shiftHeight D x : ℝ) * Z i / 4⌋

/-- The displacement fixes the root for every value of the shift vector. -/
theorem shiftedSite_zero (D : Observations 5) (Z : Fin 5 → ℝ) : shiftedSite D Z 0 = 0 := by
  have h := height_le_cap D 0
  have hz : shiftHeight D 0 = 0 := by simpa [heightCap, Real.zero_rpow shiftPower.pos.ne'] using h
  ext i
  simp [shiftedSite, hz]

/-- The sup distance moved is bounded by one quarter of the height. -/
theorem dist_shiftedSite_le (D : Observations 5) {Z : Fin 5 → ℝ}
    (hZ : ∀ i, Z i ∈ Set.Ico 0 1) (x : Site 5) :
    dist (shiftedSite D Z x) x ≤ (shiftHeight D x : ℝ) / 4 := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Int.dist_eq']
  simp only [shiftedSite, add_sub_cancel_left]
  rw [abs_of_nonneg (Int.floor_nonneg.mpr (by have := (hZ i).1; positivity))]
  apply (Int.floor_le _).trans
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (hZ i).2.le) (by norm_num)

/-- The displaced sites still escape whenever the original sites escape. -/
theorem radius_shiftedSite_ge (D : Observations 5) {Z : Fin 5 → ℝ}
    (hZ : ∀ i, Z i ∈ Set.Ico 0 1) (x : Site 5) :
    3 * dist x 0 / 4 ≤ dist (shiftedSite D Z x) 0 := by
  by_cases h : 1 ≤ dist x 0
  · have hcap : (shiftHeight D x : ℝ) ≤ (heightCap x : ℝ) := by exact_mod_cast height_le_cap D x
    have hr := hcap.trans ((Nat.floor_le (Real.rpow_nonneg dist_nonneg _)).trans
      (Real.rpow_le_self_of_one_le h shiftPower.lt_one.le))
    linarith [dist_shiftedSite_le D hZ x, dist_triangle_left x (0 : Site 5) (shiftedSite D Z x),
      dist_comm (shiftedSite D Z x) x, dist_comm (shiftedSite D Z x) 0]
  · have hx : x = 0 := by
      ext i
      have hi := (dist_le_pi_dist x (0 : Site 5) i).trans_lt (lt_of_not_ge h)
      simp only [Pi.zero_apply, Int.dist_eq', sub_zero] at hi
      have hz : |x i| < (1 : ℤ) := by exact_mod_cast hi
      change x i = 0
      exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
    simp [hx, shiftedSite_zero]

/-- With a positive height, every atom of the displaced site has probability
at most (4/h)^5 under the single uniform shift. -/
theorem shiftedSite_atom_le (D : Observations 5) (x z : Site 5) (hh : 0 < shiftHeight D x) :
    shiftLaw {Z | shiftedSite D Z x = z} ≤ ENNReal.ofReal (4/(shiftHeight D x : ℝ)) ^ 5 := by
  let h : ℝ := shiftHeight D x
  have hp : 0 < h := by dsimp [h]; exact_mod_cast hh
  let I (i : Fin 5) := Set.Ico ((z i - x i : ℤ) * 4 / h : ℝ) (((z i - x i : ℤ) + 1 : ℤ) * 4 / h : ℝ)
  have hs : {Z | shiftedSite D Z x = z} ⊆ Set.univ.pi I := by
    intro Z hZ i _
    have he := congrFun hZ i
    change x i + ⌊h * Z i / 4⌋ = z i at he
    have hf : ⌊h * Z i / 4⌋ = z i - x i := by omega
    have hl := Int.floor_eq_iff.mp hf
    change _ ≤ Z i ∧ Z i < _
    push_cast at *
    constructor
    · apply (div_le_iff₀ hp).mpr
      linarith only [hl.1, mul_comm h (Z i)]
    · apply (lt_div_iff₀ hp).mpr
      linarith only [hl.2, mul_comm h (Z i)]
  have hi (i : Fin 5) : coordLaw (I i) ≤ ENNReal.ofReal (4/h) := by
    refine (Measure.restrict_apply_le (μ := (volume : Measure ℝ)) _ (I i)).trans_eq ?_
    simp only [I, Real.volume_Ico]
    push_cast
    congr 1
    ring
  refine (measure_mono hs).trans ?_
  rw [shiftLaw, Measure.pi_pi]
  simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin 5))) (fun i _ ↦ hi i)

/-- Signed use of a positive output bond (z,i) by the coordinate-ordered
route from u to v. The earlier coordinates have already reached v. -/
def routedCrossing (u v z : Site 5) (i : Fin 5) : ℝ :=
  if (∀ j < i, z j = v j) ∧ (∀ j > i, z j = u j) then
    if u i ≤ z i ∧ z i < v i then 1 else if v i ≤ z i ∧ z i < u i then -1 else 0
  else 0

/-- Mean signed use of a positive output bond by the replacement of the
standard orientation of one input bond. A reverse traversal negates it. -/
def meanRoutedCrossing (D : Observations 5) (b : Bond) (z : Site 5) (i : Fin 5) : ℝ :=
  ∫ Z, routedCrossing (shiftedSite D Z (bondEnds b).1) (shiftedSite D Z (bondEnds b).2) z i ∂shiftLaw

/-- Projection formula from §5.3 for a candidate current J, with the common
random vector averaged out. Applying the formula to the spine also requires
integrability and identification with its conditional signed crossings. -/
def displacedCurrent (D : Observations 5) (J : Candidate D → ℝ) (z : Site 5) (i : Fin 5) : ℝ :=
  ∑' e : Candidate D, J e * meanRoutedCrossing D (project e) z i

end BRW.Simplified
