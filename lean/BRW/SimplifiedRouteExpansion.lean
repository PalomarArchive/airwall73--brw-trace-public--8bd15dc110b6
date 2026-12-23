module

public import BRW.SimplifiedBondProjection
public import BRW.SimplifiedRouteLaw
import all BRW.ProofTelescopeEstimate
import all BRW.ObservedGeometryFive

@[expose] public section

/-! Finite expansion of the displaced spine crossings in physical input bonds.
The shared vector is integrated only after grouping all traversals of a bond. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Five
open private spine_adj from BRW.ProofTelescopeEstimate
open private dist_le_one_of_lattice_adj from BRW.ObservedGeometryFive

/-- Deterministic finite set containing both ends of every input contributing at z. -/
def routeInputBox (z : Site 5) := latticeCube (0 : Site 5) (2*(1+dist 0 z)+2)

/-- Unordered physical input bonds in the deterministic box. Nonadjacent pairs
included by the cutoff have zero raw spine count. -/
def routeInputs (z : Site 5) : Finset Bond :=
  ((routeInputBox z) ×ˢ (routeInputBox z)).image (fun q ↦ s(q.1,q.2))

/-- Both canonical endpoints of a pair in the cutoff belong to the box. -/
theorem routeInputs_ends {z : Site 5} {b : Bond} (hb : b ∈ routeInputs z) :
    (bondEnds b).1 ∈ routeInputBox z ∧ (bondEnds b).2 ∈ routeInputBox z := by
  obtain ⟨⟨a,v⟩,h,rfl⟩ := mem_image.mp hb
  rcases Sym2.eq_iff.mp (bondEnds_mk s(a,v)) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂]
  · exact mem_product.mp h
  · exact (mem_product.mp h).symm

/-- Every step contributing in either orientation has both ends in the cutoff. -/
theorem step_mem_routeInputs (D : Observations 5) {Z : Fin 5 → ℝ} (hZ : ∀ j, Z j ∈ Set.Ico 0 1)
    {a v z : Site 5} {i : Fin 5} (ha : dist a v ≤ 1) (h : displacedStep D Z a v z i ≠ 0) :
    s(a,v) ∈ routeInputs z := by
  have hx := displacedStep_origin_bound D hZ ha h
  have hmem (u : Site 5) (hu : dist 0 u ≤ 2*(1+dist 0 z)+2) : u ∈ routeInputBox z :=
    (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr hu
  exact mem_image.mpr ⟨(a,v),mem_product.mpr ⟨hmem a (by linarith),hmem v (by linarith [dist_triangle (0 : Site 5) a v])⟩,rfl⟩

/-- A bond of nonzero mean use belongs to the deterministic input cutoff. -/
theorem mean_mem_routeInputs (D : Observations 5) {b : Bond} {z : Site 5} {i : Fin 5}
    (ha : dist (bondEnds b).1 (bondEnds b).2 ≤ 1) (h : meanRoutedCrossing D b z i ≠ 0) :
    b ∈ routeInputs z := by
  obtain ⟨Z,hZ,hc⟩ := exists_shift_of_mean_ne_zero D h
  have hx := routedCrossing_origin_bound D hZ ha hc
  have hmem (u : Site 5) (hu : dist 0 u ≤ 2*(1+dist 0 z)+2) : u ∈ routeInputBox z :=
    (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr hu
  exact mem_image.mpr ⟨bondEnds b,mem_product.mpr ⟨hmem _ (by linarith),
    hmem _ (by linarith [dist_triangle (0 : Site 5) (bondEnds b).1 (bondEnds b).2])⟩,bondEnds_mk b⟩

/-- Signed contribution of an unshifted step to one fixed physical input. -/
def stepSign (b : Bond) (a v : Site 5) : ℝ :=
  (bondFlag b true a v).toReal - (bondFlag b false a v).toReal

/-- The original orientation gives precisely the sign multiplying the canonical route. -/
theorem displacedStep_eq_signed_route (D : Observations 5) (Z : Fin 5 → ℝ) (a v z : Site 5) (i : Fin 5) :
    displacedStep D Z a v z i = stepSign s(a,v) a v * routeValue D Z s(a,v) z i := by
  let b := s(a,v)
  change (if a=(bondEnds b).1 then _ else _) = stepSign b a v * routeValue D Z b z i
  have he := Sym2.eq_iff.mp (bondEnds_mk b)
  by_cases h : a=(bondEnds b).1
  · have h₂ : (bondEnds b).2=v := by rcases he with he | he; exact he.2; exact he.2.trans (h.trans he.1)
    rw [ite_eq_left h]
    have hsign : stepSign b a v = 1 := by
      simp only [stepSign,bondFlag,show s(a,v)=b from rfl,decide_eq_true h]
      norm_num
    rw [hsign,one_mul,routeValue,h.symm,h₂]
  · obtain ⟨h₁,h₂⟩ : (bondEnds b).1=v ∧ (bondEnds b).2=a := he.resolve_left fun hh ↦ h hh.1.symm
    rw [ite_eq_right h]
    have hsign : stepSign b a v = -1 := by
      simp only [stepSign,bondFlag,show s(a,v)=b from rfl,decide_eq_false h]
      norm_num
    rw [hsign,neg_one_mul,routeValue,h₁,h₂]

/-- The signed raw count can be computed on the visits to any finite set
containing its two endpoints. -/
theorem signedBondCount_eq_sum (ω : SpatialSample 5) (hω : ∀ v : Site 5,
    {w : List ℕ | w ∈ kestenTree ω.1 ∧ position 0 ω.2 w = v}.Finite)
    (Q : Finset (Site 5)) (b : Bond) (hb : (bondEnds b).1 ∈ Q ∧ (bondEnds b).2 ∈ Q) :
    signedBondCount b ω = ∑ n ∈ (spineTimes_finite ω hω Q).toFinset,
      stepSign b (spatialSpine 0 ω n) (spatialSpine 0 ω (n+1)) := by
  let Y := spatialSpine 0 ω
  let N := (spineTimes_finite ω hω Q).toFinset
  have hc (d : Bool) : bondCount b d ω = ∑ n ∈ N, bondFlag b d (Y n) (Y (n+1)) := by
    apply tsum_eq_sum
    intro n hn
    apply ite_eq_right
    rintro ⟨he,_⟩
    apply hn
    apply (spineTimes_finite ω hω Q).mem_toFinset.mpr
    change spatialSpine 0 ω n ∈ Q
    rcases Sym2.eq_iff.mp (he.trans (bondEnds_mk b).symm) with hh | hh <;> rw [hh.1]
    · exact hb.1
    · exact hb.2
  have hf (d : Bool) (n : ℕ) (_ : n ∈ N) : bondFlag b d (Y n) (Y (n+1)) ≠ ⊤ := by
    unfold bondFlag; split <;> simp
  rw [signedBondCount,hc,hc,ENNReal.toReal_sum (hf true),ENNReal.toReal_sum (hf false),← sum_sub_distrib]
  rfl

/-- Pathwise finite regrouping before averaging. Every repeated traversal
uses the same routed path with its original sign. -/
theorem displacedSpineFlow_eq_sum (ω : SpatialSample 5) (hω : ∀ v : Site 5,
    {w : List ℕ | w ∈ kestenTree ω.1 ∧ position 0 ω.2 w = v}.Finite)
    (D : Observations 5) {Z : Fin 5 → ℝ} (hZ : ∀ j, Z j ∈ Set.Ico 0 1) (z : Site 5) (i : Fin 5) :
    displacedSpineFlow ω D Z z i = ∑ b ∈ routeInputs z, signedBondCount b ω * routeValue D Z b z i := by
  let Y := spatialSpine 0 ω
  let N := (spineTimes_finite ω hω (routeInputBox z)).toFinset
  have ht (n) := dist_le_one_of_lattice_adj (spine_adj ω n)
  have hz (n) (b : Bond) (he : s(Y n,Y (n+1)) ≠ b) : stepSign b (Y n) (Y (n+1)) = 0 := by simp [stepSign,bondFlag,he]
  have hstep (n : ℕ) : displacedStep D Z (Y n) (Y (n+1)) z i =
      ∑ b ∈ routeInputs z, stepSign b (Y n) (Y (n+1)) * routeValue D Z b z i := by
    rw [sum_eq_single (s(Y n,Y (n+1)))]
    · exact displacedStep_eq_signed_route _ _ _ _ _ _
    · intro b _ h; rw [hz n b h.symm,zero_mul]
    · intro hh
      rw [← displacedStep_eq_signed_route]
      exact not_ne_iff.mp fun h ↦ hh (step_mem_routeInputs D hZ (ht n) h)
  change (∑' n, displacedStep D Z (Y n) (Y (n+1)) z i) = _
  rw [tsum_eq_sum (s := N) (fun n hn ↦ not_ne_iff.mp fun h ↦ hn ?_)]
  · simp_rw [hstep]
    rw [sum_comm]
    exact sum_congr rfl fun b hb ↦ by rw [signedBondCount_eq_sum ω hω _ b (routeInputs_ends hb),sum_mul]
  · apply (spineTimes_finite ω hω (routeInputBox z)).mem_toFinset.mpr
    exact (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by linarith [displacedStep_origin_bound D hZ (ht n) h])

end BRW.Simplified
