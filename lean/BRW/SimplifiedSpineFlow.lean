module

public import BRW.SimplifiedRoutedPath
import all BRW.ProofTelescopeEstimate
import all BRW.ObservedGeometryFive
import all BRW.OrdinaryPoint

@[expose] public section

/-! The current of the displaced infinite spine before conditioning. The coordinate
routes telescope at both the lattice steps and the successive spine particles. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Five
open private spine_adj from BRW.ProofTelescopeEstimate
open private dist_le_one_of_lattice_adj from BRW.ObservedGeometryFive

/-- The vertex after the first k coordinate changes on a replacement route. -/
def routeCorner (u v : Site 5) (k : ℕ) : Site 5 := fun j ↦ if j.val < k then v j else u j

/-- At a vertex on the active coordinate line, the two corner indicators
only test the coordinate currently being changed. -/
theorem routeCorner_at (u v x : Site 5) (i : Fin 5) :
    (routeCorner u v i.val = x ↔
      ((∀ j < i, x j = v j) ∧ (∀ j > i, x j = u j)) ∧ x i = u i) ∧
    (routeCorner u v (i.val+1) = x ↔
      ((∀ j < i, x j = v j) ∧ (∀ j > i, x j = u j)) ∧ x i = v i) := by
  have before (k : ℕ) : routeCorner u v k = x ↔ ∀ j, x j = if j.val < k then v j else u j :=
    ⟨fun h j ↦ (congrFun h j).symm, fun h ↦ funext fun j ↦ (h j).symm⟩
  rw [before, before]
  constructor
  · constructor
    · intro h
      exact ⟨⟨fun j hj ↦ by simpa [show j.val < i.val from hj] using h j,
        fun j hj ↦ by simpa [show ¬ j.val < i.val from hj.le.not_gt] using h j⟩, by simpa using h i⟩
    · rintro ⟨⟨hb,ha⟩,hi⟩ j
      rcases lt_trichotomy j i with hj | rfl | hj
      · simpa [show j.val < i.val from hj] using hb j hj
      · simpa using hi
      · simpa [show ¬ (j.val < i.val) from hj.le.not_gt] using ha j hj
  · constructor
    · intro h
      exact ⟨⟨fun j hj ↦ by simpa [show j.val < i.val+1 by omega] using h j,
        fun j hj ↦ by simpa [show ¬ j.val < i.val+1 by omega] using h j⟩, by simpa using h i⟩
    · rintro ⟨⟨hb,ha⟩,hi⟩ j
      rcases lt_trichotomy j i with hj | rfl | hj
      · simpa [show j.val < i.val+1 by omega] using hb j hj
      · simpa using hi
      · simpa [show ¬ (j.val < i.val+1) by omega] using ha j hj

/-- Signed use of the integer edge from k to k+1 by the interval from a to b. -/
def intervalCrossing (a b k : ℤ) : ℝ :=
  if a ≤ k ∧ k < b then 1 else if b ≤ k ∧ k < a then -1 else 0

/-- Discrete divergence of an oriented interval on the integer line. -/
theorem intervalCrossing_difference (a b k : ℤ) :
    intervalCrossing a b k - intervalCrossing a b (k-1) =
      (if k=a then (1:ℝ) else 0) - (if k=b then (1:ℝ) else 0) := by
  unfold intervalCrossing
  split_ifs <;> (first | norm_num; done | exfalso; omega)

/-- The difference of consecutive signed bond crossings in a single coordinate
is the initial corner indicator minus the final corner indicator. -/
theorem routedCrossing_difference (u v x : Site 5) (i : Fin 5) :
    routedCrossing u v x i - routedCrossing u v (x-unit i) i =
      (if routeCorner u v i.val = x then (1:ℝ) else 0) -
      (if routeCorner u v (i.val+1) = x then (1:ℝ) else 0) := by
  let line (y : Site 5) := (∀ j < i, y j = v j) ∧ (∀ j > i, y j = u j)
  have same : line (x-unit i) ↔ line x := by
    have h (j : Fin 5) (hj : j ≠ i) : (x-unit i) j = x j := by simp [unit, Pi.single_eq_of_ne hj]
    exact ⟨fun ⟨a,b⟩ ↦ ⟨fun j hj ↦ h j hj.ne ▸ a j hj, fun j hj ↦ h j hj.ne' ▸ b j hj⟩,
      fun ⟨a,b⟩ ↦ ⟨fun j hj ↦ (h j hj.ne).trans (a j hj), fun j hj ↦ (h j hj.ne').trans (b j hj)⟩⟩
  simp only [(routeCorner_at u v x i).1, (routeCorner_at u v x i).2]
  change (if line x then intervalCrossing (u i) (v i) (x i) else 0) -
    (if line (x-unit i) then intervalCrossing (u i) (v i) ((x-unit i) i) else 0) =
    (if line x ∧ x i = u i then 1 else 0) - (if line x ∧ x i = v i then 1 else 0)
  have hc : (x-unit i) i = x i-1 := by simp [unit]
  by_cases hl : line x
  · simpa only [hl, same.mpr hl, true_and, ite_true, hc] using
      intervalCrossing_difference (u i) (v i) (x i)
  · simp only [hl, same.not.mpr hl, false_and, ite_false, sub_self]

/-- Net outflow of a current in the positively oriented lattice-bond coordinates. -/
def latticeDivergence (J : Site 5 → Fin 5 → ℝ) (x : Site 5) : ℝ :=
  ∑ i, (J x i - J (x-unit i) i)

/-- Successive coordinate changes cancel at every internal corner. -/
theorem routedCrossing_divergence (u v x : Site 5) :
    latticeDivergence (routedCrossing u v) x =
      (if u = x then (1:ℝ) else 0) - (if v = x then (1:ℝ) else 0) := by
  let f (n : ℕ) := if routeCorner u v n = x then (1:ℝ) else 0
  have hzero : routeCorner u v 0 = u := by ext j; simp [routeCorner]
  have hend : routeCorner u v 5 = v := by ext j; simp [routeCorner, j.isLt]
  calc
    _ = ∑ i : Fin 5, (f i.val - f (i.val+1)) := sum_congr rfl fun i _ ↦ routedCrossing_difference u v x i
    _ = f 0 - f 5 := by rw [Fin.sum_univ_eq_sum_range (fun k ↦ f k - f (k+1)), sum_range_sub']
    _ = _ := by simp only [f, hzero, hend]

/-- Signed replacement of one oriented step. Traversing the standard bond
backwards reverses its whole route. -/
def displacedStep (D : Observations 5) (Z : Fin 5 → ℝ) (a b : Site 5) (x : Site 5) (i : Fin 5) : ℝ :=
  if a = (bondEnds s(a,b)).1 then routedCrossing (shiftedSite D Z a) (shiftedSite D Z b) x i
  else -routedCrossing (shiftedSite D Z b) (shiftedSite D Z a) x i

/-- Net outflow of one displaced step in either orientation. -/
theorem displacedStep_divergence (D : Observations 5) (Z : Fin 5 → ℝ) (a b x : Site 5) :
    latticeDivergence (displacedStep D Z a b) x =
      (if shiftedSite D Z a = x then (1:ℝ) else 0) - (if shiftedSite D Z b = x then (1:ℝ) else 0) := by
  by_cases h : a = (bondEnds s(a,b)).1
  · simpa only [latticeDivergence, displacedStep, ite_eq_left h] using
      routedCrossing_divergence (shiftedSite D Z a) (shiftedSite D Z b) x
  · have hn : latticeDivergence (displacedStep D Z a b) x =
        -latticeDivergence (routedCrossing (shiftedSite D Z b) (shiftedSite D Z a)) x := by
      unfold latticeDivergence
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      simp only [displacedStep, ite_eq_right h]
      ring
    rw [hn, routedCrossing_divergence]
    ring

/-- The signed number of displaced spine traversals of a positive lattice bond. -/
def displacedSpineFlow (ω : SpatialSample 5) (D : Observations 5) (Z : Fin 5 → ℝ) (x : Site 5) (i : Fin 5) : ℝ :=
  ∑' n, displacedStep D Z (spatialSpine 0 ω n) (spatialSpine 0 ω (n+1)) x i

/-- Every bounded set contains only finitely many spine times on a locally
finite tree. Distinct times are recovered as the lengths of the addresses. -/
theorem spineTimes_finite (ω : SpatialSample 5)
    (hω : ∀ v : Site 5, {w : List ℕ | w ∈ kestenTree ω.1 ∧ position 0 ω.2 w = v}.Finite)
    (S : Finset (Site 5)) : {n : ℕ | spatialSpine 0 ω n ∈ S}.Finite := by
  apply (S.finite_toSet.biUnion (fun v _ ↦ (hω v).image List.length)).subset
  intro n hn
  exact Set.mem_biUnion hn ⟨spine ω.1 n, ⟨spine_mem_kestenTree ω.1 n, rfl⟩, length_spine ω.1 n⟩

/-- A crossing in either orientation forces the unshifted starting site into
a fixed deterministic cube around the root. -/
theorem displacedStep_origin_bound (D : Observations 5) {Z : Fin 5 → ℝ} (hZ : ∀ i, Z i ∈ Set.Ico 0 1)
    {a b x : Site 5} {i : Fin 5} (hab : dist a b ≤ 1) (h : displacedStep D Z a b x i ≠ 0) :
    dist 0 a ≤ 2*(1+dist 0 x)+1 := by
  unfold displacedStep at h
  split at h
  · linarith [routedCrossing_origin_bound D hZ hab h]
  · have hba : dist b a ≤ 1 := by rwa [dist_comm]
    have hr := routedCrossing_origin_bound D hZ hba (neg_ne_zero.mp h)
    linarith [dist_triangle (0 : Site 5) b a]

/-- Almost surely every cube contains finitely many spine times and each
output bond receives finitely many traversals. The full-measure event is
independent of the vector and the chosen observation. -/
theorem displacedSpineStep_finite (ω : SpatialSample 5)
    (hω : ∀ v : Site 5, {w : List ℕ | w ∈ kestenTree ω.1 ∧ position 0 ω.2 w = v}.Finite)
    (D : Observations 5) {Z : Fin 5 → ℝ} (hZ : ∀ i, Z i ∈ Set.Ico 0 1) (x : Site 5) (i : Fin 5) :
    (Function.support (fun n ↦ displacedStep D Z (spatialSpine 0 ω n) (spatialSpine 0 ω (n+1)) x i)).Finite := by
  let B := 2*(1+dist (0 : Site 5) x)+1
  apply (spineTimes_finite ω hω (latticeCube 0 B)).subset
  intro n hn
  exact (mem_latticeCube_iff_dist_le _ _ (by dsimp [B]; positivity)).mpr
    (displacedStep_origin_bound D hZ (dist_le_one_of_lattice_adj (spine_adj ω n)) hn)

/-- The pathwise displaced spine starts at the origin and has unit divergence
there and zero divergence at every other lattice site. -/
theorem displacedSpineFlow_unit (p : CriticalOffspring) : ∀ᵐ ω ∂spatialLaw p 5,
    ∀ (D : Observations 5) (Z : Fin 5 → ℝ), (∀ j, Z j ∈ Set.Ico 0 1) → ∀ x : Site 5,
    latticeDivergence (displacedSpineFlow ω D Z) x = if x = 0 then 1 else 0 := by
  filter_upwards [finite_particles_at_all_sites p (by decide : 4 < 5) (0 : Site 5)] with ω hω
  intro D Z hZ x
  let Y := spatialSpine 0 ω
  let f (n : ℕ) := if shiftedSite D Z (Y n) = x then (1:ℝ) else 0
  have hf : Summable f := by
    apply summable_of_hasFiniteSupport
    apply (spineTimes_finite ω hω (latticeCube 0 (2*dist (0 : Site 5) x))).subset
    intro n hn
    have he : shiftedSite D Z (Y n) = x := by
      by_contra he
      exact hn (by simp [f,he])
    apply (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
    have hr := radius_shiftedSite_ge D hZ (Y n)
    rw [he] at hr
    change dist 0 (Y n) ≤ _
    linarith [dist_comm (Y n) 0, dist_comm x 0, dist_nonneg (x := x) (y := 0)]
  let T (n : ℕ) := displacedStep D Z (Y n) (Y (n+1))
  have hs (w : Site 5) (i : Fin 5) : Summable (fun n ↦ T n w i) :=
    summable_of_hasFiniteSupport (displacedSpineStep_finite ω hω D hZ w i)
  have hf' : Summable (fun n ↦ f (n+1)) := (summable_nat_add_iff 1).mpr hf
  calc
    _ = ∑ i, ∑' n, (T n x i - T n (x-unit i) i) :=
      sum_congr rfl fun i _ ↦ ((hs x i).tsum_sub (hs (x-unit i) i)).symm
    _ = ∑' n, latticeDivergence (T n) x :=
      (Summable.tsum_finsetSum fun i _ ↦ (hs x i).sub (hs (x-unit i) i)).symm
    _ = ∑' n, (f n - f (n+1)) := tsum_congr fun n ↦ displacedStep_divergence _ _ _ _ _
    _ = f 0 := by rw [hf.tsum_sub hf']; linarith [hf.tsum_eq_zero_add]
    _ = _ := by simp [f, Y, spatialSpine, spine, shiftedSite_zero, eq_comm]

/-- The original spatial spine step is witnessed by its actual genealogical edge. -/
theorem spineStep_present (ω : SpatialSample 5) (n : ℕ) :
    presentBond 0 ω (spatialSpine 0 ω n) (spatialSpine 0 ω (n+1)) := by
  apply (ambientTrace_adj_iff _ _ _).mpr
  refine ⟨spine ω.1 (n+1), by simp [spine], spine_mem_kestenTree ω.1 (n+1), ?_⟩
  have he : (spine ω.1 (n+1)).dropLast = spine ω.1 n := List.dropLast_concat
  rw [he]
  exact ⟨spine_mem_kestenTree ω.1 n, Or.inl ⟨rfl,rfl⟩⟩

/-- None of the signed traversals in the displaced path uses a missing bond. -/
theorem displacedStep_zero_of_missing (ω : SpatialSample 5) (u : Draw ω) {Z : Fin 5 → ℝ}
    (hZ : ∀ j, Z j ∈ Set.Ico 0 1) {a b x : Site 5} {i : Fin 5} (hab : presentBond 0 ω a b)
    (hx : ¬ presentBond 0 ω x (x+unit i)) : displacedStep (observed ω u) Z a b x i = 0 := by
  have hh := Sym2.eq_iff.mp (bondEnds_mk s(a,b))
  have hpres : presentBond 0 ω (bondEnds s(a,b)).1 (bondEnds s(a,b)).2 := by
    rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    · exact hab
    · exact hab.symm
  have hz := not_ne_iff.mp (fun h ↦ hx (routedCrossing_present ω u hZ hpres h))
  rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simpa only [displacedStep, h₁, h₂, ite_true] using hz
  · have hn : ¬ a = (bondEnds s(a,b)).1 := fun he ↦ hab.ne (he.trans h₁)
    simp only [displacedStep, ite_eq_right hn, neg_eq_zero]
    simpa only [h₁,h₂] using hz

/-- Every pathwise current is supported on the original simple trace. -/
theorem displacedSpineFlow_zero_of_missing (ω : SpatialSample 5) (u : Draw ω) {Z : Fin 5 → ℝ}
    (hZ : ∀ j, Z j ∈ Set.Ico 0 1) {x : Site 5} {i : Fin 5}
    (hx : ¬ presentBond 0 ω x (x+unit i)) : displacedSpineFlow ω (observed ω u) Z x i = 0 := by
  unfold displacedSpineFlow
  simp only [fun n ↦ displacedStep_zero_of_missing ω u hZ (spineStep_present ω n) hx, tsum_zero]

/-- Number of visits of the original spine to a finite set. -/
def spineBoxVisits (Q : Finset (Site 5)) (ω : SpatialSample 5) : ℝ≥0∞ :=
  ∑' n : ℕ, (Q : Set (Site 5)).indicator 1 (spatialSpine 0 ω n)

open private measurable_spatialSpine spatialSpine_mass from BRW.ProofTelescopeEstimate
open private green_real from BRW.OrdinaryPoint

/-- The cutoff on the original spine is a measurable visit count. -/
theorem measurable_spineBoxVisits (Q : Finset (Site 5)) : Measurable (spineBoxVisits Q) :=
  Measurable.tsum fun n ↦ (measurable_one.indicator Q.measurableSet).comp (measurable_spatialSpine n)

/-- The mean visit-count majorant is exactly the Green mass of the finite set. -/
theorem spineBoxVisits_mean (p : CriticalOffspring) (Q : Finset (Site 5)) :
    (∫⁻ ω, spineBoxVisits Q ω ∂spatialLaw p 5) = ∑ v ∈ Q, srwGreen 0 v := by
  let f := (Q : Set (Site 5)).indicator (1 : Site 5 → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator Q.measurableSet
  have hstep (n : ℕ) : (∫⁻ ω, f (spatialSpine 0 ω n) ∂spatialLaw p 5) =
      ∑ v ∈ Q, srwMass n 0 v := by
    rw [← lintegral_map hf (measurable_spatialSpine n), lintegral_countable']
    simp only [spatialSpine_mass]
    rw [tsum_eq_sum (s := Q) (fun v hv ↦ by simp [f, Set.indicator_of_notMem hv])]
    exact sum_congr rfl fun v hv ↦ by simp [f, Set.indicator_of_mem hv]
  change (∫⁻ ω, ∑' n, f (spatialSpine 0 ω n) ∂_) = _
  rw [lintegral_tsum (f := fun n ω ↦ f (spatialSpine 0 ω n))
    (fun n ↦ (hf.comp (measurable_spatialSpine n)).aemeasurable)]
  simp only [hstep, Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable), srwGreen]

/-- This finite Green mass bounds the absolute number of crossings received
by one output bond before taking either of the two averages. -/
theorem enorm_displacedSpineFlow_le (ω : SpatialSample 5) (D : Observations 5) {Z : Fin 5 → ℝ}
    (hZ : ∀ j, Z j ∈ Set.Ico 0 1) (x : Site 5) (i : Fin 5) :
    ‖displacedSpineFlow ω D Z x i‖ₑ ≤ spineBoxVisits (latticeCube 0 (2*(1+dist 0 x)+1)) ω := by
  apply enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun n ↦ ?_)
  let a := spatialSpine 0 ω n
  let b := spatialSpine 0 ω (n+1)
  change ‖displacedStep D Z a b x i‖ₑ ≤ (↑(latticeCube (0 : Site 5) (2*(1+dist 0 x)+1)) : Set (Site 5)).indicator 1 a
  by_cases h : displacedStep D Z a b x i = 0
  · simp only [h, enorm_zero, zero_le]
  · have hb := displacedStep_origin_bound D hZ (dist_le_one_of_lattice_adj (spine_adj ω n)) h
    rw [Set.indicator_of_mem ((mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr hb)]
    change ‖displacedStep D Z a b x i‖ₑ ≤ 1
    unfold displacedStep routedCrossing
    split_ifs <;> simp

end BRW.Simplified
