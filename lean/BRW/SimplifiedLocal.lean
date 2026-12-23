module

public import BRW.SimplifiedAnnulus
public import BRW.UniformNames
import all BRW.SimplifiedFiniteSpine

@[expose] public section

/-! Local observations of the finite-spine measure in §2.2. Each particle
is assigned to its unique bush before applying the finite-prefix density. -/

noncomputable section
open MeasureTheory LatticeProb Filter
open scoped ENNReal Classical Topology

namespace BRW.Simplified
namespace Local

variable {d : ℕ}

open private measurable_particle measurable_slot measurable_prefixEvent measurableSet_endpoint
  take_spine preimage_prefix from BRW.SimplifiedFiniteSpine

/-- Particle at a specified address and site in the infinite spatial tree. -/
def visit (w : List ℕ) (v : Site d) : Set (SpatialSample d) :=
  {ω | w ∈ kestenTree ω.1 ∧ position 0 ω.2 w = v}

/-- The same address observation in the finite record. -/
def recordVisit (w : List ℕ) (v : Site d) : Set (SpineRecord d) :=
  {r | r.particles w = .inr v}

/-- Address observations in the finite record are measurable. -/
theorem measurableSet_recordVisit (w : List ℕ) (v : Site d) : MeasurableSet (recordVisit w v) := by
  change MeasurableSet ((fun r : SpineRecord d ↦ r.particles w) ⁻¹' {Sum.inr v})
  apply measurable_particle w
  simpa only [Set.image_singleton] using
    (show MeasurableSet ((Sum.inr : Site d → Unit ⊕ Site d) '' {v}) from (measurableSet_singleton v).inr_image)

/-- The address belongs to bush j when its last common spine ancestor is at depth j. -/
def bushVisit (j : ℕ) (w : List ℕ) (v : Site d) : Set (SpineRecord d) :=
  {r | r ∈ recordVisit w v ∧ r.emptySlot.take j <+: w ∧ ¬r.emptySlot.take (j+1) <+: w}

/-- Bush membership at an address is a measurable prefix observation. -/
theorem measurableSet_bushVisit (j : ℕ) (w : List ℕ) (v : Site d) :
    MeasurableSet (bushVisit j w v) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  let _ : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ ↦ trivial⟩
  exact (measurableSet_recordVisit w v).inter <| measurable_slot
    (Set.to_countable {u : List ℕ | u.take j <+: w ∧ ¬u.take (j+1) <+: w}).measurableSet

/-- Reading bush j from a prefix ending at or beyond j recovers its true membership. -/
theorem truncate_mem_bushVisit {j n : ℕ} (h : j ≤ n) (w : List ℕ) (v : Site d) (ω : SpatialSample d) :
    truncateSpine n ω ∈ bushVisit j w v ↔ w ∈ bush ω.1 j ∧ position 0 ω.2 w = v := by
  simp only [bushVisit, recordVisit, Set.mem_ofPred_eq, truncateSpine,
    take_spine ω.1 (show j ≤ n+1 by omega), take_spine ω.1 (Nat.succ_le_succ h), bush]
  have hp := spine_prefix ω.1 (Nat.succ_le_succ h)
  split_ifs with hw <;> simp_all <;> grind [List.IsPrefix.trans]

/-- To compare finite-spine event masses it suffices to compare the two events on
every actual positive-length truncation appearing in the mixture. -/
theorem finiteSpineLaw_mono_on_truncations [NeZero d] (p : CriticalOffspring) (R : ℕ)
    {s t : Set (SpineRecord d)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ n, truncateSpine (n+1) ⁻¹' s ⊆ truncateSpine (n+1) ⁻¹' t) :
    finiteSpineLaw p R s ≤ finiteSpineLaw p R t := by
  simp only [finiteSpineLaw, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  refine mul_le_mul_right ?_ _
  apply Finset.sum_le_sum
  intro z _
  rw [endpointMeasure, Measure.sum_apply _ hs, Measure.sum_apply _ ht]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [Measure.map_apply (measurable_truncateSpine _) hs, Measure.map_apply (measurable_truncateSpine _) ht]
  exact measure_mono (h n)

/-- Uniform Green density domination bounds the mass of each particle at each site.
The root bush is read from the first positive prefix. All other bushes are read
at their own level, including the event that the finite spine reaches it. -/
theorem recordVisit_le_of_density [NeZero d] (p : CriticalOffspring) (R : ℕ) (D : ℝ≥0∞)
    (hD : ∀ x : Site d, (annulusGreen R (0 : Site d))⁻¹ * annulusGreen R x ≤ D)
    (w : List ℕ) (v : Site d) :
    finiteSpineLaw p R (recordVisit w v) ≤ D * spatialLaw p d (visit w v) := by
  let level (j : ℕ) := j-1+1
  have hlevel (j : ℕ) : j ≤ level j := by dsimp [level]; omega
  let F (j : ℕ) := bushVisit j w v
  let H (j : ℕ) (x : Site d) := prefixEvent (level j) (F j) x
  let B (j : ℕ) := truncateSpine (level j) ⁻¹' F j
  let E (j : ℕ) (x : Site d) := B j ∩ {ω | spatialSpine 0 ω (level j) = x}
  have hF (j : ℕ) : MeasurableSet (F j) := measurableSet_bushVisit ..
  have hB (j : ℕ) : MeasurableSet (B j) := (measurable_truncateSpine _) (hF j)
  have hE (j : ℕ) (x : Site d) : MeasurableSet (E j x) := (hB j).inter (measurableSet_endpoint _ x)
  have eqB (j : ℕ) (ω : SpatialSample d) : ω ∈ B j ↔ w ∈ bush ω.1 j ∧ position 0 ω.2 w = v :=
    truncate_mem_bushVisit (hlevel j) w v ω
  have hBE (j : ℕ) : ⋃ x, E j x = B j := by
    ext ω
    exact ⟨fun h ↦ by obtain ⟨x, hx⟩ := Set.mem_iUnion.mp h; exact hx.1,
      fun h ↦ Set.mem_iUnion.mpr ⟨_, h, rfl⟩⟩
  have hBV : ⋃ j, B j = visit w v := by
    ext ω
    constructor
    · intro h
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      obtain ⟨hb, hv⟩ := (eqB j ω).mp hj
      exact ⟨hb.1, hv⟩
    · intro h
      obtain ⟨j, hj, _⟩ := existsUnique_bush ω.1 h.1
      exact Set.mem_iUnion.mpr ⟨j, (eqB j ω).mpr ⟨hj, h.2⟩⟩
  have disB : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    have hbi := ((eqB i ω).mp hi).1
    have hbj := ((eqB j ω).mp hj).1
    exact hij ((existsUnique_bush ω.1 hbi.1).unique hbi hbj)
  have disE (j : ℕ) : Pairwise (fun x y ↦ Disjoint (E j x) (E j y)) := fun x y hxy ↦
    Set.disjoint_left.mpr fun _ hx hy ↦ hxy (hx.2.symm.trans hy.2)
  have cover : finiteSpineLaw p R (recordVisit w v) ≤ finiteSpineLaw p R (⋃ j, ⋃ x, H j x) := by
    apply finiteSpineLaw_mono_on_truncations p R (measurableSet_recordVisit ..)
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun x ↦ measurable_prefixEvent _ (hF j) x)
    intro n ω hw
    change (if w ∈ kestenTree ω.1 ∧ ¬spine ω.1 (n+2) <+: w then Sum.inr (position 0 ω.2 w)
      else (Sum.inl () : Unit ⊕ Site d)) = .inr v at hw
    split_ifs at hw with hm
    · obtain ⟨j, hb, _⟩ := existsUnique_bush ω.1 hm.1
      have hj : j ≤ n+1 := by
        by_contra! h
        exact hm.2 ((spine_prefix ω.1 h).trans hb.2.1)
      have hl : level j ≤ n+1 := by dsimp [level]; omega
      apply Set.mem_iUnion.mpr
      refine ⟨j, Set.mem_iUnion.mpr ⟨spatialSpine 0 ω (level j), ?_⟩⟩
      change ω ∈ truncateSpine (n+1) ⁻¹' prefixEvent (level j) (F j) _
      rw [preimage_prefix hl]
      exact ⟨(eqB j ω).mpr ⟨hb, Sum.inr.inj hw⟩, rfl⟩
  calc
    _ ≤ _ := cover
    _ ≤ ∑' j, ∑' x, finiteSpineLaw p R (H j x) :=
      (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j ↦ measure_iUnion_le _)
    _ ≤ ∑' j, ∑' x, D * spatialLaw p d (E j x) := by
      apply ENNReal.tsum_le_tsum fun j ↦ ENNReal.tsum_le_tsum fun x ↦ ?_
      rw [show finiteSpineLaw p R (H j x) = _ from finiteSpineLaw_prefix p R (j-1) (F j) (hF j) x]
      change _ * (spatialLaw p d (E j x) * _) ≤ _
      rw [mul_left_comm, mul_comm D]
      exact mul_le_mul_right (hD x) _
    _ = D * spatialLaw p d (visit w v) := by
      simp_rw [ENNReal.tsum_mul_left, ← measure_iUnion (disE _) (hE _), hBE]
      rw [← measure_iUnion disB hB, hBV]

/-- The common summable majorant, before multiplying by the Green density bound. -/
def addressMass [NeZero d] (p : CriticalOffspring) (Q : Finset (Site d)) (w : List ℕ) : ℝ≥0∞ :=
  ∑ v ∈ Q, spatialLaw p d (visit w v)

/-- The expected number of particles in a finite box is finite in transient
branching dimensions, with the sum taken over the actual particle addresses. -/
theorem addressMass_summable [NeZero d] (p : CriticalOffspring) (hd : 4 < d) (Q : Finset (Site d)) :
    (∑' w, addressMass p Q w) < ⊤ := by
  have he (v : Site d) : (∑' w, spatialLaw p d (visit w v)) = meanLocalTime p 0 v := by
    rw [meanLocalTime_eq_address_sum]
    exact tsum_congr fun w ↦ Measure.prod_prod {g | w ∈ kestenTree g} {δ | position 0 δ w = v}
  obtain ⟨C, _, hc⟩ := meanLocalTime_pointwise p hd
  unfold addressMass
  rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  exact ENNReal.sum_lt_top.mpr fun v _ ↦ (he v) ▸ (hc 0 v).trans_lt ENNReal.ofReal_lt_top

/-- Box visits at a single recorded address, retaining multiplicity in the total count. -/
def visitsAt (Q : Finset (Site d)) (w : List ℕ) (r : SpineRecord d) : ℝ≥0∞ :=
  ∑ v ∈ Q, (recordVisit w v).indicator 1 r

/-- Visits at one fixed address are measurable. -/
theorem measurable_visitsAt (Q : Finset (Site d)) (w : List ℕ) : Measurable (visitsAt Q w) :=
  Finset.measurable_sum Q fun v _ ↦ measurable_one.indicator (measurableSet_recordVisit w v)

/-- Number of particles of the finite tree in the box, summing over all addresses. -/
def boxCount (Q : Finset (Site d)) (r : SpineRecord d) : ℝ≥0∞ := ∑' w, visitsAt Q w r

/-- Box visits from addresses outside the deterministic finite set F. -/
def addressTail (Q : Finset (Site d)) (F : Finset (List ℕ)) (r : SpineRecord d) : ℝ≥0∞ :=
  ∑' w : {w // w ∉ F}, visitsAt Q w r

/-- An addresswise mass bound also bounds the mean occupation from any
omitted set of addresses. -/
theorem addressTail_mean_le_of_visits [NeZero d] (p : CriticalOffspring) (μ : Measure (SpineRecord d))
    (D : ℝ≥0∞) (hD : ∀ w v, μ (recordVisit w v) ≤ D * spatialLaw p d (visit w v))
    (Q : Finset (Site d)) (F : Finset (List ℕ)) :
    (∫⁻ r, addressTail Q F r ∂μ) ≤ D * ∑' w : {w // w ∉ F}, addressMass p Q w := by
  unfold addressTail
  rw [lintegral_tsum (f := fun (w : {w : List ℕ // w ∉ F}) ↦ visitsAt Q w.val)
    (fun w ↦ (measurable_visitsAt Q w.val).aemeasurable), ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro w
  unfold visitsAt addressMass
  rw [lintegral_finsetSum _ (fun v _ ↦ measurable_one.indicator (measurableSet_recordVisit w.val v)),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [lintegral_indicator_one (measurableSet_recordVisit _ _)]
  exact hD _ _

/-- Expected visits from any omitted set of addresses are dominated by the
corresponding Kesten occupation sum, uniformly in the endpoint radius. -/
theorem addressTail_mean_le [NeZero d] (p : CriticalOffspring) (R : ℕ) (D : ℝ≥0∞)
    (hD : ∀ x : Site d, (annulusGreen R (0 : Site d))⁻¹ * annulusGreen R x ≤ D)
    (Q : Finset (Site d)) (F : Finset (List ℕ)) :
    (∫⁻ r, addressTail Q F r ∂finiteSpineLaw p R) ≤ D * ∑' w : {w // w ∉ F}, addressMass p Q w :=
  addressTail_mean_le_of_visits p _ D (recordVisit_le_of_density p R D hD) Q F

/-- On the large-count event the omitted addresses carry at least half the count. -/
theorem large_boxCount_le_twice_tail (Q : Finset (Site d)) (F : Finset (List ℕ)) (r : SpineRecord d) :
    (if 2 * ((F.card * Q.card : ℕ) : ℝ≥0∞) < boxCount Q r then boxCount Q r else 0)
      ≤ 2 * addressTail Q F r := by
  let known := ∑ w ∈ F, visitsAt Q w r
  have he : known + addressTail Q F r = boxCount Q r := ENNReal.sum_add_tsum_compl F _
  have hk : known ≤ ((F.card * Q.card : ℕ) : ℝ≥0∞) := by
    calc
      _ ≤ ∑ _w ∈ F, ∑ _v ∈ Q, (1 : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro w _
        apply Finset.sum_le_sum
        intro v _
        exact Set.indicator_le_self _ _ _
      _ = _ := by simp
  split_ifs with h
  · have hknown : known ≤ addressTail Q F r := by
      by_contra! hlt
      exact h.not_ge (he ▸ (two_mul ((F.card * Q.card : ℕ) : ℝ≥0∞)) ▸
        add_le_add hk (hlt.le.trans hk))
    rw [← he, two_mul]
    exact add_le_add_left hknown _
  · exact zero_le

/-- Uniform integrability for the different finite-spine probability spaces,
in its tail-expectation formulation with a common integer threshold. -/
theorem boxCount_uniformIntegrable_of_density [NeZero d] (p : CriticalOffspring) (hd : 4 < d)
    (Q : Finset (Site d)) (D : ℝ≥0∞) (hfin : D ≠ ⊤)
    (hD : ∀ {R : ℕ}, 0 < R → ∀ x : Site d, (annulusGreen R (0 : Site d))⁻¹ * annulusGreen R x ≤ D)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ K : ℕ, ∀ {R : ℕ}, 0 < R →
      (∫⁻ r, if (K : ℝ≥0∞) < boxCount Q r then boxCount Q r else 0 ∂finiteSpineLaw p R) < ε := by
  have ht := ENNReal.tendsto_tsum_compl_atTop_zero (addressMass_summable p hd Q).ne
  have ht' := (ENNReal.continuous_const_mul (a := 2*D) (by finiteness)).continuousAt.tendsto.comp ht
  obtain ⟨F, hF⟩ := (ht'.eventually_lt_const (show (2*D)*0 < ε by simpa using hε)).exists
  refine ⟨2*(F.card*Q.card), fun {R} hR ↦ ?_⟩
  calc
    _ ≤ ∫⁻ r, 2 * addressTail Q F r ∂finiteSpineLaw p R := by
      apply lintegral_mono
      intro r
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using large_boxCount_le_twice_tail Q F r
    _ = 2 * ∫⁻ r, addressTail Q F r ∂finiteSpineLaw p R := lintegral_const_mul' _ _ (by norm_num)
    _ ≤ 2 * (D * ∑' w : {w // w ∉ F}, addressMass p Q w) :=
      mul_le_mul_right (addressTail_mean_le p R D (hD hR) Q F) _
    _ < ε := by simpa only [mul_assoc, Function.comp_def] using hF

end Local

open Local
variable {d : ℕ} [NeZero d]

/-- A single finite constant dominates all positive-radius prefix densities. -/
theorem annulusDensity_bound (hd : 5 ≤ d) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {R : ℕ}, 0 < R → ∀ x : Site d,
      (annulusGreen R (0 : Site d))⁻¹ * annulusGreen R x ≤ D := by
  obtain ⟨C, hC, hc⟩ := annulusGreen_ratio_bounded_of_five_le hd
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun {R} hR x ↦ ?_⟩
  have h0 := annulusGreen_pos_lt_top (by omega : 3 ≤ d) hR (0 : Site d)
  have hx := annulusGreen_pos_lt_top (by omega : 3 ≤ d) hR x
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h0.1.ne') hx.2.ne)
    ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hC.le,
    div_eq_inv_mul] using hc hR x

/-- The box particle counts under the actual endpoint-mixture laws are uniformly
integrable over all positive radii. -/
theorem boxCount_uniformIntegrable (p : CriticalOffspring) (hd : 5 ≤ d) (Q : Finset (Site d))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ K : ℕ, ∀ {R : ℕ}, 0 < R →
      (∫⁻ r, if (K : ℝ≥0∞) < boxCount Q r then boxCount Q r else 0 ∂finiteSpineLaw p R) < ε := by
  obtain ⟨D, hfin, hD⟩ := annulusDensity_bound hd
  exact boxCount_uniformIntegrable_of_density p hd Q D hfin hD hε

/-- The number of retained visits in Q whose bush lies strictly beyond spinal level n. -/
def finiteSpineTail (Q : Finset (Site d)) (n : ℕ) (r : SpineRecord d) : ℝ≥0∞ :=
  ∑' w : List ℕ, if n < w.length ∧ r.emptySlot.take (n+1) <+: w then visitsAt Q w r else 0

/-- Late bushes in the finite endpoint law have uniformly vanishing mean occupation in Q. -/
theorem finiteSpineTail_mean (p : CriticalOffspring) (hd : 5 ≤ d) (Q : Finset (Site d))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ {R : ℕ}, 0 < R →
      (∫⁻ r, finiteSpineTail Q n r ∂finiteSpineLaw p R) < ε := by
  obtain ⟨D, hfin, hD⟩ := annulusDensity_bound hd
  have ht := ENNReal.tendsto_tsum_compl_atTop_zero (addressMass_summable p hd Q).ne
  obtain ⟨F, hF⟩ := (((ENNReal.continuous_const_mul hfin).continuousAt.tendsto.comp ht).eventually_lt_const
    (show D*0 < ε by simpa using hε)).exists
  filter_upwards [eventually_ge_atTop (F.sup List.length)] with n hn
  intro R hR
  refine lt_of_le_of_lt ((lintegral_mono (g := addressTail Q F) fun r ↦ ?_).trans
    (addressTail_mean_le p R D (hD hR) Q F)) hF
  unfold finiteSpineTail
  rw [← ENNReal.sum_add_tsum_compl F]
  have hzero := Finset.sum_eq_zero (s := F) (f := fun w : List ℕ ↦
    if n < w.length ∧ r.emptySlot.take (n+1) <+: w then visitsAt Q w r else 0)
    (fun w hw ↦ ite_eq_right fun h ↦ h.1.not_ge ((Finset.le_sup hw).trans hn))
  rw [hzero, zero_add]
  exact ENNReal.tsum_le_tsum fun w ↦ by split_ifs <;> simp

namespace Local

section Windows
omit [NeZero d]

/-- A visible address carries its site and its directed-spine flag. The empty word
identifies the root and dropping the last letter gives the parent of every edge. -/
abbrev Window (d : ℕ) := List ℕ → Unit ⊕ (Site d × Bool)

/-- Mask an address outside the site set, preserving its site and spine flag inside. -/
def entry (Q : Finset (Site d)) (c : Unit ⊕ Site d) (flag : Bool) : Unit ⊕ (Site d × Bool) :=
  match c with
  | .inl _ => .inl ()
  | .inr v => if v ∈ Q then .inr (v, flag) else .inl ()

/-- Read the addressed spatial record on the finite tree. The marked slot is empty. -/
def finiteWindow (Q : Finset (Site d)) (r : SpineRecord d) : Window d := fun w ↦
  if r.emptySlot <+: w then .inl () else
    entry Q (r.particles w) (decide (w = r.emptySlot.take w.length))

/-- Read the corresponding addressed record on the infinite Kesten tree. -/
def kestenWindow (Q : Finset (Site d)) (ω : SpatialSample d) : Window d := fun w ↦
  if w ∈ kestenTree ω.1 then entry Q (.inr (position 0 ω.2 w)) (decide (w = spine ω.1 w.length))
  else .inl ()

open private measurable_particle measurable_slot take_spine from BRW.SimplifiedFiniteSpine

/-- The finite spatial window is a measurable cylinder-valued observation. -/
theorem measurable_finiteWindow (Q : Finset (Site d)) : Measurable (finiteWindow Q) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  let _ : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass (Unit ⊕ Site d) := ⟨fun a ↦ by
    cases a with
    | inl u => simpa using (show MeasurableSet ((Sum.inl : Unit → Unit ⊕ Site d) '' {u}) from (measurableSet_singleton u).inl_image)
    | inr v => simpa using (show MeasurableSet ((Sum.inr : Site d → Unit ⊕ Site d) '' {v}) from (measurableSet_singleton v).inr_image)⟩
  apply measurable_pi_iff.mpr
  intro w
  apply Measurable.ite (measurable_slot (Set.to_countable {u : List ℕ | u <+: w}).measurableSet) measurable_const
  exact (measurable_of_countable (fun z : (Unit ⊕ Site d) × Bool ↦ entry Q z.1 z.2)).comp
    ((measurable_particle w).prodMk ((measurable_of_countable (fun u : List ℕ ↦ decide (w = u.take w.length))).comp measurable_slot))

/-- The infinite-tree window is measurable on the original spatial probability space. -/
theorem measurable_kestenWindow (Q : Finset (Site d)) : Measurable (kestenWindow Q) := by
  apply measurable_pi_iff.mpr
  intro w
  apply Measurable.ite (measurable_fst (measurableSet_mem_kestenTree w)) _ measurable_const
  have hflag : Measurable (fun ω : SpatialSample d ↦ decide (w = spine ω.1 w.length)) := by
    rw [show (fun ω : SpatialSample d ↦ decide (w = spine ω.1 w.length)) =
      (fun ω ↦ if w = spine ω.1 w.length then true else false) by
        funext ω
        by_cases he : w = spine ω.1 w.length
        · rw [ite_eq_left he, decide_eq_true he]
        · rw [ite_eq_right he, decide_eq_false he]]
    exact Measurable.ite (measurable_fst (measurableSet_eq_spine w w.length)) measurable_const measurable_const
  exact (measurable_of_countable (fun z : Site d × Bool ↦ entry Q (.inr z.1) z.2)).comp
    (((measurable_position 0 w).comp measurable_snd).prodMk hflag)

/-- Restrict an addressed observation to a deterministic finite set of words. -/
def clip (F : Finset (List ℕ)) (u : Window d) : Window d := fun w ↦ if w ∈ F then u w else .inl ()

/-- Deterministic address restriction is measurable. -/
theorem measurable_clip (F : Finset (List ℕ)) : Measurable (clip (d := d) F) := by
  apply measurable_pi_iff.mpr
  intro w
  by_cases h : w ∈ F <;> simp [clip, h, measurable_pi_apply, measurable_const]

/-- An address of depth at most n has the same site and spine flag in both finite readings. -/
theorem finiteWindow_readPrefix (Q : Finset (Site d)) (r : SpineRecord d)
    {n : ℕ} {w : List ℕ} (hw : w.length ≤ n) :
    finiteWindow Q (readPrefix n r) w = finiteWindow Q r w := by
  by_cases hlen : r.emptySlot.length ≤ n+1
  · simp only [finiteWindow, readPrefix, List.take_of_length_le hlen]
    split_ifs <;> rfl
  · have h₁ : ¬ r.emptySlot.take (n+1) <+: w := by
      intro hp
      have := hp.length_le
      simp only [List.length_take, Nat.min_eq_left (by omega : n+1 ≤ r.emptySlot.length)] at this
      omega
    have h₂ : ¬ r.emptySlot <+: w := fun hp ↦ h₁ ((List.take_prefix ..).trans hp)
    simp [finiteWindow, readPrefix, h₁, h₂, List.take_take, Nat.min_eq_left (by omega : w.length ≤ n+1)]

/-- The finite truncation reads the exact Kesten particle and its direction at every
address of depth at most n. -/
theorem finiteWindow_truncate (Q : Finset (Site d)) (ω : SpatialSample d) {w : List ℕ} {n : ℕ}
    (hw : w.length ≤ n) : finiteWindow Q (truncateSpine n ω) w = kestenWindow Q ω w := by
  have hp : ¬spine ω.1 (n+1) <+: w := by
    intro h
    have := h.length_le
    rw [length_spine] at this
    omega
  by_cases hm : w ∈ kestenTree ω.1 <;>
    simp [finiteWindow, kestenWindow, entry, truncateSpine, hm, hp, take_spine ω.1 (by omega : w.length ≤ n+1)]

/-- The event in either sample space that an omitted address visits a specified site set. -/
def outside {α : Type*} (atSite : List ℕ → Site d → Set α) (Q : Finset (Site d))
    (F : Finset (List ℕ)) : Set α := ⋃ w : {w // w ∉ F}, ⋃ v ∈ Q, atSite w v

end Windows
/-- A countable union bound controls omitted-address events in either law. -/
theorem outside_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : CriticalOffspring)
    (atSite : List ℕ → Site d → Set α) (D : ℝ≥0∞)
    (hb : ∀ w v, μ (atSite w v) ≤ D * spatialLaw p d (visit w v))
    (Q : Finset (Site d)) (F : Finset (List ℕ)) :
    μ (outside atSite Q F) ≤ D * ∑' w : {w // w ∉ F}, addressMass p Q w := by
  refine (measure_iUnion_le _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro w
  refine (measure_biUnion_finset_le Q (atSite w.val)).trans ?_
  rw [addressMass, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ ↦ hb _ _

/-- Event probabilities of two readings differ by at most the probability
of the exceptional samples on which the readings can differ. -/
theorem reading_error {α β : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f g : α → β) (b : Set α) (same : ∀ x ∉ b, f x = g x) (s : Set β) :
    |μ.real (f ⁻¹' s) - μ.real (g ⁻¹' s)| ≤ μ.real b := by
  have one (a c : α → β) (h : ∀ x ∉ b, a x = c x) :
      μ.real (a ⁻¹' s) ≤ μ.real (c ⁻¹' s) + μ.real b := by
    refine (measureReal_mono (μ := μ) (s₂ := (c ⁻¹' s) ∪ b) ?_).trans (measureReal_union_le ..)
    intro x hx
    by_cases hb : x ∈ b
    · exact Or.inr hb
    · apply Or.inl
      change c x ∈ s
      rw [← h x hb]
      exact hx
  have hl := one f g same
  have hr := one g f (fun x hx ↦ (same x hx).symm)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [NeZero d] in
/-- Outside the omitted-address event, the finite observation is recovered exactly by clipping. -/
theorem finiteWindow_clip_eq (Q : Finset (Site d)) (F : Finset (List ℕ)) (r : SpineRecord d)
    (h : r ∉ outside recordVisit Q F) : finiteWindow Q r = clip F (finiteWindow Q r) := by
  funext w
  by_cases hw : w ∈ F
  · simp [clip, hw]
  · simp only [clip, ite_eq_right hw, finiteWindow]
    split_ifs with hs
    · rfl
    · cases hv : r.particles w with
      | inl u => rfl
      | inr v =>
        have hn : v ∉ Q := fun hQ ↦ h (Set.mem_iUnion.mpr
          ⟨⟨w, hw⟩, Set.mem_iUnion₂.mpr ⟨v, hQ, hv⟩⟩)
        simp [entry, hn]

omit [NeZero d] in
/-- Outside the corresponding Kesten event the clipping also recovers the exact window. -/
theorem kestenWindow_clip_eq (Q : Finset (Site d)) (F : Finset (List ℕ)) (ω : SpatialSample d)
    (h : ω ∉ outside visit Q F) : kestenWindow Q ω = clip F (kestenWindow Q ω) := by
  funext w
  by_cases hw : w ∈ F
  · simp [clip, hw]
  · simp only [clip, ite_eq_right hw, kestenWindow]
    split_ifs with hm
    · have hn : position 0 ω.2 w ∉ Q := fun hQ ↦ h (Set.mem_iUnion.mpr
        ⟨⟨w, hw⟩, Set.mem_iUnion₂.mpr ⟨_, hQ, hm, rfl⟩⟩)
      simp [entry, hn]
    · rfl

end Local

/-- In every fixed finite set, the full addressed positions and spine flags
converge in total variation as the finite-spine endpoint recedes. -/
theorem spatialWindow_totalVariation (p : CriticalOffspring) (hd : 5 ≤ d) (Q : Finset (Site d))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop, ∀ S : Set (Window d), MeasurableSet S →
      |(finiteSpineLaw p R).real (finiteWindow Q ⁻¹' S) -
        (spatialLaw p d).real (kestenWindow Q ⁻¹' S)| < ε := by
  let μ := spatialLaw p d
  obtain ⟨D, hfin, hD⟩ := annulusDensity_bound hd
  have ht := ENNReal.tendsto_tsum_compl_atTop_zero (addressMass_summable p hd Q).ne
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨F, hF⟩ := (((ENNReal.continuous_const_mul (a := D+1) (by finiteness)).continuousAt.tendsto.comp ht).eventually_lt_const
    (show (D+1)*0 < ENNReal.ofReal (ε/3) by simpa using ENNReal.ofReal_pos.mpr hδ)).exists
  let t := ∑' w : {w // w ∉ F}, addressMass p Q w
  have hsmall : (D+1)*t < ENNReal.ofReal (ε/3) := hF
  let n := F.sup List.length
  let f := fun r : SpineRecord d ↦ clip F (finiteWindow Q r)
  let g := fun ω : SpatialSample d ↦ clip F (kestenWindow Q ω)
  have hf : Measurable f := (measurable_clip F).comp (measurable_finiteWindow Q)
  have hread (r : SpineRecord d) : f (readPrefix (n+1) r) = f r := by
    funext w
    by_cases hw : w ∈ F
    · simp only [f, clip, ite_eq_left hw]
      exact finiteWindow_readPrefix Q r ((Finset.le_sup hw).trans (Nat.le_succ n))
    · simp [f, clip, hw]
  have htrunc (ω : SpatialSample d) : f (truncateSpine (n+1) ω) = g ω := by
    funext w
    by_cases hw : w ∈ F
    · simp only [f, g, clip, ite_eq_left hw]
      exact finiteWindow_truncate Q ω ((Finset.le_sup hw).trans (Nat.le_succ n))
    · simp [f, g, clip, hw]
  have hreal {a : ℝ≥0∞} (ha : a ≤ (D+1)*t) : a.toReal < ε/3 := by
    have h := ha.trans_lt hsmall
    simpa only [ENNReal.toReal_ofReal hδ.le] using
      (ENNReal.toReal_lt_toReal (h.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr h
  have hk : μ.real (outside visit Q F) < ε/3 := by
    exact hreal ((outside_le μ p visit 1 (fun _ _ ↦ by simp [μ]) Q F).trans
      (mul_le_mul_left (show (1:ℝ≥0∞) ≤ D+1 from le_add_self) _))
  filter_upwards [prefix_totalVariation_of_five_le hd p n hδ, eventually_ge_atTop 1] with R hp hR
  intro S hS
  let ν := finiteSpineLaw (d := d) p R
  let _ : IsProbabilityMeasure ν := finiteSpineLaw_isProbability p (by omega) hR
  have hr : ν.real (outside recordVisit Q F) < ε/3 := hreal
    ((outside_le ν p recordVisit D (recordVisit_le_of_density p R D (hD hR)) Q F).trans
      (mul_le_mul_left (show D ≤ D+1 from le_self_add) _))
  have hpre := hp (f ⁻¹' S) (hf hS)
  rw [show readPrefix (n+1) ⁻¹' (f ⁻¹' S) = f ⁻¹' S from Set.ext fun r ↦ by
        change f (readPrefix (n+1) r) ∈ S ↔ _; rw [hread]; rfl,
      show truncateSpine (n+1) ⁻¹' (f ⁻¹' S) = g ⁻¹' S from Set.ext fun ω ↦ by
        change f (truncateSpine (n+1) ω) ∈ S ↔ _; rw [htrunc]; rfl] at hpre
  have h₁ := (reading_error ν (finiteWindow Q) f _ (finiteWindow_clip_eq Q F) S).trans_lt hr
  have h₂ := (reading_error μ (kestenWindow Q) g _ (kestenWindow_clip_eq Q F) S).trans_lt hk
  change |ν.real _ - μ.real _| < ε
  change |ν.real (f ⁻¹' S) - μ.real (g ⁻¹' S)| < ε/3 at hpre
  obtain ⟨h₁l, h₁u⟩ := abs_lt.mp h₁
  obtain ⟨h₂l, h₂u⟩ := abs_lt.mp h₂
  obtain ⟨h₃l, h₃u⟩ := abs_lt.mp hpre
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end BRW.Simplified
