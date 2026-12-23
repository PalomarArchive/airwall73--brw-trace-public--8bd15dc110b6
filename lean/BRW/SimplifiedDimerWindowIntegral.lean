module

public import BRW.SimplifiedDimerEndpointProbability
public import BRW.SimplifiedDimerLocalCuts
public import BRW.SimplifiedDimerCutReadout
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

/-! Passing bounded tests of the full marked spatial window to the Kesten
law. The bound is uniform over measurable readers, so it also applies to
bounded sums whose eligible cuts are recognized inside the box. -/

noncomputable section
open LatticeProb MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace BRW.Simplified.Dimer
open Local

/-- Layer-cake comparison for a common bounded reader of two different probability experiments. A uniform event error η gives test error Mη. -/
theorem bounded_read_difference {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → γ) (g : β → γ) (hf : Measurable f) (hg : Measurable g) (η M : ℝ) (hM : 0≤M)
    (events : ∀ A, MeasurableSet A → |μ.real (f ⁻¹' A)-ν.real (g ⁻¹' A)|≤η)
    (φ : γ → ℝ) (hφ : Measurable φ) (bound : ∀ y, φ y∈Icc 0 M) :
    |(∫ x, φ (f x) ∂μ)-(∫ x, φ (g x) ∂ν)|≤η*M := by
  have layer {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m] (u : Ω → γ) (hu : Measurable u) :
      (∫ x, φ (u x) ∂m)=∫ t in Ioc 0 M, m.real (u ⁻¹' {y | t≤φ y}) := by
    have int : Integrable (fun x ↦ φ (u x)) m := (integrable_const M).mono' (hφ.comp hu).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (bound _).1]; exact (bound _).2)
    exact int.integral_eq_integral_Ioc_meas_le (.of_forall fun _ ↦ (bound _).1) (.of_forall fun _ ↦ (bound _).2)
  have cdf {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m] (u : Ω → γ) :
      IntegrableOn (fun t : ℝ ↦ m.real (u ⁻¹' {y | t≤φ y})) (Ioc 0 M) volume := by
    have mono : Antitone fun t : ℝ ↦ m (u ⁻¹' {y | t≤φ y}) := fun _ _ h ↦ measure_mono fun _ hy ↦ h.trans hy
    exact (integrableOn_const (C := (1:ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' mono.measurable.ennreal_toReal.aestronglyMeasurable
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [layer μ f hf,layer ν g hg,← integral_sub (cdf μ f) (cdf ν g),← Real.norm_eq_abs]
  simpa only [Real.volume_real_Ioc_of_le hM,sub_zero] using norm_setIntegral_le_of_norm_le_const
    (f := fun t : ℝ ↦ μ.real (f ⁻¹' {y | t≤φ y})-ν.real (g ⁻¹' {y | t≤φ y})) (C := η) (show (volume : Measure ℝ) (Ioc 0 M)<⊤ from measure_Ioc_lt_top)
    (fun t _ ↦ (Real.norm_eq_abs _).symm ▸ events _ (measurableSet_le measurable_const hφ))

variable {d : ℕ} [NeZero d]

/-- The entire named and marked fixed-box record used to read a bounded local cut test. -/
abbrev MarkedWindowRecord (d : ℕ) [NeZero d] :=
  (Window d × (List ℕ → Unit ⊕ ((Site d × Bool) × (Site d × Bool)))) × (List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)

/-- Uniform convergence of all nonnegative, uniformly bounded tests of a marked full window under the actual annular and Kesten laws. -/
theorem marked_window_integral (p : CriticalOffspring) (hd : 5≤d) (Q : Finset (Site d)) (M : ℝ) (hM : 0≤M) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop, ∀ φ : MarkedWindowRecord d → ℝ, Measurable φ → (∀ y, φ y∈Icc 0 M) →
      |(∫ x, φ (Prod.map (fullRead Q ∘ finiteWindow (withNeighbours Q)) id x)
          ∂(realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p (by omega : 2≤d)))) -
        (∫ x, φ (Prod.map (fullRead Q ∘ kestenWindow (withNeighbours Q)) id x) ∂markedInputLaw p (by omega : 2≤d))|<ε := by
  let hd' : 2≤d := by omega
  let _ : IsProbabilityMeasure (seedLaw p hd') := by unfold seedLaw; infer_instance
  let _ : IsProbabilityMeasure (markedInputLaw p hd') := by unfold markedInputLaw; infer_instance
  have pos : 0<M+1 := by linarith
  let η := ε/(M+1)
  have small : η*M<ε := by dsimp [η]; rw [div_mul_eq_mul_div,div_lt_iff₀ pos]; nlinarith
  filter_upwards [marked_window_totalVariation p hd Q (show 0<η by dsimp [η]; positivity),eventually_ge_atTop (1:ℝ)] with R h hr φ hm hb
  let _ := realSpineLaw_isProbability (d := d) p (by omega) hr
  exact (bounded_read_difference _ _ _ _ (((measurable_fullRead Q).comp (measurable_finiteWindow _)).prodMap measurable_id)
    (((measurable_fullRead Q).comp (measurable_kestenWindow _)).prodMap measurable_id) η M hM
    (fun A hA ↦ (h A hA).le) φ hm hb).trans_lt small

open Finset

/-- An owner found in a spatial record is an ancestor of the particle. -/
theorem windowOwner_prefix (W : Window d) (w : List ℕ) : windowOwner W w <+: w := by
  induction w using List.reverseRecOn with
  | nil => simp [windowOwner]
  | append_singleton u k ih =>
    simp only [windowOwner,List.reverseRecOn_concat]
    split
    · exact ih.trans (List.prefix_append ..)
    · exact List.prefix_refl _

/-- A record cannot merge a descendant back across a visible external edge. -/
theorem windowOwner_below (W : Window d) {v w : List ℕ} (own : windowOwner W v=v) (pre : v <+: w) :
    v <+: windowOwner W w := by
  obtain ⟨a,rfl⟩ := pre
  induction a using List.reverseRecOn with
  | nil => simp [own]
  | append_singleton u k ih =>
    rw [←List.append_assoc]
    simp only [windowOwner,List.reverseRecOn_concat]
    split
    · exact ih
    · exact (List.prefix_append v u).trans (List.prefix_append ..)

/-- The near and far rows of an accepted slot are visible marked spine
rows, and the new dimer representative is precisely the child address. -/
theorem freeWindow_positions (hd : 2≤d) (Q : Finset (Site d)) (t : ℕ) (W : Window d)
    (U : (List ℕ × Table d) → Finset ℕ) {u : List ℕ × ℕ} (h : windowFreeCut hd Q t W U u.1 u.2) :
    (∃ x y, W u.1=.inr (x,true) ∧ W (u.1++[u.2])=.inr (y,true)) ∧
    windowOwner W (u.1++[u.2])=u.1++[u.2] ∧ windowCutSize Q (u.1++[u.2]) t W := by
  obtain ⟨x,y,hx,hy,_,_,cross,_,_,size⟩ := h
  refine ⟨⟨x,y,hx,hy⟩,?_,size⟩
  have extEdge : ¬windowInternal W u.1 (u.1++[u.2]) := by
    rintro ⟨a,b,ha,hb,eq⟩
    simp [windowSite,hx,hy] at ha hb
    exact cross (ha.symm ▸ hb.symm ▸ eq)
  simp only [windowOwner,List.reverseRecOn_concat,ite_eq_right extEdge]

/-- At most t free slots in any finite collection can pass the root-side
cutoff in a record whose spine flags lie on a common finite word. The
near-side owners inject into the last selected root component. -/
theorem finite_window_slot_bound (hd : 2≤d) (Q : Finset (Site d)) (t : ℕ) (W : Window d)
    (U : (List ℕ × Table d) → Finset ℕ) (path : List ℕ)
    (sp : ∀ w x, W w=.inr (x,true) → w <+: path) (S : Finset (List ℕ × ℕ))
    (active : ∀ u∈S, windowFreeCut hd Q t W U u.1 u.2) : S.card≤t := by
  by_cases non : S.Nonempty
  · obtain ⟨u,hu,maxLen⟩ := S.exists_max_image (fun v ↦ v.1.length) non
    let info (v) (h : v∈S) := freeWindow_positions hd Q t W U (active v h)
    obtain ⟨_,K,bound,owners⟩ := (info u hu).2.2
    have pref (v) (h : v∈S) : v.1 <+: path ∧ v.1++[v.2] <+: path := by
      obtain ⟨x,y,hx,hy⟩ := (info v h).1
      exact ⟨sp _ _ hx,sp _ _ hy⟩
    have mem (v) (h : v∈S) : windowOwner W v.1∈K := by
      obtain ⟨x,y,hx,hy⟩ := (info v h).1
      refine owners v.1 x (fun hp ↦ ?_) (by simp [windowSite,hx])
      have hl := hp.length_le
      simp only [List.length_append,List.length_singleton] at hl
      have := maxLen v h; omega
    have earlier {a b} (ha : a∈S) (hb : b∈S) (lt : a.1.length<b.1.length) :
        (windowOwner W a.1).length < (windowOwner W b.1).length := by
      have pre := List.prefix_of_prefix_length_le (pref a ha).2 (pref b hb).1 (by simpa using lt)
      have child := (windowOwner_below W (info a ha).2.1 pre).length_le
      have par := (windowOwner_prefix W a.1).length_le
      simp only [List.length_append,List.length_singleton] at child
      omega
    apply (Finset.card_le_card_of_injOn (fun v : List ℕ × ℕ ↦ windowOwner W v.1) mem ?_).trans bound
    intro a ha b hb eq
    have same : a.1.length=b.1.length := by
      rcases lt_trichotomy a.1.length b.1.length with h|h|h
      · exact ((earlier ha hb h).ne (congrArg List.length eq)).elim
      · exact h
      · exact ((earlier hb ha h).ne (congrArg List.length eq.symm)).elim
    have near := (List.prefix_of_prefix_length_le (pref a ha).1 (pref b hb).1 same.le).eq_of_length same
    have farLen : (a.1++[a.2]).length=(b.1++[b.2]).length := by simp [same]
    have far := (List.prefix_of_prefix_length_le (pref a ha).2 (pref b hb).2 farLen.le).eq_of_length farLen
    rw [near] at far
    exact Prod.ext near (List.singleton_inj.mp (List.append_cancel_left far))
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]

omit [NeZero d] in
/-- The actual finite window flags only ancestors of the original hidden slot. -/
theorem finiteWindow_flag_prefix (B : Finset (Site d)) (R : SpineRecord d) (w : List ℕ) (x : Site d)
    (e : finiteWindow B R w=.inr (x,true)) : w <+: R.emptySlot := by
  unfold finiteWindow at e
  split at e
  · contradiction
  · cases h : R.particles w with
    | inl a => simp [h,entry] at e
    | inr y =>
      by_cases hy : y∈B
      · have eq : w=R.emptySlot.take w.length := (by simpa [h,entry,hy] using e : y=x ∧ w=_).2
        exact eq ▸ List.take_prefix ..
      · simp [h,entry,hy] at e

omit [NeZero d] in
/-- The vertex projection from the full incident-edge record is the
original finite addressed window at the smaller set of sites. -/
theorem finite_fullRead_sites (B : Finset (Site d)) (R : SpineRecord d) :
    (fullRead B (finiteWindow (withNeighbours B) R)).1=finiteWindow B R := by
  funext w
  by_cases h : R.emptySlot <+: w <;> cases eq : R.particles w with
  | inl a => simp [finiteWindow,h,fullRead,entry,eq]
  | inr x =>
    by_cases hx : x∈B
    · have hb : x∈withNeighbours B := mem_union_left _ hx
      simp [finiteWindow,h,fullRead,entry,eq,hx,hb]
    · by_cases hb : x∈withNeighbours B <;> simp [finiteWindow,h,fullRead,entry,eq,hx,hb]

omit [NeZero d] in
/-- Projecting the full Kesten record onto its vertex rows gives the Kesten
window at the original radius. -/
theorem kesten_fullRead_sites (B : Finset (Site d)) (X : SpatialSample d) :
    (fullRead B (kestenWindow (withNeighbours B) X)).1=kestenWindow B X := by
  funext w
  by_cases h : w∈kestenTree X.1 <;> by_cases hx : position 0 X.2 w∈B
  all_goals by_cases hb : position 0 X.2 w∈withNeighbours B
  all_goals first | exact (hb (mem_union_left _ hx)).elim | simp [fullRead,kestenWindow,entry,h,hx,hb]

/-- Sum a local test at every selected real slot of the marked spatial
record. The same reader applies to finite and Kesten trees. -/
def freeSlotSum (hd : 2≤d) (Q : Finset (Site d)) (t : ℕ)
    (φ : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞) (Y : MarkedWindowRecord d) :=
  ∑' u : List ℕ × ℕ, if windowFreeCut hd Q t Y.1.1 Y.2.2 u.1 u.2 then φ Y u else 0

/-- The whole selected sum, including its random number of terms, is a
measurable function of the named and marked local record. -/
theorem measurable_freeSlotSum (hd : 2≤d) (Q : Finset (Site d)) (t : ℕ)
    (φ : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞) (hm : ∀ u, Measurable (fun Y ↦ φ Y u)) :
    Measurable (freeSlotSum hd Q t φ) := by
  apply Measurable.tsum; intro u
  apply (hm u).ite _ measurable_const
  exact ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) (measurable_windowFreeCut hd Q t u.1 u.2)

/-- Every unit-bounded nonnegative slot test sums to at most the cutoff
in the finite experiment, pointwise in the endpoint, names, and marks. -/
theorem finite_freeSlotSum_le (hd : 2≤d) (Q B : Finset (Site d)) (t : ℕ)
    (φ : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞) (bound : ∀ Y u, φ Y u≤1)
    (Y : EndpointDraw d) : freeSlotSum hd Q t φ (Prod.map (fullRead B ∘ finiteWindow (withNeighbours B)) id Y)≤t := by
  let V := Prod.map (fullRead B ∘ finiteWindow (withNeighbours B)) id Y
  let W := finiteWindow B Y.1
  let P (u : List ℕ × ℕ) := windowFreeCut hd Q t W Y.2.2 u.1 u.2
  change (∑' u, if windowFreeCut hd Q t (fullRead B (finiteWindow (withNeighbours B) Y.1)).1 Y.2.2 u.1 u.2 then φ V u else 0)≤t
  rw [finite_fullRead_sites,ENNReal.tsum_eq_iSup_sum]
  apply iSup_le; intro S
  change (∑ u ∈ S, if P u then φ V u else 0)≤_
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _u ∈ S.filter P, (1:ℝ≥0∞) := Finset.sum_le_sum fun u _ ↦ bound V u
    _ = ((S.filter P).card : ℝ≥0∞) := by simp
    _ ≤ _ := by exact_mod_cast finite_window_slot_bound hd Q t W Y.2.2 Y.1.emptySlot (finiteWindow_flag_prefix B Y.1) (S.filter P) (fun _ h ↦ (mem_filter.mp h).2)

/-- Uniform local convergence of the whole cutoff free-cut sum for all
measurable weights between zero and one. The limit sums over the actual
free edges of the contracted Kesten ray, each at its own spine depth. -/
theorem marked_free_cut_integrals (p : CriticalOffspring) (hd : 5≤d) (t : ℕ) {ε : ℝ} (hε : 0<ε) :
    let hdim : 2≤d := by omega
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    let B := cutWindow Q
    ∀ᶠ R : ℝ in atTop, ∀ φ : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞,
      (∀ u, Measurable (fun Y ↦ φ Y u)) → (∀ Y u, φ Y u≤1) →
      |(∫ x, (freeSlotSum hdim Q t φ (Prod.map (fullRead B ∘ finiteWindow (withNeighbours B)) id x)).toReal
          ∂(realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hdim))) -
       (∫ Z, (∑' i : ℕ, if freeRayStep hdim Z i ∧ (rayRootKeys Z.1 i).ncard≤t then
          φ (Prod.map (fullRead B ∘ kestenWindow (withNeighbours B)) id Z) (raySlot Z.1.1 i) else 0).toReal
          ∂markedInputLaw p hdim)| < ε := by
  let hdim : 2≤d := by omega
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let fv := Prod.map (fullRead B ∘ finiteWindow (withNeighbours B)) (id : ((List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)) → _)
  let kv := Prod.map (fullRead B ∘ kestenWindow (withNeighbours B)) (id : ((List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)) → _)
  have sides : ∀ᵐ Z ∂markedInputLaw p hdim, ∀ i, (rayRootKeys Z.1 i).Finite := by
    let _ : IsProbabilityMeasure (seedLaw p hdim) := by unfold seedLaw; infer_instance
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Recurrence.spatial_spine_root_sides_finite_ae p d)] with Z hz i
    exact (hz i).image _
  dsimp only
  filter_upwards [marked_window_integral p hd B t (Nat.cast_nonneg t) hε] with R comp φ hm bound
  let f := freeSlotSum hdim Q t φ
  let test (Y : MarkedWindowRecord d) := min (t:ℝ) (f Y).toReal
  have h := comp test (measurable_const.min (measurable_freeSlotSum hdim Q t φ hm).ennreal_toReal)
    (fun Y ↦ ⟨le_min (Nat.cast_nonneg t) ENNReal.toReal_nonneg,min_le_left ..⟩)
  have drop (v : ℝ≥0∞) (hv : v≤t) : min (t:ℝ) v.toReal=v.toReal := by
    apply min_eq_right
    simpa using ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top t) hv) (ENNReal.natCast_ne_top t) |>.mpr hv
  have finite (Y : EndpointDraw d) : test (fv Y)=(f (fv Y)).toReal := drop _ (finite_freeSlotSum_le hdim Q B t φ bound Y)
  change |(∫ Y, test (fv Y) ∂_)-(∫ Z, test (kv Z) ∂_)|<ε at h
  simp_rw [finite] at h
  convert h using 3
  apply integral_congr_ae
  filter_upwards [sides,bounded_free_ray_cuts p hdim] with Z hfin hlim
  let A := {n : ℕ | freeRayStep hdim Z n ∧ (rayRootKeys Z.1 n).ncard≤t}
  let fz (i : ℕ) := φ (kv Z) (raySlot Z.1.1 i)
  have equiv : f (kv Z)=∑' i, if i∈A then fz i else 0 := by
    unfold f freeSlotSum
    change (∑' u, if windowFreeCut hdim Q t (fullRead B (kestenWindow (withNeighbours B) Z.1)).1 Z.2.2 u.1 u.2 then φ (kv Z) u else 0)=_
    rw [kesten_fullRead_sites]
    exact windowFreeCut_sum hdim Z t _ hfin
  have hh := hlim t
  have small : (∑' i, if i∈A then fz i else 0)≤(t:ℝ≥0∞) := by
    have sums : (∑' i : A, fz i.val)=∑' i, if i∈A then fz i else 0 := by simpa only [Set.indicator_apply] using tsum_subtype A fz
    rw [←sums]
    let _ := hh.1.fintype
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _ : A, (1:ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ bound _ _
      _ = (A.ncard : ℝ≥0∞) := by simp
      _ ≤ _ := by exact_mod_cast hh.2
  exact ((congrArg ENNReal.toReal equiv).symm.trans (drop _ (equiv.symm ▸ small)).symm)

end BRW.Simplified.Dimer
