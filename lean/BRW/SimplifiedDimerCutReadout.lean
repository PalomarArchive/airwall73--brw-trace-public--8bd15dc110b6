module

public import BRW.SimplifiedDimerCutRadius
public import BRW.SimplifiedDimerMarkReadout

@[expose] public section

/-! Recognition of the root-side size cutoff on the original finite and
infinite trees from the same spatial box, including branches which go
outside the box and return at much later times. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

/-- A finite spatial window passes the root-side test if no visible root-side particle leaves the core and its visible owner set has at most t elements. -/
def windowCutSize (Q : Finset (Site d)) (v : List ℕ) (t : ℕ) (W : Window d) : Prop :=
  (∀ w x, ¬v <+: w → windowSite W w=some x → x∈Q) ∧
  ∃ K : Finset (List ℕ), K.card≤t ∧ ∀ w x, ¬v <+: w → windowSite W w=some x → windowOwner W w∈K

/-- The cutoff is measurable on the fixed spatial record, without any a priori bound on word lengths. -/
theorem measurableSet_windowCutSize (Q : Finset (Site d)) (v : List ℕ) (t : ℕ) :
    MeasurableSet {W | windowCutSize Q v t W} := by
  unfold windowCutSize
  simp only [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists]
  refine MeasurableSet.inter (.iInter fun w ↦ .iInter fun x ↦ .iInter fun _ ↦ ?_) (.iUnion fun K ↦ (MeasurableSet.const _).inter (.iInter fun w ↦ .iInter fun x ↦ .iInter fun _ ↦ ?_))
  · by_cases h : x∈Q
    · simpa only [h,imp_true_iff,Set.ofPred_true] using (MeasurableSet.univ (α := Window d))
    · simpa [h,Set.compl_ofPred] using (measurableSet_windowSite w x).compl
  · have h := (measurableSet_windowSite w x).compl.union ((measurable_windowOwner w) K.measurableSet)
    convert h using 1
    ext W; change (_ → _) ↔ (¬_ ∨ _); exact imp_iff_not_or

/-- The size test depends only on site rows on the root side, even though the owner is computed recursively using ancestor addresses. -/
theorem windowCutSize_congr (Q : Finset (Site d)) (v : List ℕ) (t : ℕ) (W V : Window d)
    (sitesEq : ∀ w, ¬v <+: w → windowSite W w=windowSite V w) : windowCutSize Q v t W ↔ windowCutSize Q v t V := by
  have owners (w : List ℕ) (side : ¬v <+: w) : windowOwner W w=windowOwner V w := by
    induction w using List.reverseRecOn with
    | nil => simp only [windowOwner,List.reverseRecOn_nil]
    | append_singleton u k ih =>
      have old : ¬v <+: u := fun h ↦ side (h.trans (List.prefix_append ..))
      have he : windowInternal W u (u++[k]) ↔ windowInternal V u (u++[k]) := by unfold windowInternal; rw [sitesEq u old,sitesEq _ side]
      have step (X : Window d) : windowOwner X (u++[k])=if windowInternal X u (u++[k]) then windowOwner X u else u++[k] := by
        simp only [windowOwner,List.reverseRecOn_concat]
      rw [step,step,propext he,ih old]
  have one {U Z : Window d} (hr : ∀ w, ¬v <+: w → windowSite U w=windowSite Z w)
      (ho : ∀ w, ¬v <+: w → windowOwner U w=windowOwner Z w) (h : windowCutSize Q v t U) : windowCutSize Q v t Z := by
    obtain ⟨hc,K,hK,hk⟩ := h
    exact ⟨fun w x hs hx ↦ hc w x hs ((hr w hs).trans hx),K,hK,fun w x hs hx ↦ (ho w hs) ▸ hk w x hs ((hr w hs).trans hx)⟩
  exact ⟨one sitesEq owners,one (fun w h ↦ (sitesEq w h).symm) (fun w h ↦ (owners w h).symm)⟩

/-- An endpoint truncation retains every root-side particle of an earlier cut, regardless of its genealogical depth. -/
theorem finite_cutSize_iff_kesten (B Q : Finset (Site d)) (ω : SpatialSample d) {i n : ℕ} (hi : i≤n) (t : ℕ) :
    windowCutSize Q (spine ω.1 (i+1)) t (finiteWindow B (truncateSpine n ω)) ↔
      windowCutSize Q (spine ω.1 (i+1)) t (kestenWindow B ω) := by
  apply windowCutSize_congr; intro w hw
  have h : ¬spine ω.1 (n+1) <+: w := fun he ↦ hw ((spine_prefix ω.1 (Nat.succ_le_succ hi)).trans he)
  by_cases mem : w∈kestenTree ω.1 <;> by_cases inB : position 0 ω.2 w∈B <;>
    simp [windowSite,finiteWindow,truncateSpine,kestenWindow,entry,h,mem,inB]

/-- On the Kesten tree this local test is equivalent to the size of the whole cut component. The first particle leaving the core would still be visible in the surrounding window. -/
theorem windowCutSize_iff (ω : SpatialSample d) (n t : ℕ) (hf : (rayRootKeys ω n).Finite)
    (Q B : Finset (Site d)) (hQ : Q=latticeCube 0 (2*(t:ℝ))) (hB : withNeighbours Q⊆B) :
    windowCutSize Q (spine ω.1 (n+1)) t (kestenWindow B ω) ↔ (rayRootKeys ω n).ncard≤t := by
  let W := kestenWindow B ω
  let v := spine ω.1 (n+1)
  have inB : Q⊆B := fun _ h ↦ hB (mem_union_left _ h)
  have dimerIn (x : Site d) (hx : x∈Q) : sites (base x)⊆B := by
    intro y hy
    have yIn (a u v : Site d) (hu : u∈sites a) (hv : v∈sites a) : v=u ∨ (lattice d).Adj u v := by
      simp only [sites,mem_insert,mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact .inl (hv.trans hu.symm)
      · exact .inr ⟨0,.inl (by rw [hu,hv])⟩
      · exact .inr ⟨0,.inr (by rw [hu,hv])⟩
      · exact .inl (hv.trans hu.symm)
    rcases yIn _ x y (mem_sites_base x) hy with rfl | ha
    · exact inB hx
    · exact hB (endpoints_mem_withNeighbours Q ha (.inl hx)).2
  have closed (h : ∀ w x, ¬v <+: w → windowSite W w=some x → x∈Q) (w : List ℕ) (hw : w∈kestenTree ω.1) (hs : ¬v <+: w) : position 0 ω.2 w∈Q := by
    induction w using List.reverseRecOn with
    | nil => rw [hQ,position_nil]; exact (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by simp)
    | append_singleton u k ih =>
      have old := ih (Descriptive.Tree.mem_of_append hw) (fun hp ↦ hs (hp.trans (List.prefix_append ..)))
      exact h _ _ hs ((windowSite_kesten ..).mpr ⟨hw,rfl,hB (endpoints_mem_withNeighbours Q (position_child_adj 0 ω.2 u k) (.inl old)).2⟩)
  constructor
  · rintro ⟨hq,K,hK,hk⟩
    have sub : rayRootKeys ω n⊆(K : Set (List ℕ)) := by
      rintro _ ⟨w,⟨hw,hs⟩,rfl⟩
      have h := closed hq w hw hs
      have row := hk w _ hs ((windowSite_kesten ..).mpr ⟨hw,rfl,inB h⟩)
      rwa [windowOwner_kesten B ω w hw (dimerIn _ h)] at row
    exact (Set.ncard_le_ncard sub (finite_toSet K)).trans (by simpa using hK)
  · intro h
    have cell (w) (hw : w∈kestenTree ω.1) (hs : ¬v <+: w) := hQ.symm ▸ rayRootKeys_box ω n t hf h w hw hs _ rfl
    refine ⟨fun w x hs hx ↦ ?_,hf.toFinset,(Set.ncard_eq_toFinset_card _ hf) ▸ h,fun w x hs hx ↦ ?_⟩
    · obtain ⟨hw,rfl,_⟩ := (windowSite_kesten ..).mp hx; exact cell w hw hs
    · obtain ⟨hw,rfl,_⟩ := (windowSite_kesten ..).mp hx
      rw [windowOwner_kesten B ω w hw (dimerIn _ (cell w hw hs)),Set.Finite.mem_toFinset]
      exact ⟨w,⟨hw,hs⟩,rfl⟩

end BRW.Simplified.Dimer
