module

public import BRW.MergedMarkMass
public import BRW.RecurrenceBlocks
public import BRW.SimplifiedDimerRayCuts

@[expose] public section

/-! The three-step geometric event of §8.3. All k choices of continuing
child are allowed. At the two central particles every incident edge is
external and the inventory consists of the parent and the k children. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer Recurrence
variable {d : ℕ} [NeZero d] (hd : 2 ≤ d)

def transverse : Dir d := (⟨1,hd⟩,true)

theorem transverse_external {ω : SpatialSample d} {v : List ℕ} {j : ℕ}
    (h : ω.2 (v++[j]) = transverse hd) :
    base (position 0 ω.2 v) ≠ base (position 0 ω.2 (v++[j])) := by
  let i : Fin d := ⟨1,hd⟩
  have hi : i ≠ 0 := by intro hi; have hh := congrArg Fin.val hi; simp [i] at hh
  intro e
  have he := congrFun e i
  rw [position_child,h,show dirVec (transverse hd) = unit i from dirVec_eq_unit i] at he
  simp [base,Function.update_of_ne hi,unit] at he

def pattern (k m : ℕ) (ω : SpatialSample d) : Prop :=
  (∀ r : Bool, (ω.1.1 (blockLevel m r)).1 = k) ∧
    ∀ s : StepSlot k, ω.2 (blockAddress ω.1 m s) = transverse hd

/-- Every central family sends all of its children to other dimers. -/
theorem pattern_child {k m : ℕ} {ω : SpatialSample d} (hp : pattern hd k m ω)
    (r : Bool) (j : ℕ) (hj : spine ω.1 (blockLevel m r) ++ [j] ∈ kestenTree ω.1) :
    j < k ∧ base (position 0 ω.2 (spine ω.1 (blockLevel m r))) ≠
      base (position 0 ω.2 (spine ω.1 (blockLevel m r) ++ [j])) := by
  have h := ((child_mem_ordinaryTree _ _ _).mp hj).2
  have hjk : j < k := by simpa [kestenDegree,hp.1 r] using h
  exact ⟨hjk,transverse_external hd (ω := ω) (hp.2 (some (r,⟨j,hjk⟩)))⟩

theorem pattern_external {k m : ℕ} {ω : SpatialSample d} (hp : pattern hd k m ω) :
    externalRayStep ω (3*m+1) :=
  (pattern_child hd hp false _ (spine_mem_kestenTree ω.1 (3*m+1+1))).2

theorem pattern_owner {k m : ℕ} {ω : SpatialSample d} (hp : pattern hd k m ω) (r : Bool) :
    owner 0 ω.2 (spine ω.1 (blockLevel m r)) = spine ω.1 (blockLevel m r) := by
  cases r
  · change owner 0 ω.2 (spine ω.1 (3*m) ++ [(ω.1.1 (3*m)).2.val]) = _
    rw [owner_child,ite_eq_right (transverse_external hd (ω := ω)
      (v := spine ω.1 (3*m)) (j := (ω.1.1 (3*m)).2.val) (hp.2 none))]
    rfl
  · change owner 0 ω.2 (spine ω.1 (3*m+1) ++ [(ω.1.1 (3*m+1)).2.val]) = _
    rw [owner_child]
    split
    · rename_i h
      exact (pattern_external hd hp h).elim
    · rfl

theorem pattern_singleton {k m : ℕ} {ω : SpatialSample d} (hp : pattern hd k m ω)
    (r : Bool) (v : List ℕ) (hv : v ∈ kestenTree ω.1)
    (he : owner 0 ω.2 v = spine ω.1 (blockLevel m r)) :
    v = spine ω.1 (blockLevel m r) := by
  induction v using List.reverseRecOn with
  | nil => simpa [owner] using he
  | append_singleton v j ih =>
    rw [owner_child] at he
    split at he
    · rename_i h
      have hv' := ih (Descriptive.Tree.mem_of_append hv) he
      subst v
      exact ((pattern_child hd hp r j hv).2 h).elim
    · exact he

def possiblePorts (u : List ℕ) (k : ℕ) : Finset ℕ :=
  insert (Encodable.encode (some (u,u.dropLast) : PortKey))
    ((range k).image fun j ↦ Encodable.encode (some (u,u++[j]) : PortKey))

theorem possiblePorts_le (u : List ℕ) (k : ℕ) :
    (possiblePorts u k).card ≤ k+1 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans (card_range k).le) _

theorem pattern_port {k m : ℕ} {ω : SpatialSample d} (hp : pattern hd k m ω)
    (r : Bool) (q : PortKey) (hq : hasPortKey ω (spine ω.1 (blockLevel m r)) q) :
    Encodable.encode q ∈ possiblePorts (spine ω.1 (blockLevel m r)) k := by
  cases q with
  | none =>
    have hh := congrArg List.length (show spine ω.1 (blockLevel m r) = [] from hq)
    simp [blockLevel] at hh
  | some q =>
    obtain ⟨u,v⟩ := q
    obtain ⟨hu,hv,ha,he,_⟩ := hq
    obtain rfl := pattern_singleton hd hp r u hu he
    rcases ha with ⟨j,rfl⟩|⟨j,hj⟩
    · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨j,mem_range.mpr
        (pattern_child hd hp r _ hv).1,rfl⟩))
    · have eq : (spine ω.1 (blockLevel m r)).dropLast = v := by rw [hj,List.dropLast_concat]
      exact mem_insert.mpr (Or.inl (by rw [eq]))

theorem pattern_table_card {k m : ℕ} {ω : SpatialSample d} (hp : pattern hd k m ω) (r : Bool) :
    (readTable hd ω (spine ω.1 (blockLevel m r))).2.1.card ≤ k+1 := by
  let u := spine ω.1 (blockLevel m r)
  apply le_trans _ (possiblePorts_le u k)
  apply card_le_card
  by_cases h : ∃ T, Matches hd ω u T
  · obtain ⟨T,hh⟩ := h
    rw [readTable_eq hh]
    intro i hi
    obtain ⟨q,hq,_⟩ := hh.2.2 ⟨i,hi⟩
    change Encodable.encode q = i at hq
    subst i
    exact pattern_port hd hp r q ((hh.2.1 q).mpr hi)
  · change (readTable hd ω u).2.1 ⊆ _
    rw [readTable,dif_neg h]
    exact empty_subset _

theorem pattern_mass_lower (p : CriticalOffspring) {k m : ℕ} {ω : SpatialSample d}
    (hp : pattern hd k m ω) (r : Bool) :
    successBound p d k ≤ emptyMass p hd (readTable hd ω (spine ω.1 (blockLevel m r))) :=
  emptyMass_lower p hd _ _ (pattern_table_card hd hp r)

end BRW.Merged
