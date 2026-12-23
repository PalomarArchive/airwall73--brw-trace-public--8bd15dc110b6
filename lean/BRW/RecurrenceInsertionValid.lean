module

public import BRW.RecurrenceInsertionGadget

@[expose] public section

/-! Validation of the bounded insertion as a plane colony, including the
bijection on old exit slots and the single additional exit at the root. -/

noncomputable section
open LatticeProb
open scoped Classical

namespace BRW.Colonies.Insertion

variable {d : ℕ} [NeZero d] {k ℓ : ℕ} {c : PlaneColonyCode} {I J : Finset ℕ}
    {dir : ℕ → Dir d} {oldEntrance entrance : ℕ}

private def query (c : PlaneColonyCode) (t : List ℕ × ℕ) (i : ℕ) : Prop :=
  ∃ h : t.1 ∈ c.1, (c.2 ⟨t.1,h⟩).2[t.2]? = some (some i)

private def slotKey {c : PlaneColonyCode} (s : c.Slot) : List ℕ × ℕ := (s.1.val,s.2.val)

private theorem slotKey_injective (c : PlaneColonyCode) : Function.Injective (slotKey (c := c)) := by
  rintro ⟨⟨a,ha⟩,⟨i,hi⟩⟩ ⟨⟨b,hb⟩,⟨j,hj⟩⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

private theorem query_iff (c : PlaneColonyCode) (t : List ℕ × ℕ) (i : ℕ) :
    query c t i ↔ ∃ s : c.Slot, slotKey s = t ∧ c.slotLabel s = some i := by
  obtain ⟨w,j⟩ := t
  constructor
  · rintro ⟨hw,hj⟩
    obtain ⟨h,he⟩ := List.getElem?_eq_some_iff.mp hj
    exact ⟨⟨⟨w,hw⟩,⟨j,h⟩⟩,rfl,he⟩
  · rintro ⟨⟨⟨u,hu⟩,⟨l,hl⟩⟩,ht,hh⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
    exact ⟨hu,List.getElem?_eq_some_iff.mpr ⟨hl,hh⟩⟩

private theorem unique_query_iff (c : PlaneColonyCode) (i : ℕ) :
    (∃! t, query c t i) ↔ ∃! s : c.Slot, c.slotLabel s = some i := by
  constructor
  · rintro ⟨t,ht,huniq⟩
    obtain ⟨s,hs,hl⟩ := (query_iff c t i).mp ht
    refine ⟨s,hl,fun u hu ↦ slotKey_injective c ?_⟩
    exact (huniq _ ((query_iff ..).mpr ⟨u,rfl,hu⟩)).trans hs.symm
  · rintro ⟨s,hs,huniq⟩
    refine ⟨slotKey s,(query_iff ..).mpr ⟨s,rfl,hs⟩, ?_⟩
    intro t ht
    obtain ⟨u,rfl,hu⟩ := (query_iff c t i).mp ht
    exact congrArg slotKey (huniq _ hu)

private def liftKey (t : List ℕ × ℕ) : List ℕ × ℕ := ([0,0] ++ t.1,t.2)

private theorem query_graft (hk : 2 ≤ k) (t : List ℕ × ℕ) (l : ℕ) :
    query (graft k ℓ c) t l ↔ (t = ([],1) ∧ l = ℓ) ∨ ∃ u, t = liftKey u ∧ query c u l := by
  obtain ⟨w,j⟩ := t
  cases w with
  | nil =>
    by_cases hj : j = 1
    · subst j
      have hk' : 1 < k := hk
      simp [query,graft,rootSlots_lookup,hk',liftKey]
      exact eq_comm
    · by_cases hlt : j < k <;> simp [query,graft,rootSlots_lookup,hj,hlt,liftKey]
  | cons a w =>
    cases w with
    | nil =>
      by_cases hj : j < k <;> simp [query,graft,hj,liftKey]
    | cons b w =>
      by_cases hab : a = 0 ∧ b = 0
      · obtain ⟨rfl,rfl⟩ := hab
        constructor
        · rintro ⟨hh,he⟩
          have hw : w ∈ c.1 := mem_graft_old.mp hh
          have ha := read_old k ℓ c hw
          refine Or.inr ⟨(w,j),rfl,hw,?_⟩
          change (read k ℓ c ([0,0] ++ w)).2[j]? = _ at he
          rwa [ha] at he
        · rintro (⟨hh,_⟩ | ⟨⟨u,i⟩,hu,hq⟩)
          · cases (Prod.mk.inj hh).1
          · obtain ⟨rfl,rfl⟩ : w = u ∧ j = i := by simpa [liftKey] using hu
            obtain ⟨hw,hq⟩ := hq
            refine ⟨mem_graft_old.mpr hw, ?_⟩
            change (read k ℓ c ([0,0] ++ w)).2[j]? = _
            rwa [read_old k ℓ c hw]
      · constructor
        · rintro ⟨_,he⟩
          change (read k ℓ c (a::b::w)).2[j]? = _ at he
          simp [read_leaf k ℓ c hab] at he
        · rintro (⟨hh,_⟩ | ⟨⟨u,i⟩,hu,_⟩)
          · cases (Prod.mk.inj hh).1
          · have hpair : a = 0 ∧ b = 0 ∧ w = u := by simpa [liftKey] using congrArg Prod.fst hu
            have : a = 0 ∧ b = 0 := ⟨hpair.1,hpair.2.1⟩
            exact (hab this).elim

private theorem graft_parent (hk : 2 ≤ k) (ho : c.Valid k J dir oldEntrance)
    (u : (graft k ℓ c).1) (h : u.val ≠ []) : u.val.dropLast ∈ (graft k ℓ c).1 := by
  obtain ⟨w,hw⟩ := u
  cases w with
  | nil => exact (h rfl).elim
  | cons a w =>
    cases w with
    | nil => exact mem_graft_nil ..
    | cons b w =>
      by_cases hab : a = 0 ∧ b = 0
      · obtain ⟨rfl,rfl⟩ := hab
        have hw' : w ∈ c.1 := mem_graft_old.mp hw
        cases w with
        | nil => exact mem_graft_single.mpr (by simp [budSlots]; omega)
        | cons v vs =>
          change ([0,0] ++ v :: vs).dropLast ∈ graftSet k c
          rw [List.dropLast_append_cons]
          exact mem_graft_old.mpr (ho.parent_mem ⟨v::vs,hw'⟩ (by simp))
      · obtain ⟨rfl,ha,_⟩ := (mem_graft_leaf hab).mp hw
        exact mem_graft_single.mpr ha

private theorem graft_children (hk : 2 ≤ k) (ho : c.Valid k J dir oldEntrance)
    (u : (graft k ℓ c).1) (j : ℕ) :
    u.val ++ [j] ∈ (graft k ℓ c).1 ↔ ((graft k ℓ c).2 u).2[j]? = some none := by
  obtain ⟨w,hw⟩ := u
  cases w with
  | nil =>
    change [j] ∈ graftSet k c ↔ (rootSlots k ℓ)[j]? = some none
    rw [mem_graft_single,rootSlots_lookup]
    by_cases hj : j < k <;> by_cases h₁ : j = 1 <;> simp [budSlots,hj,h₁]
  | cons a w =>
    cases w with
    | nil =>
      have ha : a ∈ budSlots k := mem_graft_single.mp hw
      change a :: j :: [] ∈ graftSet k c ↔ (List.replicate k (none : Option ℕ))[j]? = some none
      by_cases hab : a = 0 ∧ j = 0
      · obtain ⟨rfl,rfl⟩ := hab
        have h0 : 0 < k := by omega
        exact iff_of_true (mem_graft_old.mpr ho.root_mem) (List.getElem?_replicate_of_lt h0)
      · by_cases hj : j < k <;> simp [mem_graft_leaf hab,ha,hj]
    | cons b w =>
      by_cases hab : a = 0 ∧ b = 0
      · obtain ⟨rfl,rfl⟩ := hab
        have hw' : w ∈ c.1 := mem_graft_old.mp hw
        change [0,0] ++ (w ++ [j]) ∈ graftSet k c ↔ (read k ℓ c ([0,0] ++ w)).2[j]? = some none
        rw [mem_graft_old,read_old k ℓ c hw']
        exact ho.internal_children ⟨w,hw'⟩ j
      · change a :: b :: (w ++ [j]) ∈ graftSet k c ↔ (read k ℓ c (a :: b :: w)).2[j]? = some none
        simp [mem_graft_leaf hab,read_leaf k ℓ c hab]

private theorem graft_buds (ho : c.Valid k J dir oldEntrance) (u : (graft k ℓ c).1) (h : Odd u.val.length) :
    ((graft k ℓ c).2 u).1 = true ∧ ((graft k ℓ c).2 u).2.length = k ∧
    ∀ x ∈ ((graft k ℓ c).2 u).2, x = none := by
  obtain ⟨w,hw⟩ := u
  cases w with
  | nil => simp at h
  | cons a w =>
    cases w with
    | nil => simp [graft,read]
    | cons b w =>
      by_cases hab : a = 0 ∧ b = 0
      · obtain ⟨rfl,rfl⟩ := hab
        have hw' : w ∈ c.1 := mem_graft_old.mp hw
        have hodd : Odd w.length := by
          obtain ⟨t,ht⟩ := h
          change (0 :: 0 :: w).length = _ at ht
          simp only [List.length_cons] at ht
          exact ⟨t-1, by omega⟩
        have hs : read k ℓ c (0::0::w) = c.2 ⟨w,hw'⟩ := read_old k ℓ c hw'
        simpa only [graft,hs] using ho.bud_test ⟨w,hw'⟩ hodd
      · obtain ⟨rfl,_,_⟩ := (mem_graft_leaf hab).mp hw
        have hn : ¬ Odd (2 : ℕ) := by decide
        exact (hn h).elim

theorem graft_valid (hk : 2 ≤ k) (ho : c.Valid k J dir oldEntrance) (he : entrance ∈ I)
    (hlabels : ∀ t : ℕ, t ∈ I.erase entrance ↔ t = ℓ ∨ t ∈ J.erase oldEntrance)
    (hdisjoint : ℓ ∉ J.erase oldEntrance) : (graft k ℓ c).Valid k I dir entrance := by
  have allowed (u : List ℕ × ℕ) (i : ℕ) (h : query c u i) : i ∈ J.erase oldEntrance := by
    obtain ⟨s,_,hs⟩ := (query_iff c u i).mp h
    exact ho.allowed_exits s i hs
  refine ⟨he,mem_graft_nil ..,graft_parent hk ho,graft_children hk ho,?_,?_,graft_buds ho,?_⟩
  · intro s i h
    have hq := (query_iff _ _ i).mpr ⟨s,rfl,h⟩
    rcases (query_graft hk _ i).mp hq with ⟨_,hl⟩ | ⟨u,_,hu⟩
    · exact (hlabels i).mpr (Or.inl hl)
    · exact (hlabels i).mpr (Or.inr (allowed u i hu))
  · intro i hi
    apply (unique_query_iff _ i).mp
    rcases (hlabels i).mp hi with rfl | hold
    · refine ⟨([],1),(query_graft hk _ _).mpr (Or.inl ⟨rfl,rfl⟩), ?_⟩
      intro u hu
      rcases (query_graft hk _ _).mp hu with ⟨h,_⟩ | ⟨v,_,hv⟩
      · exact h
      · exact (hdisjoint (allowed v _ hv)).elim
    · obtain ⟨u,hu,hunique⟩ := (unique_query_iff c i).mpr (ho.distinct_exits i hold)
      refine ⟨liftKey u,(query_graft hk _ _).mpr (Or.inr ⟨u,rfl,hu⟩), ?_⟩
      intro t ht
      rcases (query_graft hk _ _).mp ht with ⟨_,hl⟩ | ⟨v,rfl,hv⟩
      · exact (hdisjoint (hl ▸ hold)).elim
      · exact congrArg liftKey (hunique v hv)
  · rintro ⟨w,hw⟩ rfl ⟨h,_,_,_⟩
    contradiction

end BRW.Colonies.Insertion