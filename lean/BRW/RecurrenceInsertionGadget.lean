module

public import BRW.RecurrenceColonyWeights

@[expose] public section

/-! A fixed finite insertion scaffold for the deletion estimate. The previous
plane tree is grafted below address [0,0]; slot 1 at the new root is the
new external label. All other added grandchildren are sterile core particles. -/

noncomputable section

open scoped Classical
open LatticeProb

namespace BRW.Colonies.Insertion

def budSlots (k : ℕ) := (Finset.range k).erase 1

def leafSlots (k : ℕ) := ((budSlots k) ×ˢ (Finset.range k)).erase (0,0)

def scaffold (k : ℕ) : Finset (List ℕ) :=
  insert [] ((budSlots k).image (fun i ↦ [i]) ∪ (leafSlots k).image (fun t ↦ [t.1,t.2]))

def graftSet (k : ℕ) (c : PlaneColonyCode) : Finset (List ℕ) :=
  scaffold k ∪ c.1.image (fun w ↦ [0,0] ++ w)

def rootSlots (k ℓ : ℕ) : List (Option ℕ) :=
  List.ofFn (fun j : Fin k ↦ if j.val = 1 then some ℓ else none)

def read (k ℓ : ℕ) (c : PlaneColonyCode) : List ℕ → Bool × List (Option ℕ)
  | [] => (false, rootSlots k ℓ)
  | [_] => (true,List.replicate k none)
  | i :: j :: w =>
    if i = 0 ∧ j = 0 then
      if h : w ∈ c.1 then c.2 ⟨w,h⟩ else (false,[])
    else (false,[])

def graft (k ℓ : ℕ) (c : PlaneColonyCode) : PlaneColonyCode :=
  ⟨graftSet k c, fun u ↦ read k ℓ c u.val⟩

@[simp] theorem read_nil (k ℓ : ℕ) (c : PlaneColonyCode) : read k ℓ c [] = (false,rootSlots k ℓ) := rfl

@[simp] theorem read_single (k ℓ i : ℕ) (c : PlaneColonyCode) :
    read k ℓ c [i] = (true,List.replicate k none) := rfl

@[simp] theorem read_old (k ℓ : ℕ) (c : PlaneColonyCode) {w : List ℕ} (h : w ∈ c.1) :
    read k ℓ c ([0,0] ++ w) = c.2 ⟨w,h⟩ := by simp [read,h]

theorem read_leaf (k ℓ : ℕ) (c : PlaneColonyCode) {i j : ℕ} (h : ¬ (i = 0 ∧ j = 0)) (w : List ℕ) :
    read k ℓ c (i :: j :: w) = (false,[]) := by simp [read,h]

@[simp] theorem mem_graft_nil (k : ℕ) (c : PlaneColonyCode) : [] ∈ graftSet k c := by
  simp [graftSet, scaffold]

@[simp] theorem mem_graft_single {k i : ℕ} {c : PlaneColonyCode} :
    [i] ∈ graftSet k c ↔ i ∈ budSlots k := by
  simp [graftSet,scaffold,Finset.mem_image]

private theorem mem_long {k i j : ℕ} {c : PlaneColonyCode} {w : List ℕ} :
    i :: j :: w ∈ graftSet k c ↔
      (w = [] ∧ (i,j) ∈ leafSlots k) ∨ (i = 0 ∧ j = 0 ∧ w ∈ c.1) := by
  constructor
  · intro hm
    rcases Finset.mem_union.mp hm with hh | hh
    · rcases Finset.mem_insert.mp hh with he | hh
      · contradiction
      · rcases Finset.mem_union.mp hh with hs | hl
        · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hs
          cases ha
        · obtain ⟨⟨a,b⟩,hab,ha⟩ := Finset.mem_image.mp hl
          cases ha
          exact Or.inl ⟨rfl,hab⟩
    · obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hh
      cases he
      exact Or.inr ⟨rfl,rfl,hu⟩
  · rintro (⟨rfl,hh⟩ | ⟨rfl,rfl,hh⟩)
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),hh,rfl⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,hh,rfl⟩)

@[simp] theorem mem_graft_old {k : ℕ} {c : PlaneColonyCode} {w : List ℕ} :
    [0,0] ++ w ∈ graftSet k c ↔ w ∈ c.1 := by
  change 0 :: 0 :: w ∈ graftSet k c ↔ w ∈ c.1
  simp [mem_long,leafSlots]

theorem mem_graft_leaf {k i j : ℕ} {c : PlaneColonyCode} {w : List ℕ}
    (h : ¬ (i = 0 ∧ j = 0)) : i :: j :: w ∈ graftSet k c ↔ w = [] ∧ i ∈ budSlots k ∧ j < k := by
  have hn : (i,j) ≠ (0,0) := fun hh ↦ h ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  rw [mem_long]
  have hz : ¬ (i = 0 ∧ j = 0 ∧ w ∈ c.1) := fun hh ↦ h ⟨hh.1,hh.2.1⟩
  simp [leafSlots,hn,hz]

theorem rootSlots_lookup {k ℓ j : ℕ} : (rootSlots k ℓ)[j]? =
    if j < k then some (if j = 1 then some ℓ else none) else none := by
  by_cases h : j < k <;> simp [rootSlots,h]

end BRW.Colonies.Insertion