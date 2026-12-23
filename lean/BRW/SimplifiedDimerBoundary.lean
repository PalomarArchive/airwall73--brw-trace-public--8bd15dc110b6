module

public import BRW.SimplifiedDimerGraft

@[expose] public section

/-! Recovering the old stopped boundary and the single new external
incidence in the two-particle insertion of §6.1. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- At the stopping boundary the two-particle graft adds exactly its prescribed
exit. Every other exit address begins with two first-child steps. -/
theorem insertion_exits {a x : Site d} (hx : x ∈ sites a) (b : Port a) {k : ℕ} (hk : 2 ≤ k)
    {X : Ord.Sample d} (hX : X ∈ insertionEvent k (upperExit x b) (portSteps x b)) :
    exits a x X = insert (exitSlot (upperExit x b)) (([0,0]++·) '' exits a x (Ord.subtree [0,0] X)) := by
  let top := upperExit x b
  let slot := exitSlot top
  obtain ⟨h0,h00,hparent,hout,hster⟩ := insertion_sites hx b hk hX
  have hd : X.1 [] = k := hX.1 [] (mem_insert_self ..)
  have hd0 : X.1 [0] = k := hX.1 [0] (mem_insert_of_mem (mem_insert_self ..))
  have first (j : ℕ) : [j] ∈ ordinaryTree X.1 ↔ j<k := by
    change []++[j] ∈ ordinaryTree X.1 ↔ _
    rw [child_mem_ordinaryTree X.1 [] j,hd]; simp
  have second (j : ℕ) : [0,j] ∈ ordinaryTree X.1 ↔ j<k := by
    change [0]++[j] ∈ ordinaryTree X.1 ↔ _
    rw [child_mem_ordinaryTree,hd0]
    simp [(first 0).mpr (by omega)]
  have hi0 : position x X.2 [0] ∈ sites a := by rw [h0,sites_across hx]; simp
  have inside (w : List ℕ) (hw : w <+: [0,0]) : position x X.2 w ∈ sites a := by
    rcases List.prefix_concat_iff.mp (show w <+: [0]++[0] from hw) with rfl | hw
    · simpa [h00] using hx
    rcases List.prefix_concat_iff.mp (show w <+: []++[0] from hw) with rfl | hw
    · exact hi0
    obtain rfl := List.prefix_nil.mp hw
    simpa using hx
  have below (v : List ℕ) : [0,0]++v ∈ exits a x X ↔ v ∈ exits a x (Ord.subtree [0,0] X) := by
    simpa [h00] using exit_below X ((second 0).mpr (by omega)) inside v
  have added : slot ∈ exits a x X := by
    have hl : slot ∈ ordinaryTree X.1 := by
      dsimp only [slot]; cases top <;> first | exact (first 1).mpr (by omega) | exact (second 1).mpr (by omega)
    refine ⟨by dsimp only [slot]; cases top <;> decide,hl,hout ▸ b.outside_notMem,?_⟩
    intro w hw hne
    apply inside
    change w <+: exitSlot top at hw
    change w ≠ exitSlot top at hne
    cases htop : top with
    | false =>
      rw [htop] at hw hne
      exact (List.prefix_concat_iff.mp (show w <+: [0]++[1] from hw)).resolve_left hne |>.trans (List.prefix_append [0] [0])
    | true =>
      rw [htop] at hw hne
      obtain rfl := List.prefix_nil.mp ((List.prefix_concat_iff.mp (show w <+: []++[1] from hw)).resolve_left hne)
      simp
  have onlyAdded (u v : List ℕ) (hu : u ∈ insertionSteps k) (hn0 : u ≠ [0]) (hn00 : u ≠ [0,0])
      (hw : u++v ∈ exits a x X) : u++v = slot := by
    by_cases hu' : u = slot
    · by_contra hne
      have hi := hw.2.2.2 u (List.prefix_append u v) (fun he ↦ hne (he.symm.trans hu'))
      have hs : position x X.2 slot ∈ sites a := hu' ▸ hi
      rw [show position x X.2 slot = b.outside from hout] at hs
      exact b.outside_notMem hs
    · have hs : u ∈ sterileSlots k top := mem_erase.mpr ⟨hu',mem_erase.mpr ⟨hn00,mem_erase.mpr ⟨hn0,hu⟩⟩⟩
      have hn : u ≠ [] := by rintro rfl; simp [mem_insertionSteps] at hu
      have hz : X.1 u = 0 :=
        (show X.1 u = insertionDegrees k u from hX.1 u (mem_insert_of_mem (mem_insert_of_mem hs))).trans
          (by simp [insertionDegrees,hn,hn0])
      cases v with
      | nil => exact (hw.2.2.1 (by simpa using hster u hs)).elim
      | cons j v =>
        have hh : (u++[j])++v ∈ ordinaryTree X.1 := by simpa using hw.2.1
        have hj := ((child_mem_ordinaryTree X.1 u j).mp (Descriptive.Tree.mem_of_append hh)).2
        omega
  ext w
  constructor
  · intro hw
    cases w with
    | nil => exact (hw.1 rfl).elim
    | cons j v =>
      have hfirst : [j] ∈ ordinaryTree X.1 := Descriptive.Tree.mem_of_append (x := [j]) (y := v) hw.2.1
      by_cases hj : j = 0
      · subst j
        cases v with
        | nil => exact (hw.2.2.1 hi0).elim
        | cons l v =>
          have hl : [0,l] ∈ ordinaryTree X.1 := Descriptive.Tree.mem_of_append (x := [0,l]) (y := v) hw.2.1
          by_cases hl0 : l = 0
          · subst l; exact Or.inr ⟨v,(below v).mp hw,rfl⟩
          · exact Or.inl (onlyAdded [0,l] v (mem_insertionSteps.mpr (.inr ⟨l,(second l).mp hl,rfl⟩))
              (by simp) (by simp [hl0]) hw)
      · exact Or.inl (onlyAdded [j] v (mem_insertionSteps.mpr (.inl ⟨j,(first j).mp hfirst,rfl⟩))
          (by simp [hj]) (by simp) hw)
  · rintro (rfl | ⟨v,hv,rfl⟩)
    · exact added
    · exact (below v).mpr hv

end BRW.Simplified.Dimer

