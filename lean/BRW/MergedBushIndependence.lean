module

public import BRW.MergedBushLaw
public import BRW.ProofContactsGrowLinearly
import all BRW.ProofContactsGrowLinearly
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! Bushes are compared in their own coordinates, without the common
prefix of spine addresses. The continuing child keeps its original slot. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical

namespace BRW.Merged.Bushes
open Five
open BRW.Five (sideAddress sideOrdinal)
open private sideOrdinal_ne_mark sideOrdinal_lt existsUnique_sideOrdinal spineAddress_eq
  from BRW.ProofEmptyBondOccupation
open private mem_bush_cons from BRW.ProofContactsGrowLinearly

def present (q : Data) : List ℕ → Prop
  | [] => True
  | j :: w => ∃ k, (k < q.1.1 - 1 ∧ sideOrdinal q.1 k = j) ∧ w ∈ ordinaryTree (q.2 k)

theorem present_iff (g : KestenSample) (i : ℕ) (w : List ℕ) :
    present (data g i) w ↔ spine g i ++ w ∈ bush g i := by
  cases w with
  | nil => simp [present]
  | cons j w =>
    simp only [present,data,sideAddress,spineAddress_eq,mem_bush_cons]
    constructor
    · rintro ⟨k,⟨hk,rfl⟩,hw⟩
      exact ⟨sideOrdinal_lt hk,sideOrdinal_ne_mark _ _,hw⟩
    · rintro ⟨hj,hm,hw⟩
      obtain ⟨k,hk,_⟩ := existsUnique_sideOrdinal (g.1 i) hj hm
      exact ⟨k,hk,by rwa [hk.2]⟩

theorem measurable_present (w : List ℕ) : MeasurableSet {q | present q w} := by
  cases w with
  | nil => simp [present]
  | cons j w =>
    simp only [present,Set.ofPred_exists,Set.ofPred_and]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ ?_
    · exact measurable_fst (Set.to_countable {m : MarkedFamily |
        k < m.1 - 1 ∧ sideOrdinal m k = j}).measurableSet
    · have he : Measurable (fun q : Data ↦ q.2 k) :=
        (measurable_pi_apply k).comp measurable_snd
      exact he (measurableSet_mem_ordinaryTree w)

def genealogy (i : ℕ) (g : KestenSample) (w : List ℕ) : Bool :=
  if spine g i ++ w ∈ bush g i then true else false

theorem independent (p : CriticalOffspring) :
    iIndepFun genealogy (kestenLaw p) := by
  let F (q : Data) (w : List ℕ) : Bool := if present q w then true else false
  have hf : Measurable F :=
    Measurable.of_eval fun w ↦ Measurable.ite (measurable_present w) measurable_const measurable_const
  have he : genealogy = fun i g ↦ F (data g i) := by
    funext i g w
    simp only [F,present_iff,genealogy]
  rw [he]
  exact (data_independent p).comp (fun _ ↦ F) fun _ ↦ hf

end BRW.Merged.Bushes
