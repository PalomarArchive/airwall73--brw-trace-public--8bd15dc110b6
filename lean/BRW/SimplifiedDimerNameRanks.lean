module

public import BRW.SimplifiedDimerAssignmentRecovery

@[expose] public section

/-! Rank the genuine colony representatives by their distinct names.
Two fresh labels are reserved for the entrance at zero and the hidden
exit at the other endpoint. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer

/-- Identifying a real representative with its distinct public name on a finite endpoint. -/
def representativeNames (K : Finset (List ℕ)) (f : List ℕ → Name) (hf : Function.Injective f) : ↥K ≃ ↥(K.image f) :=
  Equiv.ofBijective (fun k ↦ ⟨f k,mem_image_of_mem _ k.property⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)),fun v ↦ by
      obtain ⟨k,h,he⟩ := mem_image.mp v.property; exact ⟨⟨k,h⟩,Subtype.ext he⟩⟩

/-- The name-ordered enumeration of a finite set of genuine colony representatives. -/
def nameOrder (K : Finset (List ℕ)) (f : List ℕ → Name) (hf : Function.Injective f) : Fin K.card ≃ ↥K :=
  ((K.image f).orderIsoOfFin (card_image_of_injective K hf)).toEquiv.trans (representativeNames K f hf).symm

/-- The sorted enumeration uses the original real names in strictly increasing order. -/
theorem nameOrder_strict (K : Finset (List ℕ)) (f : List ℕ → Name) (hf : Function.Injective f) :
    StrictMono (fun i ↦ f (nameOrder K f hf i)) := by
  let N := K.image f
  have sorted := (N.orderEmbOfFin (card_image_of_injective K hf)).strictMono
  convert sorted using 1
  funext i
  exact congrArg Subtype.val ((representativeNames K f hf).apply_symm_apply ((K.image f).orderIsoOfFin (card_image_of_injective K hf) i))

/-- Extend a sorted rank to the full word set, with the two formal labels distinguished even on sites belonging to the same lattice dimer. -/
def rankLabel (K : Finset (List ℕ)) (order : Fin K.card ≃ ↥K) (vacancy w : List ℕ) : ℕ :=
  if h : w∈K then (order.symm ⟨w,h⟩).val else if w=vacancy then K.card+1 else K.card+2+Encodable.encode w

/-- All real and formal incidence keys of the ranked record are distinct and leave the formal root label unused. -/
theorem rankLabel_keys (K : Finset (List ℕ)) (order : Fin K.card ≃ ↥K) (vacancy : List ℕ) (hv : vacancy∉K) :
    Function.Injective (rankLabel K order vacancy) ∧ (∀ w, rankLabel K order vacancy w≠K.card) ∧
    rankLabel K order vacancy vacancy=K.card+1 ∧ ∀ i, rankLabel K order vacancy (order i)=i.val := by
  have inside (w) (h : w∈K) : rankLabel K order vacancy w=(order.symm ⟨w,h⟩).val := dite_eq_left h
  have outside (w) (h : w∉K) : rankLabel K order vacancy w=if w=vacancy then K.card+1 else K.card+2+Encodable.encode w := dite_eq_right h
  refine ⟨?_,?_,by simp [rankLabel,hv],fun i ↦ (inside _ (order i).property).trans (congrArg Fin.val (order.symm_apply_apply i))⟩
  · intro u v he
    by_cases hu : u∈K
    · rw [inside _ hu] at he; by_cases hh : v∈K
      · rw [inside _ hh] at he; exact congrArg Subtype.val (order.symm.injective (Fin.ext he))
      · rw [outside _ hh] at he; have := (order.symm ⟨u,hu⟩).isLt; split at he <;> omega
    · rw [outside _ hu] at he; by_cases hh : v∈K
      · rw [inside _ hh] at he; have := (order.symm ⟨v,hh⟩).isLt; split at he <;> omega
      · rw [outside _ hh] at he
        split at he <;> split at he
        · exact ‹u=vacancy›.trans ‹v=vacancy›.symm
        · omega
        · omega
        · exact Encodable.encode_injective (Nat.add_left_cancel he)
  · intro w; by_cases hw : w∈K
    · rw [inside _ hw]; exact (order.symm ⟨w,hw⟩).isLt.ne
    · rw [outside _ hw]; split <;> omega

end BRW.Simplified.Dimer
