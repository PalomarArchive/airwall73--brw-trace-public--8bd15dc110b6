module

public import BRW.SimplifiedEndpointCoordinates

@[expose] public section

/-! Identification of the original true matching after the selected edge
is cut. The additional condition is exactly the facing pair, on its
original physical bond, regardless of the lexicographic orientation. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- Native half of the original crossing carried by the near parent. -/
abbrev nearEnd (c d : SpatialCutPrefix) : EndpointPorts c d := .inl (.inr ())

/-- Native half of the same crossing carried by the far particle. -/
abbrev farEnd (c d : SpatialCutPrefix) : EndpointPorts c d := .inr (.inr ())

/-- Both native halves are represented by the incidences at the two new sterile leaves. -/
theorem endpoint_leaf_terminals (c d : SpatialCutPrefix) :
    let f := reversePrefix d (facingStep c)
    endpointPortEquiv c d (nearEnd c d) = parentTerminal (pooled_leaf_edges c f).1 ∧
    endpointPortEquiv c d (farEnd c d) = parentTerminal (pooled_leaf_edges c f).2 := by
  let f := reversePrefix d (facingStep c)
  have he (a : SpatialCutPrefix) (k : ℕ) : (k::a.1.exitWord).dropLast=k::a.1.exitWord.dropLast := by
    obtain ⟨j,r,hr⟩ := List.exists_cons_of_ne_nil a.1.exit_nonempty; simp [hr]
  constructor
  · apply incidenceWords_injective
    change incidenceWords (poolPortEquiv c f (.inl (.inr ())))=_
    rw [poolPort_words]; exact Prod.ext (he c 0).symm rfl
  · apply incidenceWords_injective
    change incidenceWords (poolPortEquiv c f (.inr (.inr ())))=_
    rw [poolPort_words]; exact Prod.ext (he f 1).symm rfl

/-- The unordered exceptional pair selected by cutting the real path edge. -/
def cutHalves (c d : SpatialCutPrefix) (q r : EndpointPorts c d) : Prop :=
  (q=nearEnd c d ∧ r=farEnd c d) ∨ (q=farEnd c d ∧ r=nearEnd c d)

/-- Reciprocal original incidences are precisely a true pair within a component or the two distinguished crossing halves. -/
theorem original_true_pair (c d : SpatialCutPrefix) (q r : EndpointPorts c d) :
    originalWords c d q=(originalWords c d r).swap ↔
      TruePair (endpointPortEquiv c d q) (endpointPortEquiv c d r) ∨ cutHalves c d q r := by
  let f := reversePrefix d (facingStep c)
  let P := endpointPortEquiv c d
  have ends := endpoint_leaf_terminals c d
  have noN (r : EndpointPorts c d) : ¬TruePair (P (nearEnd c d)) (P r) := ends.1 ▸ (pooled_leaves_unpaired c f (P r)).1
  have noF (r : EndpointPorts c d) : ¬TruePair (P (farEnd c d)) (P r) := ends.2 ▸ (pooled_leaves_unpaired c f (P r)).2
  have rn (r : EndpointPorts c d) : originalWords c d (nearEnd c d)=(originalWords c d r).swap ↔ r=farEnd c d := by
    constructor
    · intro h; exact originalWords_injective c d (Prod.swap_injective h.symm)
    · rintro rfl; rfl
  have rf (r : EndpointPorts c d) : originalWords c d (farEnd c d)=(originalWords c d r).swap ↔ r=nearEnd c d := by
    constructor
    · intro h; exact originalWords_injective c d (Prod.swap_injective h.symm)
    · rintro rfl; rfl
  by_cases qn : q=nearEnd c d
  · subst q; simp [rn,noN,cutHalves,P,nearEnd,farEnd] at *
  by_cases qf : q=farEnd c d
  · subst q; simp [rf,noF,cutHalves,P,nearEnd,farEnd] at *
  have rev {u v : List ℕ × List ℕ} : u=v.swap ↔ v=u.swap := ⟨fun h ↦ by rw [h,Prod.swap_swap],fun h ↦ by rw [h,Prod.swap_swap]⟩
  by_cases rn' : r=nearEnd c d
  · subst r; rw [rev,rn]; exact iff_of_false qf (fun h ↦ h.elim (fun ht ↦ noN q ht.symm) (fun ht ↦ ht.elim (qn ·.1) (qf ·.1)))
  by_cases rf' : r=farEnd c d
  · subst r; rw [rev,rf]; exact iff_of_false qn (fun h ↦ h.elim (fun ht ↦ noF q ht.symm) (fun ht ↦ ht.elim (qn ·.1) (qf ·.1)))
  rw [or_iff_left (show ¬cutHalves c d q r from fun h ↦ h.elim (qn ·.1) (qf ·.1)),truePair_iff_words]
  
  have hi (w : c.1.parents) (v : List ℕ) : w.val≠c.1.exitWord++v := fun he ↦ ((c.1.rootSide _).mp w.property).2 ⟨_,he.symm⟩
  have ev : Function.Injective (reverseAddress d.1.exitWord) := (reverseAddressEquiv _).injective
  rcases q with (q | ⟨⟩) | (q | ⟨⟩) <;> rcases r with (r | ⟨⟩) | (r | ⟨⟩) <;>
    first | contradiction | skip
  all_goals
    change _ ↔ incidenceWords (poolPortEquiv c f _)=(incidenceWords (poolPortEquiv c f _)).swap
    rw [poolPort_words,poolPort_words]
  · simp [originalWords,endpointEnds,endpointWord,poolWords,tagWords,componentWords]
    exact Prod.ext_iff
  · simp [originalWords,endpointEnds,endpointWord,poolWords,tagWords,componentWords]
    exact fun he ↦ hi ⟨_,(prefix_edge_vertices q.property.2).1⟩ r.val.2 (congrArg Prod.fst he)
  · simp [originalWords,endpointEnds,endpointWord,poolWords,tagWords,componentWords]
    exact fun he ↦ hi ⟨_,(prefix_edge_vertices r.property.2).2⟩ _ (congrArg Prod.fst he).symm
  · change (c.1.exitWord++q.val.1,c.1.exitWord++q.val.2)=(c.1.exitWord++r.val.2,c.1.exitWord++r.val.1) ↔
      (1::reverseAddress _ q.val.1,1::reverseAddress _ q.val.2)=(1::reverseAddress _ r.val.2,1::reverseAddress _ r.val.1)
    simp [ev.eq_iff]

end BRW.Simplified
