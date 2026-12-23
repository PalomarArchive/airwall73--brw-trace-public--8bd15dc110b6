module

public import BRW.SimplifiedDimerVacantShape
public import BRW.SimplifiedDimerRayCuts
public import BRW.SimplifiedDimerNameRanks
public import BRW.SimplifiedDimerMarkRelabel
import all BRW.ProofCuttingIdentity

@[expose] public section

/-! Construct the full, rank-labelled genealogy on an actual finite
endpoint. Its names, marks, formal incidences and every labelled exit are
read from a single original experiment. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
open private leaf_prefix_eq from BRW.ProofCuttingIdentity
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The canonical ordinary filling has precisely the real particle words and the single formal vacant leaf. -/
theorem EndpointCode.sample_words (c : EndpointCode d) (δ : Dir d) :
    (ordinaryTree (c.sample δ).1 : Set (List ℕ))=↑(insert c.1.exitWord c.1.parents) := by
  have hout : c.1.exitWord∉c.1.parents := fun h ↦ ((c.1.rootSide _).mp h).2 (List.prefix_refl _)
  ext w; change w∈ordinaryTree c.1.degree ↔ w∈insert c.1.exitWord c.1.parents
  rw [mem_insert]
  constructor
  · intro h; by_cases pre : c.1.exitWord <+: w
    · exact .inl (leaf_prefix_eq (c.1.zero_outside _ hout) h pre)
    · exact .inr ((c.1.rootSide _).mpr ⟨h,pre⟩)
  · rintro (rfl | h); exact c.1.legal; exact ((c.1.rootSide _).mp h).1

/-- The finite set of actual colony representatives of the original endpoint, excluding its vacancy. -/
def EndpointCode.realOwners (c : EndpointCode d) (δ : Dir d) : Finset (List ℕ) := c.1.parents.image (owner 0 (c.steps δ))

/-- The formal exit word cannot be the representative of any retained colony. -/
theorem EndpointCode.vacancy_not_owner (c : EndpointCode d) (δ : Dir d) : c.1.exitWord∉c.realOwners δ := by
  rintro h
  obtain ⟨w,hw,he⟩ := mem_image.mp h
  exact ((c.1.rootSide _).mp hw).2 (he ▸ owner_prefix 0 (c.steps δ) w)

/-- The original endpoint admits a complete marked diagram with neighbour-name ranks as incidence keys. The formal root uses rank n and the hidden slot n+1. The sorted diagram labels its full original set of colonies bijectively. -/
theorem ranked_endpoint_shape (hd : 2≤d) (c : EndpointCode d) (δ : Dir d)
    (cross : base (position 0 (c.steps δ) c.1.exitWord.dropLast)≠base (position 0 (c.steps δ) c.1.exitWord))
    (f : List ℕ → Name) (hf : Function.Injective f) (U : (List ℕ × Table d) → Finset ℕ) (valid : ∀ q, U q⊆q.2.2.1) :
    let K := c.realOwners δ
    let ord := nameOrder K f hf
    let rank := rankLabel K ord c.1.exitWord
    ∃ (S : BranchShape d) (a : S.Assignment hd) (v : S.Gaps) (order : Fin K.card ≃ S.Nodes),
      S.enteredAt hd 0 (formalRootPort hd).outside ∧ S.normalized ∧ S.compatible hd ∧
      S.fitsEndpoint hd a v δ (c.record δ) ∧ (∀ i, i=v) ∧ S.labelled hd a rank K.card ∧
      (∀ i, S.nodeKey hd a (order i)=(ord i).val) ∧ StrictMono (fun i ↦ f (S.nodeKey hd a (order i))) ∧ U∈S.seedEvent hd a := by
  let K := c.realOwners δ
  let ord := nameOrder K f hf
  let rank := rankLabel K ord c.1.exitWord
  have ranks := rankLabel_keys K ord c.1.exitWord (c.vacancy_not_owner δ)
  have finite : (ordinaryTree (c.sample δ).1 : Set (List ℕ)).Finite := (c.sample_words δ) ▸ finite_toSet _
  let m := (insert c.1.exitWord c.1.parents).sup List.length
  have height (w) (hw : w∈ordinaryTree (c.sample δ).1) : w.length ≤ m :=
    le_sup (f := List.length) ((Set.ext_iff.mp (c.sample_words δ) w).mp hw)
  have normal : base (0 : Site d)=0 := by ext j; by_cases h : j=0 <;> simp [base,h,Function.update_of_ne]
  obtain ⟨S,a,v,he,hn,hc,hX,hu,hg,hl,hm⟩ := vacant_shape_exists hd m normal (formalRootPort hd) (c.sample δ) finite height
    c.1.exitWord c.1.legal cross rank ranks.1 K.card (fun w _ ↦ ranks.2.1 w) (fun w T ↦ U (w,T))
  have hs : S.startsAt hd 0 := by
    cases S with
    | vacant => trivial
    | colony T j J ch => exact he.1.symm
  have real : S.realWords hd a=c.1.parents := by
    ext w; rw [S.one_slot_domain hd a v hu hX,hg]; exact (c.1.rootSide w).symm
  have image : Set.range (S.nodeKey hd a)=(K : Set (List ℕ)) := by
    rw [S.owner_image hd hn hc a 0 hs _ hX,real,show K=c.1.parents.image (owner 0 (c.steps δ)) from rfl,coe_image]; rfl
  let e := (Equiv.ofInjective _ (S.nodeKey_injective hd a)).trans (Equiv.subtypeEquivRight (fun w ↦ Set.ext_iff.mp image w))
  let en := ord.trans e.symm
  have key (i) : S.nodeKey hd a (en i)=(ord i).val := congrArg Subtype.val (e.apply_symm_apply (ord i))
  refine ⟨S,a,v,en,he,hn,hc,⟨c,rfl,hg,hX⟩,hu,hl,key,?_,?_⟩
  · simp only [key]; exact nameOrder_strict K f hf
  · intro i; rw [hm i,inter_eq_left.mpr (valid _)]

end BRW.Simplified.Dimer
