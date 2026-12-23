module

public import BRW.SimplifiedObservedSegment

@[expose] public section

/-! Apply the varying-window segment bound to the observed network and the
actual deletion record of a random spanning tree. The auxiliary ray witnessing
the geometry need not be chosen measurably. -/

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

namespace BRW.Simplified.Segment
variable {V E : Type*}

/-- An injective rooted ray in the realized spanning tree. Deleting a free ray edge
leaves a finite root component, and all observed fixed edges belong to the tree. -/
structure FreeTreeRay (root : V) (ends : E → V × V) (tree free : E → Prop) where
  v : ℕ → V
  edge : ℕ → E
  initial : v 0 = root
  simple : Function.Injective v
  distinct : Function.Injective edge
  present : ∀ n, tree (edge n)
  joins : ∀ n, ends (edge n) = (v n,v (n+1)) ∨ ends (edge n) = (v (n+1),v n)
  finiteSide : ∀ n, free (edge n) → (cutComponent root ends tree (edge n)).Finite
  fixedTree : ∀ f, ¬ free f → tree f

namespace FreeTreeRay
variable {root : V} {ends : E → V × V} {tree free : E → Prop} (r : FreeTreeRay root ends tree free)

/-- The actual finite root-side mark on a free ray edge. -/
def mark (n : ℕ) : Option (Finset V) :=
  if h : free (r.edge n) then some ((r.finiteSide n h).toFinset) else none

/-- A free mark identifies exactly the deleted-edge component. -/
theorem mark_spec {n : ℕ} {A : Finset V} (h : r.mark n = some A) :
    free (r.edge n) ∧ cutComponent root ends tree (r.edge n) = (A : Set V) := by
  unfold mark at h
  split at h
  next hf => obtain rfl := Option.some.inj h; exact ⟨hf,(Set.Finite.coe_toFinset _).symm⟩
  next => contradiction

/-- Before crossing an edge the ray is still connected to the root with that edge deleted. -/
theorem before_mem (j n : ℕ) (h : j ≤ n) : r.v j ∈ cutComponent root ends tree (r.edge n) := by
  induction j with
  | zero => rw [r.initial]; exact Relation.ReflTransGen.refl
  | succ j ih => exact (ih (by omega)).tail ⟨r.edge j,fun he ↦ by have := r.distinct he; omega,r.present j,r.joins j⟩

/-- No vertex past a cut with finite root side can be in that side. The unbroken
tail from such a vertex would put infinitely many distinct vertices in it. -/
theorem after_notMem {n j : ℕ} (hn : free (r.edge n)) (hj : n < j) :
    r.v j ∉ cutComponent root ends tree (r.edge n) := by
  intro h
  have htail (k : ℕ) : r.v (j+k) ∈ cutComponent root ends tree (r.edge n) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      exact ih.tail ⟨r.edge (j+k),fun he ↦ by have := r.distinct he; omega,r.present _,r.joins _⟩
  have hinj : Function.Injective (fun k : ℕ ↦ r.v (j+k)) := fun _ _ he ↦ Nat.add_left_cancel (r.simple he)
  exact Set.infinite_univ (((r.finiteSide n hn).preimage hinj.injOn).subset fun k _ ↦ htail k)

/-- Earlier finite root components are contained in later ones. A walk in
the earlier component cannot use the later joining edge, whose endpoints lie beyond it. -/
theorem side_nested {m n : ℕ} (hm : free (r.edge m)) (hle : m ≤ n) :
    cutComponent root ends tree (r.edge m) ⊆ cutComponent root ends tree (r.edge n) := by
  rcases hle.eq_or_lt with rfl | hmn
  · exact Set.Subset.rfl
  intro x hx
  change Relation.ReflTransGen _ root x at hx ⊢
  induction hx with
  | refl => exact .refl
  | @tail u v reach step ih =>
    obtain ⟨g,_,hpres,hjoin⟩ := step
    apply ih.tail
    refine ⟨g,?_,hpres,hjoin⟩
    rintro rfl
    have hends := r.joins n
    rcases hjoin with he | he <;> rcases hends with h | h <;>
      obtain ⟨h1,h2⟩ := Prod.mk.inj (he.symm.trans h) <;> subst u <;>
      first | exact r.after_notMem hm hmn reach | exact r.after_notMem hm (by omega) reach

/-- The sign is zero exactly when the labelled edge has both ends on the same side. -/
theorem sign_zero_iff (A : Finset V) (f : E) :
    cutSign ends A f = 0 ↔ ((ends f).1 ∈ A ↔ (ends f).2 ∈ A) := by
  by_cases h : (ends f).1 ∈ A <;> by_cases k : (ends f).2 ∈ A <;> simp [cutSign,h,k]

/-- All fixed edges stay on one side of each marked cut, since they remain present after the deletion. -/
theorem fixed_safe {n : ℕ} {A : Finset V} (h : r.mark n = some A) {f : E} (hf : ¬ free f) :
    cutSign ends A f = 0 := by
  obtain ⟨hfree,hA⟩ := r.mark_spec h
  have hne : f ≠ r.edge n := fun he ↦ hf (he ▸ hfree)
  apply (sign_zero_iff A f).mpr
  change (ends f).1 ∈ (A : Set V) ↔ (ends f).2 ∈ (A : Set V)
  rw [← hA]
  exact ⟨fun h ↦ h.tail ⟨f,hne,r.fixedTree f hf,Or.inl rfl⟩,
    fun h ↦ h.tail ⟨f,hne,r.fixedTree f hf,Or.inr rfl⟩⟩

/-- The actual deletion record belongs to the observed finite table and has flux at
most one across every admissible side. No table of possible spanning-tree paths is supplied. -/
theorem code_geometry (W : CodeWindow V E) (hends : W.ends = ends)
    (B : Finset V) (inc : V → Finset E) (score : Finset V → ℝ) (s t : ℝ)
    (hsides : W.sides = B.powerset.filter (fun A ↦ root ∈ A ∧ ∀ f, ¬free f → cutSign ends A f = 0))
    (hedges : W.edges = B.biUnion inc) (hinc : ∀ n, r.edge n ∈ inc (r.v n))
    (hmono : ∀ A D, A ⊆ D → score A ≤ score D)
    (hbox : ∀ n (A : Finset V), cutComponent root ends tree (r.edge n) = (A : Set V) → free (r.edge n) → score A ≤ t → A ⊆ B) :
    let c := treeCode root ends tree free B inc score s t
    c ∈ W.table ∧ ∀ A ∈ W.sides, codeFlux W.ends c A ≤ 1 := by
  have isfree (n : ℕ) : free (r.edge n) ↔ ∃ A, r.mark n = some A := by
    by_cases h : free (r.edge n) <;> simp [mark,h]
  have leaves n A (h : r.mark n = some A) : r.v n ∈ A ∧ r.v (n+1) ∉ A := by
    obtain ⟨hf,hA⟩ := r.mark_spec h
    change r.v n ∈ (A : Set V) ∧ r.v (n+1) ∉ (A : Set V)
    rw [← hA]; exact ⟨r.before_mem n n le_rfl,r.after_notMem hf (by omega)⟩
  have bound n A (h : r.mark n = some A) := hbox n A (r.mark_spec h).2 (r.mark_spec h).1
  dsimp only
  rw [treeCode_eq_rayCode root ends tree free r.v r.edge r.mark B inc score s t r.initial r.simple r.present r.joins isfree
    (fun n A h ↦ (r.mark_spec h).2)]
  constructor
  · apply mem_powerset.mpr
    intro q hq
    obtain ⟨hw,_,_,n,hm,_⟩ := mem_filter.mp hq
    obtain ⟨hA,he⟩ := mem_product.mp hw
    have hr : root ∈ (q.1 : Set V) := (r.mark_spec hm).2 ▸ Relation.ReflTransGen.refl
    rw [mem_product,hsides,hedges]
    exact ⟨mem_filter.mpr ⟨hA,hr,fun _ hf ↦ r.fixed_safe hm hf⟩,he⟩
  · intro A hA
    rw [hsides] at hA
    have hsafe := (mem_filter.mp hA).2.2
    rw [hends]
    apply rayCode_flux_le_one ends r.v r.edge r.simple r.distinct B inc r.mark score s t A r.joins leaves
    · intro n hn
      have hnf : ¬free (r.edge n) := fun h ↦ by obtain ⟨C,hc⟩ := (isfree n).mp h; simp [hn] at hc
      have hz := (sign_zero_iff A (r.edge n)).mp (hsafe _ hnf)
      rcases r.joins n with he | he
      · simpa only [he] using hz
      · simpa only [he] using hz.symm
    · intro m n C D hmn hC hD
      have hsub := r.side_nested (r.mark_spec hC).1 hmn
      rw [(r.mark_spec hC).2,(r.mark_spec hD).2] at hsub
      exact hsub
    · exact hmono
    · exact bound
    · exact fun n C h _ ht ↦ ⟨r.v n,bound n C h ht (leaves n C h).1,hinc n⟩

end FreeTreeRay
end BRW.Simplified.Segment
