module

public import BRW.SimplifiedDimerForestSupport
public import BRW.SimplifiedDimerNativePartition
public import BRW.SimplifiedDimerForestPairLaw

@[expose] public section

/-! Exhaustive fully read marked shapes of the two independent
ordinary trees. Name ranks refer to their pooled actual representatives. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- A complete two-root forest chart on a single increasing name vector. Both formal entrance labels are distinct from every real rank. -/
structure RankedForestChart (hd : 2≤d) (x y : Site d) where
  left : BranchShape d
  right : BranchShape d
  count : ℕ
  order : Fin count ≃ left.Nodes ⊕ right.Nodes
  closed_l : IsEmpty left.Gaps
  closed_r : IsEmpty right.Gaps
  normal_l : left.normalized
  normal_r : right.normalized
  compatible_l : left.compatible hd
  compatible_r : right.compatible hd
  entered_l : left.enteredAt hd x (x+dirVec (formalExitDir hd))
  entered_r : right.enteredAt hd y (y+dirVec (formalExitDir hd))
  layout_l : left.rankLayout (fun u ↦ (order.symm (.inl u)).val) count (count+1)
  layout_r : right.rankLayout (fun u ↦ (order.symm (.inr u)).val) (count+1) (count+1)

/-- A finite ordinary pair realizes an intrinsic ranked chart of its entire marked genealogy. The physical formal entrance on the far tree is the hidden exit of the corresponding endpoint. -/
theorem ordinary_chart_exists (hd : 2≤d) (x y : Site d) (X Y : Ord.Sample d) (hx : (ordinaryTree X.1 : Set (List ℕ)).Finite)
    (hy : (ordinaryTree Y.1 : Set (List ℕ)).Finite) (f : List ℕ → Name) (hf : Function.Injective f)
    (U V : (List ℕ × Table d) → Finset ℕ) (hU : ∀ q, U q⊆q.2.2.1) (hV : ∀ q, V q⊆q.2.2.1) :
    ∃ C : RankedForestChart hd x y, (((X,Y),f),U,V)∈markedForestEvent hd C.left C.right C.order Set.univ := by
  let K := ordinaryOwnerKeys 0 x X hx ∪ ordinaryOwnerKeys 1 y Y hy
  let o := nameOrder K f hf
  let rank := rankLabel K o []
  have hn : []∉K := by simp [K,ordinaryOwnerKeys]
  have rk := rankLabel_keys K o [] hn
  obtain ⟨S,T,a,en,s₀,t₀,ns,nt,cs,ct,es,et,_,_,_,_,ls,lt,keys,ev⟩ := ranked_forest_shape hd x y X Y hx hy f hf U V hU hV
  have key (u : S.Nodes ⊕ T.Nodes) : rank (forestNameKey hd S T a u)=(en.symm u).val := by
    obtain ⟨i,rfl⟩ := en.surjective u; rw [keys,en.symm_apply_apply]; exact rk.2.2.2 i
  have left := (S.rankLayout_iff hd a.1 (rank ∘ List.cons 0) K.card (K.card+1) (fun u ↦ (s₀.false u).elim)).mpr ls
  have right := (T.rankLayout_iff hd a.2 (rank ∘ List.cons 1) (K.card+1) (K.card+1) (fun u ↦ (t₀.false u).elim)).mpr lt
  exact ⟨⟨S,T,K.card,en,s₀,t₀,ns,nt,cs,ct,es,et,
    (funext (fun u ↦ key (.inl u))) ▸ left,(funext (fun u ↦ key (.inr u))) ▸ right⟩,ev⟩

/-- The two independent actual ordinary samples, all their mark seeds and the common name field almost surely realize a complete chart. -/
theorem named_forest_chart_ae (p : CriticalOffspring) (hd : 2≤d) (x y : Site d) :
    ∀ᵐ Y ∂markedForestLaw p hd, ∃ C : RankedForestChart hd x y, Y∈markedForestEvent hd C.left C.right C.order Set.univ := by
  let μ := Ord.law p d
  let m := seedLaw p hd
  let _ : IsProbabilityMeasure m := by dsimp [m,seedLaw]; infer_instance
  have one : ∀ᵐ X : Ord.Sample d ∂μ, (ordinaryTree X.1 : Set (List ℕ)).Finite := Measure.quasiMeasurePreserving_fst.ae (Recurrence.ordinaryTree_finite_ae p)
  have pair : ∀ᵐ X ∂μ.prod μ, (ordinaryTree X.1.1 : Set (List ℕ)).Finite ∧ (ordinaryTree X.2.1 : Set (List ℕ)).Finite :=
    (Measure.quasiMeasurePreserving_fst.ae one).and (Measure.quasiMeasurePreserving_snd.ae one)
  have aux : ∀ᵐ X ∂(μ.prod μ).prod (nameLaw (List ℕ)), ((ordinaryTree X.1.1.1 : Set (List ℕ)).Finite ∧ (ordinaryTree X.1.2.1 : Set (List ℕ)).Finite) ∧ Function.Injective X.2 :=
    (Measure.quasiMeasurePreserving_fst.ae pair).and (Measure.quasiMeasurePreserving_snd.ae (names_injective_ae (List ℕ)))
  have marks : ∀ᵐ X ∂m.prod m, (∀ q, X.1 q⊆q.2.2.1) ∧ (∀ q, X.2 q⊆q.2.2.1) :=
    (Measure.quasiMeasurePreserving_fst.ae (seed_valid_ae p hd)).and (Measure.quasiMeasurePreserving_snd.ae (seed_valid_ae p hd))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae aux,Measure.quasiMeasurePreserving_snd.ae marks] with Y h k
  exact ordinary_chart_exists hd x y _ _ h.1.1 h.1.2 _ h.2 _ _ k.1 k.2

end BRW.Simplified.Dimer
