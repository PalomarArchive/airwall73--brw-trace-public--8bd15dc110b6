module

public import BRW.RecurrenceMeasurableRay

@[expose] public section

/-! Choose the hidden free ray and its root sides from countably many
sample-measurable coordinates. Only the root and candidate endpoints have
to be public. On exceptional samples the supplied infinite candidate
component gives a total extension of the random variables. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace BRW.Recurrence

variable {Ω : Type*} [MeasurableSpace Ω]

def Joins (e : ℕ × ℕ) (v w : ℕ) : Prop := e = (v,w) ∨ e = (w,v)

def LabelStep (ends : ℕ → ℕ × ℕ) (keep : ℕ → Prop) (v w : ℕ) : Prop :=
  ∃ e, keep e ∧ Joins (ends e) v w

private theorem step_symm {E : ℕ → ℕ × ℕ} {K : ℕ → Prop} {v w : ℕ} :
    LabelStep E K v w → LabelStep E K w v := fun ⟨e,h,h'⟩ => ⟨e,h,h'.symm⟩

structure SampledGraph (Ω : Type*) [MeasurableSpace Ω] where
  root : Ω → ℕ
  ends : Ω → ℕ → ℕ × ℕ
  keep : Ω → ℕ → Prop
  root_m : Measurable root
  ends_m : ∀ e, Measurable (fun z => ends z e)
  keep_m : ∀ e, MeasurableSet {z | keep z e}
  incident_finite : ∀ z v, {e | ((ends z e).1 = v ∨ (ends z e).2 = v) ∧
    (ends z e).1 ≠ (ends z e).2}.Finite
  candidate_long : ∀ z, LongPaths (root z) (LabelStep (ends z) (fun _ => True))

namespace SampledGraph
variable (G : SampledGraph Ω)

def hasFreeRay (z : Ω) : Prop := LongPaths (G.root z) (LabelStep (G.ends z) (G.keep z))

private theorem joins_m (e : ℕ) {v w : Ω → ℕ} (hv : Measurable v) (hw : Measurable w) :
    MeasurableSet {z | Joins (G.ends z e) (v z) (w z)} :=
  (measurableSet_eq_fun (G.ends_m e) (hv.prodMk hw)).union
    (measurableSet_eq_fun (G.ends_m e) (hw.prodMk hv))

private theorem step_m (K : Ω → ℕ → Prop) (hK : ∀ e, MeasurableSet {z | K z e}) (a b : ℕ) :
    MeasurableSet {z | LabelStep (G.ends z) (K z) a b} := by
  simp only [LabelStep, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun e => (hK e).inter (G.joins_m e measurable_const measurable_const)

theorem hasFreeRay_m : MeasurableSet {z | G.hasFreeRay z} :=
  measurableSet_longPaths _ _ G.root_m (G.step_m _ G.keep_m)

def usable (z : Ω) (e : ℕ) : Prop := G.hasFreeRay z → G.keep z e

private theorem usable_m (e : ℕ) : MeasurableSet {z | G.usable z e} := G.hasFreeRay_m.imp (G.keep_m e)

private theorem usable_long (z : Ω) : LongPaths (G.root z) (LabelStep (G.ends z) (G.usable z)) := by
  by_cases h : G.hasFreeRay z
  · have he : G.usable z = G.keep z := funext fun e => propext ⟨fun f => f h, fun f _ => f⟩
    rw [he]
    exact h
  · have he : G.usable z = fun _ => True := funext fun e => propext ⟨fun _ => trivial, fun _ hh => (h hh).elim⟩
    rw [he]
    exact G.candidate_long z

private theorem finite_neighbors (z : Ω) (v : ℕ) :
    {w | w ≠ v ∧ LabelStep (G.ends z) (G.usable z) v w}.Finite := by
  let F := {e | ((G.ends z e).1 = v ∨ (G.ends z e).2 = v) ∧ (G.ends z e).1 ≠ (G.ends z e).2}
  have hf : F.Finite := G.incident_finite z v
  apply ((hf.image (fun e => (G.ends z e).1)).union (hf.image (fun e => (G.ends z e).2))).subset
  rintro w ⟨hn,e,_,he | he⟩
  · exact Or.inr ⟨e, by simp [F,he,hn.symm], congrArg Prod.snd he⟩
  · exact Or.inl ⟨e, by simp [F,he,hn], congrArg Prod.fst he⟩

def vertex (z : Ω) := pathVertex (G.root z) (LabelStep (G.ends z) (G.usable z))

theorem vertex_m (n : ℕ) : Measurable (fun z => G.vertex z n) :=
  measurable_pathVertex _ _ G.root_m (G.step_m _ G.usable_m) n

theorem vertex_spec (z : Ω) : G.vertex z 0 = G.root z ∧ Function.Injective (G.vertex z) ∧
    ∀ n, LabelStep (G.ends z) (G.usable z) (G.vertex z n) (G.vertex z (n+1)) :=
  pathVertex_spec (G.usable_long z) (G.finite_neighbors z)

def edge (z : Ω) (n : ℕ) := firstNat (fun e => G.usable z e ∧ Joins (G.ends z e) (G.vertex z n) (G.vertex z (n+1)))

theorem edge_m (n : ℕ) : Measurable (fun z => G.edge z n) :=
  measurable_firstNat _ fun e => (G.usable_m e).inter (G.joins_m e (G.vertex_m n) (G.vertex_m (n+1)))

theorem edge_spec (z : Ω) (n : ℕ) : G.usable z (G.edge z n) ∧
    Joins (G.ends z (G.edge z n)) (G.vertex z n) (G.vertex z (n+1)) :=
  firstNat_spec _ ((G.vertex_spec z).2.2 n)

theorem edge_injective (z : Ω) : Function.Injective (G.edge z) := by
  intro i j he
  have hi := (G.edge_spec z i).2
  have hj := (G.edge_spec z j).2
  rw [he] at hi
  have hv := (G.vertex_spec z).2.1
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact hv (congrArg Prod.fst (hi.symm.trans hj))
  · have h₁ := hv (congrArg Prod.fst (hi.symm.trans hj))
    have h₂ := hv (congrArg Prod.snd (hi.symm.trans hj))
    omega
  · have h₁ := hv (congrArg Prod.fst (hi.symm.trans hj))
    have h₂ := hv (congrArg Prod.snd (hi.symm.trans hj))
    omega
  · exact hv (congrArg Prod.snd (hi.symm.trans hj))

def without (z : Ω) (n : ℕ) := LabelStep (G.ends z) (fun e => G.usable z e ∧ e ≠ G.edge z n)

def rootSide (z : Ω) (n : ℕ) := {v | Relation.ReflTransGen (G.without z n) (G.root z) v}

private theorem sideMem_m (n v : ℕ) : MeasurableSet {z | v ∈ G.rootSide z n} := by
  have hm (a : ℕ) : MeasurableSet {z | Relation.ReflTransGen (G.without z n) a v} :=
    measurableSet_reachable _ (G.step_m _ (fun e => (G.usable_m e).inter
      (measurableSet_eq_fun measurable_const (G.edge_m n)).compl)) a v
  have he : {z | v ∈ G.rootSide z n} =
      ⋃ a : ℕ, {z | G.root z = a} ∩ {z | Relation.ReflTransGen (G.without z n) a v} := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, rootSide, exists_eq_left']
  rw [he]
  exact MeasurableSet.iUnion fun a => (measurableSet_eq_fun G.root_m measurable_const).inter (hm a)

theorem vertex_in_rootSide (z : Ω) (n : ℕ) : G.vertex z n ∈ G.rootSide z n := by
  have h (k : ℕ) (hk : k ≤ n) : Relation.ReflTransGen (G.without z n) (G.root z) (G.vertex z k) := by
    induction k with
    | zero => rw [(G.vertex_spec z).1]
    | succ k ih =>
      refine (ih (by omega)).tail ⟨G.edge z k, ⟨(G.edge_spec z k).1, ?_⟩, (G.edge_spec z k).2⟩
      intro he
      exact (show k ≠ n by omega) (G.edge_injective z he)
  exact h n le_rfl

def validSide (z : Ω) (n : ℕ) (T : Finset ℕ) : Prop :=
  (∀ x, x ∈ T ↔ x ∈ G.rootSide z n) ∧ G.vertex z (n+1) ∉ T

private theorem validSide_m (n : ℕ) (T : Finset ℕ) : MeasurableSet {z | G.validSide z n T} := by
  simp only [validSide, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun x => ?_).inter ((G.vertex_m _) T.finite_toSet.measurableSet).compl
  by_cases hx : x ∈ T
  · simpa only [hx,true_iff] using G.sideMem_m n x
  · simp only [hx,false_iff]
    exact (G.sideMem_m n x).compl

def side (z : Ω) (n : ℕ) : Finset ℕ :=
  if h : ∃ T, G.validSide z n T then h.choose else {G.root z, G.vertex z n}

theorem side_m (n : ℕ) : Measurable (fun z => G.side z n) := by
  have hex : MeasurableSet {z | ∃ T, G.validSide z n T} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion (G.validSide_m n)
  have hb : Measurable (fun z => ({G.root z, G.vertex z n} : Finset ℕ)) :=
    (measurable_of_countable (fun q : ℕ × ℕ => ({q.1,q.2} : Finset ℕ))).comp (G.root_m.prodMk (G.vertex_m n))
  apply measurable_to_countable'
  intro T
  have he : (fun z => G.side z n) ⁻¹' {T} =
      {z | G.validSide z n T} ∪ ({z | ∃ U, G.validSide z n U}ᶜ ∩
        (fun z => ({G.root z, G.vertex z n} : Finset ℕ)) ⁻¹' {T}) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union,Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq,side]
    split
    next h =>
      simp only [h, not_true_eq_false, false_and, or_false]
      exact ⟨fun he => he ▸ h.choose_spec, fun ht => Finset.ext fun x =>
        (h.choose_spec.1 x).trans (ht.1 x).symm⟩
    next h =>
      have hn : ¬ G.validSide z n T := fun ht => h ⟨T,ht⟩
      simp [h, hn]
  rw [he]
  exact (G.validSide_m n T).union (hex.compl.inter (hb (measurableSet_singleton _)))

theorem side_exact (z : Ω) (n : ℕ) (hf : (G.rootSide z n).Finite)
    (hn : G.vertex z (n+1) ∉ G.rootSide z n) :
    ∀ x, x ∈ G.side z n ↔ x ∈ G.rootSide z n := by
  have h : ∃ T, G.validSide z n T := ⟨hf.toFinset, fun _ => hf.mem_toFinset, fun h => hn (hf.mem_toFinset.mp h)⟩
  simpa only [side,dite_eq_left h] using h.choose_spec.1

def crossing (z : Ω) (A : Finset ℕ) (e : ℕ) := ((G.ends z e).1 ∈ A ∧ (G.ends z e).2 ∉ A) ∨
  ((G.ends z e).2 ∈ A ∧ (G.ends z e).1 ∉ A)

theorem finite_crossing (z : Ω) (A : Finset ℕ) : {e | G.crossing z A e}.Finite := by
  apply (A.finite_toSet.biUnion fun x _ => G.incident_finite z x).subset
  rintro e (⟨hi,ho⟩ | ⟨hi,ho⟩)
  · exact Set.mem_biUnion hi ⟨Or.inl rfl, fun he => ho (he ▸ hi)⟩
  · exact Set.mem_biUnion hi ⟨Or.inr rfl, fun he => ho (he.symm ▸ hi)⟩

def rayData : RecurrenceRayData Ω where
  root := G.root
  tail z e := (G.ends z e).1
  head z e := (G.ends z e).2
  boundary z A := (G.finite_crossing z A).toFinset
  mem_boundary z A _ := (G.finite_crossing z A).mem_toFinset
  side := G.side
  rayEdge := G.edge
  rayVertex := G.vertex
  ray_start z := (G.vertex_spec z).1
  ray_injective z := (G.vertex_spec z).2.1
  ray_endpoints z n := ((G.edge_spec z n).2).imp
    (fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
    (fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩)
  ray_inside z n := by
    unfold side
    split
    next h => exact (h.choose_spec.1 _).mpr (G.vertex_in_rootSide z n)
    next => simp
  ray_outside z n := by
    unfold side
    split
    next h => exact h.choose_spec.2
    next =>
      have hv := (G.vertex_spec z).2.1
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [← (G.vertex_spec z).1]
      exact ⟨fun h => by have := hv h; omega, fun h => by have := hv h; omega⟩
  root_inside z n := by
    unfold side
    split
    next h => exact (h.choose_spec.1 _).mpr Relation.ReflTransGen.refl
    next => simp

theorem observable {Ξ : Type*} (mD mΩ : MeasurableSpace Ξ) (A : @SampledGraph Ξ mΩ)
    (ho : Measurable[mD] (@SampledGraph.root Ξ mΩ A))
    (he : ∀ e, Measurable[mD] (fun z => @SampledGraph.ends Ξ mΩ A z e)) :
    (@rayData Ξ mΩ A).Observable mΩ mD :=
  ⟨ho, fun e => measurable_fst.comp (he e), fun e => measurable_snd.comp (he e), @side_m Ξ mΩ A, @edge_m Ξ mΩ A⟩

end SampledGraph
end BRW.Recurrence
