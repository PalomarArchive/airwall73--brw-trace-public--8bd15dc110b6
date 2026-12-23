module

public import BRW.SimplifiedDimerActualConfig
public import BRW.SimplifiedDimerEndpointMarks

@[expose] public section

/-! Every finite ordinary component has a complete dimer shape obtained by
following all of its actual first exits. The incoming port is specified
at its physical site. Auxiliary marks may be chosen separately at every
actual representative. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The first site of an actual dimer is also its canonical base. -/
theorem base_base (x : Site d) : base (base x)=base x := (base_eq_iff ..).mpr (mem_insert_self ..)

/-- The reversed external port based at the next actual dimer. -/
def Port.back {a : Site d} (hn : base a=a) (P : Port a) : Port (base P.outside) where
  inside := P.outside
  outside := P.inside
  inside_mem := mem_sites_base _
  outside_notMem := by
    intro h
    have x : base P.inside=a := ((base_eq_iff ..).mpr (hn.symm ▸ P.inside_mem)).trans hn
    have y := ((base_eq_iff ..).mpr h).symm.trans x
    exact P.outside_notMem ((congrArg (fun b ↦ P.outside∈sites b) y).mp (mem_sites_base P.outside))
  adjacent := P.adjacent.symm

/-- The incoming incidence read from the root of a nonvacant prescribed shape. -/
def BranchShape.enteredAt (hd : 2≤d) (inside outside : Site d) : BranchShape d → Prop
  | .vacant => False
  | .colony T j _ _ => (tablePort hd T j).inside=inside ∧ (tablePort hd T j).outside=outside

/-- A shape entered at the reversed physical bond is compatible with its parent's exit. -/
theorem BranchShape.accepts_of_entered (hd : 2≤d) {a : Site d} (P : Port a) (S : BranchShape d)
    (h : S.enteredAt hd P.outside P.inside) : S.accepts P hd := by
  cases S with
  | vacant => trivial
  | colony _ _ _ _ => exact h

/-- Descendants at any first exit form a finite ordinary sample, and their maximum possible word length decreases by at least one. -/
theorem branchTree_height {a : Site d} (P : ℕ → Port a) (I : Finset ℕ) (j : ℕ) (g : ↥(I.erase j) → List ℕ)
    (X : Ord.Sample d) (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite) (h : Fits P I j g X) (i : ↥(I.erase j)) (m : ℕ)
    (height : ∀ w∈ordinaryTree X.1, w.length ≤ m) :
    (ordinaryTree (branchTrees g X i).1 : Set (List ℕ)).Finite ∧
      ∀ w∈ordinaryTree (branchTrees g X i).1, w.length < m := by
  have ex : g i∈exits a (P j).inside X := h.2.1 ▸ Set.mem_range_self i
  have mem (w) := branchTrees_particle g X i ex.2.1 w
  refine ⟨(hf.preimage (List.append_right_injective (g i)).injOn).subset (fun w hw ↦ (mem w).mp hw),?_⟩
  intro w hw
  have hh := height _ ((mem w).mp hw)
  have hl := List.length_pos_iff.mpr ex.1
  simp only [List.length_append] at hh; omega

/-- Incidence labels of a realised tree: every outgoing incidence bears the identifier of its child's representative and every child uses its parent's identifier on the reverse incidence. -/
def BranchShape.labelled (hd : 2≤d) : (S : BranchShape d) → S.Assignment hd → (List ℕ → ℕ) → ℕ → Prop
  | .vacant,_,_,_ => True
  | .colony _ j _ ch,a,labels,incoming => j.val=incoming ∧ (∀ i, i.val=labels (a.1.val.1 i)) ∧
      ∀ i, (ch i).labelled hd (a.2 i) (fun w ↦ labels (a.1.val.1 i++w)) (labels [])

/-- With an injective identifier field a genuine first exit identifies its own physical table row. -/
theorem config_exit_labels (hd : 2≤d) {b : Site d} (incoming : Port b) (X : Ord.Sample d)
    (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite) (labels : List ℕ → ℕ) (T : Table d) (j : T.2.1) (k : LocalConfig T j)
    (hT : T.1=b) (he : (tablePort hd T j).inside=incoming.inside) (fit : Fits (tablePort hd T) T.2.1 j k.1 X)
    (recover : ∀ w : ↥(trueExits b incoming.inside X hf), ∃ i : ↥(T.2.1.erase j.val), i.val=labels w.val ∧ k.1 i=w.val) :
    ∀ i, i.val=labels (k.1 i) := by
  intro i
  have ex : k.1 i∈exits T.1 (tablePort hd T j).inside X := fit.2.1 ▸ Set.mem_range_self i
  have ex' : k.1 i∈exits b incoming.inside X := (congrArg₂ (fun t s ↦ k.1 i∈exits t s X) hT he).mp ex
  obtain ⟨u,h,hu⟩ := recover ⟨k.1 i,(Set.Finite.mem_toFinset _).mpr ex'⟩
  exact fit.1 hu ▸ h

/-- Every finite ordinary tree produces a realised, normalized, compatible fully marked shape with no vacant exit. The root entrance and all external attachment sites are the original ones. -/
theorem closed_shape_exists (hd : 2≤d) (m : ℕ) {b : Site d} (hn : base b=b) (incoming : Port b)
    (X : Ord.Sample d) (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite) (height : ∀ w∈ordinaryTree X.1, w.length ≤ m)
    (labels : List ℕ → ℕ) (hi : Function.Injective labels) (j₀ : ℕ) (avoid : ∀ w, w≠[] → labels w≠j₀)
    (mark : List ℕ → Table d → Finset ℕ) :
    ∃ (S : BranchShape d) (a : S.Assignment hd), S.enteredAt hd incoming.inside incoming.outside ∧ S.normalized ∧
      S.compatible hd ∧ X∈S.realEvent hd a ∧ IsEmpty S.Gaps ∧ S.labelled hd a labels j₀ ∧
      ∀ i, S.marksAt i=mark (S.nodeKey hd a i) (S.tableAt i) ∩ (S.tableAt i).2.1 := by
  induction m using Nat.strong_induction_on generalizing b X labels j₀ mark with
  | h m ih =>
    let label (w : ↥(trueExits b incoming.inside X hf)) := labels w.val
    have hlabel : Function.Injective label := fun _ _ h ↦ Subtype.ext (hi h)
    have hj (w : ↥(trueExits b incoming.inside X hf)) := avoid w.val (((Set.Finite.mem_toFinset _).mp w.property : w.val∈exits b incoming.inside X).1)
    obtain ⟨T,j,k,hT,he,he₁,he₂,hreal,hc,recov⟩ := actual_local_config hd incoming X hf j₀ label hlabel hj
    let P := tablePort hd T
    let g := k.1
    have hnorm : base T.1=T.1 := hT.symm ▸ hn
    have fit := (realized_cylinder hreal hc).2
    have child (i : ↥(T.2.1.erase j.val)) :
        ∃ (S : BranchShape d) (a : S.Assignment hd), S.enteredAt hd (P i).outside (P i).inside ∧ S.normalized ∧
          S.compatible hd ∧ branchTrees g X i∈S.realEvent hd a ∧ IsEmpty S.Gaps ∧ S.labelled hd a (fun w ↦ labels (g i++w)) (labels []) ∧
          ∀ v, S.marksAt v=mark (g i++S.nodeKey hd a v) (S.tableAt v) ∩ (S.tableAt v).2.1 := by
      have data := branchTree_height P T.2.1 j g X hf fit i m height
      have lt : m-1 < m := by have h0 := data.2 [] (root_mem_ordinaryTree _); simp at h0; omega
      exact ih (m-1) lt (base_base _) ((P i).back hnorm) (branchTrees g X i) data.1
        (fun w hw ↦ by have := data.2 w hw; omega) (fun w ↦ labels (g i++w)) (hi.comp (List.append_right_injective (g i))) (labels [])
        (fun w _ h ↦ (show g i≠[] from (show g i∈exits T.1 (P j).inside X from fit.2.1 ▸ Set.mem_range_self i).1) (List.append_eq_nil_iff.mp (hi h)).1)
        (fun w ↦ mark (g i++w))
    choose ch c h using child
    let marks : ↥T.2.1.powerset := ⟨(mark [] T)∩T.2.1,mem_powerset.mpr inter_subset_right⟩
    refine ⟨.colony T j marks ch,(⟨k,hreal⟩,c),⟨he₁,he₂⟩,⟨hnorm,fun i ↦ (h i).2.1⟩,
      fun i ↦ ⟨(ch i).accepts_of_entered hd (P i) (h i).1,(h i).2.2.1⟩,⟨hc,fun i ↦ (h i).2.2.2.1⟩,⟨fun ⟨i,v⟩ ↦ (h i).2.2.2.2.1.false v⟩,
      ⟨he,config_exit_labels hd incoming X hf labels T j k hT he₁ fit recov,fun i ↦ (h i).2.2.2.2.2.1⟩,?_⟩
    rintro (_ | ⟨i,v⟩)
    · rfl
    · exact (h i).2.2.2.2.2.2 v

end BRW.Simplified.Dimer
