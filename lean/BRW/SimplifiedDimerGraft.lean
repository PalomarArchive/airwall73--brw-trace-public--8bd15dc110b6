module

public import BRW.SimplifiedDimerInsertion

@[expose] public section

/-! The spatial and genealogical effect of the insertion of §6.1, on the
original ordinary-tree coordinates of the dimer. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical

namespace BRW.Simplified.Dimer
open BRW.Ord (belowEdge)
variable {d : ℕ} [NeZero d]

/-- Every oriented external port is one of the allowed lattice steps. -/
theorem outward_exists {a : Site d} (b : Port a) : ∃ f : Dir d, b.inside + dirVec f = b.outside := by
  obtain ⟨i,h | h⟩ := b.adjacent
  · exact ⟨(i,true),by simpa [dirVec_eq_unit] using h.symm⟩
  · exact ⟨(i,false),by simp [dirVec_eq_neg_unit,h]⟩

/-- The lattice step prescribed by the outward port. -/
def outwardStep {a : Site d} (b : Port a) : Dir d := (outward_exists b).choose

/-- The port direction traverses its actual oriented lattice bond. -/
theorem outwardStep_spec {a : Site d} (b : Port a) : b.inside + dirVec (outwardStep b) = b.outside :=
  (outward_exists b).choose_spec

/-- Direction from an entrance site to the other site in its dimer. -/
def across (a x : Site d) : Dir d := (0,decide (x=a))

/-- Both endpoints of the internal step are precisely the prescribed dimer. -/
theorem sites_across {a x : Site d} (hx : x ∈ sites a) : sites a = {x,x+dirVec (across a x)} := by
  have hne : a+unit (0 : Fin d) ≠ a := by
    intro h
    have hh := congrFun h 0
    simp [unit] at hh
  rcases mem_insert.mp hx with rfl | h
  · simp [sites,across,dirVec_eq_unit]
  · obtain rfl := mem_singleton.mp h
    simp [sites,across,hne,dirVec_eq_neg_unit,Finset.pair_comm]

/-- The inserted exit is attached at the upper particle if its port begins at the entrance site. -/
def upperExit {a : Site d} (x : Site d) (b : Port a) : Bool := decide (b.inside=x)

/-- Directions of all children of the two prepended particles. Every child
except the inserted exit takes the internal step to the opposite site. -/
def portSteps {a : Site d} (x : Site d) (b : Port a) (w : List ℕ) : Dir d :=
  if w=exitSlot (upperExit x b) then outwardStep b else
    if w.length=1 then across a x else ((across a x).1, !(across a x).2)

/-- The return step on the same axis undoes the first internal step. -/
theorem across_return (a x : Site d) :
    x+dirVec (across a x)+dirVec ((across a x).1, !(across a x).2) = x := by
  by_cases h : x=a <;> simp [across,h,dirVec_eq_unit,dirVec_eq_neg_unit]

omit [NeZero d] in
/-- Positions match when a subtree is read in its original spatial coordinates. -/
theorem position_below (x : Site d) (X : Ord.Sample d) (u v : List ℕ) :
    position x X.2 (u++v) = position (position x X.2 u) (Ord.subtree u X).2 v := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v j ih =>
    rw [← List.append_assoc,position_child,position_child,ih]
    simp [Ord.subtree,belowEdge,List.append_assoc]

/-- Below an internal prefix, the stopped exits are exactly the exits of the old subtree. -/
theorem exit_below {a x : Site d} (X : Ord.Sample d) {u : List ℕ} (hu : u ∈ ordinaryTree X.1)
    (hinside : ∀ w, w <+: u → position x X.2 w ∈ sites a) (v : List ℕ) :
    u++v ∈ exits a x X ↔ v ∈ exits a (position x X.2 u) (Ord.subtree u X) := by
  constructor
  · rintro ⟨_,hl,hout,hanc⟩
    refine ⟨fun hv ↦ ?_,((Ord.mem_subtree X u v).mp hl).2,position_below x X u v ▸ hout,?_⟩
    · subst v; simp only [List.append_nil] at hout; exact hout (hinside u (by simp))
    · intro w hw hn
      rw [← position_below]
      apply hanc
      · obtain ⟨l,hl⟩ := hw
        exact ⟨l,by simp [List.append_assoc,hl]⟩
      · exact fun h ↦ hn (List.append_cancel_left h)
  · rintro ⟨hn,hl,hout,hanc⟩
    refine ⟨fun h ↦ hn (List.append_eq_nil_iff.mp h).2,(Ord.mem_subtree X u v).mpr ⟨hu,hl⟩,
      position_below x X u v ▸ hout,?_⟩
    intro w hw hne
    rcases List.prefix_or_prefix_of_prefix hw (List.prefix_append u v) with h | ⟨l,rfl⟩
    · exact hinside _ h
    · rw [position_below]
      exact hanc l (by obtain ⟨k,hk⟩ := hw; exact ⟨k,List.append_cancel_left (by simpa only [List.append_assoc] using hk)⟩)
        (fun he ↦ hne (he ▸ rfl))

/-- The cylinder puts the original subtree root back at the entrance, assigns
the new exit to its specified physical bond, and keeps every sterile sibling inside. -/
theorem insertion_sites {a x : Site d} (hx : x ∈ sites a) (b : Port a) {k : ℕ} (hk : 2 ≤ k)
    {X : Ord.Sample d} (hX : X ∈ insertionEvent k (upperExit x b) (portSteps x b)) :
    let slot := exitSlot (upperExit x b)
    position x X.2 [0] = x+dirVec (across a x) ∧ position x X.2 [0,0] = x ∧
      position x X.2 slot.dropLast = b.inside ∧ position x X.2 slot = b.outside ∧
      ∀ w ∈ sterileSlots k (upperExit x b), position x X.2 w ∈ sites a := by
  let y := x+dirVec (across a x)
  have hy : y ∈ sites a := by rw [sites_across hx]; simp [y]
  have hchild (j : ℕ) (hj : j<k) : position x X.2 [j] =
      if [j]=exitSlot (upperExit x b) then x+dirVec (outwardStep b) else y := by
    change position x X.2 ([]++[j]) = _
    rw [position_child,position_nil,List.nil_append,show X.2 [j] = _ from hX.2 [j] (mem_insertionSteps.mpr (.inl ⟨j,hj,rfl⟩))]
    by_cases h : [j]=exitSlot (upperExit x b) <;> simp [portSteps,h,y]
  have h0 := hchild 0 (by omega)
  have hn0 : [0] ≠ exitSlot (upperExit x b) := by cases upperExit x b <;> decide
  rw [ite_eq_right hn0] at h0
  have hgrand (j : ℕ) (hj : j<k) : position x X.2 [0,j] =
      if [0,j]=exitSlot (upperExit x b) then y+dirVec (outwardStep b) else x := by
    change position x X.2 ([0]++[j]) = _
    rw [position_child,h0,List.cons_append,List.nil_append,show X.2 [0,j] = _ from hX.2 [0,j] (mem_insertionSteps.mpr (.inr ⟨j,hj,rfl⟩))]
    by_cases h : [0,j]=exitSlot (upperExit x b) <;> simp [portSteps,h,y,across_return]
  have hn00 : [0,0] ≠ exitSlot (upperExit x b) := by cases upperExit x b <;> decide
  refine ⟨h0,(hgrand 0 (by omega)).trans (ite_eq_right hn00),?_,?_,?_⟩
  · by_cases h : b.inside=x
    · simp [upperExit,h,exitSlot]
    · have hi := b.inside_mem
      rw [sites_across hx] at hi
      have hb : b.inside=y := mem_singleton.mp ((mem_insert.mp hi).resolve_left h)
      rw [show exitSlot (upperExit x b) = [0,1] by simp [exitSlot,upperExit,h]]
      exact h0.trans hb.symm
  · by_cases h : b.inside=x
    · have hs := hchild 1 (by omega)
      have he : exitSlot (upperExit x b) = [1] := by simp [upperExit,h,exitSlot]
      rw [he,ite_eq_left rfl] at hs
      rw [he,hs,← h]; exact outwardStep_spec b
    · have hi := b.inside_mem
      rw [sites_across hx] at hi
      have hb : b.inside=y := mem_singleton.mp ((mem_insert.mp hi).resolve_left h)
      have hs := hgrand 1 (by omega)
      have he : exitSlot (upperExit x b) = [0,1] := by simp [upperExit,h,exitSlot]
      rw [he,ite_eq_left rfl] at hs
      rw [he,hs,← hb]; exact outwardStep_spec b
  · intro w hw
    obtain ⟨hne,hw'⟩ := mem_erase.mp hw
    rcases mem_insertionSteps.mp (mem_of_mem_erase (mem_of_mem_erase hw')) with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · rwa [hchild j hj,ite_eq_right hne]
    · rwa [hgrand j hj,ite_eq_right hne]

end BRW.Simplified.Dimer

