module

public import BRW.SimplifiedDimerBranchCylinders

@[expose] public section

/-! Recover one full prescribed dimer configuration from the finite
ordinary tree using its actual exits. The local exit labels may be chosen
by the ordering of the neighbouring colony names. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Physical incidence of a first-exit particle, read on the original ordinary sample in the reference dimer. -/
def exitPort {a x : Site d} (X : Ord.Sample d) {w : List ℕ} (hw : w∈exits a x X) : Port a := by
  have hn := hw.1
  have he := List.dropLast_append_getLast hn
  have mem := (child_exit X w.dropLast (w.getLast hn)).mp (he.symm ▸ hw)
  refine ⟨position x X.2 w.dropLast,position x X.2 w,mem.1.2 _ (List.prefix_refl _),hw.2.2.1,?_⟩
  simpa only [he] using position_child_adj x X.2 w.dropLast (w.getLast hn)

/-- A finite set of real first exits, allowing the designated final slot to have arbitrary descendants. -/
def trueExits (a x : Site d) (X : Ord.Sample d) (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite) : Finset (List ℕ) :=
  (hf.subset (show exits a x X⊆_ from fun _ h ↦ h.2.1)).toFinset

/-- Assignment read from a single finite ordinary tree. Its only choices are the supplied distinct exit labels and the prescribed entrance. -/
theorem actual_local_config (hd : 2≤d) {a : Site d} (incoming : Port a) (X : Ord.Sample d)
    (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite) (j : ℕ)
    (label : ↥(trueExits a incoming.inside X hf) → ℕ) (hi : Function.Injective label) (hj : ∀ w, label w≠j) :
    ∃ (T : Table d) (e : ↥T.2.1) (k : LocalConfig T e), T.1=a ∧ e.val=j ∧
      (tablePort hd T e).inside=incoming.inside ∧ (tablePort hd T e).outside=incoming.outside ∧
      Realized (tablePort hd T) T.2.1 e k.1 k.2.1 k.2.2 ∧ X∈stoppedCylinder k.2.2 ∧
      (∀ w, ∃ i : ↥(T.2.1.erase e.val), i.val=label w ∧ k.1 i=w.val) := by
  let V := trueExits a incoming.inside X hf
  let I := insert j (univ.image label)
  have mem (w) : w∈V ↔ w∈exits a incoming.inside X := Set.Finite.mem_toFinset _
  have hx (i : ↥(I.erase j)) : ∃ w, label w=i.val := by
    have hl := mem_erase.mp i.property
    obtain ⟨w,_,hw⟩ := mem_image.mp ((mem_insert.mp hl.2).resolve_left hl.1)
    exact ⟨w,hw⟩
  let read (i : ↥(I.erase j)) := (hx i).choose
  have key (i) : label (read i)=i.val := (hx i).choose_spec
  have index (w : ↥V) : label w∈I.erase j := mem_erase.mpr ⟨hj w,mem_insert_of_mem (mem_image_of_mem _ (mem_univ w))⟩
  let g (i : ↥(I.erase j)) := (read i).val
  let port (i : ↥I) : Port a := if he : i.val=j then incoming else
    exitPort X ((mem _).mp (read ⟨i.val,mem_erase.mpr ⟨he,i.property⟩⟩).property)
  let T : Table d := ⟨a,I,port⟩
  let e : ↥T.2.1 := ⟨j,mem_insert_self ..⟩
  have entrance : tablePort hd T e=incoming := by
    change tablePort hd T j=incoming
    have hjI : j∈I := e.property
    simp only [tablePort,T,dite_eq_left hjI,port,dite_eq_left (rfl : j=j)]
  have fields (i : ↥(I.erase j)) : (tablePort hd T i).inside=position incoming.inside X.2 (g i).dropLast ∧
      (tablePort hd T i).outside=position incoming.inside X.2 (g i) := by
    have hs := mem_erase.mp i.property
    simp only [tablePort,T,dite_eq_left hs.2,port,dite_eq_right hs.1,exitPort,g]
    trivial
  have fit : Fits (tablePort hd T) I j g X := by
    refine ⟨fun i k h ↦ Subtype.ext ((key i).symm.trans ((congrArg label (Subtype.ext h)).trans (key k))),?_,?_⟩
    · rw [show tablePort hd T j=incoming from entrance]
      ext w; constructor
      · rintro ⟨i,rfl⟩; exact (mem _).mp (read i).property
      · intro hw
        let v : ↥V := ⟨w,(mem w).mpr hw⟩
        let i : ↥(I.erase j) := ⟨label v,index v⟩
        exact ⟨i,congrArg Subtype.val (hi (key i))⟩
    · intro i; rw [show tablePort hd T j=incoming from entrance]
      exact ⟨(fields i).1.symm,(fields i).2.symm⟩
  let A := (hf.subset (show interior a incoming.inside X⊆_ from fun _ h ↦ h.1)).toFinset
  let c : StoppedFields d A g := (fun w ↦ X.1 w,fun w ↦ X.2 w)
  have hc : X∈stoppedCylinder c := ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
  refine ⟨T,e,⟨g,A,c⟩,rfl,rfl,congrArg Port.inside entrance,congrArg Port.outside entrance,⟨X,hc,?_,fit⟩,hc,?_⟩
  · rw [entrance]; exact (Set.Finite.coe_toFinset _).symm
  · intro v; let i : ↥(I.erase j) := ⟨label v,index v⟩
    exact ⟨i,rfl,congrArg Subtype.val (hi (key i))⟩

end BRW.Simplified.Dimer
