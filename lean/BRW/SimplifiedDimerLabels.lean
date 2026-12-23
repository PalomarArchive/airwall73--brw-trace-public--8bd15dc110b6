module

public import BRW.SimplifiedDimerBoundary

@[expose] public section

/-! Label recovery in the fixed-entrance insertion. Several labels may
prescribe the same physical port. Their positions in the inserted tree,
rather than distinctness of their bonds, distinguish the images. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d] {I : Finset ℕ} {j : ℕ}

/-- Retain a label different from the inserted one in the smaller incidence set. -/
def oldLabel (i b : ↥(I.erase j)) (h : b ≠ i) : ↥((I.erase i.val).erase j) :=
  ⟨b,mem_erase.mpr ⟨(mem_erase.mp b.property).1,mem_erase.mpr ⟨fun he ↦ h (Subtype.ext he),(mem_erase.mp b.property).2⟩⟩⟩

/-- An old exit label still belongs to the enlarged label set. -/
def fullLabel (i : ↥(I.erase j)) (b : ↥((I.erase i.val).erase j)) : ↥(I.erase j) :=
  ⟨b,mem_erase.mpr ⟨(mem_erase.mp b.property).1,(mem_erase.mp (mem_erase.mp b.property).2).2⟩⟩

/-- A retained old label differs from the new label even if their ports coincide. -/
theorem fullLabel_ne (i : ↥(I.erase j)) (b : ↥((I.erase i.val).erase j)) : fullLabel i b ≠ i :=
  fun he ↦ (mem_erase.mp (mem_erase.mp b.property).2).1 (congrArg Subtype.val he)

/-- Lift a complete labelling of the old stopped tree by prefixing its
addresses and assigning the new external incidence its unique exit slot. -/
def graftLabels (top : ↥(I.erase j) → Bool) (i : ↥(I.erase j))
    (g : ↥((I.erase i.val).erase j) → List ℕ) (b : ↥(I.erase j)) : List ℕ :=
  if h : b=i then exitSlot (top i) else [0,0]++g (oldLabel i b h)

/-- No old subtree address can coincide with the newly inserted exit. -/
theorem exitSlot_ne_below (top : Bool) (v : List ℕ) : exitSlot top ≠ [0,0]++v := by
  cases top <;> simp [exitSlot]

/-- Both the added label and the old assignment are recoverable from the new
assignment. This proves disjointness of labelled images across different insertions. -/
theorem graftLabels_injective (top : ↥(I.erase j) → Bool) :
    Function.Injective (fun a : (i : ↥(I.erase j)) × (↥((I.erase i.val).erase j) → List ℕ) ↦ graftLabels top a.1 a.2) := by
  rintro ⟨i,f⟩ ⟨l,g⟩ he
  have hil : i=l := by
    by_contra hn
    have h := congrFun he i
    exact exitSlot_ne_below _ _ (by simpa [graftLabels,hn] using h)
  subst l
  have hfg : f=g := by
    funext b
    have h := congrFun he (fullLabel i b)
    have hr : oldLabel i (fullLabel i b) (fullLabel_ne i b) = b := Subtype.ext rfl
    simpa [graftLabels,fullLabel_ne,hr] using h
  subst g; rfl

/-- A compatible labelled stopped tree in the independent old subtree gives
a compatible labelling of the enlarged incidence set on its actual graft cylinder. -/
theorem graftLabels_fits {a : Site d} (port : ℕ → Port a) (i : ↥(I.erase j))
    {g : ↥((I.erase i.val).erase j) → List ℕ} {X : Ord.Sample d} {k : ℕ} (hk : 2 ≤ k)
    (hX : X ∈ insertionEvent k (upperExit (port j).inside (port i)) (portSteps (port j).inside (port i)))
    (hg : Fits port (I.erase i.val) j g (Ord.subtree [0,0] X)) :
    Fits port I j (graftLabels (fun l ↦ upperExit (port j).inside (port l)) i g) X := by
  let x := (port j).inside
  let top (l : ↥(I.erase j)) := upperExit x (port l)
  let G := graftLabels top i g
  have hnew : G i = exitSlot (top i) := by simp [G,graftLabels]
  have hold (b : ↥(I.erase j)) (h : b≠i) : G b = [0,0]++g (oldLabel i b h) := dite_eq_right h
  obtain ⟨_,hroot,hparent,hout,_⟩ := insertion_sites (port j).inside_mem (port i) hk hX
  change Fits port I j G X
  refine ⟨?_,?_,?_⟩
  · intro b c he
    by_cases hb : b=i
    · subst b
      by_contra hc
      rw [hnew,hold c (Ne.symm hc)] at he
      exact exitSlot_ne_below _ _ he
    by_cases hc : c=i
    · subst c
      rw [hnew,hold b hb] at he
      exact (exitSlot_ne_below _ _ he.symm).elim
    rw [hold b hb,hold c hc] at he
    apply Subtype.ext
    exact congrArg (fun z : ↥((I.erase i.val).erase j) ↦ z.val) (hg.1 (List.append_cancel_left he))
  · rw [insertion_exits (port j).inside_mem (port i) hk hX,← hg.2.1]
    ext w
    constructor
    · rintro ⟨b,rfl⟩
      by_cases hb : b=i
      · subst b; exact Or.inl hnew
      · exact Or.inr ⟨_,⟨_,rfl⟩,(hold b hb).symm⟩
    · rintro (rfl | ⟨_,⟨b,rfl⟩,rfl⟩)
      · exact ⟨i,hnew⟩
      · exact ⟨fullLabel i b,hold _ (fullLabel_ne i b)⟩
  · intro b
    by_cases hb : b=i
    · subst b; rw [hnew]; exact ⟨hparent,hout⟩
    · let o := oldLabel i b hb
      have hin : g o ∈ exits a x (Ord.subtree [0,0] X) := hg.2.1 ▸ Set.mem_range_self o
      rw [hold b hb,List.dropLast_append_of_ne_nil hin.1,position_below,position_below,hroot]
      exact hg.2.2 o

end BRW.Simplified.Dimer

