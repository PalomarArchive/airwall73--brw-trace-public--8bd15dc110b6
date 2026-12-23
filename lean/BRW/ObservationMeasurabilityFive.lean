module

public import BRW.CrossingPotentialConditional

@[expose] public section

/-! For a fixed underlying spatial tree, enumerate its private stars,
terminals and potential local pairs. Their names and the membership tests
for the selected pairs give a measurable listing of the public observation. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical

namespace BRW.Cut

variable [ambientStar : StarDimension]

local instance : MeasurableSpace (NamedTerminal starDim) :=
  MeasurableSpace.comap (fun t ↦ (t.name, t.carrier, t.site, t.toward)) inferInstance

def listEntries {ι α : Type*} [Countable ι] (g : ι → Unit ⊕ α) (n : ℕ) : Unit ⊕ α :=
  match (exists_surjective_nat (Option ι)).choose n with
  | none => Sum.inl ()
  | some i => g i

private theorem listed_iff {ι α : Type*} [Countable ι] (g : ι → Unit ⊕ α) (a : α) :
    (∃ n, listEntries g n = Sum.inr a) ↔ ∃ i, g i = Sum.inr a := by
  constructor
  · rintro ⟨n,hn⟩
    unfold listEntries at hn
    split at hn
    · contradiction
    · exact ⟨_,hn⟩
  · rintro ⟨i,hi⟩
    obtain ⟨n,hn⟩ := (exists_surjective_nat (Option ι)).choose_spec (some i)
    exact ⟨n, by simp [listEntries, hn, hi]⟩

private theorem measurable_listEntries {ι α Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    [MeasurableSpace α] {g : Ω → ι → Unit ⊕ α} (hg : ∀ i, Measurable (fun w ↦ g w i)) :
    Measurable (fun w ↦ listEntries (g w)) := by
  apply Measurable.of_eval
  intro n
  cases h : (exists_surjective_nat (Option ι)).choose n with
  | none => simpa only [listEntries, h] using
      (measurable_const : Measurable (fun _ : Ω ↦ (Sum.inl () : Unit ⊕ α)))
  | some i => simpa only [listEntries, h] using hg i

variable {T : Set (List ℕ)} (S : List ℕ → Site starDim)
abbrev PrivatePair := Σ b : Sym2 (Site starDim), LeftTerminal T S b × RightTerminal T S b
abbrev DrawInput := TreeNames T × BondDraw T S

def pairSlot (z : DrawInput (T := T) S) (i : PrivatePair (T := T) S) :
    Unit ⊕ NamedEdge starDim :=
  if i.2 ∈ z.2 i.1 then .inr (namedPair S z.1 (forgetBondPair i.2)) else .inl ()

def starSlot (z : DrawInput (T := T) S) (v : Star T) : Unit ⊕ (Name × Site starDim) :=
  .inr (z.1 (.inl v), S v.val)

def terminalSlot (z : DrawInput (T := T) S) (t : Terminal T) : Unit ⊕ NamedTerminal starDim :=
  .inr (namedTerminal S z.1 t)

def observationListing (hr : [] ∈ T) (z : DrawInput (T := T) S) : TestCode :=
  let dummy : NamedTerminal starDim := ⟨0,0,0,0⟩
  (listEntries (starSlot S z), listEntries (terminalSlot S z), z.1 (.inl (rootStar hr)),
    listEntries (pairSlot S z), fun _ ↦ .inl (), (dummy,dummy))

private theorem measurable_namedTerminal (t : Terminal T) :
    Measurable (fun z : DrawInput (T := T) S ↦ namedTerminal S z.1 t) := by
  apply measurable_comap_iff.mpr
  exact ((measurable_pi_apply (Sum.inr t : Star T ⊕ Terminal T)).comp measurable_fst).prodMk
    (((measurable_pi_apply (Sum.inl t.carrier : Star T ⊕ Terminal T)).comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_const))

private theorem measurable_observationListing (hr : [] ∈ T) : Measurable (observationListing S hr) := by
  have hstars : Measurable (fun z : DrawInput (T := T) S ↦ listEntries (starSlot S z)) :=
    measurable_listEntries fun v ↦ measurable_inr.comp
      (((measurable_pi_apply (Sum.inl v : Star T ⊕ Terminal T)).comp measurable_fst).prodMk measurable_const)
  have hterms : Measurable (fun z : DrawInput (T := T) S ↦ listEntries (terminalSlot S z)) :=
    measurable_listEntries fun t ↦ measurable_inr.comp (measurable_namedTerminal S t)
  have hpairs : Measurable (fun z : DrawInput (T := T) S ↦ listEntries (pairSlot S z)) := by
    apply measurable_listEntries
    intro i
    apply Measurable.ite _ _ measurable_const
    · have hev : Measurable (fun z : DrawInput (T := T) S ↦ z.2 i.1) :=
        (measurable_pi_apply i.1).comp measurable_snd
      exact @hev {m | i.2 ∈ m} (measurableSet_mem_finset i.2)
    · exact measurable_inr.comp ((measurable_namedTerminal S i.2.1.val).prodMk
        (measurable_namedTerminal S i.2.2.val))
  exact hstars.prodMk (hterms.prodMk (((measurable_pi_apply (Sum.inl (rootStar hr) : Star T ⊕ Terminal T)).comp
    measurable_fst).prodMk (hpairs.prodMk (measurable_const.prodMk measurable_const))))

private theorem decode_observationListing (hr : [] ∈ T) (z : DrawInput (T := T) S) :
    (decodeTest (observationListing S hr z)).observations = observeDraw S hr z.1 z.2 := by
  have hs : {x | ∃ n, listEntries (starSlot S z) n = Sum.inr x} =
      Set.range (fun v : Star T ↦ (z.1 (.inl v), S v.val)) := by
    ext x
    change (∃ n, listEntries _ n = _) ↔ ∃ v : Star T, _ = x
    simp only [listed_iff, starSlot, Sum.inr.injEq]
  have ht : {x | ∃ n, listEntries (terminalSlot S z) n = Sum.inr x} =
      Set.range (namedTerminal S z.1) := by
    ext x
    change (∃ n, listEntries _ n = _) ↔ ∃ t : Terminal T, _ = x
    simp only [listed_iff, terminalSlot, Sum.inr.injEq]
  have he : {e | ∃ n, listEntries (pairSlot S z) n = Sum.inr e} =
      namedPair S z.1 '' drawPairs z.2 := by
    ext e
    change (∃ n, listEntries _ n = _) ↔ _
    rw [listed_iff]
    constructor
    · rintro ⟨⟨b,q⟩,hq⟩
      by_cases h : q ∈ z.2 b
      · exact ⟨forgetBondPair q, ⟨b,q,h,rfl⟩, by simpa [pairSlot, h] using hq⟩
      · simp [pairSlot, h] at hq
    · rintro ⟨p, ⟨b,q,h,rfl⟩,rfl⟩
      exact ⟨⟨b,q⟩, by simp [pairSlot, h]⟩
  change (⟨{x | ∃ n, listEntries (starSlot S z) n = Sum.inr x},
    {x | ∃ n, listEntries (terminalSlot S z) n = Sum.inr x}, z.1 (.inl (rootStar hr)),
    {e | ∃ n, listEntries (pairSlot S z) n = Sum.inr e}⟩ : Observations starDim) = _
  rw [hs,ht,he]
  rfl

/-- The fixed-tree observation map into the enumeration sigma algebra used
by the conditional cut measures. This also covers noninjective name draws. -/
theorem measurable_observeDraw (hr : [] ∈ T) :
    Measurable (fun z : TreeNames T × BondDraw T S ↦ observeDraw S hr z.1 z.2) := by
  have hd : Measurable (fun z : TestCode ↦ (decodeTest z).observations) := fun _ hs ↦ hs
  simpa only [Function.comp_def, decode_observationListing] using
    hd.comp (measurable_observationListing S hr)

end BRW.Cut
