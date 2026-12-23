module

public import BRW.MergedPortFibre
public import BRW.MergedProductDraw

@[expose] public section

/-! A joint draw at fixed tree and truncation. The common names
are restricted by an injection. Matching choices are shared on every
covered bond, including parallel candidates and unmatched terminals. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Simplified Cut
variable [ambientStar : StarDimension]
abbrev Bond := Sym2 (Site starDim)

abbrev Small (ω : SpatialSample starDim) (n : ℕ) (b : Bond) :=
  Finset ((G ω n).Left b × (G ω n).Right b)
abbrev Large (ω : SpatialSample starDim) (b : Bond) := Finset (L ω b × R ω b)

abbrev Mix (ω : SpatialSample starDim) (n : ℕ) :=
  TreeNames (T ω) × Draw.Joint (Small ω n) (Large ω)

variable {ω : SpatialSample starDim} {n : ℕ} (hf : (G ω n).vertices.Finite)
    (hi : ∀ a, (bondTerminals (T ω) (site ω) a).Finite)

def nameIndex : (G ω n).Stars ⊕ (G ω n).Ends ↪ BRW.Star (T ω) ⊕ Terminal (T ω) where
  toFun := Sum.map toStar toPort
  inj' := by
    rintro (a|a) (b|b) h
    · have he : toStar a = toStar b := Sum.inl.inj h
      exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : BRW.Star (T ω) ↦ z.val) he))
    · cases h
    · cases h
    · exact congrArg Sum.inr (toPort_injective ω n (Sum.inr.inj h))

def restrictNames (x : TreeNames (T ω)) : (G ω n).Names := x ∘ nameIndex

theorem restrict_preserving :
    MeasurePreserving (restrictNames (ω := ω) (n := n)) (nameLaw _) (nameLaw _) :=
  ⟨Measurable.of_eval (fun _ ↦ measurable_pi_apply _),
    Measure.map_infinitePi_infinitePi_of_inj nameIndex.injective⟩

def smallLaw (b : Bond) : Measure (Small ω n b) := by
  let _ := (G ω n).finite_ends hf
  let _ : Fintype ((G ω n).Left b) := Fintype.ofFinite _
  let _ : Fintype ((G ω n).Right b) := Fintype.ofFinite _
  exact Shearer.conditionedLaw ((G ω n).required hf b)

def largeLaw (b : Bond) : Measure (Large ω b) := by
  let _ := leftTerminalFintype (T ω) (site ω) b (hi b)
  let _ := rightTerminalFintype (T ω) (site ω) b (hi b)
  exact Shearer.conditionedLaw (treeTruePairs (T ω) (site ω) hi b)

instance small_probability (b : Bond) : IsProbabilityMeasure (smallLaw hf b) := by
  let _ := (G ω n).finite_ends hf
  let _ : Fintype ((G ω n).Left b) := Fintype.ofFinite _
  let _ : Fintype ((G ω n).Right b) := Fintype.ofFinite _
  exact Shearer.conditionedLaw_probability _ ((G ω n).required_matching hf b)

instance large_probability (b : Bond) : IsProbabilityMeasure (largeLaw hi b) := by
  let _ := leftTerminalFintype (T ω) (site ω) b (hi b)
  let _ := rightTerminalFintype (T ω) (site ω) b (hi b)
  exact Shearer.conditionedLaw_probability _ (treeTruePairs_matching _ _ hi b)

def transport (b : Bond) (h : Covered ω n b) := h.pair.finsetCongr

theorem transport_preserving (b : Bond) (h : Covered ω n b) :
    MeasurePreserving (transport b h) (smallLaw hf b) (largeLaw hi b) := by
  let _ := (G ω n).finite_ends hf
  let _ : Fintype ((G ω n).Left b) := Fintype.ofFinite _
  let _ : Fintype ((G ω n).Right b) := Fintype.ofFinite _
  let _ := leftTerminalFintype (T ω) (site ω) b (hi b)
  let _ := rightTerminalFintype (T ω) (site ω) b (hi b)
  refine ⟨measurable_of_countable _,?_⟩
  have he := conditionedLaw_relabel h.left h.right ((G ω n).required hf b)
  unfold largeLaw
  rw [← h.truth hf hi]
  exact he

def coupled : Measure (Mix ω n) :=
  (nameLaw _).prod (Draw.joint (smallLaw hf) (largeLaw hi))

def short : Mix ω n → (G ω n).Names × (G ω n).Draw :=
  Prod.map restrictNames Draw.near

def long : Mix ω n → TreeNames (T ω) × BondDraw (T ω) (site ω) :=
  Prod.map id (Draw.full (Covered ω n) (fun b h ↦ transport b h))

theorem short_preserving : MeasurePreserving short (coupled hf hi) ((G ω n).law hf) := by
  let _ : IsProbabilityMeasure (Draw.joint (smallLaw hf) (largeLaw hi)) := by
    unfold Draw.joint
    infer_instance
  exact (restrict_preserving (ω := ω) (n := n)).prod
    (Draw.near_preserving (smallLaw hf) (largeLaw hi))

theorem long_preserving :
    MeasurePreserving long (coupled hf hi) (treeRandomization (T ω) (site ω) hi) := by
  let _ : IsProbabilityMeasure (Draw.joint (smallLaw hf) (largeLaw hi)) := by
    unfold Draw.joint
    infer_instance
  exact (MeasurePreserving.id (nameLaw _)).prod
    (Draw.full_preserving (smallLaw hf) (largeLaw hi) (Covered ω n)
      (fun b h ↦ transport b h) (transport_preserving hf hi))

theorem long_eq (X : Mix ω n) {b : Bond} (h : Covered ω n b) :
    (long X).2 b = h.pair.finsetCongr ((short X).2 b) :=
  Draw.full_eq (Covered ω n) (fun b h ↦ transport b h) X.2 b h

end BRW.Merged.Ports
