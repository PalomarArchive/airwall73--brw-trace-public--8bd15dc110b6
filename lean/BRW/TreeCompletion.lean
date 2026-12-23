module

public import BRW.ObservedNetwork
public import BRW.IndependentCompletions

@[expose] public section

/-! Sampling from §3.1 on a fixed spatial tree with finite bond fibers. The
additional coordinates are independent of the tree once its geometry is fixed.
The first measure below is the reference law before revealing true pairs. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb
open scoped ENNReal Classical

namespace BRW

variable {d : ℕ} (T : Set (List ℕ)) (S : List ℕ → Site d)

def treeBondLaw (b : Sym2 (Site d)) (hf : (bondTerminals T S b).Finite) :
    Measure (Finset (LeftTerminal T S b × RightTerminal T S b)) := by
  let := leftTerminalFintype T S b hf
  let := rightTerminalFintype T S b hf
  exact Shearer.bondLaw _ _

theorem treeBondLaw_contains (b : Sym2 (Site d)) (hf : (bondTerminals T S b).Finite)
    (m : Finset (LeftTerminal T S b × RightTerminal T S b)) (hm : Shearer.IsMatching m)
    (hN : 2 ≤ bondTerminalNumber T S b) :
    treeBondLaw T S b hf {s | m ⊆ s} =
      (4 * (bondTerminalNumber T S b : ℝ≥0∞))⁻¹ ^ m.card := by
  let := leftTerminalFintype T S b hf
  let := rightTerminalFintype T S b hf
  rw [← card_bondSides T S b hf] at hN ⊢
  exact Shearer.bondLaw_contains m hm hN

variable (hf : ∀ b, (bondTerminals T S b).Finite)

def treeTruePairs : BondDraw T S := by
  let : ∀ b, Fintype (LeftTerminal T S b) := fun b ↦ leftTerminalFintype T S b (hf b)
  let : ∀ b, Fintype (RightTerminal T S b) := fun b ↦ rightTerminalFintype T S b (hf b)
  exact fun b ↦ bondTruePairs T S b

theorem treeTruePairs_matching (b : Sym2 (Site d)) :
    Shearer.IsMatching (treeTruePairs T S hf b) := by
  let : ∀ b, Fintype (LeftTerminal T S b) := fun b ↦ leftTerminalFintype T S b (hf b)
  let : ∀ b, Fintype (RightTerminal T S b) := fun b ↦ rightTerminalFintype T S b (hf b)
  exact ⟨bondTruePairs_fst_injOn T S b, bondTruePairs_snd_injOn T S b⟩

def treeCompletionLaw : Measure (BondDraw T S) := by
  let : ∀ b, Fintype (LeftTerminal T S b) := fun b ↦ leftTerminalFintype T S b (hf b)
  let : ∀ b, Fintype (RightTerminal T S b) := fun b ↦ rightTerminalFintype T S b (hf b)
  exact Shearer.independentCompletions (treeTruePairs T S hf)

instance : IsProbabilityMeasure (treeCompletionLaw T S hf) := by
  let : ∀ b, Fintype (LeftTerminal T S b) := fun b ↦ leftTerminalFintype T S b (hf b)
  let : ∀ b, Fintype (RightTerminal T S b) := fun b ↦ rightTerminalFintype T S b (hf b)
  exact Shearer.independentCompletions_probability _ (treeTruePairs_matching T S hf)

theorem treeCompletion_indep :
    iIndepFun (fun b (M : BondDraw T S) ↦ M b) (treeCompletionLaw T S hf) := by
  let : ∀ b, Fintype (LeftTerminal T S b) := fun b ↦ leftTerminalFintype T S b (hf b)
  let : ∀ b, Fintype (RightTerminal T S b) := fun b ↦ rightTerminalFintype T S b (hf b)
  exact Shearer.independentCompletions_indep _ (treeTruePairs_matching T S hf)

theorem treeCompletion_good :
    ∀ᵐ M ∂treeCompletionLaw T S hf, ∀ b,
      Shearer.IsMatching (M b) ∧ treeTruePairs T S hf b ⊆ M b := by
  let : ∀ b, Fintype (LeftTerminal T S b) := fun b ↦ leftTerminalFintype T S b (hf b)
  let : ∀ b, Fintype (RightTerminal T S b) := fun b ↦ rightTerminalFintype T S b (hf b)
  exact Shearer.independentCompletions_good _ (treeTruePairs_matching T S hf)

/-- The fixed-tree auxiliary law, including names for the isolated root. -/
def treeRandomization : Measure (TreeNames T × BondDraw T S) :=
  (nameLaw (Star T ⊕ Terminal T)).prod (treeCompletionLaw T S hf)

instance : IsProbabilityMeasure (treeRandomization T S hf) := by
  unfold treeRandomization
  infer_instance

theorem treeRandomization_good :
    ∀ᵐ z ∂treeRandomization T S hf, Function.Injective z.1 ∧
      ∀ b, Shearer.IsMatching (z.2 b) ∧ treeTruePairs T S hf b ⊆ z.2 b := by
  apply Filter.Eventually.and
  · exact Measure.quasiMeasurePreserving_fst.ae (names_injective_ae _)
  · exact Measure.quasiMeasurePreserving_snd.ae (treeCompletion_good T S hf)

/-- All observed bonds satisfy (pairmass) on one event of probability one. -/
theorem treeRandomization_mass_le (hr : [] ∈ T) :
    ∀ᵐ z ∂treeRandomization T S hf, ∀ b,
      ∑ e ∈ observedEdgesOn S z.1 z.2 b, (observeDraw S hr z.1 z.2).conductance e ≤
        2 * (bondTerminalNumber T S b)^2 := by
  filter_upwards [treeRandomization_good T S hf] with z hz b
  exact observeDraw_mass_le S hr _ hz.1 _ b (hf b) (hz.2 b).1.1 (hz.2 b).1.2

end BRW
