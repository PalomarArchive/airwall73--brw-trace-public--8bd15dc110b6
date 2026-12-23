module

public import BRW.MergedWindowTest
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! Measurability of the closed radius cutoff in every dimension.
The countable records may contain duplicates and vacant entries. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Cut BRW.Merged.Star
open BRW.Cut (listed)
open private measurableSet_allListed measurable_terminalStar measurable_toward measurableSet_listed
  from BRW.ProofOutsideEstimate
attribute [local instance] Cut.outsideTerminalMeasurable Cut.outsideTerminalInhabited
  Cut.outsideNameInhabited Cut.outsideTerminalMeasurableEq Cut.outsideProductMeasurableEq
variable [ambientStar : StarDimension]

def cap (t : ℝ) (Φ : TestInput → ℝ≥0∞) (u : TestInput) :=
  if beyond u.observations u.rootSide t then 0 else Φ u

theorem measurable_out (t : ℝ) :
    MeasurableSet {z : TestCode | beyond (decodeTest z).observations (decodeTest z).rootSide t} := by
  let a (z : TestCode) := z.2.2.2.2.1
  have ha : Measurable a := by unfold a; fun_prop
  have hd : Measurable (fun x : Site starDim ↦ dist x 0) := measurable_of_countable _
  have hs := measurableSet_allListed (a := fun z : TestCode ↦ z.1) measurable_fst
    (P := fun z v ↦ ¬ (v.1 ∈ listed (a z) ∧ t < dist v.2 0))
    (((measurableSet_listed (ha.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt measurable_const (hd.comp (measurable_snd.comp measurable_snd)))).compl)
  have ht := measurableSet_allListed (a := fun z : TestCode ↦ z.2.1) (by fun_prop)
    (P := fun z u ↦ ¬ (u.carrier ∈ listed (a z) ∧ (t < dist u.site 0 ∨ t < dist u.toward 0)))
    (((measurableSet_listed (ha.comp measurable_fst)
      (measurable_fst.comp (measurable_terminalStar.comp measurable_snd))).inter
      ((measurableSet_lt measurable_const
        (hd.comp (measurable_snd.comp (measurable_terminalStar.comp measurable_snd)))).union
        (measurableSet_lt measurable_const (hd.comp (measurable_toward.comp measurable_snd))))).compl)
  convert (hs.inter ht).compl using 1
  ext z
  simp only [Set.mem_compl_iff,Set.mem_inter_iff,Set.mem_ofPred_eq,beyond]
  apply not_iff_not.mp
  rw [not_not,not_or]
  simp only [not_exists,not_and]
  rfl

variable {Q : Region} {t : ℝ} {C : ℝ≥0∞} {Φ : TestInput → ℝ≥0∞}

theorem window_cap (ht : 0 ≤ t) (hQ : latticeCube 0 t ⊆ Q) (hC : C ≠ ⊤)
    (hm : measurableTest Φ) (hb : ∀ u, Φ u ≤ C)
    (hl : ∀ D E A e, Agree Q D E → Φ ⟨D,A,e⟩ = Φ ⟨E,A,e⟩) :
    WindowTest Q t C (cap t Φ) := by
  refine ⟨ht,hQ,hC,Measurable.ite (measurable_out t) measurable_const hm,?_,?_,?_⟩
  · exact fun _ _ _ h ↦ if_pos h
  · intro D E A e h he _
    simp only [cap,he t,hl D E A e h]
  · intro D A e _
    unfold cap
    split
    · exact bot_le
    · exact hb _

end BRW.Merged.Ports
