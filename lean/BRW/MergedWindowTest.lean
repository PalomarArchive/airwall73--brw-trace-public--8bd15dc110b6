module

public import BRW.MergedLocalCuts
public import BRW.CutVisitExchange

@[expose] public section

/-! Tests in the finite windows used in §§4.4 and 5.3. The bound only
needs to hold on the support of the cutting experiment, where the deleted
edge gives at least one unit of conductance. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Cut BRW.Merged.Star
variable [ambientStar : StarDimension]

structure WindowTest (Q : Region) (t : ℝ) (C : ℝ≥0∞) (Φ : TestInput → ℝ≥0∞) : Prop where
  ht : 0 ≤ t
  box : latticeCube 0 t ⊆ Q
  finite : C ≠ ⊤
  measurable : measurableTest Φ
  off : ∀ D A e, beyond D A t → Φ ⟨D,A,e⟩ = 0
  same : ∀ D E A e, Agree Q D E → (∀ s, beyond D A s ↔ beyond E A s) →
    Compare D E A → Φ ⟨D,A,e⟩ = Φ ⟨E,A,e⟩
  bound : ∀ D A e, 1 ≤ cutConductance D A → Φ ⟨D,A,e⟩ ≤ C

variable {Q : Region} {t : ℝ} {C : ℝ≥0∞} {Φ : TestInput → ℝ≥0∞}

theorem WindowTest.average (h : WindowTest Q t C Φ) : WindowTest Q t C (averageTest Φ) := by
  refine ⟨h.ht,h.box,h.finite,measurableTest_average h.measurable,?_,?_,?_⟩
  · intro D A e he
    simp [averageTest,crossingSum,fun f ↦ h.off D A f he]
  · intro D E A e ha hr hc
    have he := hc.sum Φ (fun f _ ↦ h.same D E A f ha hr hc)
    simp only [averageTest,hc.kappa,he,h.same D E A e ha hr hc]
  · intro D A e hk
    simp only [averageTest]
    split
    · exact h.bound D A e hk
    · rename_i hn
      have hu : crossingSum Φ D A ≤ cutConductance D A * C := by
        rw [crossingSum,cutConductance,← ENNReal.tsum_mul_right]
        exact ENNReal.tsum_le_tsum fun f ↦ mul_le_mul_right (h.bound D A f.val hk) _
      exact (mul_le_mul_right hu _).trans_eq
        (ENNReal.inv_mul_cancel_left (fun hz ↦ hn (.inl hz)) (fun hz ↦ hn (.inr hz)))

end BRW.Merged.Ports
