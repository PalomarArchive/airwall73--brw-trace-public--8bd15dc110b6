module

public import BRW.MergedIntensity
public import BRW.MergedNamedBall

@[expose] public section

/-! The positive coefficients in the conditional segment of §8.1.
The possible sides can be indexed in the original graph even though
posterior samples can have different colony types. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2 ≤ d} {Z : MarkedInput d}
  {p : CriticalOffspring} (r : Regular p hd Z)

theorem Regular.alpha_eq {t : ℕ} {A : Finset (Colon Z.1)} (hA : A ∈ r.candidates t) :
    alpha hd Z (posterior p hd Z) A =
      (posterior p hd Z).real {W | ∃ n ∈ retained hd W t, namedSide Z A = rayRootNames W n} := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [r.fibre] with W hW
  exact propext ⟨r.recover_time hW.1 hA,fun ⟨n,hn,he⟩ ↦ ⟨n,hn.1,he.symm⟩⟩

theorem Regular.positive_side {t : ℕ} {A : Finset (Colon Z.1)} (hA : A ∈ r.candidates t)
    (hp : 0 < alpha hd Z (posterior p hd Z) A) :
    (∀ C ∈ A, (gammaNet Z.1 r.localFinite).Inside A (gammaRoot Z.1) C) ∧
    A ⊆ (gammaNet Z.1 r.localFinite).graphBall (gammaRoot Z.1) t ∧
    Uncrossed (sampledObservation hd Z) (namedSide Z A) := by
  have hm : posterior p hd Z (occurs hd (namedSide Z A)) ≠ 0 :=
    fun hz ↦ hp.ne' (by rw [alpha,Measure.real,hz,ENNReal.toReal_zero])
  obtain ⟨W,⟨n,_,he⟩,_,hw⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae r.fibre)
  exact ⟨r.side_connected hw he.symm, r.side_in_ball hw hA he.symm,(r.conditions hA).2.2.1⟩

end BRW.Merged
