module

public import BRW.SimplifiedDimerEndpointProbability
import all BRW.ProofGluingReconstruction

@[expose] public section

/-! Dec23 (7.5). A nonzero endpoint is sufficient for the particle
depth gate, even if the entrance and the slot belong to the same
colony. A path between different colonies is not needed here. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical ENNReal
namespace BRW.Merged.Ports
open Simplified Simplified.Dimer
open private directionVector_injective from BRW.ProofGluingReconstruction
variable {d : ℕ} [NeZero d] {hd : 2 ≤ d} {z : Site d}

theorem eligible (S : BranchShape d) (hc : S.compatible hd) (a : S.Assignment hd)
    (v : S.Gaps) (δ : Dir d) (hz : z ≠ 0) (ht : S.startsAt hd 0)
    (hb : S.gapBond hd (0,0) v = (z,z+dirVec δ)) (X : Ord.Sample d) (h : X ∈ S.realEvent hd a) :
    let w := S.gapKey hd a v
    2 ≤ w.length ∧ w ∈ ordinaryTree X.1 ∧ X.2 w = δ ∧ position 0 X.2 w.dropLast = z := by
  let w := S.gapKey hd a v
  have he := S.read_gapBond hd hc a v (0,0) ht X h
  change S.gapBond hd (0,0) v = if w = [] then _ else _ at he
  rw [hb] at he
  have hn : w ≠ [] := by
    intro hw
    rw [ite_eq_left hw] at he
    exact hz (congrArg Prod.fst he)
  rw [ite_eq_right hn] at he
  obtain ⟨hp,hq⟩ := Prod.mk.inj he
  have hl : 2 ≤ w.length := by
    by_contra! hlt
    have hw : w.dropLast = [] := List.length_eq_zero_iff.mp (by rw [List.length_dropLast]; omega)
    rw [hw] at hp
    exact hz (by simpa using hp)
  have endpos : position 0 X.2 w = z+dirVec (X.2 w) := by
    have hw := List.dropLast_append_getLast hn
    calc
      _ = position 0 X.2 (w.dropLast++[w.getLast hn]) := congrArg _ hw.symm
      _ = _ := by rw [position_child,hw,hp.symm]
  exact ⟨hl,(S.domain hd a X h).2.1 v,
    directionVector_injective (add_left_cancel (hq.trans endpos)).symm,hp.symm⟩

theorem assigned (p : CriticalOffspring) (S : BranchShape d) (hc : S.compatible hd)
    (v : S.Gaps) (hu : ∀ i, i = v) (δ : Dir d) (hz : z ≠ 0) (ht : S.startsAt hd 0)
    (hb : S.gapBond hd (0,0) v = (z,z+dirVec δ)) (a : S.Assignment hd) :
    (∫⁻ R, S.endpointOccurrence p hd a v δ R ∂endpointMeasure p z) =
      2*(d:ℝ≥0∞) * ∫⁻ X, S.occurrence p hd a X ∂Ord.law p d := by
  rw [S.endpointOccurrence_integral p hd a v hu δ z]
  apply congrArg (2*(d:ℝ≥0∞)*·)
  apply lintegral_congr
  intro X
  by_cases h : X ∈ S.realEvent hd a
  · exact ite_eq_left (eligible S hc a v δ hz ht hb X h)
  · rw [S.occurrence_eq_indicator,Set.indicator_of_notMem h]
    simp

end BRW.Merged.Ports
