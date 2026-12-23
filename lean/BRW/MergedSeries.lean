module

public import BRW.MergedSuccessEvent
public import BRW.MergedBoundary
public import BRW.MergedDivergence

@[expose] public section

/-! Dec23 (8.1) on exactly the law and the physical boundaries used for
the exchange in Proposition 7.3. All radii and cutoffs are removed. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified Simplified.Dimer Recurrence
variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 2 ≤ d) (k : ℕ)

def trialMass (p : CriticalOffspring) (d : ℕ) [NeZero d] (k : ℕ) :=
  patternMass p d k * successBound p d k ^ 2

theorem success_inter_probability (F : Finset ℕ) :
    markedInputLaw p hd (⋂ m ∈ F, successful p hd k m) = (trialMass p d k)^F.card := by
  let A := {ω | ∀ m ∈ F, pattern hd k m ω}
  let E := ⋂ m ∈ F, successful p hd k m
  let b := (successBound p d k) ^ Fintype.card (F × Bool)
  have hE : MeasurableSet E :=
    MeasurableSet.biInter F.countable_toSet fun m _ ↦ measurable_successful p hd k m
  have he (ω : SpatialSample d) :
      auxLaw p hd (Prod.mk ω ⁻¹' E) = A.indicator (fun _ ↦ b) ω := by
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      let u := fun q : F × Bool ↦ spine ω.1 (blockLevel q.1.val q.2)
      have hu := trial_words_injective F ω.1
      have hh : Prod.mk ω ⁻¹' E =
          {B : Auxiliary d | ∀ i, trialAt p hd k (u i) (ω,B)} := by
        ext B
        simp only [Set.mem_preimage,E,Set.mem_iInter,Set.mem_ofPred_eq]
        exact ⟨fun e i ↦ (e i.1.val i.1.property).2 i.2,
          fun e m hm ↦ ⟨h m hm,fun r ↦ e (⟨m,hm⟩,r)⟩⟩
      rw [hh]
      exact conditional_trials p hd k ω u hu (fun i ↦ pattern_mass_lower hd p
        (h i.1.val i.1.property) i.2)
    · have hem : Prod.mk ω ⁻¹' E = (∅ : Set (Auxiliary d)) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro B hB
        apply h
        exact fun m hm ↦ (Set.mem_iInter₂.mp (show (ω,B) ∈ E from hB) m hm).1
      rw [hem,measure_empty,Set.indicator_of_notMem h]
  change ((spatialLaw p d).prod (auxLaw p hd)) E = _
  obtain ⟨hma,ha⟩ := pattern_probability p hd k F
  rw [Measure.prod_apply hE]
  refine (lintegral_congr he).trans ?_
  rw [lintegral_indicator_const hma, ha, trialMass, mul_pow, ← pow_mul]
  have hc : Fintype.card (F × Bool) = 2*F.card := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.mul_comm]
  unfold b
  rw [hc,mul_comm]

theorem success_probability (m : ℕ) :
    markedInputLaw p hd (successful p hd k m) = trialMass p d k := by
  simpa using success_inter_probability p hd k {m}

theorem success_independent :
    iIndepSet (successful p hd k) (markedInputLaw p hd) := by
  apply (iIndepSet_iff_meas_biInter (measurable_successful p hd k)).mpr
  intro F
  simp [success_inter_probability,success_probability]

theorem trials (hk : 2 ≤ k) (hp : 0 < p.μ k) :
    SuccessfulBlocks (markedInputLaw p hd) (successful p hd k) := by
  have hm := measurable_successful p hd k
  have hi := success_independent p hd k
  refine ⟨hm, fun _ _ hij ↦ (hi.iIndepFun_indicator (β := ℝ)).indepFun hij, ?_, ?_⟩
  · intro i
    have h := hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := markedInputLaw p hd)
      (hm i).nullMeasurableSet
    have h₀ := hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := markedInputLaw p hd)
      (hm 0).nullMeasurableSet
    refine ⟨h.aemeasurable,h₀.aemeasurable,?_⟩
    simp only [h.map_eq,h₀.map_eq,Measure.real,success_probability]
  · have hk' : 0 < (k : ℝ≥0∞) := by exact_mod_cast (show 0 < k by omega)
    have hstep : 0 < (((2*d : ℕ) : ℝ≥0∞)⁻¹) := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    rw [success_probability,trialMass,patternMass]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.mul_pos_iff.mpr
      ⟨ENNReal.pow_pos (ENNReal.mul_pos_iff.mpr ⟨hk',hp⟩) _,ENNReal.pow_pos hstep _⟩,
      ENNReal.pow_pos (successBound_pos p k) _⟩

theorem successful_edge (Z : MarkedInput d) {n : ℕ} (hn : Z ∈ successes (successful p hd k) n) :
    freeRayStep hd Z n := by
  by_cases h : n % 3 = 1
  · rw [successes,ite_eq_left h] at hn
    have hf := successful_free p hd k hn
    rwa [show 3*(n/3)+1 = n by omega] at hf
  · simp [successes,h] at hn

def boundaryCost (Z : MarkedInput d) (n : ℕ) :=
  if freeRayStep hd Z n then ((rayBoundary hd Z n).ncard : ℝ≥0∞)⁻¹ else 0

theorem free_boundary_diverges (h6 : 6 ≤ d) :
    ∀ᵐ Z ∂markedInputLaw p hd, ∑' n, boundaryCost hd Z n = ⊤ := by
  obtain ⟨j,hj,hp⟩ := Colonies.exists_bud_offspring_count p
  have hf : MeasurePreserving Prod.fst (markedInputLaw p hd) (spatialLaw p d) :=
    measurePreserving_fst (ν := auxLaw p hd)
  have hcost := contact_costs_diverge h6 p hf (trials p hd j hj hp)
  filter_upwards [hcost,boundary_le_contacts_ae p (show 4 < d by omega)] with Z hZ h
  refine top_unique (hZ.ge.trans (ENNReal.tsum_le_tsum fun n ↦ ?_))
  by_cases hn : Z ∈ successes (successful p hd j) n
  · have hfree := successful_edge p hd j Z hn
    rw [cost,Set.indicator_of_mem hn,boundaryCost,ite_eq_left hfree]
    exact ENNReal.inv_le_inv.mpr (h n hfree.1)
  · rw [cost,Set.indicator_of_notMem hn]
    exact zero_le

end BRW.Merged
