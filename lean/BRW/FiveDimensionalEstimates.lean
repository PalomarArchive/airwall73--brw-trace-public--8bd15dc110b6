module

public import BRW.ObservedNetwork
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! The deterministic estimates in the proof of `thm:transience`.  The
index `n` ranges over a countable sequence of positive killing rates.
All bounds on nonnegative sums use finite partial sums, including for an
observed candidate set with arbitrarily many parallel edges. -/

noncomputable section

open LatticeProb Filter
open scoped BigOperators Topology Classical

namespace BRW.Five

abbrev Bond := Sym2 (Site 5)
abbrev Candidate (D : Observations 5) := {e // e ∈ D.pairs}

def project {D : Observations 5} (e : Candidate D) : Bond := e.val.1.bond
def conductance (D : Observations 5) (e : Candidate D) : ℝ := D.conductance e.val
def terminals (D : Observations 5) (b : Bond) : ℝ := (D.terminalsOn b).ncard
def drop (h : Site 5 → ℝ) (b : Bond) : ℝ := h (bondEnds b).1 - h (bondEnds b).2
def rho (b : Bond) : ℝ := min (dist (bondEnds b).1 0) (dist (bondEnds b).2 0)
def weight (b : Bond) : ℝ := (1 + rho b) ^ ((19 : ℝ) / 20)

/-- Shell zero includes the origin. For positive integer radii the index
is the unique k with 2^k ≤ |b⁻| < 2^(k+1). -/
def shellIndex (b : Bond) : ℕ := Nat.log 2 ⌊dist (bondEnds b).1 0⌋₊

/-- Positive conductances and the nearest-neighbor geometry of the projection. -/
def CandidateGeometry (D : Observations 5) : Prop :=
  ∀ e : Candidate D, 0 < conductance D e ∧
    dist (bondEnds (project e)).1 (bondEnds (project e)).2 ≤ 1

/-- Equation (pairmass) in finite-subset form. -/
def PairMass (D : Observations 5) : Prop :=
  ∀ (b : Bond) (F : Finset (Candidate D)), (∀ e ∈ F, project e = b) →
    ∑ e ∈ F, conductance D e ≤ 2 * terminals D b ^ 2

/-- Lemma `lem:weighted5` at a fixed observation. A finite bound for all
finite partial sums is the meaning of finiteness of a nonnegative series. -/
def WeightedCurrent (D : Observations 5) (J : Candidate D → ℝ) : Prop :=
  ∃ W : ℝ, 0 < W ∧ ∀ F : Finset (Candidate D),
    ∑ e ∈ F, weight (project e) * J e ^ 2 / conductance D e ≤ W

/-- Lemma `lem:telescope`, for each voltage in the chosen sequence.
Unconditional real summation over the edges also specifies convergence. -/
def Telescope (D : Observations 5) (J : Candidate D → ℝ) (h : ℕ → Site 5 → ℝ) : Prop :=
  ∀ n, HasSum (fun e : Candidate D ↦ J e * drop (h n) (project e)) 1

/-- Lemma `lem:shell`, with the finitely many inner shells absorbed by
Step 4 of Theorem 4.11. The factor 1+k³ covers the central shell, and
(log 2)³ is absorbed in C. Only bonds carrying a candidate enter. -/
def ShellEnergy (D : Observations 5) (h : ℕ → Site 5 → ℝ) (E : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (s : Finset Bond),
    (∀ b ∈ s, b ∈ Set.range (@project D) ∧ shellIndex b = k) →
    ∑ b ∈ s, terminals D b ^ 2 * drop (h n) b ^ 2 ≤
      C * (((2 : ℝ) ^ ((9 : ℝ) / 10)) ^ k * ((k : ℝ) ^ 3 + 1)) * E n

private def growth (k : ℕ) : ℝ := ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ k
private def decay : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 20)
private def coeff (k : ℕ) : ℝ := ((k : ℝ) ^ 3 + 1) * decay ^ k

private theorem growth_pos (k : ℕ) : 0 < growth k := by unfold growth; positivity

private theorem growth_le_weight (b : Bond)
    (hstep : dist (bondEnds b).1 (bondEnds b).2 ≤ 1) :
    growth (shellIndex b) ≤ weight b := by
  have hρ : 0 ≤ rho b := le_min dist_nonneg dist_nonneg
  have hdist : dist (bondEnds b).1 0 ≤ 1 + rho b := by
    unfold rho
    rw [add_min]
    exact le_min (le_add_of_nonneg_left zero_le_one)
      ((dist_triangle (bondEnds b).1 (bondEnds b).2 (0 : Site 5)).trans
        (add_le_add hstep (le_refl (dist (bondEnds b).2 0))))
  have hpow : (2 : ℝ) ^ shellIndex b ≤ 1 + rho b := by
    by_cases hz : ⌊dist (bondEnds b).1 0⌋₊ = 0
    · rw [shellIndex, hz, Nat.log_zero_right, pow_zero]
      exact le_add_of_nonneg_right hρ
    · have hb : (2 : ℕ) ^ shellIndex b ≤ ⌊dist (bondEnds b).1 0⌋₊ :=
        Nat.pow_log_le_self 2 hz
      exact (show (2 : ℝ) ^ shellIndex b ≤ (⌊dist (bondEnds b).1 0⌋₊ : ℝ) by
        exact_mod_cast hb).trans ((Nat.floor_le dist_nonneg).trans hdist)
  unfold growth weight
  rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)), mul_comm _ (shellIndex b : ℝ),
    Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ))]
  exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)

private theorem coeff_nonneg (k : ℕ) : 0 ≤ coeff k := by unfold coeff decay; positivity

private theorem coeff_summable : Summable coeff := by
  have hd : ‖decay‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < decay by unfold decay; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  unfold coeff
  simpa only [add_mul, one_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 3 hd).add (summable_geometric_of_norm_lt_one hd)

private theorem quotient_eq_coeff (k : ℕ) :
    (((2 : ℝ) ^ ((9 : ℝ) / 10)) ^ k * ((k : ℝ) ^ 3 + 1)) / growth k = coeff k := by
  have hr : (2 : ℝ) ^ ((9 : ℝ) / 10) / (2 : ℝ) ^ ((19 : ℝ) / 20) = decay := by
    rw [← Real.rpow_sub (by norm_num : 0 < (2 : ℝ))]
    unfold decay
    norm_num
  unfold growth coeff
  rw [mul_comm _ ((k : ℝ) ^ 3 + 1), mul_div_assoc, ← div_pow, hr]

private theorem sum_by_image {α β : Type*} [DecidableEq β]
    (F : Finset α) (p : α → β) (f : α → ℝ) :
    ∑ e ∈ F, f e = ∑ b ∈ F.image p, ∑ e ∈ F with p e = b, f e :=
  (Finset.sum_fiberwise_of_maps_to (fun _ ↦ Finset.mem_image_of_mem p) f).symm

private theorem pairmass_group (D : Observations 5) (hm : PairMass D)
    (F : Finset (Candidate D)) (a : Bond → ℝ) (ha : ∀ b, 0 ≤ a b) :
    ∑ e ∈ F, conductance D e * a (project e) ≤
      ∑ b ∈ F.image project, 2 * terminals D b ^ 2 * a b := by
  rw [sum_by_image F project]
  apply Finset.sum_le_sum
  intro b hb
  let G := F.filter (fun e ↦ project e = b)
  have hG : ∀ e ∈ G, project e = b := fun _ he ↦ (Finset.mem_filter.mp he).2
  calc
    _ = ∑ e ∈ G, conductance D e * a b := by
      exact Finset.sum_congr rfl fun e he ↦ by rw [hG e he]
    _ = (∑ e ∈ G, conductance D e) * a b := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm b G hG) (ha b)

set_option maxHeartbeats 800000 in
private theorem voltage_bound (D : Observations 5) (hm : PairMass D)
    (h : ℕ → Site 5 → ℝ) (E : ℕ → ℝ) (hn : ∀ n, 0 ≤ E n) (hs : ShellEnergy D h E) :
    ∃ B : ℝ, 0 < B ∧ ∀ n (F : Finset (Candidate D)),
      ∑ e ∈ F, conductance D e * (drop (h n) (project e) ^ 2 / growth (shellIndex (project e)))
        ≤ B * E n := by
  obtain ⟨C, hC, hbound⟩ := hs
  have hts : 0 ≤ ∑' k, coeff k := tsum_nonneg coeff_nonneg
  refine ⟨(∑' k, coeff k) * (2 * C) + 1, by positivity, ?_⟩
  intro n F
  let s := F.image project
  let f (b : Bond) := 2 * terminals D b ^ 2 * (drop (h n) b ^ 2 / growth (shellIndex b))
  have hpart (k : ℕ) :
      ∑ b ∈ s with shellIndex b = k, f b ≤ coeff k * (2 * C * E n) := by
    let t := s.filter (fun b ↦ shellIndex b = k)
    have ht (b) (hb : b ∈ t) : b ∈ Set.range (@project D) ∧ shellIndex b = k := by
      obtain ⟨hmem, hk⟩ := Finset.mem_filter.mp hb
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp hmem
      exact ⟨⟨e, he⟩, hk⟩
    calc
      _ = ∑ b ∈ t, (2 / growth k) * (terminals D b ^ 2 * drop (h n) b ^ 2) := by
        apply Finset.sum_congr rfl
        intro b hb
        dsimp only [f]
        rw [(ht b hb).2]
        ring
      _ = (2 / growth k) * ∑ b ∈ t, terminals D b ^ 2 * drop (h n) b ^ 2 :=
        (Finset.mul_sum ..).symm
      _ ≤ _ := calc
        _ ≤ (2 / growth k) *
            (C * (((2 : ℝ) ^ ((9 : ℝ) / 10)) ^ k * ((k : ℝ) ^ 3 + 1)) * E n) :=
          mul_le_mul_of_nonneg_left (hbound n k t ht) (div_nonneg (by norm_num) (growth_pos k).le)
        _ = _ := by rw [← quotient_eq_coeff]; ring
  calc
    _ ≤ ∑ b ∈ s, f b := pairmass_group D hm F _
      (fun b ↦ div_nonneg (sq_nonneg _) (growth_pos _).le)
    _ = _ := sum_by_image s shellIndex f
    _ ≤ ∑ k ∈ s.image shellIndex, coeff k * (2 * C * E n) :=
      Finset.sum_le_sum fun k _ ↦ hpart k
    _ = (∑ k ∈ s.image shellIndex, coeff k) * (2 * C * E n) := (Finset.sum_mul ..).symm
    _ ≤ (∑' k, coeff k) * (2 * C * E n) :=
      mul_le_mul_of_nonneg_right (coeff_summable.sum_le_tsum _ (fun k _ ↦ coeff_nonneg k))
        (mul_nonneg (by positivity) (hn n))
    _ ≤ _ := by nlinarith [hn n]

/-- Theorem 4.11, Steps 1--5: a single positive energy lower bound works
for every killing parameter in the countable sequence. -/
theorem energy_lower_bound (D : Observations 5) (J : Candidate D → ℝ)
    (h : ℕ → Site 5 → ℝ) (E : ℕ → ℝ) (hn : ∀ n, 0 ≤ E n)
    (hgeo : CandidateGeometry D) (hmass : PairMass D)
    (hw : WeightedCurrent D J) (ht : Telescope D J h) (hs : ShellEnergy D h E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ E n := by
  obtain ⟨W, hW, hw⟩ := hw
  obtain ⟨B, hB, hb⟩ := voltage_bound D hmass h E hn hs
  refine ⟨1 / (W * B), by positivity, ?_⟩
  intro n
  let j (e : Candidate D) := growth (shellIndex (project e)) * J e ^ 2 / conductance D e
  let v (e : Candidate D) := conductance D e *
    (drop (h n) (project e) ^ 2 / growth (shellIndex (project e)))
  have hj (e : Candidate D) : 0 ≤ j e :=
    div_nonneg (mul_nonneg (growth_pos _).le (sq_nonneg _)) (hgeo e).1.le
  have hv (e : Candidate D) : 0 ≤ v e :=
    mul_nonneg (hgeo e).1.le (div_nonneg (sq_nonneg _) (growth_pos _).le)
  have hjW (F : Finset (Candidate D)) : ∑ e ∈ F, j e ≤ W := by
    apply le_trans _ (hw F)
    apply Finset.sum_le_sum
    intro e _
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (growth_le_weight _ (hgeo e).2) (sq_nonneg _)) (hgeo e).1.le
  have hsq (F : Finset (Candidate D)) :
      (∑ e ∈ F, J e * drop (h n) (project e)) ^ 2 ≤ W * (B * E n) := by
    have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun e _ ↦ hj e) (fun e _ ↦ hv e)
      (r := fun e ↦ J e * drop (h n) (project e)) (fun e _ ↦ by
        apply le_of_eq
        dsimp only [j, v]
        field_simp [(hgeo e).1.ne', (growth_pos _).ne'])
    exact hc.trans (mul_le_mul (hjW F) (hb n F) (Finset.sum_nonneg fun e _ ↦ hv e) hW.le)
  have hlim : Tendsto (fun F : Finset (Candidate D) ↦ ∑ e ∈ F, J e * drop (h n) (project e))
      atTop (𝓝 1) := ht n
  have hone : (1 : ℝ) ^ 2 ≤ W * (B * E n) := le_of_tendsto' (hlim.pow 2) hsq
  apply (div_le_iff₀ (mul_pos hW hB)).2
  nlinarith

end BRW.Five
