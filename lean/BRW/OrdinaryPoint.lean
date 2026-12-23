module

public import BRW.OrdinaryStopping
public import BRW.OccupationHeat
public import BRW.ProofOrdinaryRadiusTail
public import BRW.ProofEmptyBondOccupation
public import LatticeProb.Walk.GreenAndPotential.GreenIdentity
public import LatticeProb.Walk.GreenAndPotential.GreenPointwise
public import LatticeProb.Walk.SimpleRandomWalkKernels.LazyGrad
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import all BRW.ProofOrdinaryRadiusTail
import all BRW.ProofEmptyBondOccupation
import all BRW.OrdinaryStopping

@[expose] public section

/-! Ordinary local time and the probability of visiting a site (Lemma 2.3).
We use nonnegative kernels throughout the branching argument. The second
moment is the least potential obtained by increasing the depth cutoff. -/

noncomputable section

open LatticeProb MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical

namespace BRW.Ord

/-! ### Time decomposition and first moment -/

/-- Each walk of length n has n+1 choices of the splitting time. -/
theorem greenPair_eq_time {d : ℕ} [NeZero d] (x y : Site d) :
    (∑' z : Site d, srwGreen x z * srwGreen z y) =
      ∑' n : ℕ, ((n : ℝ≥0∞) + 1) * srwMass n x y := by
  let g (q : ℕ × ℕ) := srwMass (q.1 + q.2) x y
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  simp only [srwGreen, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp only [← ENNReal.tsum_mul_left]
  calc
    _ = ∑' i : ℕ, ∑' j : ℕ, ∑' z : Site d, srwMass i x z * srwMass j z y :=
      tsum_congr fun _ ↦ ENNReal.tsum_comm
    _ = ∑' q : ℕ × ℕ, g q := by
      simp_rw [srwMass_add]
      exact (ENNReal.tsum_prod' (f := g)).symm
    _ = ∑' q : (n : ℕ) × ↥(Finset.HasAntidiagonal.antidiagonal n), g (e q) := (e.tsum_eq g).symm
    _ = ∑' n : ℕ, ∑' q : ↥(Finset.HasAntidiagonal.antidiagonal n), g (e ⟨n, q⟩) :=
      ENNReal.tsum_sigma' _
    _ = _ := by
      refine tsum_congr fun n ↦ ?_
      have hterm (q : ↥(Finset.HasAntidiagonal.antidiagonal n)) :
          g (e ⟨n, q⟩) = srwMass n x y := by
        change srwMass (q.val.1 + q.val.2) x y = _
        rw [Finset.HasAntidiagonal.mem_antidiagonal.mp q.property]
      simp [hterm, tsum_fintype, nsmul_eq_mul]

variable {d : ℕ} [NeZero d]

/-- Expected visits from a single child after its displacement. -/
def pg (z y : Site d) : ℝ≥0∞ := ∑' v : Site d, srwStep z v * srwGreen v y

private theorem green_split (x y : Site d) :
    srwGreen x y = (if x = y then 1 else 0) + pg x y := by
  have hstep (v : Site d) : srwStep x v = srwMass 1 x v := by
    simp [srwMass, ite_mul]
  unfold pg srwGreen
  conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp_rw [hstep, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp_rw [srwMass_add, Nat.one_add]
  rw [srwMass]

private theorem green_real (hd : 3 ≤ d) (x y : Site d) :
    srwGreen x y = ENNReal.ofReal (srwGreenInf d (x-y)) := by
  unfold srwGreen srwGreenInf
  simp_rw [srwMass_eq_srwHeat]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ srwHeat_nonneg n _) (summable_srwHeat hd _)).symm

/-- The path test for generation j reads only its final position. -/
theorem visits_mean (p : CriticalOffspring) (x y : Site d) :
    (∫⁻ t, visits x y t ∂law p d) = srwGreen x y := by
  let F (w : List ℕ) (t : Sample d) : ℝ≥0∞ :=
    if w ∈ ordinaryTree t.1 ∧ position x t.2 w = y then 1 else 0
  have hm (w) : Measurable (F w) :=
    Measurable.ite ((measurable_fst (measurableSet_mem_ordinaryTree w)).inter
      (measurableSet_eq_fun ((measurable_position x w).comp measurable_snd) measurable_const))
      measurable_const measurable_const
  have he (t : Sample d) : visits x y t = ∑' j, ∑' w : Generation j, F w.val t := by
    rw [visits, localTime, ← (Equiv.sigmaFiberEquiv List.length).tsum_eq, ENNReal.tsum_sigma']
    rfl
  simp_rw [he]
  rw [lintegral_tsum fun j ↦ (Measurable.tsum fun w : Generation j ↦ hm w.val).aemeasurable]
  refine tsum_congr fun j ↦ ?_
  let A := {γ : Segment d j | γ (Fin.last j) = y}
  have hA := (Set.to_countable A).measurableSet
  rw [← walkPathLaw_last, ← lintegral_indicator_one hA,
    ← manyToOne p x j _ (measurable_one.indicator hA)]
  refine lintegral_congr fun t ↦ tsum_congr fun w ↦ ?_
  simp only [F, Set.indicator_apply, A, Set.mem_ofPred_eq, linePath_last, Pi.one_apply]
  split_ifs <;> tauto

/-! ### Splitting the ordinary tree at the root

Only the dimension-independent field and address decompositions from the
older proofs are needed here. Each child retains its own incoming direction
at the empty address of its sample. -/

open private zipFields_preserving fieldRootChildren_preserving mem_ordinaryTree_cons
  from BRW.ProofOrdinaryRadiusTail
open BRW.Five (listAtRoot)
open private tsum_root_split from BRW.ProofEmptyBondOccupation

def childSample (t : Sample d) (j : ℕ) : Sample d :=
  (fun w ↦ t.1 (j :: w), fun w ↦ t.2 (j :: w))

abbrev Branches (d : ℕ) := ℕ × (ℕ → Sample d)

def branches (t : Sample d) : Branches d := (t.1 [], childSample t)

def branchLaw (p : CriticalOffspring) (d : ℕ) [NeZero d] : Measure (Branches d) :=
  p.μ.toMeasure.prod (BranchingProcess.fieldMeasure (law p d))

private instance branchProb (p : CriticalOffspring) : IsProbabilityMeasure (branchLaw p d) := by
  unfold branchLaw
  infer_instance

private theorem root_law (p : CriticalOffspring) :
    MeasurePreserving (fun t : Sample d ↦ (t.2 [], branches t))
      (law p d) ((stepLaw d).prod (branchLaw p d)) := by
  let μ := p.μ.toMeasure.prod (stepLaw d)
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℕ (Dir d) (List ℕ)
  have hz : MeasurePreserving E.symm (law p d) (BranchingProcess.fieldMeasure μ) :=
    zipFields_preserving _ _
  have hu := hz.symm E.symm
  have hc : MeasurePreserving (fun X : ℕ → List ℕ → ℕ × Dir d ↦ fun j ↦ E (X j))
      (BranchingProcess.fieldMeasure (BranchingProcess.fieldMeasure μ))
      (BranchingProcess.fieldMeasure (law p d)) := by
    refine ⟨Measurable.of_eval (fun j ↦ E.measurable.comp (measurable_pi_apply j)), ?_⟩
    rw [BranchingProcess.fieldMeasure, Measure.infinitePi_map_pi _ (fun _ ↦ E.measurable)]
    exact congrArg Measure.infinitePi (funext fun _ : ℕ ↦ hu.map_eq)
  exact (measurePreserving_prodAssoc _ _ _).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
      (((MeasurePreserving.id μ).prod hc).comp ((fieldRootChildren_preserving μ).comp hz)))

private theorem branches_law (p : CriticalOffspring) :
    MeasurePreserving branches (law p d) (branchLaw p d) :=
  measurePreserving_snd.comp (root_law p)

private theorem lintegral_with_children (p : CriticalOffspring)
    (F : ℕ → (ℕ → Sample d) → ℝ≥0∞) (hF : ∀ k, Measurable (F k)) :
    (∫⁻ X, F (X.1 []) (childSample X) ∂law p d) =
      ∑' k : ℕ, (∫⁻ t, F k t ∂BranchingProcess.fieldMeasure (law p d)) * p.μ k := by
  let f (q : Branches d) := F q.1 q.2
  have hf : Measurable f := measurable_from_prod_countable_right hF
  change (∫⁻ X, f (branches X) ∂law p d) = _
  rw [(branches_law p).lintegral_comp hf, branchLaw, lintegral_prod _ hf.aemeasurable,
    lintegral_countable']
  simp [f, PMF.toMeasure_apply_singleton]

private theorem lintegral_childSum (p : CriticalOffspring) (H : Sample d → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ X, ∑ j ∈ Finset.range (X.1 []), H (childSample X j) ∂law p d) =
      ∫⁻ X, H X ∂law p d := by
  let F (k : ℕ) (t : ℕ → Sample d) := ∑ j ∈ Finset.range k, H (t j)
  rw [lintegral_with_children p F (fun k ↦
    (Finset.range k).measurable_sum fun j _ ↦ hH.comp (measurable_pi_apply j))]
  have h (k : ℕ) : (∫⁻ t, F k t ∂BranchingProcess.fieldMeasure (law p d)) =
      (k : ℝ≥0∞) * ∫⁻ X, H X ∂law p d := by
    dsimp only [F]
    rw [lintegral_finsetSum (f := fun j (t : ℕ → Sample d) ↦ H (t j))
      _ (fun j _ ↦ hH.comp (measurable_pi_apply j))]
    have he (j : ℕ) :
        (∫⁻ t : ℕ → Sample d, H (t j) ∂BranchingProcess.fieldMeasure (law p d)) =
          ∫⁻ X, H X ∂law p d :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ law p d) j).lintegral_comp hH
    simp_rw [he]
    simp [nsmul_eq_mul]
  simp_rw [h, mul_right_comm (b := (∫⁻ X, H X ∂law p d))]
  rw [ENNReal.tsum_mul_right, p.critical, one_mul]

-- At fixed degree k, the k diagonal pairs use the child second moment.
-- Independence gives the square of the mean on all k(k-1) ordered off-diagonal pairs.
private theorem lintegral_childSum_sq (p : CriticalOffspring) (H : Sample d → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ X, (∑ j ∈ Finset.range (X.1 []), H (childSample X j)) ^ 2 ∂law p d) =
      (∫⁻ X, H X ^ 2 ∂law p d) + p.variance * (∫⁻ X, H X ∂law p d) ^ 2 := by
  let μ := law p d
  let ν := BranchingProcess.fieldMeasure (ι := ℕ) μ
  let a := ∫⁻ X, H X ∂μ
  let b := ∫⁻ X, H X ^ 2 ∂μ
  let Y (i : ℕ) (t : ℕ → Sample d) := H (t i)
  have hY (i : ℕ) : Measurable (Y i) := hH.comp (measurable_pi_apply i)
  let F (k : ℕ) (t : ℕ → Sample d) := (∑ j ∈ Finset.range k, Y j t) ^ 2
  rw [lintegral_with_children p F (fun k ↦
    ((Finset.range k).measurable_sum fun j _ ↦ hY j).pow_const 2)]
  have hp (i j : ℕ) : (∫⁻ t, Y i t * Y j t ∂ν) = if i = j then b else a ^ 2 := by
    have heval (k : ℕ) : MeasurePreserving (fun t : ℕ → Sample d ↦ t k) ν μ :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k
    have hE (k : ℕ) : (∫⁻ t, Y k t ∂ν) = a := (heval k).lintegral_comp hH
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      simpa only [Y, b, pow_two, Pi.mul_apply] using (heval i).lintegral_comp (hH.mul hH)
    · have hind : IndepFun (Y i) (Y j) ν :=
        ((BranchingProcess.coord_iIndepFun (ι := ℕ) μ).indepFun hij).comp hH hH
      rw [ite_eq_right hij]
      simpa only [Pi.mul_apply, hE, pow_two] using
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hY i) (hY j) hind
  have h (k : ℕ) : (∫⁻ t, F k t ∂ν) = (k : ℝ≥0∞) * b +
      (k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) * a ^ 2 := by
    have hF (t : ℕ → Sample d) :
        F k t = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, Y i t * Y j t := by
      dsimp only [F]
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hF]
    rw [lintegral_finsetSum (f := fun i t ↦ ∑ j ∈ Finset.range k, Y i t * Y j t)
      _ (fun i _ ↦ (Finset.range k).measurable_sum fun j _ ↦ (hY i).mul (hY j))]
    simp_rw [lintegral_finsetSum (f := fun j t ↦ Y _ t * Y j t)
      _ (fun j _ ↦ (hY _).mul (hY j)), hp]
    have hinner (i : ℕ) (hi : i ∈ Finset.range k) :
        (∑ j ∈ Finset.range k, if i = j then b else a ^ 2) =
          ((k - 1 : ℕ) : ℝ≥0∞) * a ^ 2 + b := by
      rw [← Finset.sum_erase_add _ _ hi, ite_eq_left rfl]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ ↦ a ^ 2) (fun j hj ↦
        ite_eq_right (Finset.mem_erase.mp hj).1.symm)]
      simp [Finset.card_erase_of_mem hi, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  change (∑' k : ℕ, (∫⁻ t, F k t ∂ν) * p.μ k) = b + p.variance * a ^ 2
  simp_rw [h, add_mul, mul_right_comm (b := b), mul_right_comm (b := a ^ 2)]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, p.critical, one_mul,
    p.tsum_extraChildren]

/-! ### Moments at finite depth -/

def truncVisits (n : ℕ) (x y : Site d) (t : Sample d) : ℝ≥0∞ :=
  localTime {u | u ∈ ordinaryTree t.1 ∧ u.length < n} (position x t.2) y

def arrival (n : ℕ) (x y : Site d) (t : Sample d) : ℝ≥0∞ :=
  truncVisits n (x + dirVec (t.2 [])) y t

def rootVisit (x y : Site d) : ℝ≥0∞ := if x = y then 1 else 0

section Truncation
omit [NeZero d]

private theorem measurable_trunc (n : ℕ) (x y : Site d) :
    Measurable (truncVisits n x y) := by
  unfold truncVisits localTime
  refine Measurable.tsum fun u ↦ ?_
  by_cases h : u.length < n
  · simp only [Set.mem_ofPred_eq, h, and_true]
    exact Measurable.ite ((measurable_fst (measurableSet_mem_ordinaryTree u)).inter
      (measurableSet_eq_fun ((measurable_position x u).comp measurable_snd) measurable_const))
      measurable_const measurable_const
  · simp [h]

private theorem measurable_arrival (n : ℕ) (x y : Site d) :
    Measurable (arrival n x y) := by
  have hr : Measurable (fun t : Sample d ↦ (t.2 [], t)) :=
    ((measurable_pi_apply []).comp (measurable_snd : Measurable (Prod.snd : Sample d → StepField d))).prodMk
      measurable_id
  exact (measurable_from_prod_countable_right (f := fun q : Dir d × Sample d ↦
    truncVisits n (x + dirVec q.1) y q.2)
    (fun a ↦ measurable_trunc n (x + dirVec a) y)).comp hr

private theorem position_cons (x : Site d) (δ : StepField d) (j : ℕ) (w : List ℕ) :
    position x δ (j :: w) = position (x + dirVec (δ [j])) (fun u ↦ δ (j :: u)) w := by
  induction w using List.reverseRecOn with
  | nil =>
    change position x δ ([] ++ [j]) = _
    rw [position_child, position_nil, position_nil]
    rfl
  | append_singleton w k ih =>
    change position x δ ((j :: w) ++ [k]) = _
    rw [position_child, position_child, ih]
    rfl

private theorem trunc_succ (n : ℕ) (x y : Site d) (t : Sample d) :
    truncVisits (n+1) x y t =
      rootVisit x y + ∑ j ∈ Finset.range (t.1 []), arrival n x y (childSample t j) := by
  unfold arrival truncVisits localTime
  rw [← listAtRoot.tsum_eq, tsum_root_split, ENNReal.tsum_prod']
  simp only [show listAtRoot (.inl ()) = [] from rfl,
    show ∀ j w, listAtRoot (.inr (j,w)) = j :: w from fun _ _ ↦ rfl,
    root_mem_ordinaryTree, Set.mem_ofPred_eq, List.length_nil, Nat.zero_lt_succ,
    position_nil, true_and, rootVisit]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (t.1 []))]
  · refine Finset.sum_congr rfl fun j hj ↦ tsum_congr fun w ↦ ?_
    simp only [mem_ordinaryTree_cons, Finset.mem_range.mp hj, true_and, List.length_cons,
      Nat.succ_lt_succ_iff, position_cons, childSample]
    by_cases he : ((w ∈ ordinaryTree fun u ↦ t.1 (j :: u)) ∧ w.length < n) ∧
        position (x + dirVec (t.2 [j])) (fun u ↦ t.2 (j :: u)) w = y <;> simp [he]
  · intro j hj
    simp [mem_ordinaryTree_cons, Finset.mem_range.not.mp hj]

end Truncation

def step (f : Site d → ℝ≥0∞) (x : Site d) : ℝ≥0∞ :=
  ∑' v, srwStep x v * f v

def moment (p : CriticalOffspring) (r n : ℕ) (x y : Site d) : ℝ≥0∞ :=
  ∫⁻ t, truncVisits n x y t ^ r ∂law p d

-- Truncated local time ignores the incoming direction at its root. Reading
-- this direction as a step before the tree gives precisely the kernel P.
private theorem arrival_moment (p : CriticalOffspring) (n r : ℕ) (x y : Site d) :
    (∫⁻ t, arrival n x y t ^ r ∂law p d) = step (fun v ↦ moment p r n v y) x := by
  have hex : ∃ F : Site d → Branches d → ℝ≥0∞, (∀ v, Measurable (F v)) ∧
      ∀ v t, truncVisits n v y t = F v (branches t) := by
    cases n with
    | zero => exact ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, by simp [truncVisits, localTime]⟩
    | succ n =>
      refine ⟨fun v q ↦ rootVisit v y + ∑ j ∈ Finset.range q.1, arrival n v y (q.2 j),
        fun v ↦ ?_, fun v ↦ trunc_succ n v y⟩
      exact measurable_from_prod_countable_right fun k ↦ measurable_const.add
        ((Finset.range k).measurable_sum fun j _ ↦
          (measurable_arrival n v y).comp (measurable_pi_apply j))
  obtain ⟨F, hF, he⟩ := hex
  let G (q : Dir d × Branches d) := F (x + dirVec q.1) q.2 ^ r
  have hG : Measurable G := measurable_from_prod_countable_right fun a ↦
    (hF (x + dirVec a)).pow_const r
  have hf (v : Site d) : (∫⁻ b, F v b ^ r ∂branchLaw p d) = moment p r n v y := by
    rw [← (branches_law p).lintegral_comp ((hF v).pow_const r)]
    exact lintegral_congr fun t ↦ congrArg (· ^ r) (he v t).symm
  let V (a : Dir d) := x + dirVec a
  let M (v : Site d) := moment p r n v y
  calc
    _ = ∫⁻ t, G (t.2 [], branches t) ∂law p d := by
      exact lintegral_congr fun t ↦ congrArg (· ^ r) (he _ t)
    _ = ∫⁻ a, M (V a) ∂stepLaw d := by
      rw [(root_law p).lintegral_comp hG, lintegral_prod _ hG.aemeasurable]
      exact lintegral_congr fun a ↦ hf (V a)
    _ = ∫⁻ v, M v ∂(stepLaw d).map V :=
      (lintegral_map (measurable_of_countable M) (measurable_of_countable V)).symm
    _ = _ := by
      rw [lintegral_countable']
      refine tsum_congr fun v ↦ ?_
      rw [Measure.map_apply (measurable_of_countable V) (measurableSet_singleton v), mul_comm]
      rfl

-- The diagonal, both strict ancestor orders and the ordered split pairs.
def cost (p : CriticalOffspring) (x y : Site d) (a : ℝ≥0∞) : ℝ≥0∞ :=
  rootVisit x y + 2 * rootVisit x y * a + p.variance * a ^ 2

set_option maxHeartbeats 500000 in
private theorem moment_succ (p : CriticalOffspring) (n : ℕ) (w y : Site d) :
    moment p 2 (n+1) w y =
      cost p w y (step (fun v ↦ moment p 1 n v y) w) +
        step (fun v ↦ moment p 2 n v y) w := by
  let H := arrival n w y
  let F (k : ℕ) (t : ℕ → Sample d) := ∑ j ∈ Finset.range k, H (t j)
  let S := (fun q : Branches d ↦ F q.1 q.2) ∘ branches
  have hH : Measurable H := measurable_arrival n w y
  have hS : Measurable S := by
    have hF (k : ℕ) : Measurable (F k) :=
      (Finset.range k).measurable_sum (fun j _ ↦ hH.comp (measurable_pi_apply j))
    have hf : Measurable (fun q : Branches d ↦ F q.1 q.2) :=
      measurable_from_prod_countable_right hF
    exact hf.comp (branches_law p).measurable
  have hl (X : Sample d) : truncVisits (n+1) w y X = rootVisit w y + S X := by
    exact trunc_succ n w y X
  have hr : (rootVisit w y) ^ 2 = rootVisit w y := by unfold rootVisit; split_ifs <;> norm_num
  unfold moment cost
  simp_rw [hl, add_sq, hr]
  rw [lintegral_add_left (f := fun X : Sample d ↦ rootVisit w y + 2 * rootVisit w y * S X)
      (measurable_const.add (measurable_const.mul hS)) (fun X ↦ S X ^ 2),
    lintegral_add_left (f := fun _ : Sample d ↦ rootVisit w y)
      measurable_const (fun X ↦ 2 * rootVisit w y * S X),
    lintegral_const, measure_univ, mul_one, lintegral_const_mul (f := S) _ hS]
  change rootVisit w y + 2 * rootVisit w y *
      (∫⁻ X, ∑ j ∈ Finset.range (X.1 []), H (childSample X j) ∂law p d) +
      (∫⁻ X, (∑ j ∈ Finset.range (X.1 []), H (childSample X j)) ^ 2 ∂law p d) = _
  rw [lintegral_childSum _ _ hH, lintegral_childSum_sq _ _ hH]
  dsimp only [H]
  rw [arrival_moment p n 2 w y]
  have h₁ := arrival_moment p n 1 w y
  simp only [moment, pow_one] at h₁ ⊢
  rw [h₁]
  ac_rfl

/-! ### Removing the depth cutoff -/

private theorem tsum_sup {ι : Type*} [Countable ι] (F : ℕ → ι → ℝ≥0∞) (h : Monotone F) :
    (∑' i, ⨆ n, F n i) = ⨆ n, ∑' i, F n i := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  simp_rw [← lintegral_count]
  exact lintegral_iSup (fun n ↦ measurable_of_countable (F n)) h

omit [NeZero d] in
private theorem trunc_mono (x y : Site d) : Monotone (fun n ↦ truncVisits n x y) := by
  intro n m h t
  unfold truncVisits localTime
  refine ENNReal.tsum_le_tsum fun w ↦ ?_
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> first | exact le_rfl | exact bot_le | grind

omit [NeZero d] in
private theorem trunc_sup (x y : Site d) (t : Sample d) :
    (⨆ n, truncVisits n x y t) = visits x y t := by
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    unfold truncVisits visits localTime
    refine ENNReal.tsum_le_tsum fun w ↦ ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> first | exact le_rfl | exact bot_le | tauto
  · let F (n : ℕ) (w : List ℕ) : ℝ≥0∞ :=
      if w ∈ {u | u ∈ ordinaryTree t.1 ∧ u.length < n} ∧ position x t.2 w = y then 1 else 0
    have hm : Monotone F := by
      intro n m h w
      simp only [F, Set.mem_ofPred_eq]
      split_ifs <;> first | exact le_rfl | exact bot_le | grind
    have hF (n : ℕ) : truncVisits n x y t = ∑' w, F n w := by
      unfold truncVisits localTime
      refine tsum_congr fun w ↦ ?_
      by_cases h : (w ∈ ordinaryTree t.1 ∧ w.length < n) ∧ position x t.2 w = y <;>
        simp [F, h]
    simp_rw [hF]
    rw [← tsum_sup F hm]
    unfold visits localTime
    refine ENNReal.tsum_le_tsum fun w ↦ le_iSup_of_le (w.length+1) ?_
    simp [F]

private theorem moment_mono (p : CriticalOffspring) (r : ℕ) (y : Site d) :
    Monotone (fun n x ↦ moment p r n x y) := by
  intro n m h x
  exact lintegral_mono fun t ↦ pow_le_pow_left' (trunc_mono x y h t) r

private theorem moment_sup (p : CriticalOffspring) (r : ℕ) (x y : Site d) :
    (⨆ n, moment p r n x y) = ∫⁻ t, visits x y t ^ r ∂law p d := by
  have hm : Monotone (fun n t ↦ truncVisits n x y t ^ r) :=
    fun _ _ h t ↦ pow_le_pow_left' (trunc_mono x y h t) r
  unfold moment
  rw [← lintegral_iSup (fun n ↦ (measurable_trunc n x y).pow_const r) hm]
  refine lintegral_congr fun t ↦ ?_
  rw [← trunc_sup, ENNReal.iSup_pow]

private theorem step_mono {f g : Site d → ℝ≥0∞} (h : f ≤ g) (x : Site d) :
    step f x ≤ step g x :=
  ENNReal.tsum_le_tsum fun v ↦ mul_le_mul_right (h v) _

private theorem step_sup (f : ℕ → Site d → ℝ≥0∞) (h : Monotone f) (x : Site d) :
    step (fun v ↦ ⨆ n, f n v) x = ⨆ n, step (f n) x := by
  unfold step
  simp_rw [ENNReal.mul_iSup]
  exact tsum_sup (fun n v ↦ srwStep x v * f n v)
    (fun _ _ hnm v ↦ mul_le_mul_right (h hnm v) _)

omit [NeZero d] in
private theorem cost_mono (p : CriticalOffspring) (x y : Site d) :
    Monotone (cost p x y) := by
  intro a b h
  unfold cost
  gcongr

omit [NeZero d] in
private theorem cost_sup (p : CriticalOffspring) (x y : Site d) (a : ℕ → ℝ≥0∞)
    (h : Monotone a) : cost p x y (⨆ n, a n) = ⨆ n, cost p x y (a n) := by
  unfold cost
  rw [ENNReal.iSup_pow, ENNReal.mul_iSup (2 * _), ENNReal.add_iSup, ENNReal.mul_iSup]
  apply ENNReal.iSup_add_iSup_of_monotone
  · intro i j hij
    exact add_le_add le_rfl (mul_le_mul_right (h hij) _)
  · intro i j hij
    exact mul_le_mul_right (pow_le_pow_left' (h hij) _) _

-- The Green potential is the least nonnegative supersolution of u = f + P u.
def potential (f : Site d → ℝ≥0∞) (x : Site d) : ℝ≥0∞ :=
  ∑' z, srwGreen x z * f z

private theorem potential_eq (f : Site d → ℝ≥0∞) (x : Site d) :
    potential f x = f x + step (potential f) x := by
  unfold step potential
  conv_lhs => simp only [green_split, add_mul, ENNReal.tsum_add]
  simp [ite_mul]
  congr 1
  simp only [pg, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

private theorem potential_le (f u : Site d → ℝ≥0∞)
    (h : ∀ x, f x + step u x ≤ u x) (x : Site d) : potential f x ≤ u x := by
  let A (i : ℕ) (v : Site d) := ∑' z, srwMass i v z * f z
  have hs (i : ℕ) (v : Site d) : A (i+1) v = step (A i) v := by
    have hstep (w : Site d) : srwStep v w = srwMass 1 v w := by simp [srwMass, ite_mul]
    simp only [step, A, hstep, ← ENNReal.tsum_mul_left, ← mul_assoc]
    conv_rhs => rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, srwMass_add, Nat.one_add]
  have hp : potential f x = ∑' i, A i x := by
    simp only [potential, srwGreen, ← ENNReal.tsum_mul_right, A]
    exact ENNReal.tsum_comm
  rw [hp, ENNReal.tsum_eq_iSup_nat]
  clear hp
  refine iSup_le fun n ↦ ?_
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hz : A 0 x = f x := by simp [A, srwMass, ite_mul]
    rw [Finset.sum_range_succ', hz, add_comm]
    refine le_trans (add_le_add le_rfl ?_) (h x)
    simp_rw [hs]
    refine le_trans ?_ (step_mono (f := fun v ↦ ∑ i ∈ Finset.range n, A i v) ih x)
    unfold step
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]

private theorem moment_potential (p : CriticalOffspring) (x y : Site d) :
    (∫⁻ t, visits x y t ^ 2 ∂law p d) = potential (fun z ↦ cost p z y (pg z y)) x := by
  let a (n : ℕ) (z : Site d) := step (fun v ↦ moment p 1 n v y) z
  let b (n : ℕ) (z : Site d) := moment p 2 n z y
  let f (z : Site d) := cost p z y (pg z y)
  have ha (z : Site d) : Monotone (fun n ↦ a n z) :=
    fun _ _ h ↦ step_mono (moment_mono p 1 y h) z
  have hb : Monotone b := moment_mono p 2 y
  have he (z : Site d) : (⨆ n, a n z) = pg z y := by
    dsimp only [a]
    rw [← step_sup _ (moment_mono p 1 y)]
    simp_rw [moment_sup, pow_one, visits_mean]
    rfl
  rw [← moment_sup]
  change (⨆ n, b n x) = potential f x
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    induction n generalizing x with
    | zero => simp [b, moment, truncVisits, localTime]
    | succ n ih =>
      rw [potential_eq]
      change moment p 2 (n+1) x y ≤ _
      rw [moment_succ]
      exact add_le_add (cost_mono p x y ((le_iSup (fun m ↦ a m x) n).trans_eq (he x)))
        (step_mono (f := b n) ih x)
  · apply potential_le f (fun z ↦ ⨆ n, b n z)
    intro z
    have hf : f z = ⨆ n, cost p z y (a n z) := by
      unfold f
      rw [← he, cost_sup _ _ _ _ (ha z)]
    have hc : Monotone (fun n ↦ cost p z y (a n z)) := (cost_mono p z y).comp (ha z)
    have hs : Monotone (fun n ↦ step (b n) z) := fun _ _ h ↦ step_mono (hb h) z
    rw [hf, step_sup _ hb, ENNReal.iSup_add_iSup_of_monotone hc hs]
    refine iSup_le fun n ↦ le_iSup_of_le (n+1) ?_
    exact (moment_succ p n z y).symm.le

/-- Second moment of ordinary local time. Each ordered pair is charged at
its last common ancestor, including pairs with a visit at that ancestor. -/
theorem visits_second (p : CriticalOffspring) (hd : 4 < d) (x y : Site d) :
    (∫⁻ t, (visits x y t)^2 ∂law p d) =
      srwGreen x y * (2 * srwGreen y y - 1) +
      p.variance * ∑' z : Site d, srwGreen x z * (pg z y)^2 := by
  have hdiag : 1 ≤ srwGreen y y ∧ srwGreen y y < ∞ := by
    constructor
    · rw [green_split, ite_eq_left rfl]
      exact le_self_add
    · rw [green_real (by omega)]
      exact ENNReal.ofReal_lt_top
  have hc (z : Site d) : cost p z y (pg z y) =
      (if z = y then 2 * srwGreen y y - 1 else 0) + p.variance * (pg z y)^2 := by
    by_cases h : z = y
    · subst z
      simp only [cost, rootVisit, ite_true, mul_one]
      congr 1
      apply ENNReal.eq_sub_of_add_eq' (ENNReal.mul_ne_top (by norm_num) hdiag.2.ne)
      rw [green_split y y, ite_eq_left rfl]
      ring
    · simp [cost, rootVisit, h]
  rw [moment_potential]
  simp [potential, hc, mul_add, ENNReal.tsum_add, mul_ite, ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun z ↦ by ac_rfl

/-! ### The time split in the Green convolution -/

-- Keep the cutoff arbitrary. Up to R² we only need the unweighted Green
-- function. Beyond R² the weighted heat kernel decays as n^(1-d/2).
private theorem weighted_partial (k : ℕ) (v : Site (k+5)) (R N : ℕ) (hR : 1 ≤ R) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * srwHeat (k+5) n v ≤
      2 * (R : ℝ)^2 * srwGreenInf (k+5) v +
        12 * diagConst (k+5) / (R : ℝ)^(k+1) := by
  let m := R^2 + 1
  let M := max N m
  have hm : m ≤ M := le_max_right _ _
  have hR₀ : (0 : ℝ) < R := by exact_mod_cast hR
  have hR₁ : (1 : ℝ) ≤ (R : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hR)
  have hD := diagConst_pos (k+5)
  have hnear : ∑ n ∈ Finset.range m, ((n : ℝ)+1) * srwHeat (k+5) n v ≤
      2 * (R : ℝ)^2 * srwGreenInf (k+5) v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((summable_srwHeat (by omega : 3 ≤ k+5) v).sum_le_tsum (Finset.range m)
        (fun _ _ ↦ srwHeat_nonneg _ _)) (by positivity : 0 ≤ 2 * (R : ℝ)^2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right ?_ (srwHeat_nonneg _ _)
    have h : n ≤ R^2 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have h' : (n : ℝ) ≤ (R : ℝ)^2 := by exact_mod_cast h
    linarith
  have hfar : ∑ n ∈ Finset.Ico m M, ((n : ℝ)+1) * srwHeat (k+5) n v ≤
      12 * diagConst (k+5) / (R : ℝ)^(k+1) := by
    have hm₁ : 1 ≤ m := Nat.succ_pos _
    refine le_trans (Finset.sum_le_sum fun n (hn : n ∈ Finset.Ico m M) ↦
      weighted_srwHeat_far_le k (hm₁.trans (Finset.mem_Ico.mp hn).1) v) ?_
    rw [← Finset.mul_sum]
    have hs : (R : ℝ) ≤ Real.sqrt (m : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      simp [m]
    calc
      _ ≤ 2 * diagConst (k+5) * (6 / Real.sqrt (m : ℝ)^(k+1)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_inv_sqrt_pow_le' (Nat.succ_pos k) hm₁ M)
          (by positivity)
      _ ≤ 2 * diagConst (k+5) * (6 / (R : ℝ)^(k+1)) := by gcongr
      _ = _ := by ring
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show N ≤ M from le_max_left _ _))
    (fun n _ _ ↦ mul_nonneg (by positivity) (srwHeat_nonneg n v))) ?_
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  exact add_le_add hnear hfar

private theorem green_pair_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site (k+5),
      (∑' z, srwGreen x z * srwGreen z y) ≤
        ENNReal.ofReal (C / (1 + (graphNorm (x-y) : ℝ))^(k+1)) := by
  obtain ⟨B, hB, hG⟩ := exists_srwGreenInf_le (k+1)
  have hD := diagConst_pos (k+5)
  refine ⟨2*B + 12*diagConst (k+5), by positivity, fun x y ↦ ?_⟩
  rw [greenPair_eq_time, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  let v := x - y
  let R := 1 + graphNorm v
  have hR : 1 ≤ R := Nat.le_add_right _ _
  have hR₀ : 0 < (R : ℝ) := by exact_mod_cast hR
  have he (n : ℕ) : ((n : ℝ≥0∞)+1) * srwMass n x y =
      ENNReal.ofReal (((n : ℝ)+1) * srwHeat (k+5) n v) := by
    rw [srwMass_eq_srwHeat, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (by positivity) (srwHeat_nonneg _ _))]
  apply ENNReal.ofReal_le_ofReal
  refine (weighted_partial k v R N hR).trans ?_
  have hcast : (R : ℝ) = 1 + (graphNorm (x-y) : ℝ) := by simp [R, v]
  rw [← hcast]
  have hg : srwGreenInf (k+5) v ≤ B / (R : ℝ)^(k+1+2) := by
    rw [hcast]
    exact hG v
  calc
    _ ≤ 2 * (R : ℝ)^2 * (B / (R : ℝ)^(k+1+2)) +
        12 * diagConst (k+5) / (R : ℝ)^(k+1) := by gcongr
    _ = _ := by rw [pow_add _ (k+1) 2]; field_simp

/-! ### A lower bound for Green in all transient dimensions

Use the gradient of the lazy kernel to transfer its on-diagonal lower
bound throughout a diffusive window. The graph distance and all exponents
here are integral, also in even dimensions. -/

section Gradient
omit [NeZero d]

private theorem step_toward_zero {x : Site d} (hx : x ≠ 0) :
    ∃ a : Dir d, graphNorm (x + dirVec a) + 1 = graphNorm x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  refine ⟨(i, decide (x i ≤ 0)), ?_⟩
  unfold graphNorm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : (∑ j ∈ Finset.univ.erase i,
      ((x + dirVec (i, decide (x i ≤ 0))) j).natAbs) =
      ∑ j ∈ Finset.univ.erase i, (x j).natAbs := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [dirVec, Pi.add_apply, (Finset.mem_erase.mp hj).1]
  rw [hrest]
  by_cases h : x i ≤ 0 <;> simp [dirVec, Pi.add_apply, h] <;> omega

private theorem graphNorm_lipschitz_from_zero (f : Site d → ℝ) {K : ℝ}
    (h : ∀ x (i : Fin d), |f x - f (x + dirVec (i, true))| ≤ K) (x : Site d) :
    f 0 - f x ≤ K * (graphNorm x : ℝ) := by
  refine (measure (graphNorm (d := d))).wf.induction
    (C := fun v ↦ f 0 - f v ≤ K * (graphNorm v : ℝ)) x ?_
  intro x ih
  by_cases hx : x = 0
  · simp [hx, graphNorm]
  obtain ⟨⟨i, sign⟩, hnorm⟩ := step_toward_zero hx
  let v := x + dirVec (i, sign)
  have hv := ih v (show graphNorm v < graphNorm x by dsimp [v]; omega)
  have hstep : f v - f x ≤ K := by
    cases sign
    · have hvx : v + dirVec (i, true) = x := by
        simp [v, dirVec_eq_neg_unit, dirVec_eq_unit, add_assoc]
      exact (le_abs_self _).trans (hvx ▸ h v i)
    · simpa [v, neg_sub] using (neg_le_abs _).trans (h x i)
  have hcast : (graphNorm x : ℝ) = (graphNorm v : ℝ) + 1 := by
    exact_mod_cast hnorm.symm
  rw [hcast, mul_add, mul_one]
  linarith only [hv, hstep]

end Gradient

private theorem lazy_gradient {m n : ℕ} (hm : 1 ≤ m) (hn : m^2 ≤ n)
    (w : Site d) (i : Fin d) :
    |Q^[n] (delta0 : Site d → ℝ) w - Q^[n] delta0 (w + dirVec (i,true))| ≤
      (8 * |gradConst d|) / (m : ℝ) ^ (d+1) := by
  have hn1 : 1 ≤ n := (Nat.pow_pos hm).trans_le hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hnlo : (m : ℝ)^2 ≤ n := by exact_mod_cast hn
  have hexp : Real.exp (-((graphNorm w : ℝ)) ^ 2 / (8 * ((n : ℝ) + d))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hpow : (n : ℝ) ^ (-((d : ℝ)+1)/2) ≤ ((m : ℝ)^(d+1))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity)]
    apply inv_anti₀ (by positivity)
    calc
      _ = ((m : ℝ)^2) ^ (((d : ℝ)+1)/2) := by
        rw [← Real.rpow_natCast_mul hm0.le, show ((2 : ℕ) : ℝ) * (((d : ℝ)+1)/2) =
          ((d+1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hnlo (by positivity)
  refine (iterate_delta0_gradient (NeZero.pos d) hn1 w i).trans ?_
  conv_rhs => rw [div_eq_mul_inv]
  refine le_trans (mul_le_mul ?_ hexp (Real.exp_nonneg _)
    (show 0 ≤ 8 * |gradConst d| * ((m : ℝ)^(d+1))⁻¹ by positivity)) (mul_one _).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) hpow
    (by positivity) (by positivity)

private theorem lazy_window (x : Site d) {m n : ℕ} (hm : 1 ≤ m)
    (hscale : (2 * 3^d) * (8 * |gradConst d|) * (graphNorm x : ℝ) ≤ (m : ℝ))
    (hn : n ∈ Finset.Ico (m^2) (2*m^2)) :
    1 / (2 * 3^d * (m : ℝ)^d) ≤ Q^[n] (delta0 : Site d → ℝ) x := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := zero_lt_one.trans_le hmR
  have hnhi : (n : ℝ) ≤ 2 * (m : ℝ)^2 := by exact_mod_cast hu.le
  have hdiag : 2 / (2 * 3^d * (m : ℝ)^d) ≤ Q^[n] (delta0 : Site d → ℝ) 0 := by
    refine le_trans ?_ (iterate_delta0_zero_ge (NeZero.pos d) n)
    rw [inv_pow, ← one_div]
    calc
      _ = 1 / (3 * (m : ℝ))^d := by rw [mul_pow]; field_simp
      _ ≤ _ := by
        refine div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ (by positivity) ?_ d)
        apply Real.sqrt_le_iff.mpr
        constructor
        · positivity
        · nlinarith only [hnhi, hmR, one_le_pow₀ hmR (n := 2)]
  have hgrad := graphNorm_lipschitz_from_zero (Q^[n] (delta0 : Site d → ℝ))
    (lazy_gradient hm hl) x
  have herr : (8 * |gradConst d| / (m : ℝ)^(d+1)) * (graphNorm x : ℝ) ≤
      1 / (2 * 3^d * (m : ℝ)^d) := by
    rw [pow_succ]
    field_simp
    linarith only [hscale]
  linarith only [hdiag, hgrad, herr, show 2 / (2 * 3^d * (m : ℝ)^d) =
    2 * (1 / (2 * 3^d * (m : ℝ)^d)) by ring]

private theorem green_lower_graph (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Site d,
      c / (1 + (graphNorm v : ℝ))^(d-2) ≤ srwGreenInf d v := by
  let A := (2 * 3^d) * (8 * |gradConst d|)
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (1 + A)
  have hK1 : 1 ≤ K := by exact_mod_cast (show (1 : ℝ) ≤ K by linarith)
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast hK1
  refine ⟨1 / (4 * 3^d * (K : ℝ)^(d-2)), by positivity, fun v ↦ ?_⟩
  let m := K * (1 + graphNorm v)
  have hm : 1 ≤ m := Nat.mul_pos hK1 (by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (m : ℝ) = K * (1 + (graphNorm v : ℝ)) := by simp [m]
  have hscale : A * (graphNorm v : ℝ) ≤ m := by
    rw [he]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) hK0.le
  let W := Finset.Ico (m^2) (2*m^2)
  have hW : W.card = m^2 := by simp [W, Nat.card_Ico, two_mul]
  have hsum : ∑ n ∈ W, Q^[n] (delta0 : Site d → ℝ) v ≤ 2 * srwGreenInf d v := by
    rw [srwGreenInf, ← tsum_iterate_delta0_eq hd]
    exact (summable_iterate_delta0 hd v).sum_le_tsum W (fun n _ ↦ iterate_delta0_nonneg n v)
  have hcount : 1 / (2 * 3^d * (m : ℝ)^(d-2)) ≤
      ∑ n ∈ W, Q^[n] (delta0 : Site d → ℝ) v := by
    calc
      _ = ∑ _n ∈ W, 1 / (2 * 3^d * (m : ℝ)^d) := by
        rw [Finset.sum_const, hW, nsmul_eq_mul]
        push_cast
        have hpow : (m : ℝ)^d = (m : ℝ)^(d-2) * (m : ℝ)^2 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
        rw [hpow]
        field_simp
      _ ≤ _ := Finset.sum_le_sum fun n hn ↦ lazy_window v hm hscale hn
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((hcount.trans hsum).trans_eq (mul_comm _ _)))
  rw [he, mul_pow]
  field_simp
  norm_num

/-! ### Two regions in the second-moment sum -/

-- The triangle inequality ensures one displacement is at least half
-- the total. The constants in this comparison are independent of x,y,z.
private theorem green_compare (hd : 4 < d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x y z : Site d,
      srwGreen x z ≤ C * srwGreen x y ∨ srwGreen z y ≤ C * srwGreen x y := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k+5 := ⟨d-5, by omega⟩
  obtain ⟨B, hB, hu⟩ := exists_srwGreenInf_le (k+1)
  obtain ⟨b, hb, hl⟩ := green_lower_graph (d := k+5) (by omega)
  let C := 2^(k+3) * B / b
  have hC : 0 < C := by unfold C; positivity
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun x y z ↦ ?_⟩
  let R := 1 + (graphNorm (x-y) : ℝ)
  have hR : 0 < R := by unfold R; positivity
  have hsmall (s t : Site (k+5)) (h : R ≤ 2 * (1 + (graphNorm (s-t) : ℝ))) :
      srwGreen s t ≤ ENNReal.ofReal C * srwGreen x y := by
    rw [green_real (by omega), green_real (by omega), ← ENNReal.ofReal_mul hC.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ B / (1 + (graphNorm (s-t) : ℝ))^(k+3) := hu _
      _ = 2^(k+3) * B / (2 * (1 + (graphNorm (s-t) : ℝ)))^(k+3) := by
        rw [mul_pow]
        field_simp
      _ ≤ 2^(k+3) * B / R^(k+3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hR.le h _)
      _ = C * (b / R^(k+3)) := by unfold C; field_simp
      _ ≤ C * srwGreenInf (k+5) (x-y) := mul_le_mul_of_nonneg_left (hl _) hC.le
  by_cases h : R ≤ 2 * (1 + (graphNorm (x-z) : ℝ))
  · exact Or.inl (hsmall _ _ h)
  · refine Or.inr (hsmall _ _ ?_)
    have htri : (graphNorm (x-y) : ℝ) ≤ graphNorm (x-z) + (graphNorm (z-y) : ℝ) := by
      have h' := graphNorm_add_le (x-z) (z-y)
      rw [sub_add_sub_cancel] at h'
      exact_mod_cast h'
    unfold R at *
    linarith

private theorem green_symm (x y : Site d) : srwGreen x y = srwGreen y x := by
  unfold srwGreen
  refine tsum_congr fun n ↦ ?_
  rw [srwMass_eq_srwHeat, srwMass_eq_srwHeat, ← neg_sub y x, srwHeat_neg]

private theorem green_pair_uniform (hd : 4 < d) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ x y : Site d, (∑' z, srwGreen x z * srwGreen z y) ≤ K := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k+5 := ⟨d-5, by omega⟩
  obtain ⟨C, hC, h⟩ := green_pair_bound k
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun x y ↦
    (h x y).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact div_le_self hC.le (one_le_pow₀ (by simp))

private theorem split_bound (x y : Site d) {K C : ℝ≥0∞}
    (hK : ∀ v w : Site d, (∑' z, srwGreen v z * srwGreen z w) ≤ K)
    (hC : ∀ z, srwGreen x z ≤ C * srwGreen x y ∨ srwGreen z y ≤ C * srwGreen x y) :
    (∑' z : Site d, srwGreen x z * (pg z y)^2) ≤ C * srwGreen x y * (K + K) := by
  have hterm (z : Site d) : srwGreen x z * (pg z y)^2 ≤
      C * srwGreen x y * (srwGreen y z * srwGreen z y + srwGreen x z * srwGreen z y) := by
    have hp : pg z y ≤ srwGreen z y := by rw [green_split]; exact le_add_self
    refine (mul_le_mul_right (pow_le_pow_left' hp 2) _).trans ?_
    rw [pow_two]
    rcases hC z with h | h
    · rw [green_symm y z]
      exact mul_le_mul' h le_self_add
    · rw [← mul_assoc, mul_comm _ (srwGreen z y)]
      exact mul_le_mul' h le_add_self
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
  exact mul_le_mul_right (add_le_add (hK y y) (hK x y)) _

private theorem second_bound (p : CriticalOffspring) (hd : 4 < d) :
    ∃ M : ℝ≥0∞, M ≠ 0 ∧ M ≠ ∞ ∧ ∀ x y : Site d,
      (∫⁻ t, visits x y t ^ 2 ∂law p d) ≤ M * srwGreen x y := by
  obtain ⟨K, hK, hp⟩ := green_pair_uniform hd
  obtain ⟨C, hC, hc⟩ := green_compare hd
  let M := 1 + (2*K + p.variance * C * (K+K))
  have hM : M ≠ 0 := by unfold M; positivity
  have hfin : M ≠ ∞ := by
    have hv : p.variance ≠ ∞ := p.variance_lt_top.ne
    unfold M
    finiteness
  refine ⟨M, hM, hfin, fun x y ↦ ?_⟩
  have hdiag : srwGreen y y ≤ K := by
    refine le_trans ?_ (hp y y)
    rw [greenPair_eq_time, srwGreen]
    exact ENNReal.tsum_le_tsum fun n ↦ le_mul_of_one_le_left' le_add_self
  rw [visits_second p hd]
  calc
    _ ≤ srwGreen x y * (2 * K) + p.variance * (C * srwGreen x y * (K+K)) :=
      add_le_add (mul_le_mul_right (tsub_le_self.trans (mul_le_mul_right hdiag _)) _)
        (mul_le_mul_right (split_bound x y hp (hc x y)) _)
    _ = (2*K + p.variance * C * (K+K)) * srwGreen x y := by ring
    _ ≤ _ := mul_le_mul_left le_add_self _

/-! ### From local time to the hitting probability -/

omit [NeZero d] in
private theorem hit_measurable (x y : Site d) :
    MeasurableSet {t | 0 < visits x y t} :=
  measurableSet_lt measurable_const (measurable_visits x y)

private theorem cauchy_schwarz (p : CriticalOffspring) (x y : Site d) :
    srwGreen x y ^ 2 ≤ law p d {t | 0 < visits x y t} *
      (∫⁻ t, visits x y t ^ 2 ∂law p d) := by
  let μ := law p d
  let E := {t | 0 < visits x y t}
  let g := E.indicator (fun _ : Sample d ↦ (1 : ℝ≥0∞))
  have hm : Measurable g := measurable_const.indicator (hit_measurable x y)
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num)]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (f := visits x y) (g := g)
    (measurable_visits x y).aemeasurable hm.aemeasurable
  have hfg (t : Sample d) : (visits x y * g) t = visits x y t := by
    by_cases ht : t ∈ E
    · simp [g, ht]
    · have hz : visits x y t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
      simp [hz]
  have hg (t : Sample d) : g t ^ (2 : ℕ) = g t := by
    by_cases ht : t ∈ E <;> simp [g, ht]
  have hmass : (∫⁻ t, g t ∂μ) = μ E := lintegral_indicator_one (hit_measurable x y)
  have hpow (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := ENNReal.rpow_natCast a 2
  simp only [hpow] at h
  simp_rw [hfg, hg, hmass] at h
  have hs := pow_le_pow_left' h 2
  have hsqrt (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  simp only [mul_pow, hsqrt] at hs
  rw [← visits_mean p, mul_comm]
  exact hs

private theorem hit_upper (p : CriticalOffspring) (x y : Site d) :
    law p d {t | 0 < visits x y t} ≤ srwGreen x y := by
  rw [← visits_mean p, ← lintegral_indicator_one (hit_measurable x y)]
  refine lintegral_mono fun t ↦ ?_
  rw [Set.indicator_apply]
  split_ifs with ht
  · obtain ⟨w, hw, he⟩ := (localTime_pos_iff _ _ _).mp ht
    unfold visits localTime
    refine le_trans ?_ (ENNReal.le_tsum w)
    rw [ite_eq_left ⟨hw, he⟩]
    exact le_rfl
  · exact bot_le

/-- Lemma 2.3. The same positive constant works for all starting and
target sites, including a visit at time zero. -/
theorem point_hit (p : CriticalOffspring) (hd : 4 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Site d,
      ENNReal.ofReal c * srwGreen x y ≤ law p d {t | 0 < visits x y t} ∧
      law p d {t | 0 < visits x y t} ≤ srwGreen x y := by
  obtain ⟨M, hM, hfin, hbound⟩ := second_bound p hd
  have hpos := ENNReal.toReal_pos hM hfin
  refine ⟨M.toReal⁻¹, inv_pos.mpr hpos, fun x y ↦ ⟨?_, hit_upper p x y⟩⟩
  rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hfin,
    ENNReal.inv_mul_le_iff hM hfin]
  by_cases hz : srwGreen x y = 0
  · rw [hz]; exact bot_le
  have hg : srwGreen x y ≠ ∞ := by rw [green_real (by omega)]; exact ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_left hz hg).mp
  rw [← pow_two]
  refine (cauchy_schwarz p x y).trans ?_
  rw [mul_comm M, mul_assoc]
  exact mul_le_mul_right (hbound x y) _

end BRW.Ord

namespace BRW.Ord

variable {d : ℕ} [NeZero d]

/-! ### Higher moments in Lemma `lem:point` of the simplified paper -/

/-- The Green potential of the square of a Green column is bounded by
a constant times that column, uniformly in its pole and starting point. -/
theorem green_square_le (hd : 4 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d,
      (∑' z : Site d, srwGreen x z * srwGreen z y ^ 2) ≤
        ENNReal.ofReal C * srwGreen x y := by
  obtain ⟨K, hK, hp⟩ := green_pair_uniform hd
  obtain ⟨A, hA, hc⟩ := green_compare hd
  let C := 1 + A * (K + K)
  have hfin : C ≠ ∞ := by unfold C; finiteness
  refine ⟨C.toReal, ENNReal.toReal_pos (by unfold C; positivity) hfin, fun x y ↦ ?_⟩
  have hterm (z : Site d) : srwGreen x z * srwGreen z y ^ 2 ≤
      A * srwGreen x y * (srwGreen y z * srwGreen z y + srwGreen x z * srwGreen z y) := by
    rw [pow_two]
    rcases hc x y z with h | h
    · rw [green_symm y z]
      exact mul_le_mul' h le_self_add
    · rw [← mul_assoc, mul_comm _ (srwGreen z y)]
      exact mul_le_mul' h le_add_self
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.ofReal_toReal hfin]
  calc
    _ ≤ A * srwGreen x y * (K + K) := mul_le_mul_right (add_le_add (hp y y) (hp x y)) _
    _ = A * (K + K) * srwGreen x y := mul_right_comm _ _ _
    _ ≤ _ := mul_le_mul_left le_add_self _

/-- Expand the power as ordered choices of summands. Only constant tuples
use the top moment. For any other tuple, each slot has a fixed partner with
a different label. Select a largest factor and retain its partner, bounding
the other k-1 factors by the largest. Summing over possible largest slots
allows this choice to depend on the sample. -/
private theorem power_sum_mean_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (Y : ι → Ω → ℝ≥0∞) (hY : ∀ i, Measurable (Y i))
    (k : ℕ) (hk : 1 ≤ k) (L : ℝ≥0∞)
    (hpair : ∀ i j, i ≠ j → (∫⁻ t, Y i t ^ (k-1) * Y j t ∂μ) ≤ L) :
    (∫⁻ t, (∑ i, Y i t) ^ k ∂μ) ≤
      (∑ i, ∫⁻ t, Y i t ^ k ∂μ) + (Fintype.card ι : ℝ≥0∞)^k * (k * L) := by
  classical
  let D (a : Fin k → ι) := ∑ i : ι,
    if (fun _ : Fin k ↦ i) = a then (∫⁻ t, Y i t ^ k ∂μ) else 0
  have hterm (a : Fin k → ι) :
      (∫⁻ t, ∏ i, Y (a i) t ∂μ) ≤ D a + k * L := by
    by_cases hc : ∃ b, (fun _ : Fin k ↦ b) = a
    · obtain ⟨b, rfl⟩ := hc
      apply le_add_right
      unfold D
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ b))
      simp
    have hpartner (i : Fin k) : ∃ j, a i ≠ a j := by
      by_contra! h
      exact hc ⟨a i, funext h⟩
    choose j hj using hpartner
    let Z (i : Fin k) (t : Ω) := Y (a i) t ^ (k-1) * Y (a (j i)) t
    apply le_add_left
    calc
      _ ≤ ∫⁻ t, ∑ i, Z i t ∂μ := by
        refine lintegral_mono fun t ↦ ?_
        obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i ↦ Y (a i) t)
          ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i))
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (j i))]
        have hb := Finset.prod_le_pow_card (Finset.univ.erase (j i))
          (fun l ↦ Y (a l) t) (Y (a i) t) (fun l _ ↦ hi l (Finset.mem_univ _))
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin] at hb
        exact mul_le_mul_left hb _
      _ ≤ ∑ _i : Fin k, L := by
        rw [lintegral_finsetSum (f := Z) _ fun i _ ↦
          ((hY (a i)).pow_const (k-1)).mul (hY (a (j i)))]
        exact Finset.sum_le_sum fun i _ ↦ hpair _ _ (hj i)
      _ = _ := by simp [nsmul_eq_mul]
  simp_rw [Fintype.sum_pow]
  rw [lintegral_finsetSum _ fun a _ ↦ Finset.univ.measurable_prod (fun i _ ↦ hY (a i))]
  refine (Finset.sum_le_sum fun a _ ↦ hterm a).trans ?_
  rw [Finset.sum_add_distrib]
  unfold D
  rw [Finset.sum_comm]
  simp [nsmul_eq_mul]

omit [NeZero d] in
private theorem root_power (x y : Site d) {k : ℕ} (hk : 1 ≤ k) :
    rootVisit x y ^ k = rootVisit x y := by
  simp [rootVisit, apply_ite (· ^ k), zero_pow (show k ≠ 0 by omega)]

private theorem root_le_green (x y : Site d) : rootVisit x y ≤ srwGreen x y := by
  rw [green_split]
  exact le_self_add

/-- Include the deterministic root in the expansion as the label `none`.
The remaining labels are the independent child samples at fixed degree m. -/
private theorem fixed_family_le (p : CriticalOffspring) (x y : Site d)
    (m k : ℕ) (hk : 2 ≤ k) (H : Sample d → ℝ≥0∞) (hH : Measurable H)
    (A : ℝ≥0∞) (hA : 1 ≤ A)
    (h₁ : (∫⁻ t, H t ∂law p d) ≤ srwGreen x y)
    (hr : (∫⁻ t, H t ^ (k-1) ∂law p d) ≤ A * srwGreen x y) :
    (∫⁻ t : ℕ → Sample d, (rootVisit x y + ∑ j ∈ Finset.range m, H (t j)) ^ k
      ∂BranchingProcess.fieldMeasure (law p d)) ≤
      (rootVisit x y + m * (∫⁻ t, H t ^ k ∂law p d)) +
        ((m : ℝ≥0∞) + 1)^k * (k * (A * srwGreen x y ^ 2)) := by
  let ν := BranchingProcess.fieldMeasure (ι := ℕ) (law p d)
  let Y : Option (Fin m) → (ℕ → Sample d) → ℝ≥0∞
    | none => fun _ ↦ rootVisit x y
    | some i => fun t ↦ H (t i)
  have hm (i) : Measurable (Y i) := by
    cases i with
    | none => exact measurable_const
    | some i => exact hH.comp (measurable_pi_apply i.val)
  have hind (i j : Option (Fin m)) (hij : i ≠ j) : IndepFun (Y i) (Y j) ν := by
    cases i with
    | none => exact indepFun_const_left _ _
    | some i =>
      cases j with
      | none => exact indepFun_const_right _ _
      | some j =>
        have hne : i.val ≠ j.val := fun e ↦ hij (congrArg some (Fin.ext e))
        exact ((BranchingProcess.coord_iIndepFun (ι := ℕ) (law p d)).indepFun hne).comp hH hH
  have hchild (i : Fin m) (r : ℕ) :
      (∫⁻ t, Y (some i) t ^ r ∂ν) = ∫⁻ t, H t ^ r ∂law p d :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ law p d) i.val).lintegral_comp (hH.pow_const r)
  have hroot {r : ℕ} (hr : 1 ≤ r) : (∫⁻ t, Y none t ^ r ∂ν) = rootVisit x y := by
    simp only [Y, root_power x y hr, lintegral_const, measure_univ, mul_one]
  have hfirst (i) : (∫⁻ t, Y i t ∂ν) ≤ srwGreen x y := by
    cases i with
    | none => simpa using (hroot (r := 1) le_rfl).le.trans (root_le_green x y)
    | some i => simpa using (hchild i 1).le.trans (by simpa using h₁)
  have hprev (i) : (∫⁻ t, Y i t ^ (k-1) ∂ν) ≤ A * srwGreen x y := by
    cases i with
    | none =>
      rw [hroot (by omega)]
      exact (root_le_green x y).trans (le_mul_of_one_le_left' hA)
    | some i => rw [hchild]; exact hr
  have hpair (i j) (hij : i ≠ j) :
      (∫⁻ t, Y i t ^ (k-1) * Y j t ∂ν) ≤ A * srwGreen x y ^ 2 := by
    have hi : IndepFun (fun t ↦ Y i t ^ (k-1)) (Y j) ν :=
      (hind i j hij).comp (measurable_id.pow_const (k-1)) measurable_id
    have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((hm i).pow_const (k-1)) (hm j) hi
    simp only [Pi.mul_apply] at he
    rw [he, pow_two, ← mul_assoc]
    exact mul_le_mul' (hprev i) (hfirst j)
  have hsum (t : ℕ → Sample d) :
      rootVisit x y + ∑ j ∈ Finset.range m, H (t j) = ∑ i, Y i t := by
    rw [Fintype.sum_option, ← Fin.sum_univ_eq_sum_range]
  simp_rw [hsum]
  refine (power_sum_mean_le ν Y hm k (by omega) _ hpair).trans ?_
  rw [Fintype.sum_option, hroot (by omega)]
  simp only [hchild, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_option, Nat.cast_add, Nat.cast_one]
  exact le_rfl

private theorem arrival_le_of_moment (p : CriticalOffspring) (n k : ℕ) (A : ℝ≥0∞)
    (x y : Site d) (hb : ∀ v, moment p k n v y ≤ A * srwGreen v y) :
    (∫⁻ t, arrival n x y t ^ k ∂law p d) ≤ A * srwGreen x y := by
  rw [arrival_moment]
  refine (step_mono (f := fun v ↦ moment p k n v y)
    (g := fun v ↦ A * srwGreen v y) hb x).trans ?_
  have hp : pg x y ≤ srwGreen x y := by rw [green_split]; exact le_add_self
  refine le_trans ?_ (mul_le_mul_right hp A)
  unfold step pg
  simp_rw [mul_left_comm _ A, ENNReal.tsum_mul_left]
  exact le_rfl

private def familyMoment (p : CriticalOffspring) (k : ℕ) : ℝ≥0∞ :=
  ∑' m : ℕ, ((m : ℝ≥0∞) + 1)^k * p.μ m

private theorem familyMoment_lt_top (p : CriticalOffspring) (k : ℕ)
    (hf : (∑' m : ℕ, (m : ℝ≥0∞)^k * p.μ m) < ∞) : familyMoment p k < ∞ := by
  have hb (m : ℕ) : ((m : ℝ≥0∞) + 1)^k ≤ 1 + 2^k * (m : ℝ≥0∞)^k := by
    by_cases hm : m = 0
    · simp [hm]
    have h : 1 ≤ (m : ℝ≥0∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    apply le_add_left
    rw [← mul_pow, two_mul]
    exact pow_le_pow_left' (add_le_add le_rfl h) k
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m ↦ mul_le_mul_left (hb m) (p.μ m)) ?_
  simp only [add_mul, one_mul, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left, p.μ.tsum_coe]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (by finiteness) hf⟩

private theorem lower_offspring_moment (p : CriticalOffspring) (k : ℕ) (hk : 1 ≤ k)
    (hf : (∑' m : ℕ, (m : ℝ≥0∞)^(k+1) * p.μ m) < ∞) :
    (∑' m : ℕ, (m : ℝ≥0∞)^k * p.μ m) < ∞ := by
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m ↦ mul_le_mul_left ?_ _) hf
  by_cases hm : m = 0
  · simp [hm, zero_pow (show k ≠ 0 by omega)]
  exact pow_le_pow_right' (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm) (Nat.le_succ k)

private theorem moment_first_le (p : CriticalOffspring) (n : ℕ) (x y : Site d) :
    moment p 1 n x y ≤ srwGreen x y := by
  refine (le_iSup (fun i ↦ moment p 1 i x y) n).trans ?_
  simp only [moment_sup, pow_one, visits_mean, le_refl]

/-- The coefficient of the top moment is exactly one after averaging over
the offspring law. All other contributions are charged to the square of g. -/
private theorem moment_step_le (p : CriticalOffspring) (n k : ℕ) (hk : 2 ≤ k)
    (A : ℝ≥0∞) (hA : 1 ≤ A) (x y : Site d)
    (hb : ∀ v, moment p (k-1) n v y ≤ A * srwGreen v y) :
    moment p k (n+1) x y ≤ (1 + familyMoment p k * (k * A)) * srwGreen x y ^ 2 +
      step (fun v ↦ moment p k n v y) x := by
  let H := arrival n x y
  let F (m : ℕ) (t : ℕ → Sample d) := (rootVisit x y + ∑ j ∈ Finset.range m, H (t j)) ^ k
  have hH : Measurable H := measurable_arrival n x y
  have h₁ : (∫⁻ t, H t ∂law p d) ≤ srwGreen x y := by
    simpa only [H, pow_one, one_mul] using arrival_le_of_moment p n 1 1 x y
      (fun v ↦ by rw [one_mul]; exact moment_first_le p n v y)
  have hr := arrival_le_of_moment p n (k-1) A x y hb
  have hF (m) : Measurable (F m) := (measurable_const.add
    ((Finset.range m).measurable_sum fun j _ ↦ hH.comp (measurable_pi_apply j))).pow_const k
  have hδ : rootVisit x y ≤ srwGreen x y ^ 2 :=
    (root_power x y (k := 2) (by decide)).symm.le.trans (pow_le_pow_left' (root_le_green x y) 2)
  unfold moment
  simp_rw [trunc_succ]
  rw [lintegral_with_children p F hF]
  refine (ENNReal.tsum_le_tsum fun m ↦ mul_le_mul_left
    (fixed_family_le p x y m k hk H hH A hA h₁ hr) (p.μ m)).trans ?_
  let b := ∫⁻ t, H t ^ k ∂law p d
  let L := k * (A * srwGreen x y ^ 2)
  change (∑' m : ℕ, (rootVisit x y + m * b + ((m : ℝ≥0∞)+1)^k * L) * p.μ m) ≤ _
  simp_rw [add_mul, mul_right_comm (b := b), mul_right_comm (b := L)]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
    ENNReal.tsum_mul_right, p.μ.tsum_coe, p.critical, one_mul, mul_one]
  have he : b = step (fun v ↦ moment p k n v y) x := arrival_moment p n k x y
  rw [he, add_right_comm, one_mul]
  exact add_le_add (add_le_add hδ (by unfold L familyMoment; exact le_of_eq (by ac_rfl))) le_rfl

private theorem moment_iteration (p : CriticalOffspring) (k : ℕ) (hk : 1 ≤ k)
    (B : ℝ≥0∞) (y : Site d)
    (h : ∀ n x, moment p k (n+1) x y ≤ B * srwGreen x y ^ 2 +
      step (fun v ↦ moment p k n v y) x) (x : Site d) :
    (∫⁻ t, visits x y t ^ k ∂law p d) ≤ B * potential (fun v ↦ srwGreen v y ^ 2) x := by
  let f (v : Site d) := srwGreen v y ^ 2
  rw [← moment_sup]
  refine iSup_le fun n ↦ ?_
  induction n generalizing x with
  | zero => simp [moment, truncVisits, localTime, zero_pow (show k ≠ 0 by omega)]
  | succ n ih =>
    refine (h n x).trans ?_
    rw [potential_eq _ x, mul_add]
    refine add_le_add le_rfl ((step_mono (f := fun v ↦ moment p k n v y)
      (g := fun v ↦ B * potential f v) ih x).trans ?_)
    unfold step
    simp_rw [mul_left_comm _ B, ENNReal.tsum_mul_left]
    exact le_rfl

/-- Lemma `lem:point`. The only extra hypothesis is the raw offspring
moment of the requested order. The constant is uniform in both sites. -/
theorem visits_moment (p : CriticalOffspring) (hd : 4 < d) :
    ∀ k : ℕ, 1 ≤ k → (∑' m : ℕ, (m : ℝ≥0∞)^k * p.μ m) < ∞ →
      ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d,
        (∫⁻ t, visits x y t ^ k ∂law p d) ≤ ENNReal.ofReal C * srwGreen x y := by
  obtain ⟨D, hD, hgreen⟩ := green_square_le hd
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk hf
    by_cases hzero : k = 0
    · subst k
      exact ⟨1, zero_lt_one, fun x y ↦ by simp [visits_mean]⟩
    have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hzero
    obtain ⟨C, _, hC⟩ := ih hk' (lower_offspring_moment p k hk' hf)
    let A := 1 + ENNReal.ofReal C
    let B := 1 + familyMoment p (k+1) * (((k+1 : ℕ) : ℝ≥0∞) * A)
    have hB : B ≠ ∞ := by
      have hfin := (familyMoment_lt_top p (k+1) hf).ne
      unfold B A
      finiteness
    have hpos : 0 < B.toReal := ENNReal.toReal_pos (by unfold B; positivity) hB
    refine ⟨B.toReal * D, mul_pos hpos hD, fun x y ↦ ?_⟩
    have hprev (n : ℕ) (v : Site d) : moment p k n v y ≤ A * srwGreen v y := by
      refine (le_iSup (fun i ↦ moment p k i v y) n).trans ?_
      rw [moment_sup]
      exact (hC v y).trans (mul_le_mul_left le_add_self _)
    refine (moment_iteration p (k+1) hk B y (fun n z ↦
      moment_step_le p n (k+1) (by omega) A le_self_add z y (hprev n)) x).trans ?_
    rw [ENNReal.ofReal_mul hpos.le, ENNReal.ofReal_toReal hB, mul_assoc]
    exact mul_le_mul_right (hgreen x y) _

/-- At orders one and two the standing hypotheses already suffice.
The exact identities `visits_mean` and `visits_second` still apply. -/
theorem visits_moment_of_le_two (p : CriticalOffspring) (hd : 4 < d)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d,
      (∫⁻ t, visits x y t ^ k ∂law p d) ≤ ENNReal.ofReal C * srwGreen x y := by
  apply visits_moment p hd k hk
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · simp only [pow_one, p.critical, ENNReal.one_lt_top]
  have he (m : ℕ) : (m : ℝ≥0∞)^2 =
      (m : ℝ≥0∞) * ((m-1 : ℕ) : ℝ≥0∞) + m := by
    cases m with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one, Nat.cast_succ]; ring
  simp_rw [he, add_mul, ENNReal.tsum_add, p.tsum_extraChildren, p.critical]
  exact ENNReal.add_lt_top.mpr ⟨p.variance_lt_top, ENNReal.one_lt_top⟩

/-! ### First entrance and the cost of hitting a cube (`lem:mass`) -/

open BRW.Ord (stop extendWord walkSegment)
open private stop_spec stop_mem pos_extend stop_extend step_dist from BRW.OrdinaryStopping

/-- Append the independent last direction to a uniform word. -/
private theorem walk_lintegral_extend (m : ℕ) (F : (Fin (m+1) → Dir d) → ℝ≥0∞) :
    (∫⁻ v, F v ∂LatticeProb.walkLaw d (m+1)) =
      ∫⁻ u, ∫⁻ a, F (extendWord u a) ∂stepLaw d ∂LatticeProb.walkLaw d m := by
  rw [lintegral_countable', tsum_fintype,
    ← (Fin.snocEquiv (fun _ : Fin (m+1) ↦ Dir d)).sum_comp
      (fun v ↦ F v * LatticeProb.walkLaw d (m+1) {v}), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [lintegral_countable', tsum_fintype, stepLaw_singleton, LatticeProb.walkLaw,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), walkPMF_apply,
    Nat.cast_pow, ENNReal.inv_pow]
  simp only [pow_succ', Finset.sum_mul, mul_assoc]
  rfl

private theorem green_step_mean_le (x y : Site d) :
    (∫⁻ a, srwGreen (x + dirVec a) y ∂stepLaw d) ≤ srwGreen x y := by
  have hp : pg x y ≤ srwGreen x y := by rw [green_split]; exact le_add_self
  refine le_trans (le_of_eq ?_) hp
  let V (a : Dir d) := x + dirVec a
  rw [← lintegral_map (measurable_of_countable (fun v ↦ srwGreen v y))
    (measurable_of_countable V), lintegral_countable']
  refine tsum_congr fun v ↦ ?_
  rw [Measure.map_apply (measurable_of_countable V) (measurableSet_singleton v), mul_comm]
  rfl

/-- Green at the entrance time capped at m. The set A is expressed in
displacements from the starting site, as in the bounded stopping lemma. -/
def stoppedGreen (x y : Site d) (A : Set (Site d)) {m : ℕ} (u : Fin m → Dir d) :=
  srwGreen (x + pos u (stop A u)) y

private theorem stoppedGreen_le (x y : Site d) (A : Set (Site d)) (m : ℕ) :
    (∫⁻ u, stoppedGreen x y A u ∂LatticeProb.walkLaw d m) ≤ srwGreen x y := by
  induction m with
  | zero =>
    have he (u : Fin 0 → Dir d) : stoppedGreen x y A u = srwGreen x y := by
      simp [stoppedGreen, Nat.eq_zero_of_le_zero (stop_spec A u).1, pos_zero]
    simp [he]
  | succ m ih =>
    rw [walk_lintegral_extend]
    refine le_trans (lintegral_mono fun u ↦ ?_) ih
    obtain ⟨hu, he, _⟩ := stop_spec A u
    by_cases h : pos u (stop A u) ∈ A
    · simp only [stoppedGreen, stop_extend, h, ite_true, pos_extend u _ hu,
        lintegral_const, measure_univ, mul_one, le_refl]
    have hstep (a : Dir d) : pos (extendWord u a) (m+1) = pos u m + dirVec a := by
      rw [pos_succ _ _ (Nat.lt_succ_self m), pos_extend u a le_rfl]
      change _ + dirVec (extendWord u a (Fin.last m)) = _
      rw [extendWord, Fin.snoc_last]
    simp only [stoppedGreen, stop_extend, ite_eq_right h, hstep, ← add_assoc]
    rw [he.resolve_right h]
    exact green_step_mean_le (x + pos u m) y

/-- A uniform Green lower bound on A gives a uniform bound on first
entrances, with no limiting stopping-time assumption. -/
private theorem hitBy_green_le (x y : Site d) (A : Set (Site d)) (m : ℕ)
    (b : ℝ≥0∞) (hb : ∀ v ∈ A, b ≤ srwGreen v y) :
    hitBy x A m * b ≤ srwGreen x y := by
  let S := {w : Site d | x + w ∈ A}
  let E := {u : Fin m → Dir d | ∃ i ≤ m, pos u i ∈ S}
  have hE := (Set.to_countable E).measurableSet
  have he : hitBy x A m = LatticeProb.walkLaw d m E := by
    rw [hitBy, walkPathLaw, Measure.map_apply (measurable_of_countable _)
      (Set.to_countable _).measurableSet]
    congr 1
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, walkSegment, E, S]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Nat.le_of_lt_succ i.isLt, hi⟩,
      fun ⟨i, hi, ha⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, ha⟩⟩
  rw [he, ← lintegral_indicator_one hE, ← lintegral_mul_const _ (measurable_one.indicator hE)]
  refine le_trans (lintegral_mono fun u ↦ ?_) (stoppedGreen_le x y S m)
  by_cases hu : u ∈ E
  · rw [Set.indicator_of_mem hu, Pi.one_apply, one_mul]
    exact hb _ (stop_mem (A := S) (u := u) hu)
  · rw [Set.indicator_of_notMem hu, zero_mul]
    exact bot_le

omit [NeZero d] in
/-- Stop on entering the larger cube of radius 2(1+r). A single step can
overshoot its boundary by at most one. This works even for 0 ≤ r < 1. -/
private theorem cube_entrance (z : Site d) (r : ℝ) (hr : 0 ≤ r)
    (hz : 4 * (1+r) ≤ dist z 0) (t : Sample d) (v : List ℕ)
    (hv : v ∈ ordinaryTree t.1) (hh : dist (position z t.2 v) 0 ≤ r) :
    ∃ k, ∃ w : Generation k, t ∈ entrance z (Metric.closedBall 0 (2*(1+r))) w ∧
      ENNReal.ofReal (1+r) ≤ radius (subtree w.val t) := by
  let D (i : ℕ) := dist (position z t.2 (v.take i)) 0
  have hend : D v.length ≤ 2*(1+r) := by simpa [D] using (show
    dist (position z t.2 v) 0 ≤ 2*(1+r) by linarith)
  have hex : ∃ i, D i ≤ 2*(1+r) := ⟨_, hend⟩
  let k := Nat.find hex
  have hk : k ≤ v.length := Nat.find_min' hex hend
  have hfirst : D k ≤ 2*(1+r) := Nat.find_spec hex
  have hprev (i : ℕ) (hi : i < k) : 2*(1+r) < D i := lt_of_not_ge (Nat.find_min hex hi)
  have hdist : 2*(1+r) - 1 ≤ D k := by
    have hne : k ≠ 0 := by
      intro h
      rw [h] at hfirst
      simp only [D, List.take_zero, position_nil] at hfirst
      linarith
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hil : i < v.length := by omega
    have hone : dist (position z t.2 (v.take i)) (position z t.2 (v.take k)) ≤ 1 := by
      rw [hi, List.take_succ_eq_append_getElem hil, position_child]
      exact step_dist _ _
    have htri : D i ≤ 1 + D k := (dist_triangle _ (position z t.2 (v.take k)) _).trans
      (add_le_add hone le_rfl)
    linarith only [hprev i (by omega), htri]
  let w : Generation k := ⟨v.take k, by rw [List.length_take, Nat.min_eq_left hk]⟩
  have ht : v.take k ++ v.drop k ∈ ordinaryTree t.1 := by simpa using hv
  refine ⟨k, w, ⟨Descriptive.Tree.mem_of_append ht, ?_, ?_⟩, ?_⟩
  · rw [linePath_last]
    exact hfirst
  · intro i
    change ¬ dist (position z t.2 ((v.take k).take i)) 0 ≤ 2*(1+r)
    rw [List.take_take, Nat.min_eq_left i.isLt.le]
    exact not_le.mpr (hprev _ i.isLt)
  · let u := position z t.2 (v.take k)
    let a := position 0 (subtree (v.take k) t).2 (v.drop k)
    have hu : dist (u + a) 0 ≤ r := by
      unfold u a
      rw [← position_subtree, List.take_append_drop]
      exact hh
    have htri : D k ≤ dist a 0 + r := by
      refine (dist_triangle u (u + a) 0).trans (add_le_add ?_ hu)
      rw [dist_self_add_right, dist_zero_right]
    unfold radius
    refine le_iSup_of_le (v.drop k) ?_
    rw [ite_eq_left ((mem_subtree t _ _).mp ht).2]
    exact ENNReal.ofReal_le_ofReal (show 1+r ≤ dist a 0 by linarith only [hdist, htri])

private theorem green_on_outer_cube :
    ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 0 ≤ r → ∀ v ∈ Metric.closedBall (0 : Site 5) (2*(1+r)),
      ENNReal.ofReal (b / (1+r)^3) ≤ srwGreen v 0 := by
  obtain ⟨a, ha, hl⟩ := green_lower_graph (d := 5) (by decide)
  refine ⟨a / 11^3, by positivity, fun r hr v hv ↦ ?_⟩
  have hcoord (i : Fin 5) : dist (v i) ((0 : Site 5) i) ≤ 2*(1+r) :=
    (dist_le_pi_dist v 0 i).trans hv
  have hnorm : (graphNorm (v-0) : ℝ) ≤ 5 * (2*(1+r)) := by
    calc
      _ = ∑ i : Fin 5, dist (v i) ((0 : Site 5) i) := by
        simp only [graphNorm, Nat.cast_sum, Int.dist_eq', Int.abs_eq_natAbs,
          Pi.sub_apply, Int.cast_natCast]
      _ ≤ ∑ _i : Fin 5, 2*(1+r) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = _ := by simp [nsmul_eq_mul]
  rw [green_real (by decide)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (hl (v-0))
  rw [div_div, ← mul_pow]
  exact div_le_div_of_nonneg_left ha.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith only [hnorm, hr]) 3)

/-- Lemma `lem:mass`. A visit by any vertex, including a leaf, counts.
The distance on the lattice is the maximum coordinate distance. -/
theorem cube_hit_mass (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → ∀ z : Site 5, 4 * (1+r) ≤ dist z 0 →
      law p 5 {t | ∃ v ∈ ordinaryTree t.1, dist (position z t.2 v) 0 ≤ r} ≤
        ENNReal.ofReal (C * (1+r)) * srwGreen 0 z := by
  obtain ⟨a, ha, _, htail⟩ := survival_radius (d := 5) p
  obtain ⟨b, hb, hgreen⟩ := green_on_outer_cube
  refine ⟨a / b, div_pos ha hb, fun r hr z hz ↦ ?_⟩
  let A := Metric.closedBall (0 : Site 5) (2*(1+r))
  let B := {t : Sample 5 | ENNReal.ofReal (1+r) ≤ radius t}
  let E (m : ℕ) := {t : Sample 5 | 1 ≤ markedEntrantsBy z A m B t}
  have hB : MeasurableSet B := measurableSet_le measurable_const measurable_radius
  have hm : Monotone E := by
    intro m n hmn t ht
    refine le_trans (show 1 ≤ markedEntrantsBy z A m B t from ht) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hmn)) (fun _ _ _ ↦ bot_le)
  have hsub : {t : Sample 5 | ∃ v ∈ ordinaryTree t.1, dist (position z t.2 v) 0 ≤ r} ⊆
      ⋃ m, E m := by
    rintro t ⟨v, hv, hh⟩
    obtain ⟨k, w, hw, hwB⟩ := cube_entrance z r hr hz t v hv hh
    have hmark : t ∈ entrance z A w ∩ subtree w.val ⁻¹' B := ⟨hw, hwB⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change 1 ≤ markedEntrantsBy z A k B t
    unfold markedEntrantsBy
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    refine le_trans ?_ (ENNReal.le_tsum w)
    rw [Set.indicator_of_mem hmark, Pi.one_apply]
  refine (measure_mono hsub).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun m ↦ ?_
  have hE : MeasurableSet (E m) :=
    measurableSet_le measurable_const (measurable_markedEntrantsBy z A m B hB)
  have hprob : law p 5 (E m) ≤ hitBy z A m * law p 5 B := by
    rw [← markedEntrantsBy_mean p z A m B hB, ← lintegral_indicator_one hE]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ E m
    · rw [Set.indicator_of_mem ht, Pi.one_apply]
      exact ht
    · rw [Set.indicator_of_notMem ht]
      exact bot_le
  have hscale : a / (1+r)^2 = b / (1+r)^3 * (a / b * (1+r)) := by
    have hR : 0 < 1+r := by positivity
    field_simp
  refine hprob.trans ((mul_le_mul_right (htail (1+r) (by linarith)) _).trans ?_)
  rw [hscale, ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_comm _ (ENNReal.ofReal _),
    green_symm 0 z]
  exact mul_le_mul_right (hitBy_green_le z 0 A m _ (hgreen r hr)) _

end BRW.Ord
