module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Tactic

@[expose] public section

/-! Finite sums in the conditional segment argument of §3. Fix the
observation and the window of eligible cuts. The lists of attainable cuts,
incident edges and possible retained paths are then finite. Parallel edges
have distinct labels. We include the intervening fixed steps in each path. -/

noncomputable section
open Finset
open scoped Classical

namespace BRW.Simplified.Segment

variable {V A E P : Type*} [Fintype A] [Fintype E] [Fintype P]

/-- The edge orientations and root sides after fixing the observation and a
cutoff window. Only edges incident to those sides need to be listed. -/
structure Window (V A E : Type*) where
  ends : E → V × V
  side : A → Set V
  conductance : E → ℝ
  conductance_pos : ∀ e, 0 < conductance e

variable (W : Window V A E)

/-- The indicator of a vertex being on the root side of a cut. -/
def inside (a : A) (v : V) : ℝ := if v ∈ W.side a then 1 else 0

/-- The outward sign in a fixed reference orientation. -/
def sign (a : A) (e : E) : ℝ := inside W a (W.ends e).1 - inside W a (W.ends e).2

/-- The sum of conductances on the boundary, counting parallel edges individually. -/
def kappa (a : A) : ℝ := ∑ e, if sign W a e = 0 then 0 else W.conductance e

/-- A path between the two ends of the segment. A marked step leaves its own
root side. Unmarked steps are fixed and cross none of the eligible cuts. -/
structure Path (W : Window V A E) where
  length : ℕ
  vertex : ℕ → V
  edge : ℕ → E
  mark : ℕ → Option A
  joins : ∀ j < length,
    W.ends (edge j) = (vertex j, vertex (j+1)) ∨ W.ends (edge j) = (vertex (j+1), vertex j)
  leaves : ∀ j < length, ∀ a, mark j = some a → vertex j ∈ W.side a ∧ vertex (j+1) ∉ W.side a
  fixedStep : ∀ j < length, mark j = none → ∀ a, vertex j ∈ W.side a ↔ vertex (j+1) ∈ W.side a

/-- Evaluation of a cut-and-edge test along the free steps of a path. -/
def pathSum (r : Path W) (f : A → E → ℝ) : ℝ :=
  ∑ j ∈ range r.length, (r.mark j).elim 0 (fun a ↦ f a (r.edge j))

omit [Fintype A] [Fintype E] in
private theorem pathFlux (r : Path W) (a : A) :
    pathSum W r (fun b e ↦ sign W b e * sign W a e) =
      inside W a (r.vertex 0) - inside W a (r.vertex r.length) := by
  have step (j : ℕ) (hj : j < r.length) :
      (r.mark j).elim 0 (fun b ↦ sign W b (r.edge j) * sign W a (r.edge j)) =
        inside W a (r.vertex j) - inside W a (r.vertex (j+1)) := by
    cases h : r.mark j with
    | none => simp [inside, r.fixedStep j hj h a]
    | some b =>
      obtain ⟨hl, hr⟩ := r.leaves j hj b h
      rcases r.joins j hj with h | h <;> simp [sign, inside, h, hl, hr]
  unfold pathSum
  rw [sum_congr rfl fun j hj ↦ step j (mem_range.mp hj)]
  exact sum_range_sub' (fun j ↦ inside W a (r.vertex j)) _

/-- The conditional mass assigned to a particular marked cut and joining edge. -/
def cutEdgeMass (q : P → ℝ) (r : P → Path W) (a : A) (e : E) : ℝ :=
  ∑ i, q i * pathSum W (r i) (fun b f ↦ if a = b ∧ e = f then 1 else 0)

variable (q : P → ℝ) (r : P → Path W)

/-- Integrate any signed test against the conditional marked-cut table. -/
theorem cutEdgeMass_test (f : A → E → ℝ) :
    (∑ a, ∑ e, cutEdgeMass W q r a e * f a e) = ∑ i, q i * pathSum W (r i) f := by
  unfold cutEdgeMass pathSum
  simp_rw [sum_mul, mul_sum, sum_mul]
  calc
    _ = ∑ i, ∑ j ∈ range (r i).length, ∑ a, ∑ e, q i *
        ((r i).mark j).elim 0 (fun b ↦ if a = b ∧ e = (r i).edge j then 1 else 0) * f a e := by
      simp_rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset P))]
      rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset P))]
      apply sum_congr rfl
      intro i _
      simp_rw [sum_comm (s := (univ : Finset E)) (t := range (r i).length)]
      rw [sum_comm (s := (univ : Finset A)) (t := range (r i).length)]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      cases h : (r i).mark j with
      | none => simp
      | some b => simp [ite_and, mul_ite, ite_mul]

/-- The conditional signed current and the conditional mass of a cut. -/
def current (e : E) : ℝ := ∑ a, cutEdgeMass W q r a e * sign W a e

/-- Expected number of retained cuts with the given root side. -/
def cutMass (a : A) : ℝ := ∑ e, cutEdgeMass W q r a e

omit [Fintype A] [Fintype E] in
private theorem mass_nonneg (hq : ∀ i, 0 ≤ q i) (a : A) (e : E) :
    0 ≤ cutEdgeMass W q r a e := by
  unfold cutEdgeMass pathSum
  exact sum_nonneg fun i _ ↦ mul_nonneg (hq i)
    (sum_nonneg fun j _ ↦ by cases (r i).mark j <;> simp [apply_ite])

omit [Fintype A] in
private theorem quotient_nonneg (hq : ∀ i, 0 ≤ q i) (a : A) :
    0 ≤ cutMass W q r a / kappa W a := by
  apply div_nonneg (sum_nonneg fun e _ ↦ mass_nonneg W q r hq a e)
  exact sum_nonneg fun e _ ↦ by split_ifs <;> simp [le_of_lt (W.conductance_pos e)]

/-- Conditional cut mass redistributed over its boundary by conductance. -/
def boundaryMass (a : A) (e : E) : ℝ :=
  if sign W a e = 0 then 0 else (cutMass W q r a / kappa W a) * W.conductance e

/-- The exchange identity tested on a single cut and a single candidate edge
under the conditional path law. Finite linear combinations give all tests. -/
def Exchange : Prop :=
  ∀ a e, cutEdgeMass W q r a e = boundaryMass W q r a e

/-- Sum of reciprocal boundary conductances under the conditional cut law. -/
def reciprocalMean : ℝ := ∑ a, cutMass W q r a / kappa W a

/-- Energy on the finite set of incident edges. -/
def energy (I : E → ℝ) : ℝ := ∑ e, I e ^ 2 / W.conductance e

/-- Flux across a root side, in the chosen reference orientations. -/
def flux (a : A) (I : E → ℝ) : ℝ := ∑ e, I e * sign W a e

private theorem sum_current_mul (u : E → ℝ) :
    (∑ e, current W q r e * u e) =
      ∑ a, ∑ e, cutEdgeMass W q r a e * (sign W a e * u e) := by
  simp only [current, sum_mul, mul_assoc]
  rw [sum_comm]

private theorem pairing (h : Exchange W q r) (I : E → ℝ) :
    (∑ e, current W q r e * (I e / W.conductance e)) =
      ∑ a, (cutMass W q r a / kappa W a) * flux W a I := by
  rw [sum_current_mul]
  apply sum_congr rfl
  intro a _
  rw [flux, mul_sum]
  apply sum_congr rfl
  intro e _
  rw [h, boundaryMass]
  split_ifs with hz
  · simp [hz]
  · field_simp [(W.conductance_pos e).ne']

private theorem currentFlux_le_one (hq : ∀ i, 0 ≤ q i) (hprob : ∑ i, q i = 1) (a : A) :
    flux W a (current W q r) ≤ 1 := by
  rw [flux, sum_current_mul, cutEdgeMass_test, ← hprob]
  apply sum_le_sum
  intro i _
  rw [pathFlux]
  exact mul_le_of_le_one_right (hq i) (by unfold inside; split_ifs <;> norm_num)

/-- The two inequalities of the segment argument at a fixed observation.
The comparator needs unit outward flux on each eligible root side. Edges
elsewhere can only increase its full energy. -/
theorem sandwich (hq : ∀ i, 0 ≤ q i) (hprob : ∑ i, q i = 1) (h : Exchange W q r)
    (K : E → ℝ) (hK : ∀ a, flux W a K = 1) :
    energy W (current W q r) ≤ reciprocalMean W q r ∧ reciprocalMean W q r ≤ energy W K := by
  let J := current W q r
  have hj : energy W J ≤ reciprocalMean W q r := by
    unfold energy
    simp_rw [pow_two, mul_div_assoc]
    rw [show (∑ e, J e * (J e / W.conductance e)) = _ from pairing W q r h J]
    exact sum_le_sum fun a _ ↦ mul_le_of_le_one_right (quotient_nonneg W q r hq a)
      (currentFlux_le_one W q r hq hprob a)
  refine ⟨hj, ?_⟩
  have hpair := pairing W q r h K
  simp only [hK, mul_one] at hpair
  have hsq : 2 * (∑ e, J e * (K e / W.conductance e)) ≤ energy W J + energy W K := by
    rw [mul_sum, energy, energy, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (J e - K e)]) (W.conductance_pos e).le
  change (∑ e, J e * (K e / W.conductance e)) = reciprocalMean W q r at hpair
  linarith

open MeasureTheory
open scoped ENNReal

/-- Localizing the exchange identity to observed events and individual
cut-edge pairs yields the segment inequalities simultaneously for every
unit-flux comparator, on one full-measure set of observations. The finite
path distribution is conditional on the observation and may vary with it. -/
theorem sandwich_ae_of_exchange {O : Type*} [MeasurableSpace O] (μ : Measure O) [SigmaFinite μ]
    (windows : O → Window V A E) (laws : O → P → ℝ) (paths : ∀ o, P → Path (windows o))
    (hprob : ∀ᵐ o ∂μ, (∀ i, 0 ≤ laws o i) ∧ ∑ i, laws o i = 1)
    (hl : ∀ a e, AEMeasurable
      (fun o ↦ ENNReal.ofReal (cutEdgeMass (windows o) (laws o) (paths o) a e)) μ)
    (hr : ∀ a e, AEMeasurable
      (fun o ↦ ENNReal.ofReal (boundaryMass (windows o) (laws o) (paths o) a e)) μ)
    (hex : ∀ a e (s : Set O), MeasurableSet s →
      (∫⁻ o in s, ENNReal.ofReal (cutEdgeMass (windows o) (laws o) (paths o) a e) ∂μ) =
       ∫⁻ o in s, ENNReal.ofReal (boundaryMass (windows o) (laws o) (paths o) a e) ∂μ) :
    ∀ᵐ o ∂μ, ∀ K : E → ℝ, (∀ a, flux (windows o) a K = 1) →
      energy (windows o) (current (windows o) (laws o) (paths o)) ≤
        reciprocalMean (windows o) (laws o) (paths o) ∧
      reciprocalMean (windows o) (laws o) (paths o) ≤ energy (windows o) K := by
  have hcoord : ∀ᵐ o ∂μ, ∀ a e,
      ENNReal.ofReal (cutEdgeMass (windows o) (laws o) (paths o) a e) =
      ENNReal.ofReal (boundaryMass (windows o) (laws o) (paths o) a e) :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun e ↦
      ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (hl a e) (hr a e) (fun s hs _ ↦ hex a e s hs)
  filter_upwards [hprob, hcoord] with o hp ho
  apply sandwich _ _ _ hp.1 hp.2
  intro a e
  have hb : 0 ≤ boundaryMass (windows o) (laws o) (paths o) a e := by
    unfold boundaryMass
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (quotient_nonneg _ _ _ hp.1 a) ((windows o).conductance_pos e).le
  simpa only [ENNReal.toReal_ofReal (mass_nonneg _ _ _ hp.1 a e), ENNReal.toReal_ofReal hb]
    using congrArg ENNReal.toReal (ho a e)

end BRW.Simplified.Segment

namespace BRW.Simplified.Segment

variable {V A E : Type*}

/-- The free steps of an infinite ray selected by the two score cutoffs. -/
def retained (mark : ℕ → Option A) (score : A → ℝ) (s t : ℝ) : Set ℕ :=
  {n | ∃ a, mark n = some a ∧ s < score a ∧ score a ≤ t}

/-- Localization in a finite observed vertex set makes the retained indices
finite on an injective ray. All free indices between the first and last
retained indices are retained as well. -/
theorem retained_window (W : Window V A E) (v : ℕ → V) (hv : Function.Injective v)
    (mark : ℕ → Option A) (score : A → ℝ) (s t : ℝ)
    (own : ∀ n a, mark n = some a → v n ∈ W.side a)
    (nested : ∀ m n a b, m ≤ n → mark m = some a → mark n = some b → W.side a ⊆ W.side b)
    (monoScore : ∀ a b, W.side a ⊆ W.side b → score a ≤ score b)
    (B : Finset V) (bound : ∀ n a, mark n = some a → score a ≤ t → W.side a ⊆ B) :
    (retained mark score s t).Finite ∧
    ∀ l u, l ∈ retained mark score s t → u ∈ retained mark score s t →
      ∀ n a, l ≤ n → n ≤ u → mark n = some a → n ∈ retained mark score s t := by
  constructor
  · refine (B.finite_toSet.preimage hv.injOn).subset ?_
    rintro n ⟨a,ha,_,ht⟩
    exact bound n a ha ht (own n a ha)
  · rintro l u ⟨b,hb,hs,_⟩ ⟨c,hc,_,ht⟩ n a hl hu ha
    exact ⟨a,ha, hs.trans_le (monoScore b a (nested l n b a hl hb ha)),
      (monoScore a c (nested n u a c hu ha hc)).trans ht⟩

/-- Cutting the infinite ray to a finite path preserves exactly its retained
free marks. Every omitted step between the endpoints is a fixed step. The
identity applies to any cut-and-edge test including signed tests. -/
theorem exists_path_of_ray (W : Window V A E) (v : ℕ → V) (e : ℕ → E) (hv : Function.Injective v)
    (mark : ℕ → Option A) (score : A → ℝ) (s t : ℝ)
    (joins : ∀ n, W.ends (e n) = (v n,v (n+1)) ∨ W.ends (e n) = (v (n+1),v n))
    (leaves : ∀ n a, mark n = some a → v n ∈ W.side a ∧ v (n+1) ∉ W.side a)
    (fixedStep : ∀ n, mark n = none → ∀ a, v n ∈ W.side a ↔ v (n+1) ∈ W.side a)
    (nested : ∀ m n a b, m ≤ n → mark m = some a → mark n = some b → W.side a ⊆ W.side b)
    (monoScore : ∀ a b, W.side a ⊆ W.side b → score a ≤ score b)
    (B : Finset V) (bound : ∀ n a, mark n = some a → score a ≤ t → W.side a ⊆ B) :
    ∃ r : Path W, ∀ f : A → E → ℝ, pathSum W r f =
      ∑' n, if n ∈ retained mark score s t then (mark n).elim 0 (fun a ↦ f a (e n)) else 0 := by
  obtain ⟨hfin,hmid⟩ := retained_window W v hv mark score s t (fun n a h ↦ (leaves n a h).1) nested monoScore B bound
  let I := hfin.toFinset
  have hI (n) : n ∈ I ↔ n ∈ retained mark score s t := Set.Finite.mem_toFinset _
  by_cases hn : I.Nonempty
  · let l := I.min' hn
    let u := I.max' hn
    let k := u+1-l
    let r : Path W := {
      length := k, vertex := fun j ↦ v (l+j), edge := fun j ↦ e (l+j), mark := fun j ↦ mark (l+j)
      joins := fun j _ ↦ joins (l+j)
      leaves := fun j _ a h ↦ leaves (l+j) a h
      fixedStep := fun j _ h ↦ fixedStep (l+j) h }
    have hl : l ∈ I := min'_mem _ _
    have hu : u ∈ I := max'_mem _ _
    have hlu : l ≤ u := min'_le _ _ hu
    refine ⟨r, fun f ↦ ?_⟩
    let g (n : ℕ) := if n ∈ retained mark score s t then (mark n).elim 0 (fun a ↦ f a (e n)) else 0
    have hzero (n : ℕ) (h : n ∉ Finset.Ico l (u+1)) : g n = 0 := by
      refine ite_eq_right fun hn ↦ h (mem_Ico.mpr ⟨min'_le _ _ ((hI n).mpr hn),
        Nat.lt_succ_of_le (le_max' _ _ ((hI n).mpr hn))⟩)
    change (∑ j ∈ range k, (mark (l+j)).elim 0 (fun a ↦ f a (e (l+j)))) = ∑' n, g n
    rw [tsum_eq_sum hzero, sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro j hj
    by_cases h : l+j ∈ retained mark score s t
    · simp only [g, ite_eq_left h]
    · have he : mark (l+j) = none := by
        cases hm : mark (l+j) with
        | none => rfl
        | some a =>
          have hj' := mem_range.mp hj
          exact (h (hmid l u ((hI _).mp hl) ((hI _).mp hu) (l+j) a (by omega)
            (by dsimp [k] at hj'; omega) hm)).elim
      simp only [g,ite_eq_right h,he,Option.elim_none]
  · have hnot (n : ℕ) : n ∉ retained mark score s t := fun h ↦ hn ⟨_,(hI n).mpr h⟩
    let r : Path W := {
      length := 0, vertex := v, edge := e, mark := mark
      joins := fun j _ ↦ joins j
      leaves := fun j _ ↦ leaves j
      fixedStep := fun j _ ↦ fixedStep j }
    exact ⟨r,fun f ↦ by simp [pathSum,r,hnot]⟩

end BRW.Simplified.Segment
