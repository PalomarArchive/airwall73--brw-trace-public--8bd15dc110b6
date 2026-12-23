module

public import BRW.SimplifiedHole
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! Conditional law of the unread ordinary trees on a finite exploration
frontier in §5.2. The step entering each pending root can already have been
read; the fresh field contains its offspring and all strictly descendant steps. -/

noncomputable section
open LatticeProb MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace BRW.Simplified
namespace Exploration
open private splitField_preserving readField_preserving from BRW.ProofEmptyBondOccupation

/-- Address of a particle in a forest with n initial roots. -/
abbrev Address (n : ℕ) := Fin n × List ℕ

/-- Strictly descendant edge indices, excluding the incoming edge at a root. -/
abbrev ChildAddress (n : ℕ) := Fin n × (ℕ × List ℕ)

/-- The full offspring field and all used direction coordinates of k ordinary trees. -/
abbrev Descendants (k : ℕ) := (Address k → ℕ) × (ChildAddress k → Dir 5)

/-- Read every offspring coordinate and each nonroot step from a fresh forest. -/
def freshFields {k : ℕ} (T : Fin k → Ord.Sample 5) : Descendants k :=
  (fun a ↦ (T a.1).1 a.2, fun q ↦ (T q.1).2 (q.2.1 :: q.2.2))

/-- Flattening the finite independent forest gives two independent iid fields
on tree addresses, for offspring numbers and incoming edge directions. -/
theorem forest_flatten (p : CriticalOffspring) (n : ℕ) :
    MeasurePreserving (fun T : Fin n → Ord.Sample 5 ↦
      (fun a : Address n ↦ (T a.1).1 a.2,fun a : Address n ↦ (T a.1).2 a.2)) (forestLaw p n)
      ((BranchingProcess.fieldMeasure p.μ.toMeasure).prod (BranchingProcess.fieldMeasure (stepLaw 5))) := by
  have h := measurePreserving_arrowProdEquivProdArrow OffspringField (StepField 5) (Fin n)
    (fun _ ↦ ordinaryLaw p) (fun _ ↦ edgeStepLaw 5)
  have hc {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] :
      MeasurePreserving (MeasurableEquiv.curry (Fin n) (List ℕ) A).symm
        (Measure.pi (fun _ : Fin n ↦ BranchingProcess.fieldMeasure μ))
        (BranchingProcess.fieldMeasure (ι := Address n) μ) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).symm.measurable,?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry_symm (fun (_ : Fin n) (_ : List ℕ) ↦ μ)
  unfold forestLaw BranchingProcess.fieldMeasure
  rw [Measure.infinitePi_eq_pi]
  exact ((hc p.μ.toMeasure).prod (hc (stepLaw 5))).comp h

/-- All coordinates actually used by descendants still have their product law
when the unused incoming labels of the fresh roots are omitted. -/
theorem freshFields_preserving (p : CriticalOffspring) (k : ℕ) :
    MeasurePreserving freshFields (forestLaw p k) ((BranchingProcess.fieldMeasure p.μ.toMeasure).prod
      (BranchingProcess.fieldMeasure (ι := ChildAddress k) (stepLaw 5))) := by
  let d (q : ChildAddress k) : Address k := (q.1,q.2.1 :: q.2.2)
  have hd : Function.Injective d := by
    rintro ⟨i,j,w⟩ ⟨i',j',w'⟩ hh
    obtain ⟨rfl,h⟩ := Prod.mk.inj hh
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    rfl
  exact ((MeasurePreserving.id _).prod (readField_preserving (stepLaw 5) d hd)).comp (forest_flatten p k)

/-- Reordering four independent factors groups the two parts of the explored
history together and the two parts of the unread forest together. -/
theorem regroup_fields {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (fun q : (A × B) × (C × D) ↦ ((q.1.1,q.2.1),(q.1.2,q.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have hswap : MeasurePreserving (Prod.swap : B × C → C × B) (b.prod c) (c.prod b) := ⟨measurable_swap,Measure.prod_swap⟩
  have hmid := (measurePreserving_prodAssoc c b d).comp
    ((hswap.prod (MeasurePreserving.id d)).comp ((measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id a).prod hmid).comp (measurePreserving_prodAssoc a b (c.prod d)))

/-- A fixed finite exploration record reads degrees on P and directions on
E. The address maps certify that the k listed subtrees are disjoint and none
of their unread coordinates was exposed in this record. -/
structure Frontier (n k : ℕ) where
  roots : Fin k → Address n
  degrees : Finset (Address n)
  steps : Finset (Address n)
  degree_inj : Function.Injective (Sum.elim (fun a : degrees ↦ a.val)
    (fun a : Address k ↦ ((roots a.1).1,(roots a.1).2 ++ a.2)))
  step_inj : Function.Injective (Sum.elim (fun a : steps ↦ a.val)
    (fun a : ChildAddress k ↦ ((roots a.1).1,(roots a.1).2 ++ a.2.1 :: a.2.2)))

/-- Values already revealed in the forest, including the steps locating the frontier. -/
def history {n k : ℕ} (F : Frontier n k) (T : Fin n → Ord.Sample 5) :
    (F.degrees → ℕ) × (F.steps → Dir 5) :=
  (fun a ↦ (T a.val.1).1 a.val.2,fun a ↦ (T a.val.1).2 a.val.2)

/-- The actual descendant coordinates of each unprocessed address in the same forest. -/
def pendingFields {n k : ℕ} (F : Frontier n k) (T : Fin n → Ord.Sample 5) : Descendants k :=
  (fun a ↦ (T (F.roots a.1).1).1 ((F.roots a.1).2 ++ a.2),
   fun a ↦ (T (F.roots a.1).1).2 ((F.roots a.1).2 ++ a.2.1 :: a.2.2))

/-- Exact joint factorization of a finite exploration history and all the
pending descendant data for a fixed frontier. -/
theorem frontier_preserving (p : CriticalOffspring) {n k : ℕ} (F : Frontier n k) :
    MeasurePreserving (fun T ↦ (history F T,pendingFields F T)) (forestLaw p n)
      (((BranchingProcess.fieldMeasure p.μ.toMeasure).prod (BranchingProcess.fieldMeasure (stepLaw 5))).prod
        ((BranchingProcess.fieldMeasure p.μ.toMeasure).prod (BranchingProcess.fieldMeasure (stepLaw 5)))) := by
  have hC := splitField_preserving p.μ.toMeasure _ F.degree_inj
  have hS := splitField_preserving (stepLaw 5) _ F.step_inj
  exact (regroup_fields _ _ _ _).comp ((hC.prod hS).comp (forest_flatten p n))

/-- On each stopping history determined by already-read coordinates, even a
history describing the frontier locations, the remaining subtrees have exactly
the product law of fresh ordinary trees, with their known entrances kept fixed. -/
theorem frontier_restart (p : CriticalOffspring) {n k : ℕ} (F : Frontier n k)
    {H : Set ((F.degrees → ℕ) × (F.steps → Dir 5))} (hH : MeasurableSet H)
    {B : Set (Descendants k)} (hB : MeasurableSet B) :
    forestLaw p n ((history F ⁻¹' H) ∩ (pendingFields F ⁻¹' B)) =
      forestLaw p n (history F ⁻¹' H) * forestLaw p k (freshFields ⁻¹' B) := by
  have hf := frontier_preserving p F
  have he := hf.measure_preimage (hH.prod hB).nullMeasurableSet
  have hhist := hf.measure_preimage (hH.prod MeasurableSet.univ).nullMeasurableSet
  rw [Measure.prod_prod] at he hhist
  have hh : ((fun T ↦ (history F T,pendingFields F T)) ⁻¹' (H ×ˢ Set.univ)) = history F ⁻¹' H := by ext; simp
  rw [hh,measure_univ,mul_one] at hhist
  rw [hhist,(freshFields_preserving p k).measure_preimage hB.nullMeasurableSet]
  exact he

/-- Reconstruct full ordinary samples from the descendant fields; only the
unused incoming direction at the empty address is assigned a default. -/
def asTrees {k : ℕ} (Y : Descendants k) (i : Fin k) : Ord.Sample 5 :=
  (fun w ↦ Y.1 (i,w),fun w ↦ match w with
    | [] => default
    | j :: u => Y.2 (i,j,u))

/-- Decoding an unread forest into ordinary samples is measurable. -/
theorem measurable_asTrees (k : ℕ) : Measurable (asTrees (k := k)) := by
  apply Measurable.of_eval; intro i
  apply Measurable.prodMk
  · exact Measurable.of_eval fun w ↦ (measurable_pi_apply _).comp measurable_fst
  · apply Measurable.of_eval
    intro w
    cases w with
    | nil => exact measurable_const
    | cons j u => exact (measurable_pi_apply _).comp measurable_snd

open BRW.Five (avoids)
open private measurableSet_avoids from BRW.ProofEmptyBondOccupation

/-- The full spatial positions after decoding a fresh forest agree at every address. -/
theorem position_asTrees {k : ℕ} (T : Fin k → Ord.Sample 5) (i : Fin k) (x : Site 5) (w : List ℕ) :
    position x (asTrees (freshFields T) i).2 w = position x (T i).2 w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    rw [position_child,position_child,ih]
    have hd : (asTrees (freshFields T) i).2 (w++[j]) = (T i).2 (w++[j]) := by cases w <;> rfl
    rw [hd]

/-- The two events permitting a further exploration round, tested on a named
finite list of starting sites in the same forest. -/
def restartEvent (p : CriticalOffspring) {k : ℕ} (x : Fin k → Site 5) (z b e : Site 5)
    (r A : ℝ) : Set (Fin k → Ord.Sample 5) :=
  {T | ENNReal.ofReal ((A*r^3)^2) ≤ forestSquare x (latticeCube z r) T} ∪
    {T | 1 ≤ ∑ i, bondHit p b e (x i) ∧ ∀ i, T i ∈ avoids b e (x i)}

/-- The restart test is measurable in the offspring and the steps below the pending roots. -/
theorem measurableSet_restartEvent (p : CriticalOffspring) {k : ℕ} (x : Fin k → Site 5)
    (z b e : Site 5) (r A : ℝ) : MeasurableSet (restartEvent p x z b e r A) := by
  have hv : Measurable (forestSquare x (latticeCube z r)) := Finset.measurable_sum _ fun v _ ↦
    (Finset.measurable_sum _ fun i _ ↦ (Ord.measurable_visits _ _).comp (measurable_pi_apply i)).pow_const 2
  apply (measurableSet_le measurable_const hv).union
  apply (MeasurableSet.const _).inter
  change MeasurableSet {T : Fin k → Ord.Sample 5 | ∀ i, T i ∈ avoids b e (x i)}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_avoids _ _ _)

/-- The unused incoming step has no effect on either the visit vector or avoidance. -/
theorem restartEvent_asTrees (p : CriticalOffspring) {k : ℕ} (x : Fin k → Site 5) (z b e : Site 5)
    (r A : ℝ) (T : Fin k → Ord.Sample 5) :
    asTrees (freshFields T) ∈ restartEvent p x z b e r A ↔ T ∈ restartEvent p x z b e r A := by
  have hp (i) : position (x i) (asTrees (freshFields T) i).2 = position (x i) (T i).2 := funext (position_asTrees T i (x i))
  have ht (i) : (asTrees (freshFields T) i).1 = (T i).1 := rfl
  simp only [restartEvent,Set.mem_union,Set.mem_ofPred_eq,forestSquare,Ord.visits,avoids,ht,hp]

/-- Conditional one-half bound for a new batch drawn from the original
forest after any fixed finite record selecting its roots and entrance sites. -/
theorem frontier_round_restart_le_half (p : CriticalOffspring) : ∃ A : ℝ, 0 < A ∧
    ∀ {n k : ℕ} (F : Frontier n k) (H : Set ((F.degrees → ℕ) × (F.steps → Dir 5))), MeasurableSet H →
      ∀ (x : Fin k → Site 5) (z b e : Site 5) (r : ℝ), 1 ≤ r → (lattice 5).Adj b e →
        b ∈ latticeCube z r → e ∈ latticeCube z r → (∑ i, bondHit p b e (x i)) ≤ 2 →
        forestLaw p n ((history F ⁻¹' H) ∩ (pendingFields F ⁻¹' (asTrees ⁻¹' restartEvent p x z b e r A))) ≤
          forestLaw p n (history F ⁻¹' H) * ENNReal.ofReal (1/2) := by
  obtain ⟨A,hA,hr⟩ := forest_round_restart_le_half p
  refine ⟨A,hA,fun F H hH x z b e r hr' hbe hb he hM ↦ ?_⟩
  rw [frontier_restart p F hH ((measurable_asTrees _) (measurableSet_restartEvent _ _ _ _ _ _ _))]
  have hE : freshFields ⁻¹' (asTrees ⁻¹' restartEvent p x z b e r A) = restartEvent p x z b e r A :=
    Set.ext fun T ↦ restartEvent_asTrees p x z b e r A T
  rw [hE]
  exact mul_le_mul_right (hr x z b e r hr' hbe hb he hM) _

/-- A branch of a countable stopping history. The starting sites and the
addresses of this selected batch can vary between branches. -/
structure RoundRecord (p : CriticalOffspring) (n : ℕ) (b e : Site 5) where
  size : ℕ
  frontier : Frontier n size
  values : Set ((frontier.degrees → ℕ) × (frontier.steps → Dir 5))
  measurable_values : MeasurableSet values
  starts : Fin size → Site 5
  mass_le : (∑ i, bondHit p b e (starts i)) ≤ 2

/-- Event in the original sample described by one branch of the search. -/
def recordEvent {p n b e} (q : RoundRecord p n b e) : Set (Fin n → Ord.Sample 5) :=
  history q.frontier ⁻¹' q.values

/-- The restart test applied to the same forest on the specified history branch. -/
def recordRestart {p n b e} (q : RoundRecord p n b e) (z : Site 5) (r A : ℝ) : Set (Fin n → Ord.Sample 5) :=
  recordEvent q ∩ pendingFields q.frontier ⁻¹' (asTrees ⁻¹' restartEvent p q.starts z b e r A)

/-- A stopping history may select among countably many frontiers. At every
stage, let the disjoint finite histories describe the active samples and let
the next stage be contained in their restart events. The chance of reaching
stage j in this single forest is at most 2⁻ʲ. -/
theorem stoppingRounds_geometric (p : CriticalOffspring) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (z b e : Site 5) (r : ℝ), 1 ≤ r → (lattice 5).Adj b e →
      b ∈ latticeCube z r → e ∈ latticeCube z r →
      ∀ (I : ℕ → Type) [∀ j, Countable (I j)] (q : ∀ j, I j → RoundRecord p n b e),
        (∀ j, Pairwise (fun a a' ↦ Disjoint (recordEvent (q j a)) (recordEvent (q j a')))) →
        (∀ j, (⋃ a, recordEvent (q (j+1) a)) ⊆ ⋃ a, recordRestart (q j a) z r A) →
        ∀ j, forestLaw p n (⋃ a, recordEvent (q j a)) ≤ (ENNReal.ofReal (1/2))^j := by
  obtain ⟨A,hA,hhalf⟩ := frontier_round_restart_le_half p
  refine ⟨A,hA,fun n z b e r hr ha hb he I _ q hd hnext j ↦ ?_⟩
  let μ := forestLaw p n
  have : IsProbabilityMeasure μ := by dsimp [μ,forestLaw]; infer_instance
  have hm j (a : I j) : MeasurableSet (recordEvent (q j a)) :=
    (measurable_fst.comp (frontier_preserving p (q j a).frontier).measurable) (q j a).measurable_values
  induction j with
  | zero => simpa only [pow_zero] using (measure_mono (μ := μ) (Set.subset_univ _)).trans_eq measure_univ
  | succ j ih =>
    calc
      _ ≤ ∑' a, μ (recordRestart (q j a) z r A) := (measure_mono (hnext j)).trans (measure_iUnion_le _)
      _ ≤ ∑' a, μ (recordEvent (q j a)) * ENNReal.ofReal (1/2) :=
        ENNReal.tsum_le_tsum fun a ↦ hhalf (q j a).frontier _ (q j a).measurable_values
          (q j a).starts z b e r hr ha hb he (q j a).mass_le
      _ = μ (⋃ a, recordEvent (q j a)) * ENNReal.ofReal (1/2) := by
        rw [ENNReal.tsum_mul_right,measure_iUnion (hd j) (hm j)]
      _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_left ih _

end Exploration
end BRW.Simplified
