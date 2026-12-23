module

public import BRW.SimplifiedForestFrontier
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! Transfer of a uniform ordinary-forest tail to the side children of a
Kesten tree. The initial step of each side child has already been revealed. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified
open Exploration
open BRW.Five (avoids)
open private measurableSet_avoids readField_preserving splitField_preserving
  from BRW.ProofEmptyBondOccupation

/-- The specified bond is avoided by every ordinary tree while their total
visit vector in the given cube has norm strictly greater than t r³. -/
def forestHole {n : ℕ} (x : Fin n → Site 5) (z b e : Site 5) (r t : ℝ) : Set (Fin n → Ord.Sample 5) :=
  {T | (∀ i, T i ∈ avoids b e (x i)) ∧ ENNReal.ofReal ((t*r^3)^2) < forestSquare x (latticeCube z r) T}

/-- The finite-forest avoidance and occupation test is measurable. -/
theorem measurableSet_forestHole {n : ℕ} (x : Fin n → Site 5) (z b e : Site 5) (r t : ℝ) :
    MeasurableSet (forestHole x z b e r t) := by
  have hm : MeasurableSet {T : Fin n → Ord.Sample 5 | ∀ i, T i ∈ avoids b e (x i)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_avoids _ _ _)
  exact hm.inter (measurableSet_lt measurable_const (Finset.measurable_sum _ fun w _ ↦
    (Finset.measurable_sum _ fun i _ ↦ (Ord.measurable_visits (x i) w).comp (measurable_pi_apply i)).pow_const 2))

/-- The bound uniform in the list of roots in the finite-forest paragraph
of Lemma 5.2. The number of roots and their sites are arbitrary. -/
def ForestHoleTail (p : CriticalOffspring) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (x : Fin n → Site 5) (z b e : Site 5) (r t : ℝ),
    1 ≤ r → 1 ≤ t → (lattice 5).Adj b e → b ∈ latticeCube z r → e ∈ latticeCube z r →
      forestLaw p n (forestHole x z b e r t) ≤ ENNReal.ofReal (C*Real.exp (-c*t))

/-- A forest hole event is invariant under replacing each unused step at
the empty word by the default root label. -/
theorem forestHole_asTrees {n : ℕ} (T : Fin n → Ord.Sample 5) (x : Fin n → Site 5)
    (z b e : Site 5) (r t : ℝ) : asTrees (freshFields T) ∈ forestHole x z b e r t ↔ T ∈ forestHole x z b e r t := by
  have hp i : position (x i) (asTrees (freshFields T) i).2 = position (x i) (T i).2 :=
    funext (position_asTrees T i (x i))
  have ho i : (asTrees (freshFields T) i).1 = (T i).1 := rfl
  simp only [forestHole,Set.mem_ofPred_eq,forestSquare,Ord.visits,avoids,ho,hp]

/-- The incoming directions at the roots of a finite forest are jointly
independent of all offspring and strictly descendant direction fields. -/
theorem entrances_preserving (p : CriticalOffspring) (n : ℕ) :
    MeasurePreserving (fun T : Fin n → Ord.Sample 5 ↦ (fun i ↦ (T i).2 [],freshFields T)) (forestLaw p n)
      ((BranchingProcess.fieldMeasure (stepLaw 5)).prod ((BranchingProcess.fieldMeasure p.μ.toMeasure).prod
        (BranchingProcess.fieldMeasure (ι := ChildAddress n) (stepLaw 5)))) := by
  let addr : Fin n ⊕ ChildAddress n → Address n := Sum.elim (fun i ↦ (i,[])) (fun q ↦ (q.1,q.2.1::q.2.2))
  have hinj : Function.Injective addr := by
    rintro (i | ⟨i,j,w⟩) (u | ⟨u,v,l⟩) h <;> simp_all [addr]
  let α := BranchingProcess.fieldMeasure (ι := Address n) p.μ.toMeasure
  let β := BranchingProcess.fieldMeasure (ι := Fin n) (stepLaw 5)
  let γ := BranchingProcess.fieldMeasure (ι := ChildAddress n) (stepLaw 5)
  have hswap : MeasurePreserving (Prod.swap : _ × _ → _ × _) (α.prod β) (β.prod α) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  exact (measurePreserving_prodAssoc β α γ).comp ((hswap.prod (MeasurePreserving.id γ)).comp
    (((measurePreserving_prodAssoc α β γ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id α).prod (splitField_preserving (stepLaw 5) addr hinj)).comp (forest_flatten p n))))

/-- A uniform tail for deterministic lists of roots is still valid when the
site of each root includes its actual incoming step from a fixed parent. -/
theorem forestHole_with_entrances (p : CriticalOffspring) {n : ℕ} (x : Fin n → Site 5)
    (z b e : Site 5) (r t : ℝ) (a : ℝ≥0∞)
    (hb : ∀ y : Fin n → Site 5, forestLaw p n (forestHole y z b e r t) ≤ a) :
    forestLaw p n {T | T ∈ forestHole (fun i ↦ x i + dirVec ((T i).2 [])) z b e r t} ≤ a := by
  let ν := BranchingProcess.fieldMeasure (ι := Fin n) (stepLaw 5)
  let η := (BranchingProcess.fieldMeasure (ι := Address n) p.μ.toMeasure).prod
    (BranchingProcess.fieldMeasure (ι := ChildAddress n) (stepLaw 5))
  let B (d : Fin n → Dir 5) := forestHole (fun i ↦ x i + dirVec (d i)) z b e r t
  let A := {q : (Fin n → Dir 5) × Descendants n | asTrees q.2 ∈ B q.1}
  have hm : MeasurableSet A := by
    have he : A = ⋃ d, {d} ×ˢ (asTrees ⁻¹' B d) := by ext q; simp [A]
    rw [he]
    exact MeasurableSet.iUnion fun d ↦ (measurableSet_singleton d).prod
      ((measurable_asTrees n) (measurableSet_forestHole _ _ _ _ _ _))
  have he : {T : Fin n → Ord.Sample 5 | T ∈ forestHole (fun i ↦ x i + dirVec ((T i).2 [])) z b e r t} =
      (fun T : Fin n → Ord.Sample 5 ↦ (fun i ↦ (T i).2 [],freshFields T)) ⁻¹' A :=
    Set.ext fun T ↦ (forestHole_asTrees T _ _ _ _ _ _).symm
  rw [he,(entrances_preserving p n).measure_preimage hm.nullMeasurableSet,Measure.prod_apply hm]
  change (∫⁻ d, η (asTrees ⁻¹' B d) ∂ν) ≤ a
  have hbound d : η (asTrees ⁻¹' B d) ≤ a := by
    rw [← (freshFields_preserving p n).measure_preimage
      ((measurable_asTrees n) (measurableSet_forestHole _ _ _ _ _ _)).nullMeasurableSet]
    have hE : freshFields ⁻¹' (asTrees ⁻¹' B d) = B d := Set.ext fun T ↦ forestHole_asTrees T _ _ _ _ _ _
    rw [hE]; exact hb _
  exact (lintegral_mono hbound).trans_eq (by simp [ν])

end BRW.Simplified
