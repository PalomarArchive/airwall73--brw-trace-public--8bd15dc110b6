module

public import BranchingProcess.Field
public import BranchingProcess.Sample
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-! Critical offspring laws and the marked Kesten tree of Dec23 §1.1.
The library's `BranchingProcess.sample` uses a fixed finite alphabet. We use its
product-field construction on words over ℕ to allow unbounded offspring counts. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BRW

/-- The centered second moment at mean one, with divergence recorded by infinity. -/
def centeredSecondMoment (μ : PMF ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) - 1) ^ 2) * μ k

/-- The offspring assumptions of the paper. -/
structure CriticalOffspring where
  μ : PMF ℕ
  critical : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) = 1
  variance_pos : 0 < centeredSecondMoment μ
  variance_lt_top : centeredSecondMoment μ < ∞

abbrev CriticalOffspring.variance (p : CriticalOffspring) : ℝ≥0∞ := centeredSecondMoment p.μ

/-- The probability generating function on the closed unit interval. -/
def CriticalOffspring.pgf (p : CriticalOffspring) (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑' k : ℕ, (p.μ k).toReal * (t : ℝ) ^ k

/-- The offspring distribution along the spine. -/
def CriticalOffspring.sizeBiased (p : CriticalOffspring) : PMF ℕ :=
  ⟨fun k ↦ (k : ℝ≥0∞) * p.μ k, ENNReal.summable.hasSum_iff.mpr p.critical⟩

/-- A spine family records its size and the index of its continuing child. -/
def MarkedFamily := (k : ℕ) × Fin k

instance : MeasurableSpace MarkedFamily := ⊤
instance : DiscreteMeasurableSpace MarkedFamily := ⟨fun _ ↦ trivial⟩
instance : Countable MarkedFamily := inferInstanceAs (Countable ((k : ℕ) × Fin k))

/-- Each ordered mark in a family of size `k` has mass `p k`. Thus summing over
its `k` choices gives the size bias and, given the size, each mark is uniform. -/
def CriticalOffspring.markedLaw (p : CriticalOffspring) : PMF MarkedFamily :=
  ⟨fun m ↦ p.μ m.1, ENNReal.summable.hasSum_iff.mpr <| by
    change (∑' m : (k : ℕ) × Fin k, p.μ m.1) = 1
    rw [ENNReal.tsum_sigma']
    simpa [tsum_fintype, nsmul_eq_mul] using p.critical⟩

theorem CriticalOffspring.markedLaw_size (p : CriticalOffspring) :
    p.markedLaw.map (fun m ↦ m.1) = p.sizeBiased := by
  ext k
  rw [PMF.map_apply]
  change (∑' m : (n : ℕ) × Fin n,
    @ite ℝ≥0∞ (k = m.1) (Classical.propDecidable _) (p.μ m.1) 0) = k * p.μ k
  rw [ENNReal.tsum_sigma']
  simp [tsum_fintype, nsmul_eq_mul]

/-- A field assigns an offspring number to every potential parent. Words are
written in root-to-leaf order, and children are indexed from zero. -/
abbrev OffspringField := List ℕ → ℕ

/-- The Galton–Watson genealogy as a deterministic function of the offspring field. -/
def ordinaryTree (c : OffspringField) : Descriptive.tree ℕ :=
  ⟨{v | ∀ i : Fin v.length, v[i] < c (v.take i)}, by
    intro v j h i
    have hl : (i : ℕ) < (v ++ [j]).length := by simp
    simpa only [Fin.getElem_fin, List.getElem_append_left i.isLt, List.take_append_of_le_length i.isLt.le]
      using h ⟨i, hl⟩⟩

@[simp] theorem root_mem_ordinaryTree (c : OffspringField) : [] ∈ ordinaryTree c := by
  intro i
  exact Fin.elim0 i

theorem child_mem_ordinaryTree (c : OffspringField) (v : List ℕ) (j : ℕ) :
    v ++ [j] ∈ ordinaryTree c ↔ v ∈ ordinaryTree c ∧ j < c v := by
  constructor
  · intro h
    refine ⟨Descriptive.Tree.mem_of_append h, ?_⟩
    have hl : v.length < (v ++ [j]).length := by simp
    simpa [List.getElem_append_right le_rfl, List.take_append_of_le_length le_rfl]
      using h ⟨v.length, hl⟩
  · rintro ⟨hv, hj⟩ i
    by_cases hi : (i : ℕ) < v.length
    · simpa [List.getElem_append_left hi, List.take_append_of_le_length hi.le] using hv ⟨i, hi⟩
    · have hlen := i.isLt
      simp only [List.length_append, List.length_singleton] at hlen
      have eq : (i : ℕ) = v.length := by omega
      simpa [eq, List.getElem_append_right le_rfl, List.take_append_of_le_length le_rfl] using hj

/-- On the bounded alphabet the new sample has exactly the library's membership criterion. -/
theorem mem_ordinaryTree_bounded {N : ℕ} (c : OffspringField) (v : BranchingProcess.Word N) :
    v.map Fin.val ∈ ordinaryTree c ↔
      v ∈ BranchingProcess.sample (fun w : BranchingProcess.Word N ↦ c (w.map Fin.val)) := by
  rw [BranchingProcess.mem_sample_iff']
  constructor
  · intro h i hi
    have hl : i < (v.map Fin.val).length := by simpa
    simpa [List.map_take, Fin.getElem_fin] using h ⟨i, hl⟩
  · intro h i
    have hl : (i : ℕ) < v.length := by simpa using i.isLt
    simpa [List.map_take, Fin.getElem_fin] using h i hl

/-- The ordinary field has independent coordinates with the given offspring law. -/
def ordinaryLaw (p : CriticalOffspring) : Measure OffspringField :=
  BranchingProcess.fieldMeasure p.μ.toMeasure

instance (p : CriticalOffspring) : IsProbabilityMeasure (ordinaryLaw p) :=
  inferInstanceAs (IsProbabilityMeasure (BranchingProcess.fieldMeasure _))

theorem ordinaryLaw_independent (p : CriticalOffspring) :
    iIndepFun (fun v : List ℕ ↦ (BranchingProcess.coord v : OffspringField → ℕ)) (ordinaryLaw p) :=
  BranchingProcess.coord_iIndepFun _

theorem ordinaryLaw_coord (p : CriticalOffspring) (v : List ℕ) :
    (ordinaryLaw p).map (BranchingProcess.coord v) = p.μ.toMeasure :=
  BranchingProcess.map_coord _ _

/-- First draw the sequence of marked families and independently draw the ordinary
offspring field. Only values at off-spine parents are used from the second field. -/
abbrev KestenSample := (ℕ → MarkedFamily) × OffspringField

def kestenLaw (p : CriticalOffspring) : Measure KestenSample :=
  (BranchingProcess.fieldMeasure p.markedLaw.toMeasure).prod (ordinaryLaw p)

instance (p : CriticalOffspring) : IsProbabilityMeasure (kestenLaw p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.prod _ _))

/-- The distinguished word at each depth. -/
def spine (ω : KestenSample) : ℕ → List ℕ
  | 0 => []
  | n + 1 => spine ω n ++ [(ω.1 n).2.val]

@[simp] theorem length_spine (ω : KestenSample) (n : ℕ) : (spine ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spine, ih]

def kestenDegree (ω : KestenSample) (v : List ℕ) : ℕ :=
  if v = spine ω v.length then (ω.1 v.length).1 else ω.2 v

def kestenTree (ω : KestenSample) : Descriptive.tree ℕ := ordinaryTree (kestenDegree ω)

theorem spine_mem_kestenTree (ω : KestenSample) (n : ℕ) : spine ω n ∈ kestenTree ω := by
  induction n with
  | zero => exact root_mem_ordinaryTree _
  | succ n ih =>
    apply (child_mem_ordinaryTree _ _ _).mpr
    exact ⟨ih, by simp [kestenDegree]⟩

/-- Bush `n` contains its spine particle and the descendants branching there
away from the continuing child. -/
def bush (ω : KestenSample) (n : ℕ) : Set (List ℕ) :=
  {v | v ∈ kestenTree ω ∧ spine ω n <+: v ∧ ¬ spine ω (n+1) <+: v}

end BRW
