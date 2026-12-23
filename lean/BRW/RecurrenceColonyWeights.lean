module

public import BRW.RecurrenceColonies

@[expose] public section

/-! The internal plane configurations counted by the colony weight in §5.1,
Step 1 of the expansion lemma. The labelled entrance fixes a plane reading
of the cyclic orders. -/

noncomputable section

namespace BRW.Colonies

open LatticeProb MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def fairCoin : PMF Bool := PMF.uniformOfFintype Bool

@[simp] theorem fairCoin_apply (b : Bool) : fairCoin b = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairCoin, PMF.uniformOfFintype_apply]

/-- An admissible choice of the bud offspring count exists for every law in
Theorem 1.6. Support in `{0,1}` and criticality would force zero variance. -/
theorem exists_bud_offspring_count (p : CriticalOffspring) : ∃ k : ℕ, 2 ≤ k ∧ 0 < p.μ k := by
  by_contra h
  have hzero (k : ℕ) (hk : 2 ≤ k) : p.μ k = 0 :=
    le_antisymm (not_lt.mp (fun hpos ↦ h ⟨k, hk, hpos⟩)) bot_le
  have h1 : p.μ 1 = 1 := calc
    p.μ 1 = ∑' k : ℕ, (k : ℝ≥0∞) * p.μ k := by
      rw [tsum_eq_single 1]
      · simp
      · intro k hk
        by_cases hk0 : k = 0
        · simp [hk0]
        · simp [hzero k (by omega)]
    _ = 1 := p.critical
  have hs := (p.μ.apply_eq_one_iff 1).mp h1
  have hv : centeredSecondMoment p.μ = 0 := by
    rw [centeredSecondMoment, ENNReal.tsum_eq_zero]
    intro k
    by_cases hk : k = 1
    · simp [hk]
    · have hz : p.μ k = 0 := (p.μ.apply_eq_zero_iff k).mpr (by simpa [hs] using hk)
      simp [hz]
  exact p.variance_pos.ne' hv

/-- Fair independent coins indexed by potential addresses, before restriction to actual particles. -/
def budCoinLaw : Measure (List ℕ → Bool) := BranchingProcess.fieldMeasure fairCoin.toMeasure

theorem budCoins_independent :
    iIndepFun (fun (u : List ℕ) (heads : List ℕ → Bool) ↦ heads u) budCoinLaw :=
  BranchingProcess.coord_iIndepFun _

/-- Each address carries a coin and its list of children in plane order.
`none` is an internal child and `some i` is the external child at incidence `i`.
The entrance edge at the empty address occupies no child slot. -/
abbrev PlaneColonyCode :=
  (v : Finset (List ℕ)) × (v → Bool × List (Option ℕ))

namespace PlaneColonyCode

abbrev Slot (c : PlaneColonyCode) := (u : c.1) × Fin (c.2 u).2.length

def slotLabel (c : PlaneColonyCode) (s : c.Slot) : Option ℕ := (c.2 s.1).2.get s.2

variable {d : ℕ} [NeZero d]

/-- Validity relative to a fixed labelled entrance. Each edge inside a colony
joins a core to a bud. Thus odd-depth addresses are buds, and every nonroot
core has a bud parent one step east. Only the core at the empty address
requires a separate check of the bud test. -/
structure Valid (c : PlaneColonyCode) (k : ℕ) (I : Finset ℕ) (dir : ℕ → Dir d)
    (entrance : ℕ) : Prop where
  entrance_mem : entrance ∈ I
  root_mem : [] ∈ c.1
  parent_mem : ∀ u : c.1, u.val ≠ [] → u.val.dropLast ∈ c.1
  internal_children : ∀ (u : c.1) (j : ℕ),
    u.val ++ [j] ∈ c.1 ↔ (c.2 u).2[j]? = some none
  allowed_exits : ∀ (s : c.Slot) (i : ℕ), c.slotLabel s = some i → i ∈ I.erase entrance
  distinct_exits : ∀ i ∈ I.erase entrance, ∃! s : c.Slot, c.slotLabel s = some i
  bud_test : ∀ u : c.1, Odd u.val.length →
    (c.2 u).1 = true ∧ (c.2 u).2.length = k ∧ ∀ a ∈ (c.2 u).2, a = none
  entrance_core : ∀ u : c.1, u.val = [] →
    ¬ ((c.2 u).1 = true ∧ (c.2 u).2.length = k ∧ dir entrance = (0, false) ∧
      ∀ a ∈ (c.2 u).2, ∃ i, a = some i ∧ dir i = (0, false))

/-- The `|c|-1` internal steps and `|I|-1` exit steps both have mass `1/(2d)`.
The degree-minus-one at an internal particle equals its number of child slots. -/
def weight (d : ℕ) (p : CriticalOffspring) (I : Finset ℕ) (c : PlaneColonyCode) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ c.1.card *
    ((2 * d : ℝ≥0∞)⁻¹ ^ (c.1.card + I.card - 2)) *
    ∏ u : c.1, p.μ (c.2 u).2.length

end PlaneColonyCode

variable {d : ℕ} [NeZero d]

/-- Unnormalized mass summed over plane readings at the given entrance. -/
def weightAtEntrance (p : CriticalOffspring) (k : ℕ) (I : Finset ℕ) (dir : ℕ → Dir d)
    (entrance : ℕ) : ℝ≥0∞ :=
  ∑' c : {c : PlaneColonyCode // c.Valid k I dir entrance},
    PlaneColonyCode.weight d p I c.val

/-- `w(I)`, using the least label as its entrance when nonempty. The paper's
entrance-invariance assertion is stated below independently of this convention. -/
def colonyWeight (p : CriticalOffspring) (k : ℕ) (I : Finset ℕ) (dir : ℕ → Dir d) : ℝ≥0∞ :=
  if h : I.Nonempty then weightAtEntrance p k I dir (I.min' h) else 1

@[simp] theorem colonyWeight_empty (p : CriticalOffspring) (k : ℕ) (dir : ℕ → Dir d) :
    colonyWeight p k ∅ dir = 1 := by simp [colonyWeight]

/-- Step 1 of the expansion lemma asserts invariance under a change of entrance. -/
def EntranceInvariant (p : CriticalOffspring) (k : ℕ) (d : ℕ) [NeZero d] : Prop :=
  ∀ (I : Finset ℕ) (dir : ℕ → Dir d) (i : ℕ), i ∈ I →
    weightAtEntrance p k I dir i = colonyWeight p k I dir

/-- Numerator in the conditional probability for the fixed set `J`.
Only the directions on `J` are supplied to the coefficient. -/
def coloringMass (ε : ℝ≥0) (B : (J : Finset ℕ) → (J → Dir d) → ℝ≥0)
    (I : Finset ℕ) (dir : ℕ → Dir d) (J : I.powerset) : ℝ≥0∞ :=
  ((B J.val (fun i ↦ dir i.val) * ε ^ (I \ J.val).card : ℝ≥0) : ℝ≥0∞)

/-- The displayed expansion from the colony-weight lemma is an explicit
input to the construction of the local coloring distribution. -/
structure WeightExpansion (p : CriticalOffspring) (k : ℕ) (d : ℕ) [NeZero d] where
  ε : ℝ≥0
  B : (J : Finset ℕ) → (J → Dir d) → ℝ≥0
  ε_pos : 0 < ε
  B_pos : ∀ J dir, 0 < B J dir
  expansion : ∀ (I : Finset ℕ) (dir : ℕ → Dir d), colonyWeight p k I dir =
    ∑ J : I.powerset, coloringMass ε B I dir J

namespace WeightExpansion

variable {p : CriticalOffspring} {k : ℕ} (W : WeightExpansion p k d)

/-- The conditional coloring probabilities sum to one even for the empty incidence set. -/
def fixedSubsetLaw (I : Finset ℕ) (dir : ℕ → Dir d) : PMF I.powerset := by
  refine PMF.ofFintype (fun J ↦ coloringMass W.ε W.B I dir J / colonyWeight p k I dir) ?_
  have hpos : 0 < colonyWeight p k I dir := by
    rw [W.expansion]
    let J : I.powerset := ⟨I, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
    have hj : 0 < coloringMass W.ε W.B I dir J :=
      ENNReal.coe_pos.mpr (mul_pos (W.B_pos _ _) (pow_pos W.ε_pos _))
    exact hj.trans_le (Finset.single_le_sum (f := fun i ↦ coloringMass W.ε W.B I dir i)
      (fun _ _ ↦ zero_le)
      (Finset.mem_univ J))
  have hfin : colonyWeight p k I dir < ∞ := by
    rw [W.expansion, ENNReal.sum_lt_top]
    exact fun _ _ ↦ ENNReal.coe_lt_top
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← W.expansion]
  exact ENNReal.mul_inv_cancel hpos.ne' hfin.ne

theorem fixedSubsetLaw_apply (I : Finset ℕ) (dir : ℕ → Dir d) (J : I.powerset) :
    W.fixedSubsetLaw I dir J = coloringMass W.ε W.B I dir J / colonyWeight p k I dir := rfl

end WeightExpansion

/-- A complete assignment of distinct labels to the actual boundary incidences,
including the formal root incidence when present. -/
structure LabelledIncidences (y : Site d) (ω : SpatialSample d) (m : BudMarking)
    (C : Colony y ω m) where
  labels : Finset ℕ
  incidence : labels ≃ Incidence y ω m C

variable {y : Site d} {ω : SpatialSample d} {m : BudMarking} {C : Colony y ω m}

def LabelledIncidences.direction (l : LabelledIncidences y ω m C) (i : ℕ) : Dir d :=
  if hi : i ∈ l.labels then (l.incidence ⟨i, hi⟩).direction y ω m else (0, true)

def LabelledIncidences.weight (l : LabelledIncidences y ω m C) (p : CriticalOffspring) : ℝ≥0∞ :=
  colonyWeight p m.k l.labels l.direction

private theorem finite_particle_neighbors {g : KestenSample} (u : Particle g) :
    {v : Particle g | ParticleAdj u v}.Finite := by
  let children := (Finset.range (kestenDegree g u.val)).image (fun j ↦ u.val ++ [j])
  have hf := (children.finite_toSet.insert u.val.dropLast).preimage (f := (Subtype.val : Particle g → List ℕ))
    Subtype.val_injective.injOn
  apply hf.subset
  intro v hv
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := hv
  · right
    have hc : u.val ++ [j] ∈ kestenTree g := hj ▸ v.property
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ((child_mem_ordinaryTree _ _ _).mp hc).2,
      hj.symm⟩
  · left
    rw [hj, List.dropLast_concat]

private def Incidence.key : Incidence y ω m C → Option (Particle ω.1 × Particle ω.1)
  | .edge u v _ _ _ => some (u, v)
  | .formalRoot _ => none

private theorem Incidence.key_injective :
    Function.Injective (Incidence.key (y := y) (ω := ω) (m := m) (C := C)) := by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl

/-- The actual boundary inventory is finite when its colony is finite, including
the possible extra formal root incidence. -/
theorem finite_incidences (hf : {u : Particle ω.1 | colonyOf y ω m u = C}.Finite) :
    Finite (Incidence y ω m C) := by
  let S := ⋃ u ∈ {u : Particle ω.1 | colonyOf y ω m u = C},
    Prod.mk u '' {v | ParticleAdj u v}
  have hs : S.Finite := hf.biUnion fun u _ ↦ (finite_particle_neighbors u).image (Prod.mk u)
  have ht := ((hs.image Option.some).insert none).preimage (Incidence.key_injective
    (y := y) (ω := ω) (m := m) (C := C)).injOn
  apply Set.finite_univ_iff.mp (ht.subset _)
  intro i _
  cases i with
  | formalRoot _ => exact Or.inl rfl
  | edge u v he hm _ =>
    right
    exact ⟨(u, v), Set.mem_biUnion hm ⟨v, he, rfl⟩, rfl⟩

theorem labelledIncidences_ae (p : CriticalOffspring) (hd : 4 < d) (y : Site d) :
    ∀ᵐ ω ∂spatialLaw p d, ∀ (m : BudMarking) (C : Colony y ω m),
      Nonempty (LabelledIncidences y ω m C) := by
  apply (finite_colonies_ae y p hd).mono
  intro ω hf m C
  let := finite_incidences (hf m C)
  let := Fintype.ofFinite (Incidence y ω m C)
  exact ⟨⟨Finset.range (Fintype.card (Incidence y ω m C)), Fintype.equivOfCardEq (by simp)⟩⟩

end BRW.Colonies
