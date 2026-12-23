module

public import BRW.RecurrenceColoring

@[expose] public section

/-! Canonical finite incidence labels, independent uniform seeds, and a
positive interval forcing an all-free mark at bounded-size colonies. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb
open scoped ENNReal Classical

namespace BRW.Recurrence
open Colonies

variable {d : ℕ} [NeZero d] (ω : SpatialSample d) (m : BudMarking)

theorem exists_core_code (C : Colony 0 ω m) :
    ∃ n : ℕ, ∃ u : Particle ω.1, IsCore 0 ω m u ∧ colonyOf 0 ω m u = C ∧
      Encodable.encode u.val = n := by
  obtain ⟨u, hu, hC⟩ := exists_core_in_colony 0 ω m C
  exact ⟨_, u, hu, hC, rfl⟩

/-- A core address of least natural-number code in this class. -/
def selectedParticle (C : Colony 0 ω m) : Particle ω.1 :=
  (Nat.find_spec (exists_core_code ω m C)).choose

theorem selectedParticle_core (C : Colony 0 ω m) : IsCore 0 ω m (selectedParticle ω m C) :=
  (Nat.find_spec (exists_core_code ω m C)).choose_spec.1

theorem selectedParticle_colony (C : Colony 0 ω m) : colonyOf 0 ω m (selectedParticle ω m C) = C :=
  (Nat.find_spec (exists_core_code ω m C)).choose_spec.2.1

def selectedAddress (C : Colony 0 ω m) := (selectedParticle ω m C).val

theorem selectedAddress_min (C : Colony 0 ω m) (u : Particle ω.1) (hu : IsCore 0 ω m u)
    (hC : colonyOf 0 ω m u = C) : Encodable.encode (selectedAddress ω m C) ≤ Encodable.encode u.val := by
  rw [show Encodable.encode (selectedAddress ω m C) = Nat.find (exists_core_code ω m C) from
    (Nat.find_spec (exists_core_code ω m C)).choose_spec.2.2]
  exact Nat.find_min' _ ⟨u, hu, hC, rfl⟩

theorem selectedAddress_injective : Function.Injective (selectedAddress ω m) := by
  intro C C' h
  have hp : selectedParticle ω m C = selectedParticle ω m C' := Subtype.ext h
  simpa only [selectedParticle_colony] using congrArg (colonyOf 0 ω m) hp

def incidenceKey {C : Colony 0 ω m} : Incidence 0 ω m C → Option (List ℕ × List ℕ)
  | .formalRoot _ => none
  | .edge u v _ _ _ => some (u.val,v.val)

theorem incidenceKey_injective {C : Colony 0 ω m} : Function.Injective (incidenceKey ω m (C := C)) := by
  intro i j he
  cases i with
  | formalRoot => cases j <;> first | rfl | contradiction
  | edge u v hu hm hn =>
    cases j with
    | formalRoot => contradiction
    | edge u' v' hu' hm' hn' =>
      have h := Option.some.inj he
      obtain rfl : u = u' := Subtype.ext (congrArg Prod.fst h)
      obtain rfl : v = v' := Subtype.ext (congrArg Prod.snd h)
      rfl

def incidenceCodes (C : Colony 0 ω m) [Finite (Incidence 0 ω m C)] : Finset ℕ := by
  let _ := Fintype.ofFinite (Incidence 0 ω m C)
  exact Finset.univ.image (fun u : Incidence 0 ω m C => Encodable.encode (incidenceKey ω m u))

theorem incidenceCodes_spec (C : Colony 0 ω m) [Finite (Incidence 0 ω m C)] (k : ℕ) :
    k ∈ incidenceCodes ω m C ↔ ∃ u : Incidence 0 ω m C, Encodable.encode (incidenceKey ω m u) = k := by
  let _ := Fintype.ofFinite (Incidence 0 ω m C)
  simp [incidenceCodes]

def keyEquiv (C : Colony 0 ω m) [Finite (Incidence 0 ω m C)] :
    Incidence 0 ω m C ≃ incidenceCodes ω m C := by
  let T := incidenceCodes ω m C
  let key (u : Incidence 0 ω m C) : T := ⟨_, (incidenceCodes_spec ω m C _).mpr ⟨u, rfl⟩⟩
  exact Equiv.ofBijective key
    ⟨fun _ _ h => incidenceKey_injective ω m (Encodable.encode_injective (congrArg Subtype.val h)),
      fun h => by
        obtain ⟨u, hu⟩ := (incidenceCodes_spec ω m C _).mp h.property
        exact ⟨u, Subtype.ext hu⟩⟩

theorem incidenceCodes_card (C : Colony 0 ω m) [Finite (Incidence 0 ω m C)] :
    (incidenceCodes ω m C).card = Nat.card (Incidence 0 ω m C) := by
  simpa using (Nat.card_congr (keyEquiv ω m C)).symm

def rangeToFin (n : ℕ) : (Finset.range n) ≃ Fin n :=
  ⟨fun u => ⟨u.val, Finset.mem_range.mp u.property⟩,
    fun i => ⟨i.val, Finset.mem_range.mpr i.isLt⟩, fun _ => rfl, fun _ => rfl⟩

/-- Label the actual incidences by increasing address-pair code. -/
def canonicalLabels (C : Colony 0 ω m) [Finite (Incidence 0 ω m C)] :
    LabelledIncidences 0 ω m C :=
  let T := incidenceCodes ω m C
  ⟨Finset.range T.card, ((rangeToFin T.card).trans (T.orderIsoOfFin rfl).toEquiv).trans (keyEquiv ω m C).symm⟩

abbrev BudWeights (p : CriticalOffspring) (d : ℕ) [NeZero d] :=
  WeightExpansion p (exists_bud_offspring_count p).choose d

variable {p : CriticalOffspring} (W : BudWeights p d)

def emptyChoice (I : Finset ℕ) : I.powerset := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩

def emptyThreshold (I : Finset ℕ) (dir : ℕ → Dir d) : Name :=
  atomThreshold (W.fixedSubsetLaw I dir).toMeasure (emptyChoice I)

theorem emptyThreshold_pos (I : Finset ℕ) (dir : ℕ → Dir d) : 0 < (emptyThreshold W I dir : ℝ) := by
  change 0 < ((W.fixedSubsetLaw I dir).toMeasure {emptyChoice I}).toReal
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), WeightExpansion.fixedSubsetLaw_apply]
  apply ENNReal.toReal_pos _ (by
    rw [← WeightExpansion.fixedSubsetLaw_apply]; exact (W.fixedSubsetLaw I dir).apply_ne_top _)
  apply (ENNReal.div_pos _ _).ne'
  · exact (ENNReal.coe_pos.mpr (mul_pos (W.B_pos _ _) (pow_pos W.ε_pos _))).ne'
  · rw [W.expansion, ne_eq]
    exact (ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.coe_lt_top)).ne

def paddedDirections (L : ℕ) (g : Fin L → Dir d) (i : ℕ) : Dir d :=
  if hi : i < L then g ⟨i, hi⟩ else (0,true)

/-- There are finitely many relevant label and direction lists for at most L incidences. -/
def blockThreshold (L : ℕ) : Name :=
  let T := (Finset.univ : Finset (Fin (L+1) × (Fin L → Dir d))).image (fun z =>
    emptyThreshold W (Finset.range z.1.val) (paddedDirections L z.2))
  T.min' (Finset.univ_nonempty.image _)

theorem blockThreshold_pos (L : ℕ) : 0 < (blockThreshold W L : ℝ) := by
  have h := Finset.min'_mem _ (show ((Finset.univ : Finset (Fin (L+1) × (Fin L → Dir d))).image
    (fun z => emptyThreshold W (Finset.range z.1.val) (paddedDirections L z.2))).Nonempty from
    Finset.univ_nonempty.image _)
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h
  exact (congrArg Subtype.val hz) ▸ emptyThreshold_pos W _ _

theorem blockThreshold_le (C : Colony 0 ω m) [Finite (Incidence 0 ω m C)]
    (L : ℕ) (hL : Nat.card (Incidence 0 ω m C) ≤ L) :
    blockThreshold W L ≤ emptyThreshold W (canonicalLabels ω m C).labels (canonicalLabels ω m C).direction := by
  let l := canonicalLabels ω m C
  let z : Fin (L+1) × (Fin L → Dir d) :=
    (⟨Nat.card (Incidence 0 ω m C), by omega⟩, fun i => l.direction i.val)
  have he : paddedDirections L z.2 = l.direction := by
    funext i
    by_cases hi : i < L
    · simp [paddedDirections, hi, z]
    · have him : i ∉ l.labels := by
        change i ∉ Finset.range (incidenceCodes ω m C).card
        simp only [Finset.mem_range, incidenceCodes_card]; omega
      simp [paddedDirections, hi, LabelledIncidences.direction, him]
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, by
    rw [he]
    change emptyThreshold W (Finset.range (Nat.card (Incidence 0 ω m C))) _ =
      emptyThreshold W (Finset.range (incidenceCodes ω m C).card) _
    rw [incidenceCodes_card]⟩

variable (z : MarkedSample d)

/-- Which incidences are fixed. For each finite colony the two uniforms live
at one of its own addresses. Labels and this address depend only on the
spatial tree and the bud coins. -/
def fixedAt : FixedIncidences z.1 (marking p z) := fun C =>
  if _h : Finite (Incidence 0 z.1 (marking p z) C) then
    let l := canonicalLabels z.1 (marking p z) C
    let addr := selectedAddress z.1 (marking p z) C
    let J := atomSampler (W.fixedSubsetLaw l.labels l.direction).toMeasure (emptyChoice l.labels)
      (z.2.2.1 addr, z.2.2.2.1 addr)
    {a | (l.incidence.symm a).val ∈ J.val}
  else ∅

theorem fixedAt_empty_of_lt (C : Colony 0 z.1 (marking p z)) [Finite (Incidence 0 z.1 (marking p z) C)]
    (L : ℕ) (hL : Nat.card (Incidence 0 z.1 (marking p z) C) ≤ L)
    (ht : z.2.2.1 (selectedAddress z.1 (marking p z) C) < blockThreshold W L) : fixedAt W z C = ∅ := by
  have h := ht.trans_le (blockThreshold_le z.1 (marking p z) W C L hL)
  unfold fixedAt
  simp only [dite_eq_left (inferInstance : Finite (Incidence 0 z.1 (marking p z) C))]
  let l := canonicalLabels z.1 (marking p z) C
  let addr := selectedAddress z.1 (marking p z) C
  have hj : atomSampler (W.fixedSubsetLaw l.labels l.direction).toMeasure (emptyChoice l.labels)
      (z.2.2.1 addr, z.2.2.2.1 addr) = emptyChoice l.labels := atomSampler_first _ _ _ _ h
  change {a | (l.incidence.symm a).val ∈
    (atomSampler (W.fixedSubsetLaw l.labels l.direction).toMeasure (emptyChoice l.labels)
      (z.2.2.1 addr, z.2.2.2.1 addr)).val} = ∅
  rw [hj]
  ext; simp [emptyChoice]

end BRW.Recurrence
