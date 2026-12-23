module

public import BRW.RecurrenceColonyWeights

@[expose] public section

/-! The finite induction in the colony weight expansion. The remaining input
is the uniform one-deletion estimate for the actual plane configuration sum,
together with its finiteness. -/

noncomputable section
open scoped ENNReal NNReal Classical
open Finset LatticeProb

namespace BRW.Colonies
namespace DeletionExpansion

variable (ε : ℝ≥0) (w : Finset ℕ → ℝ≥0)

def coefficient : Finset ℕ → ℝ≥0 :=
  Finset.strongInduction fun I prev ↦ w I - ∑ J : I.ssubsets,
    prev J.val (mem_ssubsets.mp J.property) * ε ^ (I \ J.val).card

private theorem coefficient_eq (I : Finset ℕ) :
    coefficient ε w I = w I - ∑ J ∈ I.ssubsets, coefficient ε w J * ε ^ (I \ J).card := by
  rw [coefficient, Finset.strongInduction_eq]
  congr 1
  exact sum_attach I.ssubsets (fun J ↦ coefficient ε w J * ε ^ (I \ J).card)

theorem coefficient_congr {v : Finset ℕ → ℝ≥0} (I : Finset ℕ)
    (h : ∀ J ⊆ I, w J = v J) : coefficient ε w I = coefficient ε v I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rw [coefficient_eq, coefficient_eq, h I Subset.rfl]
    congr 1
    refine sum_congr rfl fun J hJ ↦ ?_
    rw [ih J (mem_ssubsets.mp hJ) (fun K hK ↦ h K (hK.trans (mem_ssubsets.mp hJ).subset))]

private theorem proper_contribution (I : Finset ℕ) (B : Finset ℕ → ℝ≥0) :
    ∑ J ∈ I.ssubsets, B J * ε ^ (I \ J).card ≤
    ε * ∑ i ∈ I, ∑ J ∈ (I.erase i).powerset, B J * ε ^ (I.erase i \ J).card := by
  let f (J : Finset ℕ) := B J * ε ^ (I \ J).card
  calc
    ∑ J ∈ I.ssubsets, f J ≤ ∑ J ∈ I.ssubsets, ∑ i ∈ I, if i ∉ J then f J else 0 := by
      apply sum_le_sum
      intro J hJ
      obtain ⟨i, hi, hij⟩ := (ssubset_iff_of_subset (mem_ssubsets.mp hJ).subset).mp (mem_ssubsets.mp hJ)
      simpa only [ite_eq_left hij] using single_le_sum
        (f := fun i ↦ if i ∉ J then f J else 0) (fun _ _ ↦ zero_le) hi
    _ = ∑ i ∈ I, ∑ J ∈ I.ssubsets with i ∉ J, f J := by
      rw [sum_comm]
      simp only [sum_filter]
    _ = ε * ∑ i ∈ I, ∑ J ∈ (I.erase i).powerset, B J * ε ^ (I.erase i \ J).card := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hset : I.ssubsets.filter (fun J ↦ i ∉ J) = (I.erase i).powerset := by
        ext J
        simp only [mem_filter, mem_ssubsets, mem_powerset]
        constructor
        · rintro ⟨hss, hn⟩ j hj
          exact mem_erase.mpr ⟨fun he ↦ hn (he ▸ hj), hss.subset hj⟩
        · intro hs
          exact ⟨Finset.ssubset_of_subset_of_ssubset hs (erase_ssubset hi), fun hn ↦ notMem_erase _ _ (hs hn)⟩
      rw [hset, mul_sum]
      apply sum_congr rfl
      intro J hJ
      have hn : i ∉ J := fun h ↦ notMem_erase _ _ (mem_powerset.mp hJ h)
      have hcard := card_erase_add_one (mem_sdiff.mpr ⟨hi,hn⟩)
      rw [← erase_sdiff_comm] at hcard
      simp only [f, ← hcard, pow_succ]
      ring

theorem coefficient_spec {C : ℝ≥0} (hc : ε * C < 1)
    (hpos : ∀ I, 0 < w I) (hd : ∀ I : Finset ℕ, ∑ i ∈ I, w (I.erase i) ≤ C * w I)
    (I : Finset ℕ) :
    0 < coefficient ε w I ∧ w I = ∑ J ∈ I.powerset, coefficient ε w J * ε ^ (I \ J).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    let T := ∑ J ∈ I.ssubsets, coefficient ε w J * ε ^ (I \ J).card
    have hu : T ≤ ε * ∑ i ∈ I, w (I.erase i) := by
      have h := proper_contribution ε I (coefficient ε w)
      refine h.trans_eq (congrArg (ε * ·) (sum_congr rfl fun i hi ↦ ?_))
      exact (ih _ (erase_ssubset hi)).2.symm
    have hlt : T < w I := calc
      T ≤ ε * ∑ i ∈ I, w (I.erase i) := hu
      _ ≤ ε * (C * w I) := mul_le_mul_right (hd I) _
      _ = (ε*C) * w I := (mul_assoc ..).symm
      _ < 1 * w I := mul_lt_mul_of_pos_right hc (hpos I)
      _ = w I := one_mul _
    have he : coefficient ε w I = w I - T := coefficient_eq ε w I
    refine ⟨he ▸ tsub_pos_of_lt hlt, ?_⟩
    rw [← sum_erase_add _ _ (mem_powerset_self I)]
    change w I = T + coefficient ε w I * ε ^ (I \ I).card
    simp [he, add_tsub_cancel_of_le hlt.le]

end DeletionExpansion

variable {d : ℕ} [NeZero d]

private theorem valid_of_direction_eq {c : PlaneColonyCode} {k e : ℕ} {I : Finset ℕ}
    {dir dir' : ℕ → Dir d} (h : c.Valid k I dir e) (he : ∀ i ∈ I, dir i = dir' i) :
    c.Valid k I dir' e := by
  refine ⟨h.entrance_mem, h.root_mem, h.parent_mem, h.internal_children,
    h.allowed_exits, h.distinct_exits, h.bud_test, ?_⟩
  rintro u hu ⟨hcoin, hlen, hdir, hslots⟩
  apply h.entrance_core u hu
  refine ⟨hcoin, hlen, (he e h.entrance_mem).trans hdir, ?_⟩
  intro a ha
  obtain ⟨i, rfl, hi⟩ := hslots a ha
  obtain ⟨j, hj⟩ := List.get_of_mem ha
  have hm : i ∈ I := mem_of_mem_erase (h.allowed_exits ⟨u,j⟩ i hj)
  exact ⟨i, rfl, (he i hm).trans hi⟩

theorem colonyWeight_congr_direction (p : CriticalOffspring) (k : ℕ) (I : Finset ℕ)
    {dir dir' : ℕ → Dir d} (hd : ∀ i ∈ I, dir i = dir' i) :
    colonyWeight p k I dir = colonyWeight p k I dir' := by
  by_cases h : I.Nonempty
  · simp only [colonyWeight, dite_eq_left h, weightAtEntrance]
    let e : {c : PlaneColonyCode // c.Valid k I dir (I.min' h)} ≃
            {c : PlaneColonyCode // c.Valid k I dir' (I.min' h)} :=
      { toFun := fun c ↦ ⟨c.val, valid_of_direction_eq c.property hd⟩
        invFun := fun c ↦ ⟨c.val, valid_of_direction_eq c.property (fun i hi ↦ (hd i hi).symm)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.tsum_eq (fun c ↦ PlaneColonyCode.weight d p I c.val)
  · simp [colonyWeight,h]

def extendDirections (I : Finset ℕ) (dir : I → Dir d) (j : ℕ) : Dir d :=
  if h : j ∈ I then dir ⟨j,h⟩ else (0,true)

/-- The single-deletion estimate of Step 2 and the finiteness in Step 1
imply the whole positive expansion. It suffices to bound the concrete
configuration sums; the positive coefficients need not be supplied. -/
def WeightExpansion.ofDeletion (p : CriticalOffspring) (k : ℕ) (C : ℝ≥0)
    (hfin : ∀ I (dir : ℕ → Dir d), colonyWeight p k I dir ≠ ∞)
    (hdel : ∀ (I : Finset ℕ) (dir : ℕ → Dir d),
      ∑ i ∈ I, (colonyWeight p k (I.erase i) dir).toNNReal ≤ C * (colonyWeight p k I dir).toNNReal) :
    WeightExpansion p k d := by
  let w (dir : ℕ → Dir d) (I : Finset ℕ) := (colonyWeight p k I dir).toNNReal
  let ε := (C+1)⁻¹
  have he : 0 < ε := inv_pos.mpr (by positivity)
  have hc : ε * C < 1 := by
    change (C+1)⁻¹ * C < 1
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by simp)
  have hpos (dir : ℕ → Dir d) (I : Finset ℕ) : 0 < w dir I := by
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      rcases I.eq_empty_or_nonempty with rfl | hI
      · simp [w]
      obtain ⟨i,hi⟩ := hI
      have hpos := ih (I.erase i) (erase_ssubset hi)
      have hle := single_le_sum (f := fun j ↦ w dir (I.erase j)) (fun _ _ ↦ zero_le) hi
      have hs : 0 < C * w dir I := hpos.trans_le (hle.trans (hdel I dir))
      by_contra! hn
      have hzero := le_antisymm hn zero_le
      simp [hzero] at hs
  let B (I : Finset ℕ) (dir : I → Dir d) := DeletionExpansion.coefficient ε (w (extendDirections I dir)) I
  have hspec (dir : ℕ → Dir d) (I : Finset ℕ) :=
    DeletionExpansion.coefficient_spec ε (w dir) hc (hpos dir) (fun J ↦ hdel J dir) I
  refine ⟨ε, B, he, fun I dir ↦ (hspec (extendDirections I dir) I).1, ?_⟩
  intro I dir
  have hB (J : Finset ℕ) : B J (fun i ↦ dir i.val) = DeletionExpansion.coefficient ε (w dir) J := by
    apply DeletionExpansion.coefficient_congr
    intro K hK
    exact congrArg ENNReal.toNNReal (colonyWeight_congr_direction p k K
      (fun i hi ↦ by simp [extendDirections,hK hi]))
  rw [← ENNReal.coe_toNNReal (hfin I dir)]
  change (↑(w dir I) : ℝ≥0∞) = _
  rw [(hspec dir I).2, ENNReal.ofNNReal_finsetSum]
  simp only [coloringMass, hB]
  exact (sum_attach _ _).symm

end BRW.Colonies
