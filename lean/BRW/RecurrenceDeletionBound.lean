module

public import BRW.RecurrenceColonyWeights
public import BRW.CuttingStatement

@[expose] public section

/-! Summing the single-exit insertions in Step 2 of the expansion lemma.
With the least entrance convention, a tag and one bit suffice to recover
the deleted label, including when it was the least one. -/

noncomputable section
open LatticeProb
open scoped ENNReal NNReal Classical

namespace BRW.Colonies

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} {k : ℕ}

/-- A uniform-cost insertion of one labelled child slot. -/
structure ExitInsertion (p : CriticalOffspring) (k : ℕ) (d : ℕ) [NeZero d] where
  graft : ℕ → PlaneColonyCode → PlaneColonyCode
  injective : ∀ {i j c c'}, graft i c = graft j c' → i = j ∧ c = c'
  cost : ℝ≥0
  positive : 0 < cost
  valid : ∀ {I J : Finset ℕ} {i j ℓ : ℕ} {dir : ℕ → Dir d} {c : PlaneColonyCode},
    c.Valid k J dir j → i ∈ I → (∀ t, t ∈ I.erase i ↔ t = ℓ ∨ t ∈ J.erase j) →
    ℓ ∉ J.erase j → (graft ℓ c).Valid k I dir i
  weight : ∀ {I J : Finset ℕ} {c : PlaneColonyCode} (ℓ : ℕ),
    I.card = J.card+1 → J.Nonempty → c.1.Nonempty →
    PlaneColonyCode.weight d p I (graft ℓ c) = (cost : ℝ≥0∞) * PlaneColonyCode.weight d p J c

private def leafCode : PlaneColonyCode := ⟨{[]}, fun _ => (false,[])⟩

private theorem leaf_valid (i : ℕ) (dir : ℕ → Dir d) : leafCode.Valid k {i} dir i := by
  constructor
  · simp
  · simp [leafCode]
  · intro u h
    exact (h (by simpa [leafCode] using u.2)).elim
  · intro u j
    simp [leafCode]
  · rintro ⟨u,j⟩
    exact Fin.elim0 j
  · simp
  · intro u h
    have he : u.val = [] := by simpa [leafCode] using u.2
    simp [he] at h
  · simp [leafCode]

private theorem singleton_weight (i : ℕ) (dir : ℕ → Dir d) :
    (2 : ℝ≥0∞)⁻¹ * p.μ 0 ≤ colonyWeight p k {i} dir := by
  have hh := ENNReal.le_tsum (f := fun c : {c : PlaneColonyCode // c.Valid k {i} dir i} =>
    PlaneColonyCode.weight d p {i} c.val) ⟨leafCode,leaf_valid _ _⟩
  have hp : (∏ u : leafCode.1, p.μ (leafCode.2 u).2.length) = p.μ 0 := by
    change (∏ u : ({[]} : Finset (List ℕ)), (fun _ : List ℕ => p.μ 0) u.val) = _
    rw [Finset.prod_coe_sort ({[]} : Finset (List ℕ)) (fun _ => p.μ 0)]
    simp
  have hm : ({i} : Finset ℕ).min' (Finset.singleton_nonempty i) = i :=
    Finset.mem_singleton.mp (Finset.min'_mem _ _)
  have hc : leafCode.1.card = 1 := Finset.card_singleton _
  have hw : PlaneColonyCode.weight d p {i} leafCode = (2 : ℝ≥0∞)⁻¹ * p.μ 0 := by
    rw [PlaneColonyCode.weight,hp,hc]
    simp
  rw [colonyWeight,dite_eq_left (Finset.singleton_nonempty _), hm, weightAtEntrance]
  exact hw ▸ hh

namespace ExitInsertion

variable (G : ExitInsertion p k d)

theorem sum_weight (I : Finset ℕ) (dir : ℕ → Dir d) (hn : 1 < I.card) :
    (G.cost : ℝ≥0∞) * (∑ i ∈ I, colonyWeight p k (I.erase i) dir) ≤ 2 * colonyWeight p k I dir := by
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  let e := I.min' hI
  have he : e ∈ I := I.min'_mem hI
  have hj (i : I) : (I.erase i.val).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem i.property]; omega)
  let old (i : I) := (I.erase i.val).min' (hj i)
  have hold (i : I) : old i ∈ I.erase i.val := Finset.min'_mem _ _
  have heq (i : I) (hi : i.val ≠ e) : old i = e :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hi.symm,he⟩))
      (Finset.min'_le _ _ (Finset.mem_of_mem_erase (hold i)))
  let tag (i : I) := if i.val = e then old i else i.val
  let Source (i : I) := {c : PlaneColonyCode // c.Valid k (I.erase i.val) dir (old i)}
  let Target := {c : PlaneColonyCode // c.Valid k I dir e}
  have hval (i : I) (c : Source i) : (G.graft (tag i) c.val).Valid k I dir e := by
    apply G.valid c.2 he
    · intro t
      have ho := Finset.mem_erase.mp (hold i)
      by_cases hi : i.val = e
      · simp only [tag, hi, ite_true, Finset.mem_erase] at *
        grind
      · simp only [tag, hi, ite_false, heq i hi, Finset.mem_erase] at *
        grind
    · by_cases hi : i.val = e <;> simp [tag,hi]
  let F (s : Σ i, Source i) : Bool × Target :=
    (decide (s.1.val = e), ⟨G.graft (tag s.1) s.2.val, hval _ _⟩)
  have hinj : Function.Injective F := by
    rintro ⟨i,c⟩ ⟨j,b⟩ hh
    have hflag : decide (i.val = e) = decide (j.val = e) := congrArg Prod.fst hh
    obtain ⟨ht, hc⟩ := G.injective (congrArg (fun x : Bool × Target => x.2.val) hh)
    have hij : i = j := by
      apply Subtype.ext
      by_cases hi : i.val = e
      · simpa [hi] using (of_decide_eq_true (show decide (j.val = e) = true by simpa [hi] using hflag.symm)).symm
      · have hj' : j.val ≠ e := by simpa [hi] using hflag.symm
        simpa [tag,hi,hj'] using ht
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hc)
  let w (b : Bool × Target) := PlaneColonyCode.weight d p I b.2.val
  have hw (i : I) (c : Source i) : w (F ⟨i,c⟩) =
      (G.cost : ℝ≥0∞) * PlaneColonyCode.weight d p (I.erase i.val) c.val := by
    apply G.weight
    · rw [Finset.card_erase_of_mem i.2]; omega
    · exact hj i
    · exact ⟨[],c.2.root_mem⟩
  have holdWeight (i : I) : (∑' c : Source i, PlaneColonyCode.weight d p (I.erase i.val) c.val) =
      colonyWeight p k (I.erase i.val) dir := by simp [colonyWeight,hj i,weightAtEntrance,Source,old]
  have htar : (∑' c : Target, PlaneColonyCode.weight d p I c.val) = colonyWeight p k I dir := by
    simp [colonyWeight,hI,weightAtEntrance,Target,e]
  calc
    _ = ∑' b : Σ i, Source i, w (F b) := by
      rw [ENNReal.tsum_sigma']
      simp_rw [hw, ENNReal.tsum_mul_left, holdWeight]
      simp only [tsum_fintype]
      exact congrArg (fun v => (G.cost : ℝ≥0∞) * v)
        (Finset.sum_coe_sort I (fun i => colonyWeight p k (I.erase i) dir)).symm
    _ ≤ ∑' b : Bool × Target, w b := ENNReal.tsum_comp_le_tsum_of_injective hinj w
    _ = _ := by rw [ENNReal.tsum_prod']; simp [w, htar, two_mul]

include G in
/-- A single finite constant for the sum of all deletions. -/
theorem deletion_bound (hfin : ∀ I (dir : ℕ → Dir d), colonyWeight p k I dir ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (I : Finset ℕ) (dir : ℕ → Dir d),
      ∑ i ∈ I, (colonyWeight p k (I.erase i) dir).toNNReal ≤ C * (colonyWeight p k I dir).toNNReal := by
  let a : ℝ≥0 := min G.cost ((2 : ℝ≥0)⁻¹ * (p.μ 0).toNNReal)
  have ha : 0 < a := lt_min G.positive (mul_pos (by positivity)
    (ENNReal.toNNReal_pos (Cut.leaf_probability_pos p).ne' (p.μ.apply_ne_top _)))
  refine ⟨2/a, fun I dir => ?_⟩
  have bound : (a : ℝ≥0∞) * ∑ i ∈ I, colonyWeight p k (I.erase i) dir ≤
      2 * colonyWeight p k I dir := by
    rcases lt_or_ge 1 I.card with hn | hn
    · exact (mul_le_mul_left (ENNReal.coe_le_coe.mpr (min_le_left ..)) _).trans (G.sum_weight I dir hn)
    · rcases I.eq_empty_or_nonempty with rfl | hI
      · simp
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hn (Finset.card_pos.mpr hI))
        simp only [Finset.sum_singleton,Finset.erase_singleton,colonyWeight_empty,mul_one]
        calc
          _ ≤ (↑((2 : ℝ≥0)⁻¹ * (p.μ 0).toNNReal) : ℝ≥0∞) :=
            ENNReal.coe_le_coe.mpr (min_le_right ..)
          _ = (2 : ℝ≥0∞)⁻¹ * p.μ 0 := by rw [ENNReal.coe_mul,ENNReal.coe_inv_two,ENNReal.coe_toNNReal (p.μ.apply_ne_top 0)]
          _ ≤ colonyWeight p k {i} dir := singleton_weight _ _
          _ ≤ _ := by simp [two_mul]
  have hN : a * ∑ i ∈ I, (colonyWeight p k (I.erase i) dir).toNNReal ≤
      2 * (colonyWeight p k I dir).toNNReal := by
    apply ENNReal.coe_le_coe.mp
    simpa only [ENNReal.coe_mul,ENNReal.ofNNReal_finsetSum,ENNReal.coe_ofNat,ENNReal.coe_toNNReal (hfin _ _)]
      using bound
  calc
    _ ≤ (2 * (colonyWeight p k I dir).toNNReal) / a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hN)
    _ = _ := by ring

end ExitInsertion
end BRW.Colonies
