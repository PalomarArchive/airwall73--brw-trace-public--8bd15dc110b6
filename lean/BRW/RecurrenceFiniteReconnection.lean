module

public import BRW.RecurrenceEntrance

@[expose] public section

/-! Proposition 5.6, Steps 3–4. Work on one finite named forest obtained
by deleting a free edge. A reconnection adds one fresh incidence at each
of two distinct colonies. The inventory includes all unchanged exterior
and formal incidences. Labels are common across completions. -/

noncomputable section
open Finset LatticeProb
open scoped ENNReal NNReal Classical

namespace BRW.Colonies.WeightExpansion

variable {d k : ℕ} [NeZero d] {p : CriticalOffspring} (W : WeightExpansion p k d)

/-- Multiplication by the uncoloured colony density cancels the
normalizing denominator in the actual colouring PMF. -/
theorem weight_mul_fixedSubsetLaw (I : Finset ℕ) (dir : ℕ → Dir d) (J : I.powerset) :
    colonyWeight p k I dir * W.fixedSubsetLaw I dir J = coloringMass W.ε W.B I dir J := by
  have hp : 0 < coloringMass W.ε W.B I dir J :=
    ENNReal.coe_pos.mpr (mul_pos (W.B_pos _ _) (pow_pos W.ε_pos _))
  have hn : 0 < colonyWeight p k I dir := by
    rw [W.expansion]
    exact hp.trans_le (single_le_sum (fun _ _ ↦ zero_le) (mem_univ J))
  have ht : colonyWeight p k I dir < ∞ := by
    rw [W.expansion, ENNReal.sum_lt_top]
    exact fun _ _ ↦ ENNReal.coe_lt_top
  rw [W.fixedSubsetLaw_apply, div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hn.ne' ht.ne,
    mul_one]

private theorem tsum_configurations {n : ℕ} (C : Fin n → Type*) (w : ∀ i, C i → ℝ≥0∞) :
    (∑' c : ∀ i, C i, ∏ i, w i (c i)) = ∏ i, ∑' x, w i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv C).tsum_eq (fun c ↦ ∏ i, w i (c i)), ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
    rw [ih (fun i ↦ C i.succ) (fun i ↦ w i.succ)]

/-- Summing over all local plane codes, with a separate prescribed entrance
at every named vertex, gives the product of the coloured colony masses.
This sums the internal configurations of a proposed completion. Its
identification with physical prefix cylinders is a separate counting step. -/
theorem sum_coloured_plane_codes {n : ℕ} (I : Fin n → Finset ℕ) (dir : Fin n → ℕ → Dir d)
    (a : Fin n → ℕ) (ha : ∀ v, a v ∈ I v) (J : ∀ v, (I v).powerset) :
    (∑' c : ∀ v, {c : PlaneColonyCode // c.Valid k (I v) (dir v) (a v)},
      ∏ v, PlaneColonyCode.weight d p (I v) (c v).val * W.fixedSubsetLaw (I v) (dir v) (J v)) =
      ∏ v, coloringMass W.ε W.B (I v) (dir v) (J v) := by
  rw [tsum_configurations (fun v ↦ {c : PlaneColonyCode // c.Valid k (I v) (dir v) (a v)})
    (fun v c ↦ PlaneColonyCode.weight d p (I v) c.val * W.fixedSubsetLaw (I v) (dir v) (J v))]
  apply prod_congr rfl
  intro v _
  rw [ENNReal.tsum_mul_right]
  change weightAtEntrance p k (I v) (dir v) (a v) * _ = _
  rw [entranceInvariant p k (I v) (dir v) (a v) (ha v),W.weight_mul_fixedSubsetLaw]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The inventory after reconnecting with label `l` at the named endpoints
`u,v`. Different labels can connect the same two contracted components. -/
def rejoined (I : V → Finset ℕ) (u v : V) (l : ℕ) (x : V) : Finset ℕ :=
  if x = u ∨ x = v then insert l (I x) else I x

omit [Fintype V] in
theorem old_subset (I : V → Finset ℕ) (u v : V) (l : ℕ) (x : V) :
    I x ⊆ rejoined I u v l x := by
  unfold rejoined
  split
  · exact subset_insert _ _
  · exact Subset.rfl

/-- The product density for a particular reconnection, including all of
the fixed marks. -/
def reconnectionMass (I J : V → Finset ℕ) (hJ : ∀ x, J x ⊆ I x)
    (dir : V → ℕ → Dir d) (u v : V) (l : ℕ) : ℝ≥0∞ :=
  ∏ x, colonyWeight p k (rejoined I u v l x) (dir x) *
    W.fixedSubsetLaw (rejoined I u v l x) (dir x)
      ⟨J x, mem_powerset.mpr ((hJ x).trans (old_subset I u v l x))⟩

theorem reconnectionMass_eq (I J : V → Finset ℕ) (hJ : ∀ x, J x ⊆ I x)
    (dir : V → ℕ → Dir d) {u v : V} (huv : u ≠ v) {l : ℕ} (hu : l ∉ I u) (hv : l ∉ I v) :
    W.reconnectionMass I J hJ dir u v l =
      ((∏ x, (W.B (J x) (fun i ↦ dir x i.val) : ℝ≥0∞)) *
        (W.ε : ℝ≥0∞) ^ ((∑ x, (I x \ J x).card) + 2)) := by
  classical
  have hcard (x : V) : (rejoined I u v l x \ J x).card =
      (I x \ J x).card + (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
    rw [card_sdiff_of_subset ((hJ x).trans (old_subset I u v l x)), card_sdiff_of_subset (hJ x)]
    have hx := card_le_card (hJ x)
    by_cases hxu : x = u
    · subst x
      simp [rejoined, huv, hu]
      omega
    · by_cases hxv : x = v
      · subst x
        simp [rejoined, hxu, hv]
        omega
      · simp [rejoined, hxu, hxv]
  simp only [reconnectionMass, W.weight_mul_fixedSubsetLaw, coloringMass, ENNReal.coe_mul,
    ENNReal.coe_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hcard, sum_add_distrib]
  simp [add_assoc]

/-- Finite weighted average over one cut forest. Directions at free
incidences may change with the reconnection. Only the fixed directions
enter the common product. -/
theorem finite_reconnection_exchange (B : Finset ℕ) (hB : B.Nonempty)
    (I J : V → Finset ℕ) (hJ : ∀ x, J x ⊆ I x) (dir : V → ℕ → Dir d)
    (directions : ℕ → V → ℕ → Dir d)
    (fixed : ∀ e ∈ B, ∀ x, ∀ i ∈ J x, directions e x i = dir x i)
    (u v : ℕ → V) (ends : ∀ e ∈ B, u e ≠ v e ∧ e ∉ I (u e) ∧ e ∉ I (v e))
    (F : ℕ → ℝ≥0∞) :
    ∑ e ∈ B, W.reconnectionMass I J hJ (directions e) (u e) (v e) e * F e =
      ∑ e ∈ B, W.reconnectionMass I J hJ (directions e) (u e) (v e) e *
        ((B.card : ℝ≥0∞)⁻¹ * ∑ f ∈ B, F f) := by
  let c := (∏ x, (W.B (J x) (fun i ↦ dir x i.val) : ℝ≥0∞)) *
    (W.ε : ℝ≥0∞) ^ ((∑ x, (I x \ J x).card) + 2)
  have equal (e : ℕ) (he : e ∈ B) :
      W.reconnectionMass I J hJ (directions e) (u e) (v e) e = c := by
    obtain ⟨hne, hu, hv⟩ := ends e he
    rw [W.reconnectionMass_eq I J hJ _ hne hu hv]
    congr 1
    apply prod_congr rfl
    intro x _
    rw [show (fun i : J x ↦ directions e x i.val) = (fun i : J x ↦ dir x i.val) from
      funext fun i ↦ fixed e he x i i.property]
  simp_rw [sum_congr rfl (fun e he ↦ congrArg (· * F e) (equal e he))]
  rw [sum_congr rfl (fun e he ↦ congrArg (· * ((B.card : ℝ≥0∞)⁻¹ * ∑ f ∈ B, F f)) (equal e he)),
    ← mul_sum, sum_const, nsmul_eq_mul]
  have hcancel := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (card_pos.mpr hB).ne')
    (ENNReal.natCast_ne_top B.card)
  calc
    _ = c * (((B.card : ℝ≥0∞) * (B.card : ℝ≥0∞)⁻¹) * ∑ f ∈ B, F f) := by rw [hcancel, one_mul]
    _ = _ := by ac_rfl

end BRW.Colonies.WeightExpansion

#print axioms BRW.Colonies.WeightExpansion.weight_mul_fixedSubsetLaw
#print axioms BRW.Colonies.WeightExpansion.sum_coloured_plane_codes
#print axioms BRW.Colonies.WeightExpansion.reconnectionMass_eq
#print axioms BRW.Colonies.WeightExpansion.finite_reconnection_exchange
