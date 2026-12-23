module

public import BRW.SimplifiedDimerRelabelling

@[expose] public section

/-! Finite products for prescribed physical dimer inventories. The factors
are sums of ordinary stopped configurations at the specified entrances.
Fresh unmarked ports contribute one epsilon per endpoint. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal NNReal Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- A complete local plane configuration with its chosen entrance and distinct labels on all exits. -/
abbrev LocalConfig (T : Table d) (j : ℕ) :=
  (g : ↥(T.2.1.erase j) → List ℕ) × (V : Finset (List ℕ)) × StoppedFields d V g

/-- The actual mass of a compatible ordinary configuration with this recorded port assignment. -/
def localConfigMass (p : CriticalOffspring) (hd : 2≤d) (T : Table d) (j : ℕ) (x : LocalConfig T j) : ℝ≥0∞ :=
  if Realized (tablePort hd T) T.2.1 j x.1 x.2.1 x.2.2 then
    (2*(d:ℝ≥0∞))⁻¹^(x.2.1.card+T.2.1.card-2) * ∏ w : x.2.1, p.μ (x.2.2.1 w) else 0

/-- Summing the actual interiors and the label bijections recovers the colony weight at every entrance. -/
theorem localConfigMass_sum (p : CriticalOffspring) (hd : 2≤d) (T : Table d) (j : ℕ) (hj : j∈T.2.1) :
    ∑' x, localConfigMass p hd T j x = weight p (tablePort hd T) T.2.1 := by
  rw [entranceIndependent p _ _ _ _ hj,rootedWeight_configuration_sum p _ _ _ hj,ENNReal.tsum_sigma']
  apply tsum_congr; intro g
  exact ENNReal.tsum_sigma' (fun y ↦ localConfigMass p hd T j ⟨g,y⟩)

/-- Unnormalized mass at a finite inventory after the marks are sampled from the actual table kernel. -/
def markedFactor (p : CriticalOffspring) (hd : 2≤d) (T : Table d) (J : Finset ℕ) : ℝ≥0∞ :=
  markMass (epsilon p d) (portCoefficient p (tablePort hd T)) T.2.1 J

/-- Multiplying the marking probability by the total local mass cancels the entire normalizing weight. -/
theorem local_marked_sum (p : CriticalOffspring) (hd : 2≤d) (T : Table d) (j : ℕ) (hj : j∈T.2.1)
    (J : Finset ℕ) (hJ : J⊆T.2.1) :
    ∑' x : LocalConfig T j, tableMarkMeasure p hd T {J} * localConfigMass p hd T j x = markedFactor p hd T J := by
  rw [ENNReal.tsum_mul_left,localConfigMass_sum p hd T j hj,tableMarkMeasure_atom,dite_eq_left hJ]
  let P := tablePort hd T
  let I := T.2.1
  have hp : 0 < weight p P I := by
    rw [(portCoefficient_spec p P I).2]
    exact (show 0 < markMass (epsilon p d) (portCoefficient p P) I I by simpa [markMass] using (portCoefficient_spec p P I).1).trans_le
      (single_le_sum (fun _ _ ↦ zero_le) (mem_powerset_self I))
  change (markedFactor p hd T J / weight p P I) * weight p P I = _
  rw [div_eq_mul_inv,mul_assoc,ENNReal.inv_mul_cancel hp.ne' (weight_ne_top p P I),mul_one]

/-- Summing independent choices of internal configurations in a finite list factors even for countably infinite configuration spaces. -/
theorem tsum_configuration_product {n : ℕ} (A : Fin n → Type) (W : ∀ i, A i → ℝ≥0∞) :
    ∑' x : ∀ i, A i, ∏ i, W i (x i) = ∏ i, ∑' x, W i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv A).tsum_eq,ENNReal.tsum_prod',Fin.prod_univ_succ]
    change (∑' x : A 0, ∑' y : ∀ i : Fin n, A i.succ, ∏ i, W i (Fin.cons x y i))=_
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,ENNReal.tsum_mul_left]
    rw [ih (fun i ↦ A i.succ) (fun i ↦ W i.succ),ENNReal.tsum_mul_right]

/-- On an arbitrary finite list of inventories and entrances the sum over complete independently stopped, marked interiors is the product in (product). -/
theorem marked_configuration_product (p : CriticalOffspring) (hd : 2≤d) {n : ℕ} (T : Fin n → Table d)
    (j : Fin n → ℕ) (hj : ∀ i, j i∈(T i).2.1) (J : Fin n → Finset ℕ) (hJ : ∀ i, J i⊆(T i).2.1) :
    (∑' x : ∀ i, LocalConfig (T i) (j i), ∏ i, tableMarkMeasure p hd (T i) {J i} * localConfigMass p hd (T i) (j i) (x i)) =
      ∏ i, markedFactor p hd (T i) (J i) := by
  rw [tsum_configuration_product (fun i ↦ LocalConfig (T i) (j i))
    (fun i x ↦ tableMarkMeasure p hd (T i) {J i} * localConfigMass p hd (T i) (j i) x)]
  exact prod_congr rfl fun i _ ↦ local_marked_sum p hd (T i) (j i) (hj i) (J i) (hJ i)

/-- Extend a table by the actual prescribed port of a newly joined bond. -/
def addPort (T : Table d) (i : ℕ) (v : Port T.1) : Table d :=
  ⟨T.1,insert i T.2.1,fun k ↦ if h : k.val∈T.2.1 then T.2.2 ⟨k,h⟩ else v⟩

/-- An unmarked new physical incidence contributes exactly one epsilon, regardless of its prescribed lattice bond. -/
theorem markedFactor_addPort (p : CriticalOffspring) (hd : 2≤d) (T : Table d) (v : Port T.1) {i : ℕ}
    (hi : i∉T.2.1) (J : Finset ℕ) (hJ : J⊆T.2.1) :
    markedFactor p hd (addPort T i v) J = markedFactor p hd T J * epsilon p d := by
  have he : portCoefficient p (tablePort hd (addPort T i v)) J = portCoefficient p (tablePort hd T) J := by
    have eqp := portCoefficient_relabel (a := T.1) p (tablePort hd (addPort T i v)) (tablePort hd T) (Equiv.refl _) J
      (fun k hk ↦ by have hm := hJ hk; simp [tablePort,addPort,hm])
    have eid : J.map (Equiv.refl ℕ).toEmbedding=J := by ext k; simp
    rw [eid] at eqp
    exact eqp
  have hc : (insert i T.2.1).card-J.card = (T.2.1.card-J.card)+1 := by
    rw [card_insert_of_notMem hi]; have := card_le_card hJ; omega
  unfold markedFactor markMass
  rw [he,show (addPort T i v).2.1=insert i T.2.1 from rfl,hc,pow_succ,mul_assoc]

/-- For a fixed choice of the two colonies and their physical ports the unsampled slot correction and two unmarked ends give exactly the pairing factor in §6.2. -/
theorem marked_join_ratio (p : CriticalOffspring) (hd : 2≤d) (T U : Table d) (v : Port T.1) (w : Port U.1)
    {i k : ℕ} (hi : i∉T.2.1) (hk : k∉U.2.1) (J K : Finset ℕ) (hJ : J⊆T.2.1) (hK : K⊆U.2.1)
    (other : ℝ≥0∞) :
    2*(d:ℝ≥0∞) * (markedFactor p hd (addPort T i v) J * markedFactor p hd (addPort U k w) K * other) =
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2) * (markedFactor p hd T J * markedFactor p hd U K * other) := by
  rw [markedFactor_addPort p hd T v hi J hJ,markedFactor_addPort p hd U w hk K hK,pow_two]
  ac_rfl

end BRW.Simplified.Dimer
