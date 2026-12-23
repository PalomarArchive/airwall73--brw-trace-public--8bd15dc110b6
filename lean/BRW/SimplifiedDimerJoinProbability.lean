module

public import BRW.SimplifiedDimerMarkedProduct

@[expose] public section

/-! Finite reattachment weights on the actual physical boundary of a list
of dimer colonies. Edges on parallel lattice bonds are separate choices.
For the marked configuration products the normalized probability is
uniform on this boundary, including joins at previously unvisited sites. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
variable {d n : ℕ} [NeZero d]

/-- Every physical bond joining selected distinct dimers supplies two opposite prescribed ports. -/
def bondPorts {a b : Site d} (ha : base a=a) (hb : base b=b) {q : Site d × Site d} (hq : q∈bonds a b) :
    Port a × Port b := by
  have hne : a≠b := fun he ↦ by simp [bonds,he] at hq
  obtain ⟨⟨hx,hy⟩,hxy⟩ : (q.1∈sites a ∧ q.2∈sites b) ∧ (lattice d).Adj q.1 q.2 := by simpa [bonds,hne] using hq
  have key (u v : Site d) (hv : base v=v) (h : u∈sites v) : base u=v := ((base_eq_iff u v).mpr (by rwa [hv])).trans hv
  exact ⟨⟨q.1,q.2,hx,fun h ↦ hne ((key _ _ ha h).symm.trans (key _ _ hb hy)),hxy⟩,
    ⟨q.2,q.1,hy,fun h ↦ hne ((key _ _ ha hx).symm.trans (key _ _ hb h)),hxy.symm⟩⟩

/-- Physical edges crossing the partition, listed by their two distinct colony indices and their actual lattice bond. -/
abbrev BoundaryJoin (T : Fin n → Table d) (A : Finset (Fin n)) :=
  (l : ↥A) × (r : ↥(univ\A)) × ↥(bonds (T l.val).1 (T r.val).1)

/-- The fresh incidence label at a reattached endpoint, distinct even when its physical bond is repeated. -/
def newLabel (T : Table d) : ℕ := T.2.1.sup id+1

/-- The original finite inventory contains no copy of the fresh label. -/
theorem newLabel_notMem (T : Table d) : newLabel T∉T.2.1 := by
  intro h; have := le_sup (f := id) h; change T.2.1.sup id+1 ≤ T.2.1.sup id at this; omega

/-- The local tables after inserting a particular boundary edge, with all surviving marked subsets kept fixed. -/
def rejoinedTable (T : Fin n → Table d) (hT : ∀ i, base (T i).1=(T i).1) {A : Finset (Fin n)}
    (q : BoundaryJoin T A) (i : Fin n) : Table d :=
  let ports := bondPorts (hT q.1.val) (hT q.2.1.val) q.2.2.property
  if i=q.1.val then addPort (T q.1.val) (newLabel (T q.1.val)) ports.1 else
    if i=q.2.1.val then addPort (T q.2.1.val) (newLabel (T q.2.1.val)) ports.2 else T i

/-- Summed interior and marking weight of a prescribed reattachment, including the correction at the distinguished empty slot. -/
def rejoinedMass (p : CriticalOffspring) (hd : 2≤d) (T : Fin n → Table d) (hT : ∀ i, base (T i).1=(T i).1)
    (J : Fin n → Finset ℕ) {A : Finset (Fin n)} (q : BoundaryJoin T A) : ℝ≥0∞ :=
  2*(d:ℝ≥0∞)*∏ i, markedFactor p hd (rejoinedTable T hT q i) (J i)

/-- Every choice of a real physical boundary edge gives the same multiple of the original marked inventory product. -/
theorem rejoinedMass_eq (p : CriticalOffspring) (hd : 2≤d) (T : Fin n → Table d) (hT : ∀ i, base (T i).1=(T i).1)
    (J : Fin n → Finset ℕ) (hJ : ∀ i, J i⊆(T i).2.1) {A : Finset (Fin n)} (q : BoundaryJoin T A) :
    rejoinedMass p hd T hT J q=(2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*∏ i, markedFactor p hd (T i) (J i) := by
  let l := q.1.val
  let r := q.2.1.val
  have hn : r≠l := fun he ↦ (mem_sdiff.mp q.2.1.property).2 (show r∈A by rw [he]; exact q.1.property)
  have he i : markedFactor p hd (rejoinedTable T hT q i) (J i) = markedFactor p hd (T i) (J i) *
      ((if i=l then (epsilon p d : ℝ≥0∞) else 1) * (if i=r then (epsilon p d : ℝ≥0∞) else 1)) := by
    by_cases hl : i=l
    · subst i; simp [rejoinedTable,l,r,hn.symm,markedFactor_addPort,newLabel_notMem,hJ]
    · by_cases hr : i=r
      · subst i; simp [rejoinedTable,l,r,hn,markedFactor_addPort,newLabel_notMem,hJ]
      · simp [rejoinedTable,show i≠q.1.val from hl,show i≠q.2.1.val from hr,hl,hr]
  unfold rejoinedMass
  simp_rw [he]
  rw [prod_mul_distrib,prod_mul_distrib]
  simp [pow_two]; ac_rfl

/-- Normalizing the reconnected configuration products over all actual crossing bonds gives exactly the reciprocal boundary cardinal for each one. -/
theorem boundary_join_probability (p : CriticalOffspring) (hd : 2≤d) (T : Fin n → Table d) (hT : ∀ i, base (T i).1=(T i).1)
    (J : Fin n → Finset ℕ) (hJ : ∀ i, J i⊆(T i).2.1) {A : Finset (Fin n)} (q : BoundaryJoin T A) :
    rejoinedMass p hd T hT J q / (∑ f : BoundaryJoin T A, rejoinedMass p hd T hT J f) = (Fintype.card (BoundaryJoin T A) : ℝ≥0∞)⁻¹ := by
  let W : ℝ≥0∞ := (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*∏ i, markedFactor p hd (T i) (J i)
  have hε : 0 < (epsilon p d : ℝ≥0∞) := ENNReal.coe_pos.mpr (coefficients (d := d) p).choose_spec.1
  have hB i : 0 < (portCoefficient p (tablePort hd (T i)) (J i) : ℝ≥0∞) := ENNReal.coe_pos.mpr (portCoefficient_spec p _ _).1
  have hd0 : (d:ℝ≥0∞)≠0 := by exact_mod_cast NeZero.ne d
  have hW : W≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd0) (pow_ne_zero _ hε.ne'))
    (prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero (hB i).ne' (pow_ne_zero _ hε.ne'))
  have hfin : W≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _))
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)) (ENNReal.prod_ne_top fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  let N : ℝ≥0∞ := Fintype.card (BoundaryJoin T A)
  have _ : Nonempty (BoundaryJoin T A) := ⟨q⟩
  have hN : N≠0 := by dsimp [N]; exact_mod_cast (Fintype.card_ne_zero (α := BoundaryJoin T A))
  simp_rw [rejoinedMass_eq p hd T hT J hJ]
  rw [sum_const,card_univ,nsmul_eq_mul]
  change W / (N*W)=N⁻¹
  rw [div_eq_mul_inv,ENNReal.mul_inv (.inl hN) (.inr hW),mul_left_comm,ENNReal.mul_inv_cancel hW hfin,mul_one]

end BRW.Simplified.Dimer
