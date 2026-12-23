module

public import BRW.SimplifiedDimerChartInventory

@[expose] public section

/-! All physical free cuts of the native finite endpoint chart, with a
single sampled vector of increasing names. Tests can inspect the entire
residual forest and the distinguished physical bond. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d n : ℕ} [NeZero d] {hd : 2≤d}

/-- The formal root row at zero, before specifying a position for the
hidden exit. -/
def rootPlacement (T : NamedTreeInventory hd n) : Prop :=
  ((tablePort hd (T.table T.root) n).inside,(tablePort hd (T.table T.root) n).outside)=(0,(formalRootPort hd).outside)

/-- Recovered endpoint charts are in bijection with the entire finite
ranked undirected inventories having the prescribed physical root. -/
def chartInventoryEquiv (hd : 2≤d) : RankedChart hd ≃ {t : (n : ℕ) × NamedTreeInventory hd n // rootPlacement t.2} where
  toFun C := ⟨⟨C.count,C.inventory⟩,C.root_info.choose_spec.2.2.2⟩
  invFun t := t.val.2.chart t.property
  left_inv C := C.inventory_chart
  right_inv := by
    rintro ⟨⟨n,T⟩,h⟩
    let C := T.chart h
    have eq : C.inventory=T := by
      apply NamedTreeInventory.chart_injective C.root_info.choose_spec.2.2.2 h
      exact C.inventory_chart
    exact Subtype.ext (congrArg (Sigma.mk n) eq)

/-- The physical site z of the tip under the native endpoint measure
agrees with the actual unsampled last step in that draw's whole chart. -/
theorem RankedChart.actual_placement (C : RankedChart hd) (z : Site d) (c : EndpointCode d)
    (pos : position 0 (c.steps (formalExitDir hd)) c.1.exitWord.dropLast=z)
    (f : List ℕ → Name) (U : (List ℕ × Table d) → Finset ℕ)
    (ev : (c.record (formalExitDir hd),f,U)∈C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order Set.univ) :
    formalPlacement hd z C.inventory.root C.inventory.tip C.inventory.table := by
  obtain ⟨a,⟨b,eq,gap,real⟩,_,_,_⟩ := ev
  have same : b=c := (endpointCode_record_injective _ eq).symm
  subst b
  have start : C.shape.startsAt hd 0 := by
    have h := C.entered; generalize eq : C.shape=S at h ⊢
    cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  have bond := C.shape.read_gapBond hd C.consistent a C.gap (0,0) start _ real
  dsimp only at bond; rw [gap,ite_eq_right c.1.exit_nonempty] at bond
  have endpos : position 0 (c.steps (formalExitDir hd)) c.1.exitWord=z+dirVec (formalExitDir hd) := by
    have e := List.dropLast_append_getLast c.1.exit_nonempty
    calc
      _ = position 0 (c.steps (formalExitDir hd)) (c.1.exitWord.dropLast++[c.1.exitWord.getLast c.1.exit_nonempty]) := congrArg _ e.symm
      _ = _ := by rw [position_child,e,c.exit_step,pos]
  exact ⟨C.root_info.choose_spec.2.2.2,(C.tip_info.choose_spec.2.2 (0,0)).symm.trans (bond.trans (Prod.ext pos endpos))⟩

/-- The sorted vector belonging to the unique realized chart can be
read once for all public tests and all its distinguished edges. -/
theorem RankedChart.one_name_vector (C : RankedChart hd) (Y : EndpointDraw d) (inj : Function.Injective Y.2.1)
    (ev : Y∈C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order Set.univ) :
    ∃ a : C.shape.Assignment hd, ∀ B : Set (Fin C.count → Name),
      Y∈C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order B ↔ (fun i ↦ Y.2.1 (C.shape.nodeKey hd a (C.order i)))∈B := by
  obtain ⟨a,fit,_,mono,marks⟩ := ev
  obtain ⟨c,record,gap,real⟩ := fit
  have start : C.shape.startsAt hd 0 := by
    have h := C.entered; generalize eq : C.shape=S at h ⊢
    cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  refine ⟨a,fun B ↦ ⟨?_,fun h ↦ ⟨a,⟨c,record,gap,real⟩,h,mono,marks⟩⟩⟩
  rintro ⟨b,⟨e,hr,hg,he⟩,hb,mb,_⟩
  obtain rfl : e=c := endpointCode_record_injective _ (hr.symm.trans record)
  have same := C.shape.ordered_assignment_unique hd C.normal C.consistent C.gap C.only_gap 0 start _ b a he real
    (hg.trans gap.symm) C.order _ inj mb mono
  exact same ▸ hb

/-- The native event on a whole ranked marked tree with a genuine
pointed cut and an arbitrary name test, including both formal rows. -/
def NamedCut.readEvent {T : NamedTreeInventory hd n} (_c : NamedCut T) (z : Site d) (B : Set (Fin n → Name)) : Set (EndpointDraw d) :=
  if h : formalPlacement hd z T.root T.tip T.table then
    (T.chart h.1).shape.namedShapeEvent hd (T.chart h.1).gap (formalExitDir hd) (T.chart h.1).order B
  else ∅

/-- Every cut reader is a measurable event on the original endpoint draw. -/
theorem NamedCut.measurable_readEvent {T : NamedTreeInventory hd n} (c : NamedCut T) (z : Site d) {B : Set (Fin n → Name)} (hm : MeasurableSet B) :
    MeasurableSet (c.readEvent z B) := by
  unfold readEvent
  split
  · exact BranchShape.measurable_namedShapeEvent hd _ _ _ _ hm
  · exact .empty

/-- The forest simplex integral arising on the other side of a given
physical free cut. -/
def NamedForestInventory.simplexMass (F : NamedForestInventory hd n) (p : CriticalOffspring) (z : Site d) (B : Set (Fin n → Name)) : ℝ≥0∞ :=
  if formalPlacement hd z F.root F.tip F.table then
    Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {a | StrictMono a}) * ∏ i, markedFactor p hd (F.table i) (F.marks i).val
  else 0

/-- For a given residual inventory the native mass above every physical
join has the same density even when the test depends on another candidate. -/
theorem NamedForestInventory.freeCut_probability (F : NamedForestInventory hd n) (p : CriticalOffspring) (z : Site d)
    (q : F.Join) {B : Set (Fin n → Name)} (hm : MeasurableSet B) :
    ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))) ((F.freeCut q).readEvent z B)=
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2) * F.simplexMass p z B := by
  unfold NamedCut.readEvent simplexMass
  change ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))) (if h : formalPlacement hd z F.root F.tip (F.joinedTable q) then _ else ∅)=_*_
  by_cases ok : formalPlacement hd z F.root F.tip F.table
  · rw [dite_eq_left ((F.join_formal_iff q z).mpr ok),ite_eq_left ok]
    exact F.pairing_density p z (formalRootPort hd).outside (formalExitDir hd) (congrArg Prod.fst ok.1) ok.2 q hm
  · rw [dite_eq_right (mt (F.join_formal_iff q z).mp ok),ite_eq_right ok,measure_empty,mul_zero]

/-- A native marked experiment is counted by a cut reader over all sizes
and physical inventories. For a realized endpoint this count reduces to
the genuine cuts of its single sorted chart. -/
def endpointCutCount (hd : 2≤d) (z : Site d)
    (B : (n : ℕ) → (T : NamedTreeInventory hd n) → NamedCut T → Set (Fin n → Name)) (Y : EndpointDraw d) : ℝ≥0∞ :=
  ∑' (n : ℕ) (t : (T : NamedTreeInventory hd n) × NamedCut T), (t.2.readEvent z (B n t.1 t.2)).indicator (fun _ ↦ 1) Y

/-- A size-indexed name test can be transported across equality of charts
whose dimensions are stored inside the chart. -/
def RankedChart.nameEventAt (C : RankedChart hd) (m : ℕ) (B : Set (Fin m → Name)) : Set (EndpointDraw d) :=
  if h : C.count=m then C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order ((fun v ↦ v ∘ finCongr h.symm) ⁻¹' B) else ∅

/-- At the actual dimension the transported test is the original joint name event. -/
theorem RankedChart.nameEventAt_self (C : RankedChart hd) (B : Set (Fin C.count → Name)) :
    C.nameEventAt C.count B=C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order B := by
  unfold nameEventAt; rw [dite_eq_left rfl]; rfl

/-- Almost surely every cut count on the finite endpoint is a sum over
the rootside-to-tip free edges of its actual recovered graph, all read
with the same name vector. The statement is simultaneous in all tests. -/
theorem endpointCutCount_native (p : CriticalOffspring) (hd : 2≤d) (z : Site d) :
    ∀ᵐ Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)),
      ∃ (C : RankedChart hd) (a : C.shape.Assignment hd),
        Y∈C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order Set.univ ∧
        ∀ B, endpointCutCount hd z B Y=∑' c : NamedCut C.inventory,
          if (fun i ↦ Y.2.1 (C.shape.nodeKey hd a (C.order i)))∈B C.count C.inventory c then 1 else 0 := by
  filter_upwards [native_chart_partition p hd z,native_ranked_endpoint_ae p hd z] with Y part code
  obtain ⟨C,ev,unique⟩ := part
  obtain ⟨k,inj,hk,pos,_⟩ := code
  obtain ⟨a,names⟩ := C.one_name_vector Y inj ev
  have legal : formalPlacement hd z C.inventory.root C.inventory.tip C.inventory.table :=
    C.actual_placement z k pos Y.2.1 Y.2.2 (by simpa only [← hk] using ev)
  refine ⟨C,a,ev,fun B ↦ ?_⟩
  let all (q : (n : ℕ) × NamedTreeInventory hd n) := ∑' c : NamedCut q.2,
    (c.readEvent z (B q.1 q.2 c)).indicator (fun _ ↦ (1:ℝ≥0∞)) Y
  have reindex : endpointCutCount hd z B Y=∑' q, all q := by unfold endpointCutCount all; simp_rw [ENNReal.tsum_sigma']
  rw [reindex,tsum_eq_single (⟨C.count,C.inventory⟩ : (n : ℕ) × NamedTreeInventory hd n)]
  · apply tsum_congr; intro c
    have mem : Y∈c.readEvent z (B C.count C.inventory c) ↔ (fun i ↦ Y.2.1 (C.shape.nodeKey hd a (C.order i)))∈B C.count C.inventory c := by
      unfold NamedCut.readEvent; rw [dite_eq_left legal]
      let D := C.inventory.chart legal.1
      have he := congrArg (fun E : RankedChart hd ↦ E.nameEventAt C.count (B C.count C.inventory c)) C.inventory_chart
      have same : D.shape.namedShapeEvent hd D.gap (formalExitDir hd) D.order (B C.count C.inventory c)=
          C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order (B C.count C.inventory c) :=
        (D.nameEventAt_self _).symm.trans (he.trans (C.nameEventAt_self _))
      change Y∈D.shape.namedShapeEvent hd D.gap _ D.order _ ↔ _
      rw [same]; exact names _
    by_cases h : Y∈c.readEvent z (B C.count C.inventory c)
    · rw [Set.indicator_of_mem h,ite_eq_left (mem.mp h)]
    · rw [Set.indicator_of_notMem h,ite_eq_right (mt mem.mpr h)]
  · rintro ⟨n,T⟩ ne
    apply ENNReal.tsum_eq_zero.mpr; intro c
    apply Set.indicator_of_notMem
    unfold NamedCut.readEvent; split
    next h =>
      intro hit
      have eu : Y∈(T.chart h.1).shape.namedShapeEvent hd (T.chart h.1).gap (formalExitDir hd) (T.chart h.1).order Set.univ := by
        obtain ⟨v,fit,_,mono,mark⟩ := hit; exact ⟨v,fit,Set.mem_univ _,mono,mark⟩
      have charts := unique _ eu
      have raw := congrArg (fun D ↦ ((chartInventoryEquiv hd) D).val) charts
      exact ne (((congrArg Subtype.val ((chartInventoryEquiv hd).apply_symm_apply ⟨⟨n,T⟩,h.1⟩)).symm).trans raw)
    next => exact Set.notMem_empty _

/-- The joint original endpoint integral summed over every eligible free
cut and every possible residual forest. The Borel tests may use the
whole forest as well as its selected physical boundary bond. -/
theorem native_forest_cut_density (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (B : (n : ℕ) → (F : NamedForestInventory hd n) → F.Join → Set (Fin n → Name))
    (meas : ∀ n F e, MeasurableSet (B n F e)) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∫⁻ Y, endpointCutCount hd z (fun n _ c ↦ B n c.forest c.candidate) Y ∂μ)=
    (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2) * ∑' n : ℕ, ∑' F : NamedForestInventory hd n, ∑ e : F.Join, F.simplexMass p z (B n F e) := by
  let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
  let event (n) (t : (T : NamedTreeInventory hd n) × NamedCut T) := t.2.readEvent z (B n t.2.forest t.2.candidate)
  have hm (n) (t) : MeasurableSet (event n t) := t.2.measurable_readEvent z (meas n _ _)
  have term (n : ℕ) (f : (F : NamedForestInventory hd n) × F.Join) : μ (event n ((markedCutRejoin hd n).symm f)) =
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*f.1.simplexMass p z (B n f.1 f.2) := by
    have e := congrArg (fun v : (F : NamedForestInventory hd n) × F.Join ↦ B n v.1 v.2) ((markedCutRejoin hd n).apply_symm_apply f)
    change μ ((f.1.freeCut f.2).readEvent z (B n (f.1.freeCut f.2).forest (f.1.freeCut f.2).candidate))=_
    rw [show B n (f.1.freeCut f.2).forest (f.1.freeCut f.2).candidate=B n f.1 f.2 from e]
    exact f.1.freeCut_probability p z f.2 (meas n _ _)
  dsimp only
  unfold endpointCutCount
  change (∫⁻ Y, ∑' n, ∑' t, (event n t).indicator (fun _ ↦ 1) Y ∂μ)=_
  rw [lintegral_tsum (fun n ↦ (Measurable.tsum fun t ↦ measurable_const.indicator (hm n t)).aemeasurable)]
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr; intro n
  rw [lintegral_tsum (fun t ↦ (measurable_const.indicator (hm n t)).aemeasurable)]
  trans ∑' t, μ (event n t)
  · exact tsum_congr fun t ↦ lintegral_indicator_one (hm n t)
  rw [←(markedCutRejoin hd n).symm.tsum_eq (fun t ↦ μ (event n t))]
  calc
    _ = ∑' f : (F : NamedForestInventory hd n) × F.Join, _ := tsum_congr (term n)
    _ = _ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_sigma']; simp_rw [tsum_fintype]

end BRW.Simplified.Dimer
