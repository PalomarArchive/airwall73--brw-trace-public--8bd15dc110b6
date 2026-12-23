module

public import BRW.SimplifiedDimerAddressLaw
public import BRW.SimplifiedDimerAnnularExchange

@[expose] public section

/-! All free cuts in the native annular exchange read their marks in
one field on actual particle-port addresses. The finite ordered
interiors, public names and the real terminal site are retained. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d n : ℕ} [NeZero d] {hd : 2≤d}

/-- One measurable vector of original names for every test of the
address-marked chart. Changing the joint name test does not resample. -/
def RankedChart.addressReader (C : RankedChart hd) : NameReader (EndpointDraw d) (Fin C.count → Name) where
  event := C.addressEvent
  measurable_event _ := C.measurable_addressEvent
  subset_univ _ := fun _ ⟨a,f,_,m,s⟩ ↦ ⟨a,f,Set.mem_univ _,m,s⟩
  good := {Y | Function.Injective Y.2.1}
  measurable_good := (measurable_fst.comp measurable_snd) measurableSet_distinct_names
  one Y inj ev := by
    obtain ⟨a,⟨c,eq,gap,real⟩,_,mono,marks⟩ := ev
    have start : C.shape.startsAt hd 0 := by
      have h := C.entered; generalize e : C.shape=S at h ⊢; cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
    refine ⟨fun i ↦ Y.2.1 (C.shape.nodeKey hd a (C.order i)),fun B ↦ ⟨?_,fun b ↦ ⟨a,⟨c,eq,gap,real⟩,b,mono,marks⟩⟩⟩
    rintro ⟨v,⟨k,eq',gap',real'⟩,b,m,_⟩
    obtain rfl : k=c := endpointCode_record_injective _ (eq'.symm.trans eq)
    exact C.shape.ordered_assignment_unique hd C.normal C.consistent C.gap C.only_gap 0 start _ v a real' real (gap'.trans gap.symm) C.order _ inj m mono ▸ b

/-- One cut score read from the original tree with *address-labelled*
incidences. Both formal incidences are retained in its counting chart. -/
def NamedCut.addressScore {T : NamedTreeInventory hd n} (_c : NamedCut T) (z : Site d)
    (g : (Fin n → Name) → ℝ≥0∞) (Y : EndpointDraw d) :=
  if h : formalPlacement hd z T.root T.tip T.table then (T.chart h.1).addressReader.score (zeroNames n) g Y else 0

/-- An addressed score is measurable under the original endpoint experiment. -/
theorem NamedCut.measurable_addressScore {T : NamedTreeInventory hd n} (c : NamedCut T) (z : Site d)
    {g : (Fin n → Name) → ℝ≥0∞} (meas : Measurable g) : Measurable (c.addressScore z g) := by
  change Measurable (fun Y ↦ c.addressScore z g Y)
  by_cases h : formalPlacement hd z T.root T.tip T.table
  · simpa only [NamedCut.addressScore,dite_eq_left h] using (T.chart h.1).addressReader.measurable_score (zeroNames n) meas
  · simpa only [NamedCut.addressScore,dite_eq_right h] using (measurable_const : Measurable (fun _ : EndpointDraw d ↦ (0:ℝ≥0∞)))

/-- Equal laws of both complete named charts give equality for a
nonnegative jointly Borel score of the selected physical cut. -/
theorem NamedCut.addressScore_integral {T : NamedTreeInventory hd n} (c : NamedCut T) (p : CriticalOffspring) (z : Site d)
    (g : (Fin n → Name) → ℝ≥0∞) (meas : Measurable g) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∫⁻ Y, c.addressScore z g Y ∂μ)=∫⁻ Y, c.score z g Y ∂μ := by
  let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have inj : ∀ᵐ Y ∂μ, Function.Injective Y.2.1 := Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (names_injective_ae (List ℕ)))
  dsimp only
  by_cases h : formalPlacement hd z T.root T.tip T.table
  · simp only [NamedCut.addressScore,NamedCut.score,dite_eq_left h]
    let C := T.chart h.1
    have eq := C.addressReader.compare C.reader μ μ (zeroNames _) inj inj 1
      (fun B hb ↦ (C.address_probability p (endpointMeasure p z) hb).trans (one_mul _).symm) g meas
    rw [one_mul] at eq; exact eq
  · simp only [NamedCut.addressScore,NamedCut.score,dite_eq_right h]

/-- Sum over all genuine finite endpoint cuts using their observed
address-labelled marks and the jointly measured name vector. -/
def addressCutSum (hd : 2≤d) (z : Site d)
    (g : (n : ℕ) → (T : NamedTreeInventory hd n) → NamedCut T → (Fin n → Name) → ℝ≥0∞) (Y : EndpointDraw d) :=
  ∑' (n : ℕ) (t : (T : NamedTreeInventory hd n) × NamedCut T), t.2.addressScore z (g n t.1 t.2) Y

/-- Switching all finite cut scores at once to the actual address field
preserves their original endpoint integral. -/
theorem address_cut_integral (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (g : (n : ℕ) → (T : NamedTreeInventory hd n) → NamedCut T → (Fin n → Name) → ℝ≥0∞) (hg : ∀ n T c, Measurable (g n T c)) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∫⁻ Y, addressCutSum hd z g Y ∂μ)=∫⁻ Y, markedEndpointCutSum hd z g Y ∂μ := by
  let A (n : ℕ) (t : (T : NamedTreeInventory hd n) × NamedCut T) := t.2.addressScore z (g n t.1 t.2)
  let F (n : ℕ) (t : (T : NamedTreeInventory hd n) × NamedCut T) := t.2.score z (g n t.1 t.2)
  have ma (n t) : Measurable (A n t) := t.2.measurable_addressScore z (hg n t.1 t.2)
  have mf (n t) : Measurable (F n t) := t.2.measurable_score z (hg n t.1 t.2)
  change (∫⁻ Y, ∑' n, ∑' t, A n t Y ∂_)=(∫⁻ Y, ∑' n, ∑' t, F n t Y ∂_)
  rw [lintegral_tsum (fun n ↦ (Measurable.tsum (ma n)).aemeasurable),lintegral_tsum (fun n ↦ (Measurable.tsum (mf n)).aemeasurable)]
  apply tsum_congr; intro n
  rw [lintegral_tsum (fun t ↦ (ma n t).aemeasurable),lintegral_tsum (fun t ↦ (mf n t).aemeasurable)]
  exact tsum_congr fun t ↦ t.2.addressScore_integral p z _ (hg n t.1 t.2)

/-- Uniform free-edge resampling under the real annular law in the
address-marked original tree, for all nonnegative measurable residual
forest scores and all physical boundary candidates simultaneously. -/
theorem address_annular_exchange (p : CriticalOffspring) (hd : 2≤d) (R : ℝ)
    (g : (n : ℕ) → (F : NamedForestInventory hd n) → F.Join → (Fin n → Name) → ℝ≥0∞) (hg : ∀ n F q, Measurable (g n F q)) :
    let μ := (realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    let avg := fun n (F : NamedForestInventory hd n) (v : Fin n → Name) ↦ (Fintype.card F.Join : ℝ≥0∞)⁻¹ * ∑ e : F.Join, g n F e v
    (∫⁻ Y, addressCutSum hd (terminalSite Y.1) (fun n _ c ↦ g n c.forest c.candidate) Y ∂μ)=
      ∫⁻ Y, addressCutSum hd (terminalSite Y.1) (fun n _ c ↦ avg n c.forest) Y ∂μ := by
  let aux := (nameLaw (List ℕ)).prod (seedLaw p hd)
  let μ : Measure (EndpointDraw d) := (realSpineLaw p R).prod aux
  let avg (n : ℕ) (F : NamedForestInventory hd n) (_q : F.Join) (v : Fin n → Name) := (Fintype.card F.Join : ℝ≥0∞)⁻¹ * ∑ e : F.Join, g n F e v
  have hm (n F q) : Measurable (avg n F q) := measurable_const.mul (Finset.measurable_fun_sum _ fun e _ ↦ hg n F e)
  have transport (f : (n : ℕ) → (T : NamedTreeInventory hd n) → NamedCut T → (Fin n → Name) → ℝ≥0∞) (hf : ∀ n T c, Measurable (f n T c)) :
      (∫⁻ Y, addressCutSum hd (terminalSite Y.1) f Y ∂μ)=∫⁻ Y, markedEndpointCutSum hd (terminalSite Y.1) f Y ∂μ := by
    dsimp only [μ,aux]
    rw [marked_annulus_integral,marked_annulus_integral]
    apply congrArg (fun v : ℝ≥0∞ ↦ ((Local.cloud p (Local.realAnnulus d R)) Set.univ)⁻¹*v)
    apply sum_congr rfl; intro z _
    calc
      _ = ∫⁻ Y, addressCutSum hd z f Y ∂(endpointMeasure p z).prod aux := by
        apply lintegral_congr_ae; filter_upwards [terminalSite_ae p hd z] with Y h; rw [h]
      _ = _ := address_cut_integral p hd z f hf
      _ = _ := by apply lintegral_congr_ae; filter_upwards [terminalSite_ae p hd z] with Y h; rw [h]
  exact (transport _ (fun n _ c ↦ hg n c.forest c.candidate)).trans ((annular_marked_exchange p hd R g hg).trans
    (transport _ (fun n _ c ↦ hm n c.forest c.candidate)).symm)

end BRW.Simplified.Dimer
