module

public import BRW.SimplifiedDimerPublicProbes
public import BRW.SimplifiedDimerBoundaryAverage

@[expose] public section

/-! Finite public measures of bounded selected cuts and their uniformly resampled candidates. Both are defined on the original Kesten sample; latent addresses are integrated out. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

attribute [local instance] publicCutSigma

/-- A published cut with its root-side names read in the bounded spatial window. The first field always contains the entire public observation. -/
def cutOutcome (hd : 2≤d) (Q : Finset (Site d)) (Z : MarkedInput d) (u : List ℕ × ℕ) (e : Name × Name × Site d × Site d) : PublicCutData d :=
  (sampledObservation hd Z,windowRootNames Q (kestenWindow (cutWindow Q) Z.1) Z.2.1 (u.1++[u.2]),e)

/-- Publishing a candidate bond and the true marked observation is measurable in the public sigma algebra at any fixed slot. -/
theorem measurable_cutOutcome (hd : 2≤d) (Q : Finset (Site d)) (u : List ℕ × ℕ)
    (e : MarkedInput d → Name × Name × Site d × Site d) (me : Measurable e) :
    Measurable (fun Z ↦ cutOutcome hd Q Z u (e Z)) := by
  apply measurable_generateFrom
  rintro _ ⟨q,rfl⟩
  let L := publicListing hd
  have mL := measurable_publicListing (d := d) hd
  let B := cutWindow Q
  let V (Z : MarkedInput d) : MarkedWindowRecord d := (fullRead B (kestenWindow (withNeighbours B) Z.1),Z.2)
  have mV : Measurable V := (((measurable_fullRead B).comp (measurable_kestenWindow _)).prodMap measurable_id)
  cases q with
  | root h mh =>
    exact ((measurable_fst.comp (measurable_snd.comp mL)).prodMk (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp mL)))) mh
  | dimer a H mh =>
    let A : Set (Name × Site d) := H ×ˢ {a}
    have mA : MeasurableSet (Sum.inr '' A : Set (Unit ⊕ (Name × Site d))) := (mh.prod (measurableSet_singleton a)).inr_image
    have eq : (fun Z ↦ cutOutcome hd Q Z u (e Z)) ⁻¹' {y | (PublicProbe.dimer a H mh).holds y}=
        {Z | ∃ w, (L Z).1 w∈Sum.inr '' A} := by
      ext Z; change (∃ n, (n,a)∈(sampledObservation hd Z).dimers ∧ n∈H) ↔ _
      rw [←decode_publicListing]
      exact ⟨fun ⟨n,⟨w,h⟩,hn⟩ ↦ ⟨w,⟨(n,a),⟨hn,rfl⟩,h.symm⟩⟩,
        fun ⟨w,⟨⟨n,z⟩,⟨hn,hz⟩,m⟩⟩ ↦ ⟨n,⟨w,(show z=a from hz) ▸ m.symm⟩,hn⟩⟩
    rw [eq,Set.ofPred_exists]; exact .iUnion fun w ↦ ((measurable_pi_apply w).comp (measurable_fst.comp mL)) mA
  | fixed x y l r H mh =>
    let A : Set (Name × Name × Site d × Site d × Bool × Bool) := {v | (v.1,v.2.1)∈H ∧ v.2.2=(x,y,l,r)}
    have ma : MeasurableSet A := ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) mh).inter ((measurable_snd.comp measurable_snd) (measurableSet_singleton _))
    have eq : (fun Z ↦ cutOutcome hd Q Z u (e Z)) ⁻¹' {v | (PublicProbe.fixed x y l r H mh).holds v}=
        {Z | ∃ w : List ℕ × List ℕ, (L Z).2.2.2 w∈Sum.inr '' A} := by
      ext Z; change (∃ n m, (n,m,x,y,l,r)∈(sampledObservation hd Z).fixed ∧ (n,m)∈H) ↔ _
      rw [←decode_publicListing]
      constructor
      · rintro ⟨n,m,⟨w,z⟩,h⟩; exact ⟨w,⟨_,⟨h,rfl⟩,z.symm⟩⟩
      · rintro ⟨w,⟨⟨n,m,b⟩,⟨h,eq⟩,v⟩⟩
        change b=(x,y,l,r) at eq; subst b; exact ⟨n,m,⟨w,v.symm⟩,h⟩
    rw [eq,Set.ofPred_exists]
    exact .iUnion fun w ↦ ((measurable_pi_apply w).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mL)))) (ma.inr_image (α := Unit))
  | side H mh =>
    have eq : (fun Z ↦ cutOutcome hd Q Z u (e Z)) ⁻¹' {v | (PublicProbe.side H mh).holds v}=
        V ⁻¹' {Y | (PublicProbe.side H mh).window hd Q Y u ((0:Name),0,0,0)} := by
      ext Z; change (∃ n∈windowRootNames Q _ _ _, n∈H) ↔ ∃ w x, ¬u.1++[u.2] <+: w ∧ windowSite (V Z).1.1 w=some x ∧ x∈Q ∧ readName (V Z) w∈H
      have sw : (V Z).1.1=kestenWindow B Z.1 := kesten_fullRead_sites ..
      simp only [readName,sw]
      exact ⟨fun ⟨_,⟨w,x,h,s,q,rfl⟩,m⟩ ↦ ⟨w,x,h,s,q,m⟩,fun ⟨w,x,h,s,q,m⟩ ↦ ⟨_,⟨w,x,h,s,q,rfl⟩,m⟩⟩
    rw [eq]; exact mV ((PublicProbe.side H mh).measurable_window hd Q u _ measurable_const)
  | bond H mh => exact me mh

/-- Push forward each member of a countable family of weighted observations under the original source measure. -/
def indexedCutMeasure {ι α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (w : ι → α → ℝ≥0∞) (obs : ι → α → β) : Measure β :=
  Measure.sum fun i ↦ (μ.withDensity (w i)).map (obs i)

/-- Integration against the joint cut measure sums the scores on the actual realization before averaging. -/
theorem indexedCutMeasure_integral {ι α β : Type} [Countable ι] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (w : ι → α → ℝ≥0∞) (obs : ι → α → β) (mw : ∀ i, Measurable (w i)) (mo : ∀ i, Measurable (obs i))
    (f : β → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ y, f y ∂indexedCutMeasure μ w obs)=∫⁻ x, ∑' i, w i x*f (obs i x) ∂μ := by
  rw [indexedCutMeasure,lintegral_sum_measure,lintegral_tsum (f := fun i x ↦ w i x*f (obs i x)) (fun i ↦ ((mw i).mul (mf.comp (mo i))).aemeasurable)]
  apply tsum_congr; intro i
  exact (lintegral_map mf (mo i)).trans (lintegral_withDensity_eq_lintegral_mul μ (mw i) (mf.comp (mo i)))

/-- Finite intersections of public hit events. The empty intersection is the whole public space. -/
def probeCylinder (L : List (PublicProbe d)) : Set (PublicCutData d) := {P | ∀ q∈L, q.holds P}

omit [NeZero d] in
/-- Public cut measures of finite total mass are determined by their spatial cylinder probabilities. -/
theorem publicCutMeasure_ext (μ ν : Measure (PublicCutData d)) (finite : μ univ≠⊤)
    (agree : ∀ L : List (PublicProbe d), μ (probeCylinder L)=ν (probeCylinder L)) : μ=ν := by
  let S := Set.range (probeCylinder (d := d))
  have app (L K : List (PublicProbe d)) : probeCylinder (L++K)=probeCylinder L ∩ probeCylinder K := by
    ext x; simp [probeCylinder,List.mem_append,or_imp,forall_and]
  have gen : publicCutSigma d=MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · apply MeasurableSpace.generateFrom_le; rintro A ⟨q,rfl⟩
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨[q],by ext x; simp [probeCylinder]⟩
    · apply MeasurableSpace.generateFrom_le; rintro A ⟨L,rfl⟩
      induction L with
      | nil => simp [probeCylinder]
      | cons q L ih =>
        have m : @MeasurableSet _ (publicCutSigma d) {P | q.holds P} := MeasurableSpace.measurableSet_generateFrom ⟨q,rfl⟩
        convert m.inter ih using 1; ext x; simp [probeCylinder,List.mem_cons,or_imp,forall_and]
  have full : probeCylinder ([] : List (PublicProbe d))=univ := by ext x; simp [probeCylinder]
  apply Measure.ext_of_generateFrom_of_iUnion S (fun _ ↦ univ) gen
  · rintro A ⟨L,rfl⟩ B ⟨K,rfl⟩ _; exact ⟨L++K,app L K⟩
  · exact Set.eq_univ_of_forall (fun x ↦ Set.mem_iUnion.mpr ⟨0,Set.mem_univ x⟩)
  · exact fun _ ↦ ⟨[],full⟩
  · exact fun _ ↦ finite
  · rintro A ⟨L,rfl⟩; exact agree L

end BRW.Simplified.Dimer
