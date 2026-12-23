module

public import BRW.RecurrencePrefixEnumeration

@[expose] public section

/-! Joint Borel law of all interior uniforms and the full continuation of
one physical prefix. In particular the name test may compare an interior
name with exterior names at the same site. -/

noncomputable section
open LatticeProb MeasureTheory MeasurableSpace Set
open scoped Classical ENNReal
namespace BRW.Recurrence.DecoratedPrefix

variable {d : ℕ} [NeZero d] (c : DecoratedPrefix d)

abbrev Seeds := (c.tree.parents → Name) × ((c.tree.parents → Name) × (c.tree.parents → Name))

def seedsLaw : Measure c.Seeds :=
  let m := Measure.pi (fun _ : c.tree.parents ↦ (volume : Measure Name))
  m.prod (m.prod m)

def record (z : MarkedSample d) : c.Seeds × MarkedSample d :=
  ((fun i ↦ z.2.2.1 i.val,(fun i ↦ z.2.2.2.1 i.val,fun i ↦ z.2.2.2.2 i.val)),c.tree.continuation z)

omit [NeZero d] in
private theorem cont_meas : Measurable (c.tree.continuation (d := d)) := by
  unfold PlaneCutPrefix.continuation
  repeat' first | apply Measurable.prodMap | exact Measurable.of_eval (fun _ ↦ measurable_pi_apply _)

omit [NeZero d] in
theorem record_meas : Measurable c.record := by
  apply Measurable.prodMk _ c.cont_meas
  exact (Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
    ((Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
      (Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

private abbrev Box (P : Type*) := @Set.pi P (fun _ ↦ Name) univ '' univ.pi
  (fun _ : P ↦ {s : Set Name | MeasurableSet s})

private theorem rectangle (p : CriticalOffspring)
    (U V N : c.tree.parents → Set Name) (hU : ∀ i, MeasurableSet (U i))
    (hV : ∀ i, MeasurableSet (V i)) (hN : ∀ i, MeasurableSet (N i))
    (S : Set (MarkedSample d)) (hS : MeasurableSet S) :
    let R := ((univ.pi U) ×ˢ ((univ.pi V) ×ˢ (univ.pi N))) ×ˢ S
    (((markedLaw p d).restrict c.event).map c.record) R =
      (markedLaw p d c.event • (c.seedsLaw.prod (markedLaw p d))) R := by
  let t := c.tree
  let D (w : List ℕ) := if h : w ∈ t.steps then c.dir ⟨w,h⟩ else (0,true)
  let coin (w : List ℕ) := if h : w ∈ t.parents then c.coin ⟨w,h⟩ else false
  let lift (H : t.parents → Set Name) (w : List ℕ) := if h : w ∈ t.parents then H ⟨w,h⟩ else univ
  have hm (H : t.parents → Set Name) (h : ∀ i, MeasurableSet (H i)) (w) (hw : w ∈ t.parents) :
      MeasurableSet (lift H w) := by simpa [lift,hw] using h ⟨w,hw⟩
  let R := ((univ.pi U) ×ˢ ((univ.pi V) ×ˢ (univ.pi N))) ×ˢ S
  have mR : MeasurableSet R := ((MeasurableSet.univ_pi hU).prod
    ((MeasurableSet.univ_pi hV).prod (MeasurableSet.univ_pi hN))).prod hS
  let E := t.seedEvent D coin (lift U) (lift V) (lift N)
  have pi_iff (H : t.parents → Set Name) (g : List ℕ → Name) :
      (fun i : t.parents ↦ g i.val) ∈ univ.pi H ↔ g ∈ Set.pi t.parents (lift H) := by
    constructor
    · intro h w hw
      change w ∈ t.parents at hw
      rw [show lift H w = H ⟨w,hw⟩ from dite_eq_left hw]
      exact h ⟨w,hw⟩ trivial
    · intro h i _
      simpa [lift,i.property] using h i.val i.property
  have sets : c.record ⁻¹' R ∩ c.event = t.continuation ⁻¹' S ∩ E := by
    ext z
    change (((_ ∈ univ.pi U ∧ _ ∈ univ.pi V ∧ _ ∈ univ.pi N) ∧ _) ∧
      ((_ ∧ _) ∧ _ ∧ True)) ↔ _ ∧ ((_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _)
    constructor
    · rintro ⟨⟨⟨u,v,n⟩,hs⟩,ht,hc,_⟩
      exact ⟨hs,ht,hc,(pi_iff U z.2.2.1).mp u,(pi_iff V z.2.2.2.1).mp v,(pi_iff N z.2.2.2.2).mp n⟩
    · rintro ⟨hs,ht,hc,u,v,n⟩
      exact ⟨⟨⟨(pi_iff U z.2.2.1).mpr u,(pi_iff V z.2.2.2.1).mpr v,(pi_iff N z.2.2.2.2).mpr n⟩,hs⟩,ht,hc,trivial⟩
  have vol (H : t.parents → Set Name) : (∏ w ∈ t.parents, volume (lift H w)) = ∏ i, volume (H i) := by
    rw [← Finset.prod_attach t.parents (fun w ↦ volume (lift H w))]
    apply Finset.prod_congr rfl
    intro i _
    simp [lift,i.property]
  change (((markedLaw p d).restrict c.event).map c.record) R = _
  rw [Measure.map_apply c.record_meas mR,Measure.restrict_apply (c.record_meas mR),sets,
    ← Measure.restrict_apply (c.cont_meas hS),← Measure.map_apply c.cont_meas hS]
  change (((markedLaw p d).restrict (t.seedEvent D coin (lift U) (lift V) (lift N))).map t.continuation) S = _
  rw [t.seedEvent_continuation p _ _ _ _ _ (hm U hU) (hm V hV) (hm N hN),
    t.seedEvent_mass p _ _ _ _ _ (hm U hU) (hm V hV) (hm N hN)]
  simp only [Measure.smul_apply,smul_eq_mul,seedsLaw,Measure.prod_prod,Measure.pi_pi,
    Finset.prod_mul_distrib,vol]
  change (markedLaw p d c.event * _ * _) = _
  ac_rfl

/-- Any joint Borel test of the inside colour/name seeds and the reindexed
outside fields can be evaluated on this product law. -/
theorem record_law (p : CriticalOffspring) :
    ((markedLaw p d).restrict c.event).map c.record =
      markedLaw p d c.event • (c.seedsLaw.prod (markedLaw p d)) := by
  let B := Box c.tree.parents
  let E := {S : Set (MarkedSample d) | MeasurableSet S}
  let seedBoxes := image2 (· ×ˢ ·) B (image2 (· ×ˢ ·) B B)
  let boxes := image2 (· ×ˢ ·) seedBoxes E
  have sp : IsCountablySpanning B := IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet
  have gen : generateFrom B = _ := generateFrom_pi
  have genS : generateFrom seedBoxes = _ := generateFrom_eq_prod gen
    (generateFrom_eq_prod gen gen sp sp) sp (sp.prod sp)
  have full : univ ∈ B := ⟨fun _ ↦ univ,fun _ _ ↦ (show MeasurableSet (univ : Set Name) from .univ),by simp⟩
  have hfull {X Y : Type} {a : Set (Set X)} {b : Set (Set Y)} (ha : univ ∈ a) (hb : univ ∈ b) :
      univ ∈ image2 (· ×ˢ ·) a b := ⟨_,ha,_,hb,univ_prod_univ⟩
  have test : ∀ R ∈ boxes, (((markedLaw p d).restrict c.event).map c.record) R =
      (markedLaw p d c.event • (c.seedsLaw.prod (markedLaw p d))) R := by
    rintro _ ⟨_,⟨_,⟨U,hU,rfl⟩,_,⟨_,⟨V,hV,rfl⟩,_,⟨N,hN,rfl⟩,rfl⟩,rfl⟩,S,hS,rfl⟩
    exact c.rectangle p _ _ _ (fun i ↦ hU i trivial) (fun i ↦ hV i trivial) (fun i ↦ hN i trivial) S hS
  apply ext_of_generate_finite boxes
    (generateFrom_eq_prod genS generateFrom_measurableSet (sp.prod (sp.prod sp)) isCountablySpanning_measurableSet).symm
    ((isPiSystem_pi.prod (isPiSystem_pi.prod isPiSystem_pi)).prod isPiSystem_measurableSet) test
  have hu : (univ : Set (MarkedSample d)) ∈ E := by
    change MeasurableSet (univ : Set (MarkedSample d)); exact MeasurableSet.univ
  have hseed : univ ∈ seedBoxes := hfull (a := B) (b := image2 (· ×ˢ ·) B B) full
    (hfull (a := B) (b := B) full full)
  exact test _ (hfull (a := seedBoxes) (b := E) hseed hu)

end BRW.Recurrence.DecoratedPrefix

#print axioms BRW.Recurrence.DecoratedPrefix.record_law
