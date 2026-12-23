module

public import BRW.RecurrenceLocalReadingDensity

@[expose] public section

/-! Seed disintegration for the named cut in Proposition 5.6, Steps 1–3. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical ENNReal

namespace BRW.Recurrence.NamedCut
open Colonies

variable {d k : ℕ} [NeZero d] {p : CriticalOffspring} {C : NamedCut}

/-- The interior names indexed by their slots, together with the continuation. -/
abbrev NamedExterior (C : NamedCut) (d : ℕ) := (C.inside → Name) × MarkedSample d

abbrev uniformNames (V : Type*) [Fintype V] : Measure (V → Name) :=
  Measure.pi fun _ : V ↦ (volume : Measure Name)

abbrev namedExteriorLaw (p : CriticalOffspring) (d : ℕ) [NeZero d] (C : NamedCut) :
    Measure (NamedExterior C d) :=
  (uniformNames C.inside).prod (markedLaw p d)

private theorem restrictNames {V P : Type*} [Fintype V] [Fintype P] (a : V ↪ P) :
    MeasurePreserving (fun (x : P → Name) v ↦ x (a v)) (uniformNames P) (uniformNames V) := by
  refine ⟨Measurable.of_eval (fun v ↦ measurable_pi_apply (a v)), ?_⟩
  simpa only [uniformNames, ← Measure.infinitePi_eq_pi] using
    (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : P ↦ (volume : Measure Name)) a.injective)

def readSeeds {r : Reading C d} (a : C.inside ↪ r.1.tree.parents) :
    r.1.Seeds × MarkedSample d → (C.inside → Name × Name) × NamedExterior C d :=
  fun x ↦ (fun v ↦ (x.1.1 (a v), x.1.2.1 (a v)), (fun v ↦ x.1.2.2 (a v), x.2))

private theorem readSeeds_law (r : Reading C d) (a : C.inside ↪ r.1.tree.parents) :
    MeasurePreserving (readSeeds a) (r.1.seedsLaw.prod (markedLaw p d))
      ((Measure.pi fun _ : C.inside ↦ (volume : Measure Name).prod volume).prod
        (namedExteriorLaw p d C)) := by
  let m := uniformNames C.inside
  let n := markedLaw p d
  let e := MeasurableEquiv.arrowProdEquivProdArrow Name Name C.inside
  have hpair := (measurePreserving_arrowProdEquivProdArrow Name Name C.inside
    (fun _ ↦ volume) (fun _ ↦ volume)).symm e
  have hrestrict := restrictNames a
  have hread := (hrestrict.prod (hrestrict.prod hrestrict)).prod (MeasurePreserving.id n)
  let assoc := MeasurableEquiv.prodAssoc (α := (C.inside → Name)) (β := (C.inside → Name))
    (γ := (C.inside → Name))
  have hleft := ((measurePreserving_prodAssoc m m m).symm assoc).prod (MeasurePreserving.id n)
  have hassoc := (measurePreserving_prodAssoc (m.prod m) m n).comp hleft
  exact (hpair.prod (MeasurePreserving.id (m.prod n))).comp (hassoc.comp hread)

private theorem fixedSubsetLaw_relabel (W : WeightExpansion p k d) (I : Finset ℕ)
    (dir : ℕ → Dir d) (σ : Equiv.Perm ℕ) (J : I.powerset) :
    W.fixedSubsetLaw (I.map σ.toEmbedding) (dir ∘ σ.symm)
      ⟨J.val.map σ.toEmbedding, Finset.mem_powerset.mpr
        (Finset.map_subset_map.mpr (Finset.mem_powerset.mp J.property))⟩ =
    W.fixedSubsetLaw I dir J := by
  rw [W.fixedSubsetLaw_apply, W.fixedSubsetLaw_apply, colonyWeight_relabel]
  congr 1
  simp only [coloringMass, Function.comp_apply, W.B_relabel, ← Finset.map_sdiff, Finset.card_map]

private theorem fixedSubsetLaw_congr (W : WeightExpansion p k d) {I I' : Finset ℕ}
    {dir dir' : ℕ → Dir d} (hI : I = I') (hdir : ∀ j ∈ I, dir j = dir' j)
    (J : Finset ℕ) (hJ : J ⊆ I) (hJ' : J ⊆ I') :
    W.fixedSubsetLaw I dir ⟨J, Finset.mem_powerset.mpr hJ⟩ =
      W.fixedSubsetLaw I' dir' ⟨J, Finset.mem_powerset.mpr hJ'⟩ := by
  subst I'
  have he (K : I.powerset) : coloringMass W.ε W.B I dir K = coloringMass W.ε W.B I dir' K := by
    unfold coloringMass
    rw [show (fun i : K.val ↦ dir i.val) = (fun i ↦ dir' i.val) from
      funext fun i ↦ hdir _ (Finset.mem_powerset.mp K.property i.property)]
  simp only [W.fixedSubsetLaw_apply, W.expansion, he]

abbrev prefixAddress (t : PlaneCutPrefix) (w : List ℕ) :=
  w ∈ t.parents ∨ w = t.exitWord

def prefixDirections (c : DecoratedPrefix d) : StepField d :=
  fun w ↦ if h : w ∈ c.tree.steps then c.dir ⟨w, h⟩ else (0, true)

private theorem prefix_position {c : DecoratedPrefix d} {z : MarkedSample d}
    (hz : z ∈ c.event) (w : List ℕ) (hw : prefixAddress c.tree w) :
    position 0 z.1.2 w = position 0 (prefixDirections c) w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    have ha : w ++ [j] ∈ ordinaryTree c.tree.degree :=
      hw.elim (fun h ↦ ((c.tree.rootSide _).mp h).1) (fun h ↦ h ▸ c.tree.legal)
    have hp : w ∈ c.tree.parents := by
      apply (c.tree.rootSide _).mpr
      refine ⟨(child_mem_ordinaryTree .. |>.mp ha).1, fun h ↦ ?_⟩
      rcases hw with hw | hw
      · exact ((c.tree.rootSide _).mp hw).2 (h.trans (List.prefix_append ..))
      · have hlen := h.length_le
        rw [← hw] at hlen
        simp at hlen
    have hs : w ++ [j] ∈ c.tree.steps := by
      rcases hw with hw | hw
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, hw⟩)
      · exact Finset.mem_insert.mpr (Or.inl hw)
    rw [position_child, position_child, ih (Or.inl hp), ((c.mem_event z).mp hz).2.1 ⟨_, hs⟩,
      prefixDirections, dite_eq_left hs]

omit [NeZero d] in
private theorem prefix_neighbour {c : DecoratedPrefix d} {z : MarkedSample d}
    (hz : z.1.1 ∈ c.tree.treeEvent) (u : c.tree.parents) {v : List ℕ}
    (h : addressAdj u.val v) : v ∈ kestenTree z.1.1 ↔ prefixAddress c.tree v := by
  constructor
  · intro hv
    by_cases hb : c.tree.exitWord <+: v
    · have hu := ((c.tree.rootSide_exact hz _).mp u.property).2
      right
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
      · symm
        apply hb.eq_of_length_le
        by_contra! hlen
        apply hu
        rw [List.prefix_iff_eq_take] at hb ⊢
        rw [hj, List.length_append, List.length_singleton] at hlen
        have hl : c.tree.exitWord.length ≤ u.val.length := by omega
        simpa only [hj, List.take_append_of_le_length hl] using hb
      · exact (hu (hb.trans ⟨[j], hj.symm⟩)).elim
    · exact Or.inl ((c.tree.rootSide_exact hz _).mpr ⟨hv, hb⟩)
  · rintro (hv | rfl)
    · exact ((c.tree.rootSide_exact hz _).mp hv).1
    · exact hz.1 ▸ spine_mem_kestenTree z.1.1 c.tree.exitWord.length

def prefixBud (p : CriticalOffspring) (c : DecoratedPrefix d)
    (u : c.tree.parents) : Prop :=
  u.val ≠ [] ∧ c.coin u = true ∧ c.tree.degree u.val = (exists_bud_offspring_count p).choose ∧
    ∀ v, prefixAddress c.tree v → addressAdj u.val v →
      position 0 (prefixDirections c) v = position 0 (prefixDirections c) u.val - unit (0 : Fin d)

private theorem prefixBud_iff (p : CriticalOffspring) {c : DecoratedPrefix d} {z : MarkedSample d}
    (hz : z ∈ c.event) (u : c.tree.parents) : prefixBud p c u ↔ rawBud p z u.val := by
  have he := (c.mem_event z).mp hz
  unfold prefixBud rawBud marking
  dsimp only
  rw [he.2.2 u, he.1.2 _ u.property]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have hpos := prefix_position hz u.val (Or.inl u.property)
  constructor
  · intro h v hv ha
    have hp := (prefix_neighbour he.1 u ha).mp hv
    rw [prefix_position hz v hp, hpos]
    exact h v hp ha
  · intro h v hv ha
    rw [← prefix_position hz v hv, ← hpos]
    exact h v ((prefix_neighbour he.1 u ha).mpr hv) ha

private abbrev slotOf {z : MarkedSample d} (H : SampleNames p z) (u : Particle z.1.1) :=
  H.colonySlot (colonyOf 0 z.1 (marking p z) u)

private theorem endQuery_slot {z : MarkedSample d} (H : SampleNames p z)
    (u : Particle z.1.1) (a : ℕ) :
    endQuery p z u.val (PublicData.slot d a) ↔ slotOf H u = a :=
  (endQuery_iff p z u _).trans (H.fits_iff _ a)

def rootAddress (r : Reading C d) : r.1.tree.parents :=
  ⟨[], (r.1.tree.rootSide []).mpr ⟨root_mem_ordinaryTree _, fun h ↦ by
    have hlen := h.length_le
    exact r.1.tree.exit_nonempty (List.length_eq_zero_iff.mp (by simpa using hlen))⟩⟩

def prefixParticle {z : MarkedSample d} {c : DecoratedPrefix d}
    (hz : z ∈ c.event) (u : c.tree.parents) : Particle z.1.1 :=
  ⟨u.val, ((c.tree.rootSide_exact ((c.mem_event z).mp hz).1 u.val).mp u.property).1⟩

private theorem slotOf_prefixParticle {z : MarkedSample d} (H : SampleNames p z)
    {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r) (u : r.1.tree.parents) :
    slotOf H (prefixParticle hr.1 u) = (r.2 u).val :=
  (endQuery_slot H (prefixParticle hr.1 u) _).mp (hr.2.2.2 u)

private theorem inside_prefix_iff (W : BudWeights p d) {z : MarkedSample d}
    (H : SampleNames p z) {B : Finset ℕ} (hC : z ∈ selected W B C)
    {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r) (u : Particle z.1.1) :
    u.val ∈ r.1.tree.parents ↔ slotOf H u ∈ C.inside := by
  obtain ⟨ht, hnear, hfar, _⟩ := hr
  have hpos := List.length_pos_iff.mpr r.1.tree.exit_nonempty
  obtain ⟨n, hn⟩ : ∃ n, r.1.tree.exitWord.length = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (show 1 ≤ r.1.tree.exitWord.length by omega)).symm⟩
  have htree := ((r.1.mem_event z).mp ht).1
  have hspine := htree.1
  rw [hn] at hspine
  have hparent : r.1.tree.exitWord.dropLast = spine z.1.1 n := by
    rw [← hspine, spine, List.dropLast_concat]
  change endQuery p z r.1.tree.exitWord.dropLast _ at hnear
  change endQuery p z r.1.tree.exitWord _ at hfar
  rw [hparent] at hnear
  rw [← hspine] at hfar
  have hs := owner_mem_iff W H hC.1 ((endQuery_slot H (spineParticle z.1.1 n) _).mp hnear)
    ((endQuery_slot H (spineParticle z.1.1 (n + 1)) _).mp hfar) u
  rw [hspine] at hs
  exact (r.1.tree.rootSide_exact htree u.val).trans ((and_iff_right u.property).trans hs.symm)

/-- The named cores of a reading are computed from its finite prefix.
The bud test at the near end can use the outgoing step already in the prefix. -/
def IsReadingCore (p : CriticalOffspring) (r : Reading C d) (a : C.inside)
    (u : r.1.tree.parents) : Prop :=
  r.2 u = a ∧ ¬prefixBud p r.1 u

private theorem isReadingCore_iff {z : MarkedSample d} (H : SampleNames p z)
    {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r) (a : C.inside) (u : r.1.tree.parents) :
    let x := prefixParticle hr.1 u
    IsReadingCore p r a u ↔ slotOf H x = a.val ∧ IsCore 0 z.1 (marking p z) x := by
  dsimp only
  unfold IsReadingCore
  exact and_congr (by rw [slotOf_prefixParticle H hr u]; exact ⟨congrArg Subtype.val, Subtype.ext⟩)
    (not_congr ((prefixBud_iff p hr.1 u).trans (rawBud_iff p z _ _)))

/-- Every occupied slot has its selected representative inside a fitting
physical reading. -/
theorem exists_readingCore (W : BudWeights p d) {z : MarkedSample d} (H : SampleNames p z)
    {B : Finset ℕ} (hC : z ∈ selected W B C) {r : Reading C d}
    (hr : z ∈ readingEvent (p := p) C r) (a : C.inside) : ∃ u, IsReadingCore p r a u := by
  obtain ⟨K, hK⟩ := (H.present_iff W a.val).mp (hC.1.2.2.1 _ a.property)
  let x := selectedParticle z.1 (marking p z) K
  have hslot : slotOf H x = a.val := (congrArg H.colonySlot (selectedParticle_colony ..)).trans hK
  let u : r.1.tree.parents := ⟨x.val, (inside_prefix_iff W H hC hr x).mpr (hslot ▸ a.property)⟩
  exact ⟨u, (isReadingCore_iff H hr a u).mpr ⟨hslot, selectedParticle_core z.1 (marking p z) K⟩⟩

/-- The address key of an incidence is either the formal root key or an
ordered pair with its first address in the specified slot. The cutoff
prefix already contains the address of the outgoing child. -/
def IsReadingIncidence (r : Reading C d) (a : C.inside) : Option (List ℕ × List ℕ) → Prop
  | none => r.2 (rootAddress r) = a
  | some (w, v) =>
    ∃ u : r.1.tree.parents, u.val = w ∧ r.2 u = a ∧ addressAdj w v ∧
      ((∃ t : r.1.tree.parents, t.val = v ∧ r.2 t ≠ a) ∨ v = r.1.tree.exitWord)

/-- The physical canonical-label ordering at an interior slot can be
computed from its reading, with the same keys as on the full sample. -/
theorem isReadingIncidence_iff (W : BudWeights p d) {z : MarkedSample d} (H : SampleNames p z)
    {B : Finset ℕ} (hC : z ∈ selected W B C) {r : Reading C d}
    (hr : z ∈ readingEvent (p := p) C r) (a : C.inside)
    (K : MarkedColony p z) (hK : H.colonySlot K = a.val) (q : Option (List ℕ × List ℕ)) :
    IsReadingIncidence r a q ↔
      ∃ i : Incidence 0 z.1 (marking p z) K, incidenceKey z.1 (marking p z) i = q := by
  let classOf (x : Particle z.1.1) := colonyOf 0 z.1 (marking p z) x
  have howner (u : r.1.tree.parents) : r.2 u = a ↔ classOf (prefixParticle hr.1 u) = K := by
    rw [← H.colonySlot_injective.eq_iff]
    change _ ↔ slotOf H (prefixParticle hr.1 u) = H.colonySlot K
    rw [slotOf_prefixParticle H hr u, hK]
    exact ⟨congrArg Subtype.val, Subtype.ext⟩
  have htree := ((r.1.mem_event z).mp hr.1).1
  cases q with
  | none =>
    constructor
    · intro h
      exact ⟨.formalRoot ((howner _).mp h), rfl⟩
    · rintro ⟨i, hi⟩
      cases i with
      | formalRoot h => exact (howner _).mpr h
      | edge => contradiction
  | some q =>
    obtain ⟨w, v⟩ := q
    constructor
    · rintro ⟨u, rfl, hu, ha, hv⟩
      let x := prefixParticle hr.1 u
      rcases hv with ⟨t, rfl, ht⟩ | rfl
      · let y := prefixParticle hr.1 t
        exact ⟨.edge x y ha ((howner _).mp hu) (fun h ↦ ht ((howner _).mpr h)), rfl⟩
      · let y : Particle z.1.1 := ⟨r.1.tree.exitWord,
          htree.1 ▸ spine_mem_kestenTree z.1.1 r.1.tree.exitWord.length⟩
        have hy : classOf y ≠ K := by
          intro h
          have hslot : slotOf H y = a.val := (congrArg H.colonySlot h).trans hK
          have hmem := (inside_prefix_iff W H hC hr y).mpr (hslot ▸ a.property)
          exact ((r.1.tree.rootSide_exact htree _).mp hmem).2 (List.prefix_refl _)
        exact ⟨.edge x y ha ((howner _).mp hu) hy, rfl⟩
    · rintro ⟨i, hi⟩
      cases i with
      | formalRoot => contradiction
      | edge x y ha hx hy =>
        obtain rfl : x.val = w := congrArg Prod.fst (Option.some.inj hi)
        obtain rfl : y.val = v := congrArg Prod.snd (Option.some.inj hi)
        have hslot : slotOf H x = a.val := (congrArg H.colonySlot hx).trans hK
        let u : r.1.tree.parents := ⟨x.val, (inside_prefix_iff W H hC hr x).mpr
          (hslot ▸ a.property)⟩
        refine ⟨u, rfl, (howner u).mpr hx, ha, ?_⟩
        rcases (prefix_neighbour htree u ha).mp y.property with hm | he
        · let t : r.1.tree.parents := ⟨y.val, hm⟩
          exact Or.inl ⟨t, rfl, fun h ↦ hy ((howner t).mp h)⟩
        · exact Or.inr he

theorem existsLeastCore (p : CriticalOffspring) (r : Reading C d) (a : C.inside)
    (h : ∃ u, IsReadingCore p r a u) :
    ∃ u, IsReadingCore p r a u ∧
      ∀ w, IsReadingCore p r a w → Encodable.encode u.val ≤ Encodable.encode w.val := by
  have hex : ∃ n, ∃ w, IsReadingCore p r a w ∧ Encodable.encode w.val = n :=
    h.elim fun w hw ↦ ⟨Encodable.encode w.val, w, hw, rfl⟩
  obtain ⟨u, hu, he⟩ := Nat.find_spec hex
  exact ⟨u, hu, fun w hw ↦ he.symm ▸ Nat.find_min' hex ⟨w, hw, rfl⟩⟩

/-- The addresses and incidence labels used to decode seeds on one reading.
The continuation can be reindexed by a measure-preserving change of coordinates
before it is tested together with the interior names. -/
structure ReadingSeedView (p : CriticalOffspring) (r : Reading C d) where
  hasCore : ∀ a, ∃ u, IsReadingCore p r a u
  inventory : C.inside → Finset ℕ
  direction : C.inside → ℕ → Dir d
  canonical : C.inside → Equiv.Perm ℕ
  canonical_labels : ∀ v, (inventory v).map (canonical v).toEmbedding =
    Finset.range (inventory v).card
  normalize : NamedExterior C d → NamedExterior C d
  normalize_law : MeasurePreserving normalize (namedExteriorLaw p d C) (namedExteriorLaw p d C)

namespace ReadingSeedView

variable {r : Reading C d} (V : ReadingSeedView p r)

/-- The same least-address-code rule as the physical representative. -/
def core : C.inside ↪ r.1.tree.parents :=
  ⟨fun a ↦ (existsLeastCore p r a (V.hasCore a)).choose, fun a b h ↦
    ((existsLeastCore p r a (V.hasCore a)).choose_spec.1.1).symm.trans
      ((congrArg r.2 h).trans (existsLeastCore p r b (V.hasCore b)).choose_spec.1.1)⟩

theorem core_eq_selectedAddress (W : BudWeights p d) {z : MarkedSample d} (H : SampleNames p z)
    {B : Finset ℕ} (hC : z ∈ selected W B C) (hr : z ∈ readingEvent (p := p) C r)
    (a : C.inside) (K : MarkedColony p z) (hK : H.colonySlot K = a.val) :
    (V.core a).val = selectedAddress z.1 (marking p z) K := by
  let x := selectedParticle z.1 (marking p z) K
  have hslot : slotOf H x = a.val := (congrArg H.colonySlot (selectedParticle_colony ..)).trans hK
  let w : r.1.tree.parents := ⟨x.val, (inside_prefix_iff W H hC hr x).mpr (hslot ▸ a.property)⟩
  have hw := (isReadingCore_iff H hr a w).mpr ⟨hslot, selectedParticle_core z.1 (marking p z) K⟩
  have hleast := (existsLeastCore p r a (V.hasCore a)).choose_spec
  have hu := (isReadingCore_iff H hr a (V.core a)).mp hleast.1
  apply Encodable.encode_injective
  exact le_antisymm (hleast.2 w hw) (selectedAddress_min _ _ K _ hu.2
    (H.colonySlot_injective (hu.1.trans hK.symm)))

def rootSlot (r : Reading C d) : C.inside := r.2 (rootAddress r)

def colourLaw (W : BudWeights p d) (v : C.inside) :=
  W.fixedSubsetLaw ((V.inventory v).map (V.canonical v).toEmbedding)
    (V.direction v ∘ (V.canonical v).symm)

/-- The canonical sampler's output with labels returned to the inventory
of the reading. -/
def readColour (W : BudWeights p d) (v : C.inside) (u : Name × Name) : Finset ℕ :=
  (atomSampler (V.colourLaw W v).toMeasure (emptyChoice _) u).val.map
    (V.canonical v).symm.toEmbedding

private theorem readColour_meas (W : BudWeights p d) (v : C.inside) :
    Measurable (V.readColour W v) := by
  unfold readColour
  exact ((measurable_of_countable (Finset.map (V.canonical v).symm.toEmbedding)).comp
    measurable_subtype_coe).comp
      (atomSampler_law (V.colourLaw W v).toMeasure (emptyChoice _)).measurable

private theorem sampler_congr (W : BudWeights p d) {I I' : Finset ℕ} {g g' : ℕ → Dir d}
    (h : I = I') (hg : ∀ j ∈ I', g j = g' j) (u : Name × Name) :
    (atomSampler (W.fixedSubsetLaw I g).toMeasure (emptyChoice I) u).val =
      (atomSampler (W.fixedSubsetLaw I' g').toMeasure (emptyChoice I') u).val := by
  subst I'
  have hm : W.fixedSubsetLaw I g = W.fixedSubsetLaw I g' := by
    apply PMF.ext
    intro J
    exact fixedSubsetLaw_congr W rfl hg J.val
      (Finset.mem_powerset.mp J.property) (Finset.mem_powerset.mp J.property)
  rw [hm]

/-- With the physical canonical label table, decoding the retained seeds
at the chosen core gives exactly the physical mark on that incidence. -/
theorem readColour_mem_iff_fixedAt (W : BudWeights p d) {z : MarkedSample d} (H : SampleNames p z)
    {B : Finset ℕ} (hC : z ∈ selected W B C) (hr : z ∈ readingEvent (p := p) C r)
    (a : C.inside) (K : MarkedColony p z) (hK : H.colonySlot K = a.val)
    [Finite (Incidence 0 z.1 (marking p z) K)] (j : ℕ) :
    let L := canonicalLabels z.1 (marking p z) K
    (V.inventory a).map (V.canonical a).toEmbedding = L.labels →
    (∀ i ∈ L.labels, V.direction a ((V.canonical a).symm i) = L.direction i) →
    ∀ hj : V.canonical a j ∈ L.labels,
      j ∈ V.readColour W a ((r.1.record z).1.1 (V.core a), (r.1.record z).1.2.1 (V.core a)) ↔
        L.incidence ⟨V.canonical a j, hj⟩ ∈ fixedAt W z K := by
  intro L hlabels hdir hj
  let w := selectedAddress z.1 (marking p z) K
  have hseed :
      ((r.1.record z).1.1 (V.core a), (r.1.record z).1.2.1 (V.core a)) =
        (z.2.2.1 w, z.2.2.2.1 w) := by
    change (z.2.2.1 (V.core a).val, z.2.2.2.1 (V.core a).val) = _
    rw [V.core_eq_selectedAddress W H hC hr a K hK]
  have hsample := sampler_congr W (g := V.direction a ∘ (V.canonical a).symm)
    (g' := L.direction) hlabels hdir (z.2.2.1 w, z.2.2.2.1 w)
  change (atomSampler (V.colourLaw W a).toMeasure (emptyChoice _)
    (z.2.2.1 w, z.2.2.2.1 w)).val = _ at hsample
  rw [hseed, readColour, hsample]
  unfold fixedAt
  rw [dite_eq_left (inferInstance : Finite (Incidence 0 z.1 (marking p z) K))]
  let drawn := (atomSampler (W.fixedSubsetLaw L.labels L.direction).toMeasure
    (emptyChoice L.labels) (z.2.2.1 w, z.2.2.2.1 w)).val
  change j ∈ drawn.map (V.canonical a).symm.toEmbedding ↔
    (L.incidence.symm (L.incidence ⟨V.canonical a j, hj⟩)).val ∈ drawn
  rw [Equiv.symm_apply_apply]
  simp only [Finset.mem_map_equiv, Equiv.symm_symm]

private theorem readColour_mass (W : BudWeights p d) (v : C.inside) (J : Finset ℕ)
    (hJ : J ⊆ V.inventory v) :
    ((volume : Measure Name).prod volume) (V.readColour W v ⁻¹' {J}) =
      W.fixedSubsetLaw (V.inventory v) (V.direction v) ⟨J, Finset.mem_powerset.mpr hJ⟩ := by
  let σ := V.canonical v
  let L := V.colourLaw W v
  let j : ((V.inventory v).map σ.toEmbedding).powerset :=
    ⟨J.map σ.toEmbedding, Finset.mem_powerset.mpr (Finset.map_subset_map.mpr hJ)⟩
  have he : V.readColour W v ⁻¹' {J} =
      atomSampler L.toMeasure (emptyChoice _) ⁻¹' {j} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, readColour]
    constructor
    · intro h
      apply Subtype.ext
      simpa [j, σ, Finset.map_map] using congrArg (Finset.map σ.toEmbedding) h
    · intro h
      simpa [j, σ, Finset.map_map] using
        congrArg (fun K : ((V.inventory v).map σ.toEmbedding).powerset ↦
          K.val.map σ.symm.toEmbedding) h
  rw [he, (atomSampler_law L.toMeasure (emptyChoice _)).measure_preimage
    (measurableSet_singleton j).nullMeasurableSet, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton j)]
  exact fixedSubsetLaw_relabel W (V.inventory v) (V.direction v) σ
    ⟨J, Finset.mem_powerset.mpr hJ⟩

/-- On a reading in the gluing image these are the root, inventory and directions
that can be read from the plane prefix. -/
def Matches {o : C.inside} {J : C.inside → Finset ℕ} {δ : C.inside → ℕ → Dir d}
    (M : Completion d C o J δ) : Prop :=
  rootSlot r = o ∧ ∀ v : M.routes.vertices,
    V.inventory (M.tag v) = M.routes.inventory v.val ∧
    ∀ j ∈ V.inventory (M.tag v), V.direction (M.tag v) j = M.dir v.val j

/-- In seed coordinates, a fibre prescribes the interior colours and tests
the exterior using the slot-indexed names and the normalized continuation. -/
def test (W : BudWeights p d) (o : C.inside) (J : C.inside → Finset ℕ)
    (E : Set (NamedExterior C d)) : Set (r.1.Seeds × MarkedSample d) :=
  readSeeds V.core ⁻¹'
    (({_x : C.inside → Name × Name | rootSlot r = o} ∩
      Set.univ.pi (fun v ↦ V.readColour W v ⁻¹' {J v})) ×ˢ (V.normalize ⁻¹' E))

theorem test_meas (W : BudWeights p d) (o : C.inside) (J : C.inside → Finset ℕ)
    {E : Set (NamedExterior C d)} (hE : MeasurableSet E) :
    MeasurableSet (V.test W o J E) := by
  apply (readSeeds_law (p := p) r V.core).measurable
  exact ((MeasurableSet.const _).inter (.univ_pi fun v ↦
    V.readColour_meas W v (measurableSet_singleton _))).prod (V.normalize_law.measurable hE)

private theorem test_mass (W : BudWeights p d) (o : C.inside)
    (J : C.inside → Finset ℕ) (hJ : ∀ v, J v ⊆ V.inventory v) (ho : rootSlot r = o)
    {E : Set (NamedExterior C d)} (hE : MeasurableSet E) :
    (r.1.seedsLaw.prod (markedLaw p d)) (V.test W o J E) =
      (∏ v, W.fixedSubsetLaw (V.inventory v) (V.direction v)
        ⟨J v, Finset.mem_powerset.mpr (hJ v)⟩) * namedExteriorLaw p d C E := by
  unfold test
  rw [(readSeeds_law (p := p) r V.core).measure_preimage]
  · simp only [ho, Set.ofPred_true, Set.univ_inter]
    rw [Measure.prod_prod, V.normalize_law.measure_preimage hE.nullMeasurableSet, Measure.pi_pi]
    simp_rw [V.readColour_mass W _ _ (hJ _)]
  · exact (((MeasurableSet.const _).inter (.univ_pi fun v ↦
      V.readColour_meas W v (measurableSet_singleton _))).prod
        (V.normalize_law.measurable hE)).nullMeasurableSet

private theorem test_key (W : BudWeights p d) {o : C.inside} {J : C.inside → Finset ℕ}
    {E : Set (NamedExterior C d)} {x : r.1.Seeds × MarkedSample d} (hx : x ∈ V.test W o J E) :
    (rootSlot r, fun v ↦ V.readColour W v (x.1.1 (V.core v), x.1.2.1 (V.core v))) = (o, J) := by
  exact Prod.ext hx.1.1 (funext fun v ↦ hx.1.2 v (Set.mem_univ v))

private theorem test_modelWeight (W : BudWeights p d)
    {o : C.inside} {J : C.inside → Finset ℕ} {δ : C.inside → ℕ → Dir d}
    (M : Completion d C o J δ) (hV : V.Matches M)
    (hr : r ∈ Set.range (M.routes.assemble (k := (exists_bud_offspring_count p).choose) M.dir M.tag))
    {E : Set (NamedExterior C d)} (hE : MeasurableSet E) :
    markedLaw p d r.1.event * (r.1.seedsLaw.prod (markedLaw p d)) (V.test W o J E) =
      namedExteriorLaw p d C E * M.modelWeight W r := by
  have hJ (a : C.inside) : J a ⊆ V.inventory a := by
    obtain ⟨v, rfl⟩ := M.tag.surjective a
    rw [(hV.2 v).1]
    exact M.subset v
  rw [V.test_mass W o J hJ hV.1 hE, Completion.modelWeight, Set.indicator_of_mem hr]
  rw [← M.tag.prod_comp (fun a ↦ W.fixedSubsetLaw (V.inventory a) (V.direction a)
    ⟨J a, Finset.mem_powerset.mpr (hJ a)⟩)]
  have hcolour (v : M.routes.vertices) :=
    fixedSubsetLaw_congr W (hV.2 v).1 (hV.2 v).2 (J (M.tag v)) (hJ (M.tag v)) (M.subset v)
  simp_rw [hcolour]
  ac_rfl

end ReadingSeedView

/-- A named root and the retained incidence labels at each slot. -/
abbrev GluingIndex (C : NamedCut) := C.inside × (C.inside → Finset ℕ)

/-- The two completions associated to a named root and a fixed forest use
the same directions on fixed incidences and the same exterior test. -/
structure GluingDatum (p : CriticalOffspring) (d : ℕ) [NeZero d] (C : NamedCut)
    (i : GluingIndex C) where
  fixedDir : C.inside → ℕ → Dir d
  completion : Bool → Completion d C i.1 i.2 fixedDir
  exterior : Set (NamedExterior C d)
  exterior_meas : MeasurableSet exterior

def GluingDatum.support {i : GluingIndex C} (D : GluingDatum p d C i) (b : Bool) :
    Set (Reading C d) :=
  Set.range ((D.completion b).routes.assemble (k := (exists_bud_offspring_count p).choose)
    (D.completion b).dir (D.completion b).tag)

/-- Candidate gluing data over a pair of reconnected trees. One seed
decoder is shared by every datum whose gluing image contains a reading. -/
structure GluingFamily (p : CriticalOffspring) (d : ℕ) [NeZero d] (C : NamedCut)
    (F : Finset ℕ) (e f : ℕ) where
  index : Set (GluingIndex C)
  datum : ∀ i : index, GluingDatum p d C i.val
  tree : ∀ i b, ((datum i).completion b).routes.diagramTree ((datum i).completion b).tag =
    insert (if b then f else e) F
  view : ∀ r : Reading C d, Option (ReadingSeedView p r)
  supports_view : ∀ i b r, r ∈ (datum i).support b →
    ∃ V, view r = some V ∧ V.Matches ((datum i).completion b)

namespace GluingFamily

variable {F : Finset ℕ} {e f : ℕ} (G : GluingFamily p d C F e f) (W : BudWeights p d)

/-- Seed records whose plane reading, fixed colours and exterior pass
the tests of this gluing datum. -/
def fibre (b : Bool) (r : Reading C d) (i : G.index) : Set (r.1.Seeds × MarkedSample d) :=
  if r ∈ (G.datum i).support b then
    match G.view r with
    | some V => V.test W i.val.1 i.val.2 (G.datum i).exterior
    | none => ∅
  else ∅

theorem fibre_meas (b : Bool) (r : Reading C d) (i : G.index) :
    MeasurableSet (G.fibre W b r i) := by
  by_cases hr : r ∈ (G.datum i).support b
  · obtain ⟨V, hV, _⟩ := G.supports_view i b r hr
    simpa only [fibre, ite_eq_left hr, hV] using V.test_meas W _ _ (G.datum i).exterior_meas
  · simp [fibre, hr]

theorem fibre_disjoint (b : Bool) (r : Reading C d) :
    Pairwise fun i j : G.index ↦ Disjoint (G.fibre W b r i) (G.fibre W b r j) := by
  intro i j hne
  refine Set.disjoint_left.mpr fun x hi hj ↦ hne (Subtype.ext ?_)
  have hs (l : G.index) (hl : x ∈ G.fibre W b r l) : r ∈ (G.datum l).support b := by
    by_contra h
    simp [fibre, h] at hl
  have hsi := hs i hi
  have hsj := hs j hj
  obtain ⟨V, hV, _⟩ := G.supports_view i b r hsi
  rw [fibre, ite_eq_left hsi, hV] at hi
  rw [fibre, ite_eq_left hsj, hV] at hj
  exact (V.test_key W hi).symm.trans (V.test_key W hj)

theorem fibre_mass (b : Bool) (r : Reading C d) (i : G.index) :
    markedLaw p d r.1.event * (r.1.seedsLaw.prod (markedLaw p d)) (G.fibre W b r i) =
      namedExteriorLaw p d C (G.datum i).exterior * ((G.datum i).completion b).modelWeight W r := by
  by_cases hr : r ∈ (G.datum i).support b
  · obtain ⟨V, hV, hm⟩ := G.supports_view i b r hr
    rw [fibre, ite_eq_left hr, hV]
    exact V.test_modelWeight W _ hm hr (G.datum i).exterior_meas
  · have hout := hr
    unfold GluingDatum.support at hout
    rw [fibre, ite_eq_right hr, measure_empty, mul_zero, Completion.modelWeight,
      Set.indicator_of_notMem hout, mul_zero]

end GluingFamily

/-- Physical gluing-fibre identification for Proposition 5.6.
At paper lines 1773 and 1777–1785 the named finite side and continuation
are read from a physical prefix. Lines 1788–1791 and 1794–1805 require the
same exterior test for both reconnections. This is an event-level claim
identifying the physical event with the inverse images of the gluing fibres. -/
def GluingFibreIdentification (W : BudWeights p d) : Prop :=
  ∀ (A B : Finset ℕ) (e f : ℕ), e ∈ B → f ∈ B → e < f →
    ∀ s : Set (PublicData d), PublicCylinder s → ∀ (C : NamedCut) (F : Finset ℕ), Disjoint F B →
      ∃ G : GluingFamily p d C F e f,
        ∀ (b : Bool) (r : Reading C d), readingTree C r = insert (if b then f else e) F →
          gate W A B s ∩ selected W B C ∩ readingEvent (p := p) C r =ᵐ[markedLaw p d]
            r.1.record ⁻¹' (⋃ i, G.fibre W b r i) ∩ r.1.event

theorem localReadingDensity_proved (W : BudWeights p d)
    (hGluing : GluingFibreIdentification W) : LocalReadingDensity W := by
  intro A B e f he hf hef s hs C F hF
  obtain ⟨G, hG⟩ := hGluing A B e f he hf hef s hs C F hF
  refine ⟨G.index, fun i ↦ namedExteriorLaw p d C (G.datum i).exterior,
    fun i ↦ (G.datum i).fixedDir, fun i ↦ (G.datum i).completion, G.tree, ?_⟩
  intro b r hr
  have hm := physicalWeight_of_seed_test W A B s C r (⋃ i, G.fibre W b r i)
    (MeasurableSet.iUnion (G.fibre_meas W b r)) (hG b r hr)
  rw [physicalWeight, Set.indicator_of_mem
    (show r ∈ {t : Reading C d | readingTree C t = readingTree C r} from rfl)] at hm
  rw [hm, measure_iUnion (G.fibre_disjoint W b r) (G.fibre_meas W b r), ← ENNReal.tsum_mul_left]
  exact tsum_congr (G.fibre_mass W b r)

/-- The existing reduction sums the plane readings via
`Completion.sum_modelWeight` on each side of the switch. -/
theorem fixedBoundaryBalance_of_gluingFibreIdentification (W : BudWeights p d) (hd : 6 ≤ d)
    (hGluing : GluingFibreIdentification W) : FixedBoundaryBalance W :=
  fixedBoundaryBalance_of_localReadingDensity W hd (localReadingDensity_proved W hGluing)

end BRW.Recurrence.NamedCut

#print axioms BRW.Recurrence.NamedCut.isReadingIncidence_iff
#print axioms BRW.Recurrence.NamedCut.ReadingSeedView.core_eq_selectedAddress
#print axioms BRW.Recurrence.NamedCut.ReadingSeedView.readColour_mem_iff_fixedAt
#print axioms BRW.Recurrence.NamedCut.GluingFamily.fibre_mass
#print axioms BRW.Recurrence.NamedCut.localReadingDensity_proved
#print axioms BRW.Recurrence.NamedCut.fixedBoundaryBalance_of_gluingFibreIdentification
