module

public import BRW.CutVisitData
public import BRW.MeanOccupation
public import BRW.ProofCuttingIdentity

@[expose] public section

/-! Visits to a fixed cube on the eternal tree of §3.2. The vertex sums
descend under relabelling. Only the measurability and finiteness proofs
use particular addresses. -/

noncomputable section

open LatticeProb MeasureTheory
open scoped ENNReal BigOperators Classical

namespace BRW.Cut

variable [ambientStar : StarDimension]

section Relabelling

variable {s t : PointedTree starDim}

/-- The same bijection transports all visits, including the marked one if
present, and gives the same rooted class at every corresponding vertex. -/
theorem SameRootedTree.visitSet_equiv (h : SameRootedTree s t) (r : ℝ) :
    ∃ e : s.tree.vertices ≃ t.tree.vertices, e s.root = t.root ∧
      (∀ v, v ∈ visitSet r s.tree ↔ e v ∈ visitSet r t.tree) ∧
      ∀ v, rootAt s.tree v = rootAt t.tree (e v) := by
  obtain ⟨e, hr, hs, ha⟩ := h
  refine ⟨e, hr, fun v ↦ ?_, fun v ↦ Quot.sound ⟨e, rfl, hs, ha⟩⟩
  change s.tree.site v ∈ latticeCube 0 r ↔ t.tree.site (e v) ∈ latticeCube 0 r
  rw [hs]

theorem SameRootedTree.visitSum_eq (h : SameRootedTree s t) (r : ℝ)
    (F : RootedTreeClass starDim → ℝ≥0∞) :
    visitSum r s.tree F = visitSum r t.tree F := by
  obtain ⟨e, _, hv, he⟩ := h.visitSet_equiv r
  let E : visitSet r s.tree ≃ visitSet r t.tree := e.subtypeEquiv hv
  exact (tsum_congr fun v : visitSet r s.tree ↦ congrArg F (he v.val)).trans
    (E.tsum_eq fun v ↦ F (rootAt t.tree v.val))

theorem visitSum_one (r : ℝ) (T : SpatialTree starDim) :
    visitSum r T (fun _ ↦ 1) = visitCount r T :=
  ENNReal.tsum_set_one (visitSet r T)

theorem SameRootedTree.visitCount_eq (h : SameRootedTree s t) (r : ℝ) :
    visitCount r s.tree = visitCount r t.tree := by
  rw [← visitSum_one, ← visitSum_one, h.visitSum_eq]

theorem SameRootedTree.invVisits_eq (h : SameRootedTree s t) (r : ℝ) :
    invVisits r s.tree = invVisits r t.tree := by
  rw [invVisits, invVisits, h.visitCount_eq]

end Relabelling

/-- A fixed countable index set for the sum. The guard checks existence
before forming the pointed tree, and imposes no condition on the degree. -/
theorem visitSum_eq_tsum (r : ℝ) (T : SpatialTree starDim) (F : RootedTreeClass starDim → ℝ≥0∞) :
    visitSum r T F = ∑' a : Address, if h : a ∈ T.vertices ∧ T.site a ∈ latticeCube 0 r
      then F (rootAt T ⟨a, h.1⟩) else 0 := by
  let f (a : Address) := if h : a ∈ T.vertices ∧ T.site a ∈ latticeCube 0 r
    then F (rootAt T ⟨a, h.1⟩) else 0
  let i (v : visitSet r T) := v.val.val
  have hi : Function.Injective i := fun _ _ he ↦ Subtype.ext (Subtype.ext he)
  have hs : Function.support f ⊆ Set.range i := by
    intro a ha
    by_cases h : a ∈ T.vertices ∧ T.site a ∈ latticeCube 0 r
    · exact ⟨⟨⟨a, h.1⟩, h.2⟩, rfl⟩
    · exact (ha (dite_eq_right h)).elim
  refine Eq.trans ?_ (hi.tsum_eq hs)
  apply tsum_congr
  intro v
  have h : i v ∈ T.vertices ∧ T.site (i v) ∈ latticeCube 0 r :=
    ⟨v.val.property, v.property⟩
  rw [dite_eq_left h]

theorem visitCount_eq_tsum (r : ℝ) (T : SpatialTree starDim) :
    visitCount r T = ∑' a : Address,
      if a ∈ T.vertices ∧ T.site a ∈ latticeCube 0 r then (1 : ℝ≥0∞) else 0 := by
  rw [← visitSum_one, visitSum_eq_tsum]
  simp only [dite_eq_ite]

section Measurability

local instance : MeasurableSpace Address := ⊤

private theorem measurable_spatialCode :
    Measurable (fun T : SpatialTree starDim ↦
      (T.vertices, {p : Address × Address | T.graph.Adj p.1 p.2}, T.site)) :=
  comap_measurable _

private theorem measurableSet_visitAddress (r : ℝ) (a : Address) :
    MeasurableSet {T : SpatialTree starDim | a ∈ T.vertices ∧ T.site a ∈ latticeCube 0 r} :=
  (measurable_set_iff.mp measurable_spatialCode.fst a).setOf.inter
    (((measurable_pi_apply a).comp measurable_spatialCode.snd.snd)
      (latticeCube (0 : Site starDim) r).finite_toSet.measurableSet)

theorem measurable_visitCount (r : ℝ) : Measurable (visitCount r) := by
  rw [funext (visitCount_eq_tsum r)]
  exact Measurable.tsum fun a ↦
    Measurable.ite (measurableSet_visitAddress r a) measurable_const measurable_const

theorem measurable_invVisits (r : ℝ) : Measurable (invVisits r) :=
  Measurable.ite (measurableSet_eq_fun (measurable_visitCount r) measurable_const)
    measurable_const (measurable_visitCount r).inv

theorem measurable_visitSum (r : ℝ) {F : RootedTreeClass starDim → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun T ↦ visitSum r T F) := by
  simp_rw [visitSum_eq_tsum]
  apply Measurable.tsum
  intro a
  let B := {T : SpatialTree starDim | a ∈ T.vertices ∧ T.site a ∈ latticeCube 0 r}
  have hT := measurable_spatialCode.comp (measurable_subtype_coe (p := (· ∈ B)))
  have hp : Measurable (fun T : B ↦ (⟨T.val, ⟨a, T.property.1⟩⟩ : PointedTree starDim)) :=
    measurable_comap_iff.mpr
      (hT.fst.prodMk (hT.snd.fst.prodMk (hT.snd.snd.prodMk measurable_const)))
  exact (hF.comp (measurable_quot_mk.comp hp)).dite (g := fun _ ↦ 0) measurable_const
    (measurableSet_visitAddress r a)

theorem measurableSet_mem_eternalVertices (a : Address) :
    MeasurableSet {ω : KestenSample | a ∈ eternalVertices ω} := by
  have hb (u w : List ℕ) :
      MeasurableSet {ω : KestenSample | w ∈ ordinaryTree (fun v ↦ ω.2 (u ++ v))} := by
    have h : Measurable (fun ω : KestenSample ↦ fun v ↦ ω.2 (u ++ v)) :=
      Measurable.of_eval fun v ↦ (measurable_pi_apply (u ++ v)).comp measurable_snd
    exact h (measurableSet_mem_ordinaryTree w)
  obtain ⟨n, w⟩ := a
  cases n with
  | zero => exact hb [0] w
  | succ n =>
    cases w with
    | nil => exact MeasurableSet.const True
    | cons j w =>
      have hm : Measurable (fun ω : KestenSample ↦ ω.1 n) :=
        (measurable_pi_apply n).comp measurable_fst
      exact (hm (Set.to_countable {m : MarkedFamily | j < m.1}).measurableSet).inter
        ((hm (Set.to_countable {m : MarkedFamily | j ≠ m.2.val}).measurableSet).inter
          (hb [n + 1, j] w))

theorem measurable_eternalTree (x : Site starDim) : Measurable (eternalTree x) := by
  have hd (w : List ℕ) : Measurable (fun ω : SpatialSample starDim ↦ dirVec (ω.2 w)) :=
    (measurable_of_countable dirVec).comp ((measurable_pi_apply w).comp measurable_snd)
  have ha (n : ℕ) : Measurable (fun ω : SpatialSample starDim ↦ ancestorSite ω.2 x n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact ih.add (hd [n + 1])
  have hs : Measurable (fun ω : SpatialSample starDim ↦ (eternalTree x ω).site) := by
    apply Measurable.of_eval
    rintro ⟨n, w⟩
    change Measurable (fun ω : SpatialSample starDim ↦
      position (ancestorSite ω.2 x n) (fun v ↦ ω.2 (n :: v)) w)
    induction w using List.reverseRecOn with
    | nil => simpa only [position_nil] using ha n
    | append_singleton w j ih =>
      simp only [position_child]
      exact ih.add (hd (n :: (w ++ [j])))
  have hv : Measurable (fun ω : SpatialSample starDim ↦ (eternalTree x ω).vertices) :=
    measurable_set_iff.mpr fun a ↦
      measurableSet_setOfPred.mp ((measurableSet_mem_eternalVertices a).preimage measurable_fst)
  have hg : Measurable (fun ω : SpatialSample starDim ↦
      {p : Address × Address | (eternalTree x ω).graph.Adj p.1 p.2}) :=
    measurable_set_iff.mpr fun _ ↦ measurable_const
  exact measurable_comap_iff.mpr (hv.prodMk (hg.prodMk hs))

theorem measurable_visitCount_eternalTree (x : Site starDim) (r : ℝ) :
    Measurable (fun ω ↦ visitCount r (eternalTree x ω)) :=
  (measurable_visitCount r).comp (measurable_eternalTree x)

theorem measurable_guarded_visitSum (x : Site starDim) (r : ℝ)
    {F : RootedTreeClass starDim → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun ω ↦ if 0 < visitCount r (eternalTree x ω)
      then visitSum r (eternalTree x ω) F else 0) :=
  ((measurable_visitSum r hF).comp (measurable_eternalTree x)).ite
    (measurableSet_lt measurable_const (measurable_visitCount_eternalTree x r)) measurable_const

theorem measurable_guarded_visitAverage (x : Site starDim) (r : ℝ)
    {F : RootedTreeClass starDim → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun ω ↦ if 0 < visitCount r (eternalTree x ω)
      then (visitCount r (eternalTree x ω))⁻¹ * visitSum r (eternalTree x ω) F else 0) :=
  ((measurable_visitCount_eternalTree x r).inv.mul
    ((measurable_visitSum r hF).comp (measurable_eternalTree x))).ite
      (measurableSet_lt measurable_const (measurable_visitCount_eternalTree x r)) measurable_const

end Measurability

section ForestVisits

-- The eternal leaf of a crossing is at the site of the ordinary parent.
private theorem marked_leaf_mem_cube (G : Forest)
    (ht : (ordinaryTree G.ordinary.1 : Set (List ℕ)).Finite)
    {w : List ℕ} (hw : OrdinaryLeaf G.ordinary w) {a : Address}
    (q : G.FacingPair) (hq : G.marksLeaves q w a) :
    G.eternal.site a ∈ latticeCube 0 (Ord.radiusNat G.ordinary) := by
  have face {i j : Incidence} (hf : G.FacingLeaves i j)
      (hm : (i.2 = .inl w ∧ j.2 = .inr a) ∨ (j.2 = .inl w ∧ i.2 = .inr a)) :
      G.eternal.site a = position 0 G.ordinary.2 w.dropLast := by
    obtain ⟨u, b, _, rfl, rfl, _, _, _, hs, _⟩ := hf
    obtain ⟨rfl, rfl⟩ : u = w ∧ b = a := by simpa using hm
    exact hs.symm
  have he : G.eternal.site a = position 0 G.ordinary.2 w.dropLast :=
    q.property.elim (fun hf ↦ face hf hq) (fun hf ↦ face hf hq.symm)
  have hp : w.dropLast ∈ ordinaryTree G.ordinary.1 :=
    Descriptive.Tree.mem_of_append ((List.dropLast_append_getLast hw.1).symm ▸ hw.2.1)
  rw [he, mem_latticeCube_iff_dist_le _ _ (by positivity), dist_comm]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_natCast, Ord.radiusNat_spec_of_finite _ ht, Ord.radius]
  apply le_iSup_of_le w.dropLast
  rw [ite_eq_left hp]

/-- The numerator of the cutting statement in visit-sum form. The rooted
test is specified by its values on representatives, so this rewrite does
not depend on the later construction of the quotient leaf scores. -/
theorem visitForestValue_eq_atStarts_visitSum (p : CriticalOffspring)
    (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) (t : OrdinarySample)
    (ht : (ordinaryTree t.1 : Set (List ℕ)).Finite) (F : RootedTreeClass starDim → ℝ≥0∞)
    (hF : ∀ (T : SpatialTree starDim) (v : T.vertices), F (rootAt T v) =
      ∑' w : {w : List ℕ // OrdinaryLeaf t w}, (Forest.mk t T).leafScore Φ w.val v.val) :
    let r : ℝ := (Ord.radiusNat t : ℕ)
    visitForestValue p Φ t = atStarts p r (fun x ω ↦
      invVisits r (eternalTree x ω) * visitSum r (eternalTree x ω) F) := by
  let r : ℝ := Ord.radiusNat t
  have hnum (T : SpatialTree starDim) : forestValue Φ t T = visitSum r T F := by
    have hs : Function.support (fun v : T.vertices ↦ F (rootAt T v)) ⊆ visitSet r T := by
      intro v hv
      by_contra h
      apply hv
      change F (rootAt T v) = 0
      rw [hF, ENNReal.tsum_eq_zero]
      intro w
      have hz (q : (Forest.mk t T).FacingPair) :
          ¬(Forest.mk t T).marksLeaves q w.val v.val :=
        fun hq ↦ h (marked_leaf_mem_cube _ ht w.property q hq)
      simp only [Forest.leafScore, hz, ite_false, tsum_zero]
    calc
      _ = ∑' w : {w : List ℕ // OrdinaryLeaf t w}, ∑' v : T.vertices,
          (Forest.mk t T).leafScore Φ w.val v.val :=
        (Forest.mk t T).forestValue_eq_leafScores Φ hΦ
      _ = ∑' v : T.vertices, ∑' w : {w : List ℕ // OrdinaryLeaf t w},
          (Forest.mk t T).leafScore Φ w.val v.val := ENNReal.tsum_comm
      _ = ∑' v : T.vertices, F (rootAt T v) := tsum_congr fun v ↦ (hF T v).symm
      _ = _ := (tsum_subtype_eq_of_support_subset hs).symm
  dsimp only [visitForestValue]
  apply congrArg (atStarts p r)
  funext x ω
  rw [hnum]

end ForestVisits

/-- This is deterministic, even when the marked particle is a leaf. -/
theorem one_le_visitCount (x : Site starDim) (r : ℝ) (hx : x ∈ latticeCube 0 r)
    (ω : SpatialSample starDim) : 1 ≤ visitCount r (eternalTree x ω) := by
  rw [visitCount, ← ENat.toENNReal_one, ENat.toENNReal_le, Set.one_le_encard_iff_nonempty]
  exact ⟨originVertex x ω, by simpa only [visitSet, Set.mem_ofPred_eq, origin_site] using hx⟩

section Continuation

-- Decode an ancestor height followed by a bush address. The spine only
-- reads the marked families, so the auxiliary offspring field is immaterial.
private def decodeOutward (m : ℕ → MarkedFamily) : List ℕ → List ℕ
  | [] => []
  | k :: w => spine (m, fun _ ↦ 0) (k - 1) ++ w

private theorem decode_outwardCode (m : ℕ → MarkedFamily) (n : ℕ) (w : List ℕ) :
    decodeOutward m (outwardCode m n w) = spine (m, fun _ ↦ 0) n ++ w := by
  induction w generalizing n with
  | nil => rfl
  | cons j w ih =>
    rw [outwardCode]
    split
    · rename_i hj
      rw [ih, spine, List.append_assoc, hj]
      rfl
    · rfl

/-- Unconditional Kesten law of the positive-height part. For each fixed
sequence of marks the offspring and direction fields are separately read
along injections. The unused empty direction remains at the empty word. -/
theorem readOutward_law (p : CriticalOffspring) :
    MeasurePreserving readOutward (spatialLaw p starDim) (spatialLaw p starDim) := by
  have hleft (m : ℕ → MarkedFamily) :
      Function.LeftInverse (decodeOutward m) (outwardCode m 0) :=
    fun w ↦ decode_outwardCode m 0 w
  have hc : Measurable (fun z : KestenSample ↦ fun w ↦ z.2 (outwardCode z.1 0 w)) :=
    measurable_readOutward.fst.snd.comp (measurable_prodMk_right (y := fun _ ↦ (0, true)))
  have hk : MeasurePreserving (fun z : KestenSample ↦
      (z.1, fun w ↦ z.2 (outwardCode z.1 0 w))) (kestenLaw p) (kestenLaw p) := by
    unfold kestenLaw
    refine (MeasurePreserving.id _).skew_product
      (g := fun m (c : OffspringField) w ↦ c (outwardCode m 0 w)) hc ?_
    exact ae_of_all _ fun m ↦ Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : List ℕ ↦ p.μ.toMeasure) (hleft m).injective
  refine hk.skew_product (g := fun z δ ↦ (readOutward (z, δ)).2)
    measurable_readOutward.snd (ae_of_all _ fun z ↦ ?_)
  have hd : Function.LeftInverse (decodeOutward z.1)
      (fun w ↦ if w = [] then [] else outwardCode z.1 0 w) := by
    rintro (_ | ⟨j, w⟩)
    · rfl
    · exact hleft z.1 (j :: w)
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ stepLaw starDim) hd.injective

private theorem height_zero_finite_ae (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p starDim, (ordinaryTree (fun w ↦ ω.1.2 (0 :: w)) : Set (List ℕ)).Finite := by
  have hp : MeasurePreserving (fun c : OffspringField ↦ fun w ↦ c (0 :: w))
      (ordinaryLaw p) (ordinaryLaw p) :=
    ⟨Measurable.of_eval fun w ↦ measurable_pi_apply (0 :: w),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ p.μ.toMeasure)
        (f := List.cons 0) (fun _ _ h ↦ (List.cons.inj h).2)⟩
  exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae
    (hp.quasiMeasurePreserving.ae (Recurrence.ordinaryTree_finite_ae p)))

end Continuation

/-- The height-zero addresses form one ordinary family. At positive heights
use the Kesten bound simultaneously for every possible first upward step. -/
theorem visits_finite_ae (p : CriticalOffspring) (x : Site starDim) (r : ℝ) :
    ∀ᵐ ω ∂spatialLaw p starDim, visitCount r (eternalTree x ω) < ⊤ := by
  have hk : ∀ᵐ η ∂spatialLaw p starDim, ∀ (d : Dir starDim) (v : Site starDim),
      {w : List ℕ | w ∈ kestenTree η.1 ∧ position (x + dirVec d) η.2 w = v}.Finite :=
    ae_all_iff.mpr fun d ↦ finite_particles_at_all_sites p starDim_gt (x + dirVec d)
  filter_upwards [height_zero_finite_ae p, (readOutward_law p).quasiMeasurePreserving.ae hk]
    with ω hzero hsites
  let y := x + dirVec (ω.2 [1])
  let B := ⋃ v ∈ (latticeCube (0 : Site starDim) r : Set (Site starDim)),
    {w : List ℕ | w ∈ kestenTree (readOutward ω).1 ∧ position y (readOutward ω).2 w = v}
  have hb : B.Finite := (latticeCube (0 : Site starDim) r).finite_toSet.biUnion
    fun v _ ↦ hsites (ω.2 [1]) v
  let V := {a : Address // a ∈ eternalVertices ω.1 ∧ a.1 ≠ 0}
  let f (a : V) := (eternalContinuationEquiv ω a).val
  have hf : Function.Injective f := Subtype.val_injective.comp (eternalContinuationEquiv ω).injective
  have hpos : (f ⁻¹' B).Finite := hb.preimage hf.injOn
  rw [visitCount, ENat.toENNReal_lt_top, Set.encard_lt_top_iff]
  apply (Set.finite_image_iff (f := Subtype.val) Subtype.val_injective.injOn).mp
  refine ((hzero.image (Prod.mk 0)).union (hpos.image Subtype.val)).subset ?_
  rintro _ ⟨⟨⟨n, w⟩, hw⟩, hbox, rfl⟩
  cases n with
  | zero => exact Or.inl ⟨w, hw, rfl⟩
  | succ n =>
    let a : V := ⟨(n + 1, w), hw, Nat.succ_ne_zero n⟩
    refine Or.inr ⟨a, ?_, rfl⟩
    exact Set.mem_biUnion hbox ⟨(eternalContinuationEquiv ω a).property,
      (eternalContinuation_site x ω a).symm⟩

end BRW.Cut
