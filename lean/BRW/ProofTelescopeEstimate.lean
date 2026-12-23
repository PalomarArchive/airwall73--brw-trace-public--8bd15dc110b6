module

public import BRW.TransienceConditional
public import BRW.SpineEdgeOrientation
public import BRW.KilledVoltageIdentification
public import LatticeProb.Graph.Zd
public import LatticeProb.Walk.SimpleRandomWalkKernels.SRWGreenGrad

@[expose] public section

/-! Lemma 4.4 of `critical_brw.tex`, lines 1137–1169. -/

noncomputable section

open LatticeProb MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace BRW.Five

/-- The unrestricted signature permits the zero intensity, for which the
current vanishes on every candidate. -/
theorem not_telescopeEstimate_zero (p : CriticalOffspring) :
    ¬ TelescopeEstimate p (fun _ ↦ 0) := by
  intro h
  obtain ⟨ω, hf, hω⟩ := ((finite_bondTerminals_ae p (d := 5) (by decide) 0).and h).exists
  obtain ⟨z, hz⟩ := (hω hf).exists
  have hsum := hz 0
  have hzero (e : Candidate (observed ω z)) : current (fun _ ↦ 0) (observed ω z) e = 0 := by
    simp [current, Cut.spineCurrent, Cut.conditionalCutMean]
  simp only [hzero, zero_mul] at hsum
  exact zero_ne_one (hasSum_zero.unique hsum)

private def killingFactor (n : ℕ) : ℝ := 10 / (10 + killingRate n)

private theorem killingFactor_pos (n : ℕ) : 0 < killingFactor n := by
  unfold killingFactor
  exact div_pos (by norm_num) (by linarith [killingRate_pos n])

private theorem killingFactor_lt_one (n : ℕ) : killingFactor n < 1 := by
  unfold killingFactor
  have h := killingRate_pos n
  exact (div_lt_one (by positivity)).2 (by linarith)

private theorem traceVoltage_mem_Icc (ω : SpatialSample 5) (n : ℕ) (x : Site 5) :
    traceKilledVoltage 0 ω n x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ visitedSites 0 ω
  · simpa only [traceKilledVoltage, dite_eq_left hx] using
      killedVoltage_mem_Icc (spatialTrace 0 ω) (traceRoot 0 ω) n ⟨x, hx⟩
  · simp [traceKilledVoltage, hx]

private theorem lattice_neighbor {x y : Site 5} (h : (lattice 5).Adj x y) :
    y ∈ nbrFinset x := by
  rw [← Graph.Zd.neighborFinset_eq, SimpleGraph.mem_neighborFinset]
  exact h

/-- The killed harmonic equation gives the exponential bound at distance `m`
by paying at most one survival factor for the first step. -/
private theorem killedVoltage_le_pow (ω : SpatialSample 5) (n m : ℕ)
    (x : visitedSites 0 ω) (hx : m ≤ graphNorm x.val) :
    killedVoltage (spatialTrace 0 ω) (traceRoot 0 ω) n x ≤ killingFactor n ^ m := by
  let G := spatialTrace 0 ω
  let o := traceRoot 0 ω
  let h := killedVoltage G o n
  let r := killingFactor n
  change h x ≤ r ^ m
  induction m generalizing x with
  | zero => simpa only [pow_zero] using (killedVoltage_mem_Icc G o n x).2
  | succ m ih =>
    have hxo : x ≠ o := by
      intro he
      subst x
      have : graphNorm o.val = 0 := graphNorm_eq_zero_iff.mpr rfl
      omega
    have hdeg : (G.degree x : ℝ) ≤ 10 := by
      exact_mod_cast trace_degree_le 0 ω x
    have hη := killingRate_pos n
    have hden : 0 < (G.degree x : ℝ) + killingRate n := by positivity
    have hratio : (G.degree x : ℝ) / ((G.degree x : ℝ) + killingRate n) ≤ r := by
      change _ ≤ 10 / (10 + killingRate n)
      apply (div_le_div_iff₀ hden (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right hdeg hη.le]
    have hsum : (∑ y ∈ G.neighborFinset x, h y) ≤ G.degree x * r ^ m := by
      calc
        _ ≤ ∑ _y ∈ G.neighborFinset x, r ^ m := by
          apply Finset.sum_le_sum
          intro y hy
          have ha : (lattice 5).Adj x.val y.val := ((G.mem_neighborFinset x y).mp hy).1
          have hnorm := graphNorm_le_of_mem_nbrFinset (lattice_neighbor ha)
          exact ih y (by omega)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    calc
      h x = (∑ y ∈ G.neighborFinset x, h y) / ((G.degree x : ℝ) + killingRate n) :=
        (eq_div_iff hden.ne').2 (by simpa only [mul_comm] using killedVoltage_harmonic G o n hxo)
      _ ≤ (G.degree x * r ^ m) / ((G.degree x : ℝ) + killingRate n) :=
        div_le_div_of_nonneg_right hsum hden.le
      _ = ((G.degree x : ℝ) / ((G.degree x : ℝ) + killingRate n)) * r ^ m := by ring
      _ ≤ r ^ (m + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hratio (pow_nonneg (killingFactor_pos n).le _)

private theorem traceVoltage_le_pow (ω : SpatialSample 5) (n : ℕ) (x : Site 5) :
    traceKilledVoltage 0 ω n x ≤ killingFactor n ^ graphNorm x := by
  by_cases hx : x ∈ visitedSites 0 ω
  · exact (traceKilledVoltage_coe 0 ω n ⟨x, hx⟩).trans_le
      (killedVoltage_le_pow ω n _ ⟨x, hx⟩ le_rfl)
  · simpa only [traceKilledVoltage, dite_eq_right hx] using pow_nonneg (killingFactor_pos n).le _

private theorem spine_adj (ω : SpatialSample 5) (i : ℕ) :
    (lattice 5).Adj (spatialSpine 0 ω i) (spatialSpine 0 ω (i + 1)) :=
  position_child_adj 0 ω.2 (spine ω.1 i) (ω.1.1 i).2.val

private def spineDrop (ω : SpatialSample 5) (n i : ℕ) : ℝ :=
  traceKilledVoltage 0 ω n (spatialSpine 0 ω i) -
    traceKilledVoltage 0 ω n (spatialSpine 0 ω (i + 1))

private theorem abs_spineDrop_le (ω : SpatialSample 5) (n i : ℕ) :
    |spineDrop ω n i| ≤ (2 / killingFactor n) * killingFactor n ^ graphNorm (spatialSpine 0 ω i) := by
  let x := spatialSpine 0 ω i
  let y := spatialSpine 0 ω (i + 1)
  let h := traceKilledVoltage 0 ω n
  let r := killingFactor n
  have hr := killingFactor_pos n
  have hr₁ := (killingFactor_lt_one n).le
  have hnorm : graphNorm x ≤ graphNorm y + 1 :=
    graphNorm_le_of_mem_nbrFinset (lattice_neighbor (spine_adj ω i))
  have hx : r ^ graphNorm x ≤ r ^ graphNorm x / r := by
    apply (le_div_iff₀ hr).2
    exact mul_le_of_le_one_right (pow_nonneg hr.le _) hr₁
  have hy : r ^ graphNorm y ≤ r ^ graphNorm x / r := by
    apply (le_div_iff₀ hr).2
    rw [← pow_succ]
    exact pow_right_anti₀ hr.le hr₁ hnorm
  have hx₀ : 0 ≤ h x := (traceVoltage_mem_Icc ω n x).1
  have hy₀ : 0 ≤ h y := (traceVoltage_mem_Icc ω n y).1
  have hx₁ : h x ≤ r ^ graphNorm x / r := (traceVoltage_le_pow ω n x).trans hx
  have hy₁ : h y ≤ r ^ graphNorm x / r := (traceVoltage_le_pow ω n y).trans hy
  change |h x - h y| ≤ (2 / r) * r ^ graphNorm x
  rw [div_mul_eq_mul_div, mul_comm (2 : ℝ), ← div_mul_eq_mul_div]
  exact abs_le.mpr ⟨by linarith only [hx₀, hy₁, hx₁, hy₀], by linarith only [hx₀, hy₁, hx₁, hy₀]⟩

private def spineEnvelope (n : ℕ) (ω : SpatialSample 5) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal ((2 / killingFactor n) *
    killingFactor n ^ graphNorm (spatialSpine 0 ω i))

private theorem measurable_spatialSpine (i : ℕ) : Measurable (fun ω : SpatialSample 5 ↦ spatialSpine 0 ω i) := by
  have hsingle (x : Site 5) : MeasurableSet ((fun ω : SpatialSample 5 ↦ spatialSpine 0 ω i) ⁻¹' {x}) := by
    have he : (fun ω : SpatialSample 5 ↦ spatialSpine 0 ω i) ⁻¹' {x} =
      ⋃ w : List ℕ, {ω : KestenSample | w = spine ω i} ×ˢ {δ : StepField 5 | position 0 δ w = x} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
      constructor
      · exact fun h ↦ ⟨spine ω.1 i, rfl, h⟩
      · rintro ⟨w, hw, hx⟩
        simpa only [spatialSpine, ← hw] using hx
    rw [he]
    exact MeasurableSet.iUnion fun w ↦ (measurableSet_eq_spine w i).prod
      (measurable_position 0 w (MeasurableSet.singleton x))
  intro s _
  rw [show s = ⋃ x : s, ({x.val} : Set (Site 5)) by ext; simp, Set.preimage_iUnion]
  exact MeasurableSet.iUnion fun x ↦ hsingle x.val

private theorem spatialSpine_mass (p : CriticalOffspring) (i : ℕ) (x : Site 5) :
    (spatialLaw p 5).map (fun ω ↦ spatialSpine 0 ω i) {x} = srwMass i 0 x := by
  rw [Measure.map_apply (measurable_spatialSpine i) (MeasurableSet.singleton x), spatialLaw,
    Measure.prod_apply (measurable_spatialSpine i (MeasurableSet.singleton x))]
  have he (ω : KestenSample) :
      edgeStepLaw 5 (Prod.mk ω ⁻¹' ((fun v : SpatialSample 5 ↦ spatialSpine 0 v i) ⁻¹' {x})) =
        srwMass i 0 x := by
    change edgeStepLaw 5 {δ | position 0 δ (spine ω i) = x} = _
    rw [position_mass_eq, length_spine]
  simp only [he, lintegral_const, measure_univ, mul_one]

private theorem geometric_lattice_lt_top {r : ℝ≥0∞} (hr : r < 1) (d : ℕ) :
    (∑' x : Site d, r ^ graphNorm x) < ⊤ := by
  have hZ : (∑' z : ℤ, r ^ z.natAbs) < ⊤ := by
    rw [← Equiv.intEquivNatSumNat.symm.tsum_eq (fun z : ℤ ↦ r ^ z.natAbs),
      Summable.tsum_sum ENNReal.summable ENNReal.summable]
    change (∑' m : ℕ, r ^ m) + (∑' m : ℕ, r ^ (m+1)) < ⊤
    rw [ENNReal.tsum_geometric_add_one, ← ENNReal.tsum_geometric]
    exact ENNReal.add_lt_top.mpr ⟨tsum_geometric_lt_top.mpr hr,
      ENNReal.mul_lt_top (hr.trans ENNReal.one_lt_top) (tsum_geometric_lt_top.mpr hr)⟩
  induction d with
  | zero => simp [graphNorm, tsum_fintype]
  | succ d ih =>
    let e := (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ))
    rw [← e.tsum_eq (fun x : Site (d+1) ↦ r ^ graphNorm x), ENNReal.tsum_prod']
    have he (z : ℤ) (x : Site d) : graphNorm (e (z, x)) = z.natAbs + graphNorm x := by
      simp [e, graphNorm, Fin.consEquiv_apply, Fin.sum_univ_succ]
    simp_rw [he, pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hZ ih

private theorem srwGreen_uniform (x : Site 5) :
    srwGreen (0 : Site 5) x ≤ ENNReal.ofReal (1 + 3 * (Real.sqrt 2 ^ 5 * greenConst 5)) := by
  have hsum := summable_srwHeat (d := 5) (by decide) (0 - x)
  unfold srwGreen
  simp_rw [srwMass_eq_srwHeat]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ srwHeat_nonneg i _) hsum]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto hsum.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 1] with i hi
  exact srwGreen_high_dim_le (by decide) i hi (0 - x)

private theorem measurable_spineEnvelope (n : ℕ) : Measurable (spineEnvelope n) :=
  Measurable.tsum fun i ↦ (measurable_of_countable (fun x : Site 5 ↦
    ENNReal.ofReal ((2 / killingFactor n) * killingFactor n ^ graphNorm x))).comp (measurable_spatialSpine i)

/-- The bound at paper lines 1160–1165, using the one-time spatial spine
marginals and a uniformly bounded lattice Green function. -/
private theorem lintegral_spineEnvelope_lt_top (p : CriticalOffspring) (n : ℕ) :
    (∫⁻ ω, spineEnvelope n ω ∂spatialLaw p 5) < ⊤ := by
  let r := killingFactor n
  let w : Site 5 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((2 / r) * r ^ graphNorm x)
  have hw : Measurable w := measurable_of_countable _
  have hstep (i : ℕ) : (∫⁻ ω, w (spatialSpine 0 ω i) ∂spatialLaw p 5) =
      ∑' x : Site 5, w x * srwMass i 0 x := by
    rw [← lintegral_map hw (measurable_spatialSpine i), lintegral_countable']
    simp only [spatialSpine_mass]
  change (∫⁻ ω, ∑' i : ℕ, w (spatialSpine 0 ω i) ∂spatialLaw p 5) < ⊤
  rw [lintegral_tsum (f := fun i ω ↦ w (spatialSpine 0 ω i))
    (fun i ↦ (hw.comp (measurable_spatialSpine i)).aemeasurable)]
  simp_rw [hstep]
  rw [ENNReal.tsum_comm]
  have hwfinite : (∑' x, w x) < ⊤ := by
    have hr : 0 < r := killingFactor_pos n
    have hweight (x : Site 5) : w x = ENNReal.ofReal (2 / r) * (ENNReal.ofReal r) ^ graphNorm x := by
      dsimp only [w]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / r), ENNReal.ofReal_pow hr.le]
    simp_rw [hweight, ENNReal.tsum_mul_left]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top (geometric_lattice_lt_top _ 5)
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 (killingFactor_lt_one n)
  calc
    _ = ∑' x : Site 5, w x * srwGreen (0 : Site 5) x :=
      tsum_congr fun _ ↦ ENNReal.tsum_mul_left
    _ ≤ ∑' x : Site 5, w x * ENNReal.ofReal (1 + 3 * (Real.sqrt 2 ^ 5 * greenConst 5)) :=
      ENNReal.tsum_le_tsum fun x ↦ mul_le_mul_of_nonneg_left (srwGreen_uniform x) bot_le
    _ < ⊤ := by rw [ENNReal.tsum_mul_right]; exact ENNReal.mul_lt_top hwfinite ENNReal.ofReal_lt_top

private theorem summable_spineEnvelope (ω : SpatialSample 5) (n : ℕ)
    (hf : spineEnvelope n ω ≠ ⊤) :
    Summable (fun i ↦ (2 / killingFactor n) * killingFactor n ^ graphNorm (spatialSpine 0 ω i)) := by
  apply (ENNReal.summable_toReal hf).congr
  intro i
  have hr := killingFactor_pos n
  exact ENNReal.toReal_ofReal (by positivity)

private theorem spatialSpine_escapes (ω : SpatialSample 5) (n : ℕ) (hf : spineEnvelope n ω ≠ ⊤) :
    Tendsto (fun i ↦ graphNorm (spatialSpine 0 ω i)) atTop atTop := by
  let r := killingFactor n
  have hr := killingFactor_pos n
  have hsum : Summable (fun i ↦ r ^ graphNorm (spatialSpine 0 ω i)) := by
    convert (summable_spineEnvelope ω n hf).mul_left (r / 2) using 1
    ext i
    change r ^ _ = r / 2 * (2 / r * r ^ _)
    field_simp [show r ≠ 0 from hr.ne']
  apply tendsto_atTop.2
  intro m
  filter_upwards [hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (pow_pos hr m))] with i hi
  by_contra! h
  exact (not_le_of_gt hi) (pow_right_anti₀ hr.le (killingFactor_lt_one n).le h.le)

private theorem spineDrop_abs_summable (ω : SpatialSample 5) (n : ℕ) (hf : spineEnvelope n ω ≠ ⊤) :
    Summable (fun i ↦ |spineDrop ω n i|) :=
  (summable_spineEnvelope ω n hf).of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_spineDrop_le ω n)

private theorem spineDrop_hasSum (ω : SpatialSample 5) (n : ℕ) (hf : spineEnvelope n ω ≠ ⊤) :
    HasSum (spineDrop ω n) 1 := by
  have hvoltage : Tendsto (fun i ↦ traceKilledVoltage 0 ω n (spatialSpine 0 ω i)) atTop (𝓝 0) :=
    squeeze_zero (fun i ↦ (traceVoltage_mem_Icc ω n _).1) (fun i ↦ traceVoltage_le_pow ω n _)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (killingFactor_pos n).le (killingFactor_lt_one n)).comp
        (spatialSpine_escapes ω n hf))
  have hroot : traceKilledVoltage 0 ω n (spatialSpine 0 ω 0) = 1 := by
    rw [show spatialSpine 0 ω 0 = (traceRoot 0 ω).val from position_nil _ _]
    exact (traceKilledVoltage_coe 0 ω n (traceRoot 0 ω)).trans (killedVoltage_root ..)
  have hpartial (m : ℕ) : (∑ i ∈ Finset.range m, spineDrop ω n i) =
      1 - traceKilledVoltage 0 ω n (spatialSpine 0 ω m) := by
    induction m with
    | zero => simp [hroot]
    | succ m ih => rw [Finset.sum_range_succ, ih, spineDrop]; ring
  have hsum := (spineDrop_abs_summable ω n hf).of_abs.hasSum
  have hlim : Tendsto (fun m ↦ ∑ i ∈ Finset.range m, spineDrop ω n i) atTop (𝓝 1) := by
    simp_rw [hpartial]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hvoltage
  exact (tendsto_nhds_unique hsum.tendsto_sum_nat hlim) ▸ hsum

section ObservableVoltage

local instance telescopeStarTerminal : MeasurableSpace (NamedTerminal starDim) :=
  MeasurableSpace.comap (fun t ↦ (t.name, t.carrier, t.site, t.toward)) inferInstance

def terminalCoordinates (t : NamedTerminal 5) : Name × Name × Site 5 × Site 5 :=
  (t.name, t.carrier, t.site, t.toward)

local instance telescopeTerminalMeasurable : MeasurableSpace (NamedTerminal 5) :=
  MeasurableSpace.comap terminalCoordinates inferInstance

local instance telescopeProductMeasurableEq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq α] [MeasurableEq β] : MeasurableEq (α × β) where
  measurableSet_diagonal := by
    change MeasurableSet {w : (α × β) × (α × β) | w.1 = w.2}
    simp only [Prod.ext_iff, Set.ofPred_and]
    exact (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))

local instance telescopeSiteMeasurableEq : MeasurableEq (Site 5) where
  measurableSet_diagonal := (Set.to_countable (Set.diagonal (Site 5))).measurableSet

private theorem measurable_terminalCoordinates : Measurable terminalCoordinates := comap_measurable _

private theorem terminalCoordinates_injective : Function.Injective terminalCoordinates := by
  rintro ⟨a,b,x,y⟩ ⟨a',b',x',y'⟩ h
  simpa [terminalCoordinates] using h

private theorem measurable_carrier : Measurable (NamedTerminal.carrier : NamedTerminal 5 → Name) :=
  (measurable_fst.comp measurable_snd).comp measurable_terminalCoordinates

private theorem measurable_terminalSites :
    Measurable (fun t : NamedTerminal 5 ↦ (t.site, t.toward)) :=
  (measurable_snd.comp measurable_snd).comp measurable_terminalCoordinates

private theorem measurableSet_slot_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableEq β] {f : Ω → Unit ⊕ α} {g : Ω → α}
    (hf : Measurable f) (hg : Measurable g) {encode : α → β} (hm : Measurable encode)
    (hi : Function.Injective encode) (dummy : β) : MeasurableSet {w | f w = .inr (g w)} := by
  let read : Unit ⊕ α → β := Sum.elim (fun _ ↦ dummy) encode
  have hr : Measurable read := measurable_const.sumElim hm
  have he : {w | f w = .inr (g w)} = {w | f w ∈ Set.range Sum.inr} ∩
      {w | read (f w) = encode (g w)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨⟨g w, h.symm⟩, by rw [h]; rfl⟩
    · rintro ⟨⟨a, ha⟩, heq⟩
      rw [← ha] at heq ⊢
      exact congrArg Sum.inr (hi heq)
  rw [he]
  exact (hf measurableSet_range_inr).inter (measurableSet_eq_fun (hr.comp hf) (hm.comp hg))

def observedBond (D : Observations 5) (x y : Site 5) : Prop :=
  ∃ t ∈ D.terminals, t.bond = s(x, y)

private theorem observedBond_iff (ω : SpatialSample 5) (z : Draw ω) (x y : Site 5) :
    observedBond (observed ω z) x y ↔ (ambientTrace (TreeSet ω) (SiteMap ω)).Adj x y := by
  let S := SiteMap ω
  rw [ambientTrace_adj_iff]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, ht⟩
    have he : s(S t.val.1.dropLast, S t.val.1) = s(x, y) :=
      (namedTerminal_bond S z.1 t).symm.trans ht
    exact ⟨t.val.1, t.property.1.1, t.property.1.2.1, t.property.1.2.2, Sym2.eq_iff.mp he⟩
  · rintro ⟨w, hn, hw, hp, hxy⟩
    let t := parentTerminal (T := TreeSet ω) (w := w) ⟨hn, hw, hp⟩
    refine ⟨namedTerminal S z.1 t, ⟨t, rfl⟩, (namedTerminal_bond S z.1 t).trans ?_⟩
    exact Sym2.eq_iff.mpr hxy

private theorem visited_of_ambient_adj {ω : SpatialSample 5} {x y : Site 5}
    (h : (ambientTrace (TreeSet ω) (SiteMap ω)).Adj x y) : y ∈ visitedSites 0 ω := by
  obtain ⟨w, _, hw, hp, hxy | hyx⟩ := (ambientTrace_adj_iff (TreeSet ω) 0 ω.2).mp h
  · exact ⟨w, hw, hxy.2⟩
  · exact ⟨w.dropLast, hp, hyx.1⟩

def observedNeighbors (D : Observations 5) (x : Site 5) : Finset (Site 5) :=
  (nbrFinset x).filter (observedBond D x)

private theorem observedNeighbors_eq (ω : SpatialSample 5) (z : Draw ω) (x : visitedSites 0 ω) :
    observedNeighbors (observed ω z) x.val =
      ((spatialTrace 0 ω).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext y
  simp only [observedNeighbors, Finset.mem_filter, observedBond_iff, Finset.mem_map,
    Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨⟨y, visited_of_ambient_adj h⟩, h, rfl⟩
  · rintro ⟨u, h, rfl⟩
    exact ⟨lattice_neighbor h.1, h⟩

def observedHorizon (D : Observations 5) (n : ℕ) : ℕ → Site 5 → ℝ
  | 0, x => if x = 0 then 1 else 0
  | k+1, x => if x = 0 then 1 else
    (∑ y ∈ observedNeighbors D x, observedHorizon D n k y) /
      ((observedNeighbors D x).card + killingRate n)

private theorem observedHorizon_coe (ω : SpatialSample 5) (z : Draw ω) (n k : ℕ)
    (x : visitedSites 0 ω) :
    observedHorizon (observed ω z) n k x.val =
      hitBeforeKillingBy (spatialTrace 0 ω) (killingRate n) (traceRoot 0 ω) k x := by
  have hroot (x : visitedSites 0 ω) : x.val = 0 ↔ x = traceRoot 0 ω := by
    change x.val = (traceRoot 0 ω).val ↔ x = traceRoot 0 ω
    exact Subtype.ext_iff.symm
  induction k generalizing x with
  | zero => simp only [observedHorizon, hitBeforeKillingBy, hroot]; split_ifs <;> rfl
  | succ k ih =>
    simp only [observedHorizon, hitBeforeKillingBy, hroot, observedNeighbors_eq,
      Finset.sum_map, Function.Embedding.coeFn_mk, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree, ih]
    split_ifs <;> rfl

def observedVoltage (D : Observations 5) (n : ℕ) (x : Site 5) : ℝ :=
  limsup (fun k ↦ observedHorizon D n k x) atTop

/-- The terminals record every bond of the trace, including those ending
at a leaf. Thus the finite-horizon recursion and its limit are observable. -/
private theorem observedVoltage_eq (ω : SpatialSample 5) (z : Draw ω) (n : ℕ) :
    observedVoltage (observed ω z) n = traceKilledVoltage 0 ω n := by
  funext x
  by_cases hx : x ∈ visitedSites 0 ω
  · let u : visitedSites 0 ω := ⟨x, hx⟩
    change (limsup (fun k ↦ observedHorizon (observed ω z) n k u.val) atTop) = _
    simp_rw [observedHorizon_coe ω z n]
    exact (trace_hitBeforeKillingBy_tendsto 0 ω n u).limsup_eq
  · have hroot : x ≠ 0 := fun h ↦ hx (h ▸ (traceRoot 0 ω).property)
    have hn : observedNeighbors (observed ω z) x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro y hy
      have ha := (observedBond_iff ω z x y).1 (Finset.mem_filter.mp hy).2
      exact hx (visited_of_ambient_adj ha.symm)
    have hz (k : ℕ) : observedHorizon (observed ω z) n k x = 0 := by
      cases k <;> simp [observedHorizon, hroot, hn]
    simp [observedVoltage, hz, traceKilledVoltage, hx]

private theorem measurableSet_observedBond_code (x y : Site 5) :
    MeasurableSet {c : Cut.TestCode | observedBond (Cut.decodeTest c).observations x y} := by
  change MeasurableSet {c : Cut.TestCode | ∃ t : NamedTerminal 5,
    (∃ k, c.2.1 k = .inr t) ∧ t.bond = s(x, y)}
  have he : {c : Cut.TestCode | ∃ t : NamedTerminal 5, (∃ k, c.2.1 k = .inr t) ∧ t.bond = s(x, y)} =
      ⋃ k, (fun c : Cut.TestCode ↦ c.2.1 k) ⁻¹' (Sum.inr '' {t : NamedTerminal 5 | t.bond = s(x, y)}) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨t, ⟨k, hk⟩, ht⟩ ↦ ⟨k, t, ht, hk.symm⟩, fun ⟨k, t, ht, hk⟩ ↦ ⟨t, ⟨k, hk.symm⟩, ht⟩⟩
  rw [he]
  have hb : MeasurableSet {t : NamedTerminal 5 | t.bond = s(x, y)} :=
    measurable_terminalSites ((Set.to_countable {p : Site 5 × Site 5 | s(p.1, p.2) = s(x, y)}).measurableSet)
  apply MeasurableSet.iUnion
  intro k
  exact ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)) hb.inr_image

private theorem measurable_observedHorizon_code (n k : ℕ) (x : Site 5) :
    Measurable (fun c : Cut.TestCode ↦ observedHorizon (Cut.decodeTest c).observations n k x) := by
  induction k generalizing x with
  | zero => exact measurable_const
  | succ k ih =>
    by_cases hx : x = 0
    · simpa only [observedHorizon, ite_eq_left hx] using
        (measurable_const : Measurable (fun _ : Cut.TestCode ↦ (1 : ℝ)))
    rw [show (fun c : Cut.TestCode ↦ observedHorizon (Cut.decodeTest c).observations n (k+1) x) =
        (fun c ↦ (∑ y ∈ nbrFinset x, if observedBond (Cut.decodeTest c).observations x y
          then observedHorizon (Cut.decodeTest c).observations n k y else 0) /
          ((∑ y ∈ nbrFinset x, if observedBond (Cut.decodeTest c).observations x y then (1 : ℝ) else 0) +
            killingRate n)) by
      funext c
      rw [observedHorizon, ite_eq_right hx, observedNeighbors, Finset.sum_filter,
        Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp only [Nat.cast_one]]
    apply Measurable.div
    · exact Finset.measurable_sum _ fun y _ ↦
        Measurable.ite (measurableSet_observedBond_code x y) (ih y) measurable_const
    · exact (Finset.measurable_sum _ fun y _ ↦
        Measurable.ite (measurableSet_observedBond_code x y) measurable_const measurable_const).add measurable_const

private theorem measurable_observedVoltage_code (n : ℕ) {x : Cut.TestCode → Site 5}
    (hx : Measurable x) :
    Measurable (fun c ↦ observedVoltage (Cut.decodeTest c).observations n (x c)) := by
  apply Measurable.limsup
  intro k
  exact (measurable_from_prod_countable_left
    (f := fun (c, y) ↦ observedHorizon (Cut.decodeTest c).observations n k y)
    (measurable_observedHorizon_code n k)).comp (measurable_id.prodMk hx)

open Cut

def crossesInDirection (A : Set Name) (e : NamedEdge 5) (forward : Bool) : Prop :=
  (if forward then e.1.carrier else e.2.carrier) ∈ A ∧
    (if forward then e.2.carrier else e.1.carrier) ∉ A

private theorem crossingTest_const (e : NamedEdge 5) (b : Bool) (t : TestInput) :
    crossingTest (fun _ ↦ e) b t = if t.edge = e ∧ crossesInDirection t.rootSide e b then 1 else 0 := rfl

private theorem crossesInDirection_disjoint {A : Set Name} {e : NamedEdge 5}
    (h : crossesInDirection A e true) : ¬ crossesInDirection A e false :=
  fun h' ↦ h.2 h'.1

def directedDrop (h : Site 5 → ℝ) (A : Set Name) (e : NamedEdge 5) : ℝ :=
  if crossesInDirection A e true then drop h e.1.bond
  else if crossesInDirection A e false then -drop h e.1.bond else 0

private def spineTestInput (ω : SpatialSample 5) (z : Draw ω) (i : ℕ) : TestInput :=
  ⟨observed ω z, kestenRootSide ω.1 z.1 i, namedSpineEdge ω z.1 i⟩

private theorem directedDrop_spine (ω : SpatialSample 5) (z : Draw ω) (hi : Function.Injective z.1)
    (n i : ℕ) :
    directedDrop (traceKilledVoltage 0 ω n) (kestenRootSide ω.1 z.1 i) (namedSpineEdge ω z.1 i) =
      spineDrop ω n i := by
  let S := SiteMap ω
  let A := kestenRootSide ω.1 z.1 i
  let p := namedTerminal S z.1 (spineParentTerminal ω.1 i)
  let c := namedTerminal S z.1 (spineChildTerminal ω.1 i)
  have hp : p.carrier ∈ A := (mem_kestenRootSide_iff ω.1 z.1 hi i _).2 (spineParent_mem_rootSideStars _ _)
  have hc : c.carrier ∉ A := fun h ↦ spineChild_notMem_rootSideStars _ _
    ((mem_kestenRootSide_iff ω.1 z.1 hi i _).1 h)
  have hps : p.site = spatialSpine 0 ω i := by simp [p, S, namedTerminal, Terminal.site, spatialSpine]
  have hcs : c.site = spatialSpine 0 ω (i+1) := by simp [c, S, namedTerminal, Terminal.site, spatialSpine]
  have hne : p.site ≠ c.site := by rw [hps, hcs]; exact (spine_adj ω i).ne
  have hop := (spineTerminals_truePair ω.1 i).opposite S
  have hpc : p.bond = s(p.site, c.site) := congrArg (fun x ↦ s(p.site, x)) hop.2.2
  have hcb : c.bond = p.bond := by
    rw [namedTerminal_bond, namedTerminal_bond]
    exact (hop.bond_eq S).symm
  have hends := Sym2.eq_iff.mp ((bondEnds_mk p.bond).trans hpc)
  change directedDrop _ A (if p.site = (bondEnds p.bond).1 then (p,c) else (c,p)) = _
  rcases hends with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [ite_eq_left hl.symm]
    simp [directedDrop, crossesInDirection, hp, hc, drop, hl, hr, hps, hcs, spineDrop]
  · rw [ite_eq_right (fun h ↦ hne (h.trans hl))]
    simp [directedDrop, crossesInDirection, hp, hc, drop, hcb, hl, hr, hps, hcs, spineDrop]

private theorem signedDrop_on_spine (ω : SpatialSample 5) (z : Draw ω) (hi : Function.Injective z.1)
    (n i : ℕ) :
    signedSpineTraversal ω z.1 (namedSpineEdge ω z.1 i) *
      drop (traceKilledVoltage 0 ω n) (namedSpineEdge ω z.1 i).1.bond = spineDrop ω n i := by
  let e := namedSpineEdge ω z.1 i
  have hone (b : Bool) : (∑' j, crossingTest (fun _ ↦ e) b (spineTestInput ω z j)) =
      crossingTest (fun _ ↦ e) b (spineTestInput ω z i) := by
    apply tsum_eq_single i
    intro j hj
    rw [crossingTest_const, ite_eq_right]
    exact fun h ↦ hj (namedSpineEdge_injective ω z.1 hi h.1)
  rw [signedSpineTraversal_eq_counts ω z.1 hi (observed ω z)]
  change ((∑' j, crossingTest (fun _ ↦ e) true (spineTestInput ω z j)).toReal -
    (∑' j, crossingTest (fun _ ↦ e) false (spineTestInput ω z j)).toReal) * _ = _
  rw [hone true, hone false, ← directedDrop_spine ω z hi n i]
  simp only [crossingTest_const, spineTestInput, e, eq_self, true_and, directedDrop]
  by_cases h : crossesInDirection (kestenRootSide ω.1 z.1 i) (namedSpineEdge ω z.1 i) true
  · simp [h, crossesInDirection_disjoint h]
  · by_cases h' : crossesInDirection (kestenRootSide ω.1 z.1 i) (namedSpineEdge ω z.1 i) false <;>
      simp [h, h']

private theorem spine_hasSum_candidates (ω : SpatialSample 5) (z : Draw ω)
    (hi : Function.Injective z.1) (hc : ∀ i, namedSpineEdge ω z.1 i ∈ (observed ω z).pairs)
    (n : ℕ) (hf : spineEnvelope n ω ≠ ⊤) :
    HasSum (fun e : Candidate (observed ω z) ↦
      signedSpineTraversal ω z.1 e.val * drop (traceKilledVoltage 0 ω n) (project e)) 1 := by
  let edge (i : ℕ) : Candidate (observed ω z) := ⟨namedSpineEdge ω z.1 i, hc i⟩
  have hinj : Function.Injective edge := fun _ _ h ↦ namedSpineEdge_injective ω z.1 hi
    (congrArg Subtype.val h)
  have hsum := (hasSum_extend_zero hinj).2 (spineDrop_hasSum ω n hf)
  refine hsum.congr_fun fun e ↦ ?_
  by_cases he : ∃ i, edge i = e
  · obtain ⟨i, rfl⟩ := he
    rw [hinj.extend_apply]
    exact signedDrop_on_spine ω z hi n i
  · rw [Function.extend_apply' _ _ _ he]
    have hnone (b : Bool) : ¬∃ i, traversalAt ω z.1 i e.val b :=
      fun ⟨i, h⟩ ↦ he ⟨i, Subtype.ext h.1⟩
    simp [signedSpineTraversal, hnone]

private def voltagePart (n : ℕ) (positive : Bool) (t : TestInput) : ℝ≥0∞ :=
  if t.edge ∈ t.observations.pairs then
    let v := directedDrop (observedVoltage t.observations n) t.rootSide t.edge
    ENNReal.ofReal (if positive then v else -v)
  else 0

private theorem voltagePart_spine (ω : SpatialSample 5) (z : Draw ω) (hi : Function.Injective z.1)
    (n i : ℕ) (hc : namedSpineEdge ω z.1 i ∈ (observed ω z).pairs) (b : Bool) :
    voltagePart n b (spineTestInput ω z i) = ENNReal.ofReal (if b then spineDrop ω n i else -spineDrop ω n i) := by
  simp only [voltagePart, spineTestInput, ite_eq_left hc, observedVoltage_eq, directedDrop_spine ω z hi]

private def edgeCoordinates (e : NamedEdge 5) := (terminalCoordinates e.1, terminalCoordinates e.2)

private theorem measurable_edgeCoordinates : Measurable edgeCoordinates :=
  (measurable_terminalCoordinates.comp measurable_fst).prodMk
    (measurable_terminalCoordinates.comp measurable_snd)

private theorem edgeCoordinates_injective : Function.Injective edgeCoordinates := fun _ _ h ↦
  Prod.ext (terminalCoordinates_injective (congrArg Prod.fst h))
    (terminalCoordinates_injective (congrArg Prod.snd h))

private theorem measurableSet_crosses_slots {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → Slots Name} {e : Ω → NamedEdge 5} (ha : Measurable a) (he : Measurable e) (b : Bool) :
    MeasurableSet {w | crossesInDirection {u | ∃ k, a w k = .inr u} (e w) b} := by
  have hmem {u : Ω → Name} (hu : Measurable u) : MeasurableSet {w | ∃ k, a w k = .inr (u w)} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k ↦ measurableSet_slot_eq ((measurable_pi_apply k).comp ha)
      hu measurable_id Function.injective_id 0
  have hfirst := hmem (measurable_carrier.comp (measurable_fst.comp he))
  have hsecond := hmem (measurable_carrier.comp (measurable_snd.comp he))
  cases b
  · exact hsecond.inter hfirst.compl
  · exact hfirst.inter hsecond.compl

private theorem measurable_voltagePart (n : ℕ) (b : Bool) : measurableTest (voltagePart n b) := by
  have he : Measurable (fun c : TestCode ↦ c.2.2.2.2.2) := by fun_prop
  have ha : Measurable (fun c : TestCode ↦ c.2.2.2.2.1) := by fun_prop
  have hp : MeasurableSet {c : TestCode | (decodeTest c).edge ∈ (decodeTest c).observations.pairs} := by
    change MeasurableSet {c : TestCode | ∃ k, c.2.2.2.1 k = .inr c.2.2.2.2.2}
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    have hev : Measurable (fun c : TestCode ↦ c.2.2.2.1 k) := by fun_prop
    exact measurableSet_slot_eq hev he measurable_edgeCoordinates edgeCoordinates_injective
      (edgeCoordinates (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩))
  have hend (g : Site 5 × Site 5 → Site 5) :
      Measurable (fun c : TestCode ↦ g (bondEnds (decodeTest c).edge.1.bond)) :=
    (measurable_of_countable (fun xy : Site 5 × Site 5 ↦ g (bondEnds s(xy.1, xy.2)))).comp
      (measurable_terminalSites.comp (measurable_fst.comp he))
  have hv : Measurable (fun c : TestCode ↦
      drop (observedVoltage (decodeTest c).observations n) (decodeTest c).edge.1.bond) :=
    (measurable_observedVoltage_code n (hend Prod.fst)).sub
      (measurable_observedVoltage_code n (hend Prod.snd))
  have hd : Measurable (fun c : TestCode ↦ directedDrop
      (observedVoltage (decodeTest c).observations n) (decodeTest c).rootSide (decodeTest c).edge) :=
    Measurable.ite (measurableSet_crosses_slots ha he true) hv
      (Measurable.ite (measurableSet_crosses_slots ha he false) hv.neg measurable_const)
  change Measurable (fun c : TestCode ↦ voltagePart n b (decodeTest c))
  cases b
  · exact Measurable.ite hp hd.neg.ennreal_ofReal measurable_const
  · exact Measurable.ite hp hd.ennreal_ofReal measurable_const

private theorem measurable_mark_crossingTest (D : Observations 5) (e : NamedEdge 5) (b : Bool) :
    Measurable (fun m : CutMark ↦ crossingTest (fun _ ↦ e) b ⟨D, m.rootSide, m.edge⟩) := by
  simp only [crossingTest_const]
  apply Measurable.ite _ measurable_const measurable_const
  change MeasurableSet {c : Slots Name × NamedEdge 5 | c.2 = e ∧
    crossesInDirection {u | ∃ k, c.1 k = .inr u} e b}
  have he : MeasurableSet {c : Slots Name × NamedEdge 5 | c.2 = e} := by
    simpa only [Function.comp_apply, edgeCoordinates_injective.eq_iff] using
      measurableSet_eq_fun (measurable_edgeCoordinates.comp measurable_snd)
        (measurable_const (a := edgeCoordinates e))
  exact he.inter (measurableSet_crosses_slots measurable_fst measurable_const b)

private theorem hasSum_toReal_total {ι : Type*} {f : ι → ℝ≥0∞} (hf : (∑' e, f e) < ⊤) :
    HasSum (fun e ↦ (f e).toReal) (∑' e, f e).toReal := by
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf.ne)]
  exact ENNReal.hasSum_toReal hf.ne

private theorem ofReal_signed_le_envelope (ω : SpatialSample 5) (n i : ℕ) (b : Bool) :
    ENNReal.ofReal (if b then spineDrop ω n i else -spineDrop ω n i) ≤
      ENNReal.ofReal ((2 / killingFactor n) * killingFactor n ^ graphNorm (spatialSpine 0 ω i)) := by
  apply ENNReal.ofReal_le_ofReal
  have h := abs_le.mp (abs_spineDrop_le ω n i)
  cases b
  · simpa using neg_le_neg h.1
  · exact h.2

private theorem toReal_signed_parts (v : ℝ) :
    (ENNReal.ofReal v).toReal - (ENNReal.ofReal (-v)).toReal = v := by
  rcases le_total 0 v with h | h
  · simp [ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
  · simp [ENNReal.toReal_ofReal (neg_nonneg.mpr h), ENNReal.ofReal_eq_zero.mpr h]

private theorem spineParts_add_one (ω : SpatialSample 5) (n : ℕ) (hf : spineEnvelope n ω < ⊤) :
    (∑' i, ENNReal.ofReal (spineDrop ω n i)) = (∑' i, ENNReal.ofReal (-spineDrop ω n i)) + 1 := by
  have hfin (b : Bool) : (∑' i, ENNReal.ofReal (if b then spineDrop ω n i else -spineDrop ω n i)) < ⊤ :=
    (ENNReal.tsum_le_tsum fun i ↦ ofReal_signed_le_envelope ω n i b).trans_lt hf
  have hpos : (∑' i, ENNReal.ofReal (spineDrop ω n i)) < ⊤ := hfin true
  have hneg : (∑' i, ENNReal.ofReal (-spineDrop ω n i)) < ⊤ := hfin false
  have hsum := ((hasSum_toReal_total hpos).sub (hasSum_toReal_total hneg)).congr_fun
    (fun i ↦ (toReal_signed_parts (spineDrop ω n i)).symm)
  have he := hsum.unique (spineDrop_hasSum ω n hf.ne)
  have htotal := ENNReal.add_lt_top.mpr ⟨hneg, ENNReal.one_lt_top⟩
  have hreal : (∑' i, ENNReal.ofReal (spineDrop ω n i)).toReal =
      ((∑' i, ENNReal.ofReal (-spineDrop ω n i)) + 1).toReal := by
    rw [ENNReal.toReal_add hneg.ne ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith only [he]
  rw [← ENNReal.ofReal_toReal hpos.ne, ← ENNReal.ofReal_toReal htotal.ne, hreal]

private theorem kestenValue_part_le (p : CriticalOffspring) (n : ℕ) (b : Bool) :
    ∀ᵐ ω ∂spatialLaw p 5,
      kestenValue (onObservation Set.univ (voltagePart n b)) ω ≤ spineEnvelope n ω := by
  filter_upwards [finite_bondTerminals_ae p (d := 5) (by decide) 0] with ω hf
  unfold kestenValue
  simp only [dite_eq_left (show FiniteFibers ω from hf)]
  change (∫⁻ z : Draw ω, ∑' i, onObservation Set.univ (voltagePart n b) (spineTestInput ω z i)
    ∂drawLaw ω hf) ≤ _
  rw [← show (∫⁻ _z : Draw ω, spineEnvelope n ω ∂drawLaw ω hf) = spineEnvelope n ω by
    rw [lintegral_const, measure_univ, mul_one]]
  apply lintegral_mono_ae
  filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf, namedSpineEdge_crossing_ae ω hf]
    with z hz hc
  apply ENNReal.tsum_le_tsum
  intro i
  rw [show onObservation Set.univ (voltagePart n b) (spineTestInput ω z i) =
    voltagePart n b (spineTestInput ω z i) by simp [onObservation]]
  rw [voltagePart_spine ω z hz.1 n i (hc i).1 b]
  exact ofReal_signed_le_envelope ω n i b

private theorem kestenValue_parts_add_probability (p : CriticalOffspring) (n : ℕ)
    {s : Set (Observations 5)} (hs : MeasurableSet s) :
    ∀ᵐ ω ∂spatialLaw p 5, kestenValue (onObservation s (voltagePart n true)) ω =
      kestenValue (onObservation s (voltagePart n false)) ω + observationGivenTree ω s := by
  filter_upwards [finite_bondTerminals_ae p (d := 5) (by decide) 0,
    ae_lt_top (measurable_spineEnvelope n) (lintegral_spineEnvelope_lt_top p n).ne] with ω hf henv
  unfold kestenValue observationGivenTree
  simp only [dite_eq_left (show FiniteFibers ω from hf)]
  change (∫⁻ z : Draw ω, ∑' i, onObservation s (voltagePart n true) (spineTestInput ω z i) ∂drawLaw ω hf) =
    (∫⁻ z : Draw ω, ∑' i, onObservation s (voltagePart n false) (spineTestInput ω z i) ∂drawLaw ω hf) +
      ((drawLaw ω hf).map (observed ω)) s
  have hd := measurable_observed ω hs
  have hind : Measurable ((observed ω ⁻¹' s).indicator (1 : Draw ω → ℝ≥0∞)) :=
    measurable_const.indicator hd
  rw [Measure.map_apply (measurable_observed ω) hs, ← lintegral_indicator_one (μ := drawLaw ω hf) hd,
    ← lintegral_add_right _ hind]
  apply lintegral_congr_ae
  filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf, namedSpineEdge_crossing_ae ω hf]
    with z hz hc
  by_cases hin : observed ω z ∈ s
  · have hval (b : Bool) (i : ℕ) : onObservation s (voltagePart n b) (spineTestInput ω z i) =
        ENNReal.ofReal (if b then spineDrop ω n i else -spineDrop ω n i) := by
      rw [onObservation, ite_eq_left (show (spineTestInput ω z i).observations ∈ s from hin),
        voltagePart_spine ω z hz.1 n i (hc i).1]
    have hzmem : z ∈ (observed ω) ⁻¹' s := hin
    simpa only [hval, Bool.false_eq_true, ite_true, ite_false,
      Set.indicator_of_mem hzmem, Pi.one_apply] using spineParts_add_one ω n henv
  · simp [onObservation, spineTestInput, hin]

/-- Under normalization, both complementary draw probabilities have the
correct lower integrals. Their measurable lower representatives must then
add to one almost surely. -/
private theorem aemeasurable_observationEvent {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K)
    {s : Set (Observations 5)} (hs : MeasurableSet s) :
    AEMeasurable (fun ω ↦ observationGivenTree ω s) (spatialLaw p 5) := by
  let μ := spatialLaw p 5
  let f := fun ω ↦ observationGivenTree ω s
  let g := fun ω ↦ observationGivenTree ω sᶜ
  obtain ⟨f', hmf, hle, hf'⟩ := exists_measurable_le_lintegral_eq μ f
  obtain ⟨g', hmg, hle', hg'⟩ := exists_measurable_le_lintegral_eq μ g
  let _ := observation_probability_of_rootNormalized hDis hNorm
  have hfg : (fun ω ↦ f ω + g ω) =ᵐ[μ] fun _ ↦ 1 := by
    filter_upwards [finite_bondTerminals_ae p (d := 5) (by decide) 0] with ω hf
    let _ : IsProbabilityMeasure ((drawLaw ω hf).map (observed ω)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_observed ω).aemeasurable).2 inferInstance
    simpa only [f, g, observationGivenTree, dite_eq_left (show FiniteFibers ω from hf), measure_univ] using
      (measure_add_measure_compl (μ := (drawLaw ω hf).map (observed ω)) hs)
  have hi : (∫⁻ ω, f' ω + g' ω ∂μ) = 1 := by
    rw [lintegral_add_left hmf, ← hf', ← hg']
    change (∫⁻ ω, observationGivenTree ω s ∂spatialLaw p 5) +
      (∫⁻ ω, observationGivenTree ω sᶜ ∂spatialLaw p 5) = 1
    erw [← observation_marginal_of_rootNormalized hDis hNorm hs,
      ← observation_marginal_of_rootNormalized hDis hNorm hs.compl,
      measure_add_measure_compl hs, measure_univ]
  have hsum : (fun ω ↦ f' ω + g' ω) =ᵐ[μ] fun _ ↦ 1 := by
    refine ae_eq_of_ae_le_of_lintegral_le ?_ (by simp [hi]) aemeasurable_const (by simp [hi])
    filter_upwards [hfg] with ω hω
    exact (add_le_add (hle ω) (hle' ω)).trans_eq hω
  refine ⟨f', hmf, ?_⟩
  filter_upwards [hsum, hfg] with ω hsumω hfgω
  have hfinite : g' ω ≠ ⊤ := by
    intro ht
    change f' ω + g' ω = 1 at hsumω
    simp [ht] at hsumω
  apply le_antisymm _ (hle ω)
  have hcmp : f' ω + g' ω ≤ f ω + g' ω := add_le_add_left (hle ω) _
  have hrev : f ω + g' ω ≤ f' ω + g' ω := by
    calc
      _ ≤ f ω + g ω := add_le_add_right (hle' ω) _
      _ = _ := hfgω.trans hsumω.symm
  exact ((ENNReal.add_left_inj hfinite).mp (le_antisymm hrev hcmp)).le

private theorem conditional_voltageParts_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K) (n : ℕ) :
    ∀ᵐ D ∂Q, conditionalCutMean K (voltagePart n true) D =
      conditionalCutMean K (voltagePart n false) D + 1 ∧
      conditionalCutMean K (voltagePart n true) D < ⊤ ∧
      conditionalCutMean K (voltagePart n false) D < ⊤ := by
  let _ := observation_probability_of_rootNormalized hDis hNorm
  have hm (b : Bool) := hDis.measurable_mean _ (measurable_voltagePart n b)
  have hfin (b : Bool) : ∀ᵐ D ∂Q, conditionalCutMean K (voltagePart n b) D < ⊤ := by
    apply ae_lt_top' (hm b)
    apply LT.lt.ne
    erw [← Measure.restrict_univ (μ := Q),
      hDis.setIntegral _ (measurable_voltagePart n b) _ MeasurableSet.univ]
    exact (lintegral_mono_ae (kestenValue_part_le p n b)).trans_lt (lintegral_spineEnvelope_lt_top p n)
  have heq : conditionalCutMean K (voltagePart n true) =ᵐ[Q]
      fun D ↦ conditionalCutMean K (voltagePart n false) D + 1 := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (hm true) ((hm false).add aemeasurable_const)
    intro s hs _
    simp only [Pi.add_apply]
    erw [lintegral_add_right _ measurable_const,
      hDis.setIntegral _ (measurable_voltagePart n true) _ hs,
      hDis.setIntegral _ (measurable_voltagePart n false) _ hs,
      lintegral_congr_ae (kestenValue_parts_add_probability p n hs),
      lintegral_add_right' _ (aemeasurable_observationEvent hDis hNorm hs),
      ← observation_marginal_of_rootNormalized hDis hNorm hs]
    simp
    rfl
  exact heq.and ((hfin true).and (hfin false))

private def candidatePart (D : Observations 5) (n : ℕ) (b : Bool) (e : Candidate D)
    (m : CutMark) : ℝ≥0∞ :=
  let v := drop (observedVoltage D n) (project e)
  let t : TestInput := ⟨D, m.rootSide, m.edge⟩
  ENNReal.ofReal (if b then v else -v) * crossingTest (fun _ ↦ e.val) true t +
    ENNReal.ofReal (if b then -v else v) * crossingTest (fun _ ↦ e.val) false t

private theorem measurable_candidatePart (D : Observations 5) (n : ℕ) (b : Bool) (e : Candidate D) :
    Measurable (candidatePart D n b e) :=
  (measurable_const.mul (measurable_mark_crossingTest D e.val true)).add
    (measurable_const.mul (measurable_mark_crossingTest D e.val false))

private theorem voltagePart_eq_tsum (D : Observations 5) (n : ℕ) (b : Bool) (m : CutMark) :
    voltagePart n b ⟨D, m.rootSide, m.edge⟩ = ∑' e : Candidate D, candidatePart D n b e m := by
  by_cases hc : m.edge ∈ D.pairs
  · let e : Candidate D := ⟨m.edge, hc⟩
    have hzero (v : Candidate D) (hne : v ≠ e) : candidatePart D n b v m = 0 := by
      have hh : m.edge ≠ v.val := fun h ↦ hne (Subtype.ext h.symm)
      simp [candidatePart, crossingTest_const, hh]
    rw [tsum_eq_single e hzero]
    by_cases hf : crossesInDirection m.rootSide m.edge true
    · simp [voltagePart, directedDrop, candidatePart, crossingTest_const, hc, hf,
        crossesInDirection_disjoint hf, e, project]
    · by_cases hr : crossesInDirection m.rootSide m.edge false
      · simp [voltagePart, directedDrop, candidatePart, crossingTest_const, hc, hf, hr, e, project]
      · simp [voltagePart, directedDrop, candidatePart, crossingTest_const, hc, hf, hr, e, project]
  · have hz (e : Candidate D) : m.edge ≠ e.val := fun he ↦ hc (he.symm ▸ e.property)
    simp [voltagePart, candidatePart, crossingTest_const, hc, hz]

private def candidateMean (K : CutIntensity) (D : Observations 5) (n : ℕ) (b : Bool) (e : Candidate D) : ℝ≥0∞ :=
  ∫⁻ m, candidatePart D n b e m ∂K D

private theorem conditionalCutMean_eq_tsum (K : CutIntensity) (D : Observations 5)
    (hcount : D.pairs.Countable) (n : ℕ) (b : Bool) :
    conditionalCutMean K (voltagePart n b) D = ∑' e : Candidate D, candidateMean K D n b e := by
  let _ : Countable (Candidate D) := hcount.to_subtype
  unfold conditionalCutMean candidateMean
  simp_rw [voltagePart_eq_tsum]
  exact lintegral_tsum fun e ↦ (measurable_candidatePart D n b e).aemeasurable

private theorem candidateMean_eq (K : CutIntensity) (D : Observations 5) (n : ℕ) (b : Bool) (e : Candidate D) :
    candidateMean K D n b e =
      ENNReal.ofReal (if b then drop (observedVoltage D n) (project e) else -drop (observedVoltage D n) (project e)) *
        conditionalCutMean K (crossingTest (fun _ ↦ e.val) true) D +
      ENNReal.ofReal (if b then -drop (observedVoltage D n) (project e) else drop (observedVoltage D n) (project e)) *
        conditionalCutMean K (crossingTest (fun _ ↦ e.val) false) D := by
  let v := drop (observedVoltage D n) (project e)
  let a := ENNReal.ofReal (if b then v else -v)
  let c := ENNReal.ofReal (if b then -v else v)
  let f (m : CutMark) := crossingTest (fun _ ↦ e.val) true ⟨D, m.rootSide, m.edge⟩
  let g (m : CutMark) := crossingTest (fun _ ↦ e.val) false ⟨D, m.rootSide, m.edge⟩
  change (∫⁻ m, a * f m + c * g m ∂K D) = a * (∫⁻ m, f m ∂K D) + c * (∫⁻ m, g m ∂K D)
  have ht := measurable_mark_crossingTest D e.val true
  have hf := measurable_mark_crossingTest D e.val false
  have hm : Measurable (fun m ↦ a * f m) := measurable_const.mul ht
  rw [lintegral_add_left hm, lintegral_const_mul a ht, lintegral_const_mul c hf]

/-- Taking the difference of the two conditional means recovers the paper's
signed current against the observed voltage drop (lines 1166–1168). -/
private theorem candidateMean_sub (K : CutIntensity) (D : Observations 5) (n : ℕ) (e : Candidate D) :
    (candidateMean K D n true e).toReal - (candidateMean K D n false e).toReal =
      current K D e * drop (observedVoltage D n) (project e) := by
  let v := drop (observedVoltage D n) (project e)
  let f := conditionalCutMean K (crossingTest (fun _ ↦ e.val) true) D
  let r := conditionalCutMean K (crossingTest (fun _ ↦ e.val) false) D
  rw [candidateMean_eq, candidateMean_eq]
  change (ENNReal.ofReal v * f + ENNReal.ofReal (-v) * r).toReal -
    (ENNReal.ofReal (-v) * f + ENNReal.ofReal v * r).toReal = (f.toReal - r.toReal) * v
  rcases le_total 0 v with hv | hv
  · simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hv), ENNReal.toReal_mul, ENNReal.toReal_ofReal hv]
    ring
  · simp [ENNReal.ofReal_eq_zero.mpr hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (neg_nonneg.mpr hv)]
    ring

private theorem telescope_observed_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K) (n : ℕ) :
    ∀ᵐ D ∂Q, D.pairs.Countable →
      HasSum (fun e : Candidate D ↦ current K D e * drop (observedVoltage D n) (project e)) 1 := by
  filter_upwards [conditional_voltageParts_ae hDis hNorm n] with D hD hc
  obtain ⟨he, hpos, hneg⟩ := hD
  rw [conditionalCutMean_eq_tsum K D hc n true, conditionalCutMean_eq_tsum K D hc n false] at he
  rw [conditionalCutMean_eq_tsum K D hc n true] at hpos
  rw [conditionalCutMean_eq_tsum K D hc n false] at hneg
  have hs := ((hasSum_toReal_total hpos).sub (hasSum_toReal_total hneg)).congr_fun
    (fun e ↦ (candidateMean_sub K D n e).symm)
  rw [he, ENNReal.toReal_add hneg.ne ENNReal.one_ne_top, ENNReal.toReal_one, add_sub_cancel_left] at hs
  exact hs

/-- Lemma 4.4 with the normalized conditional cut intensity of §3.4
(`critical_brw.tex`, lines 723–727 and 1166–1168). -/
theorem telescopeEstimate_proved (p : CriticalOffspring) (K : CutIntensity) {Q : Measure (Observations 5)}
    (hDis : Cut.RepresentsCutIntensity p Q K) (hNorm : Cut.RootNormalized Q K) : TelescopeEstimate p K := by
  have ht := Cut.transfer_cut_observation_ae hDis (ae_all_iff.2 (telescope_observed_ae hDis hNorm))
  filter_upwards [ht] with ω hω hf
  obtain ⟨hf', hz⟩ := hω
  filter_upwards [hz] with z hz n
  have hc : (observed ω z).pairs.Countable :=
    (Set.to_countable (drawPairs z.2)).image (namedPair (SiteMap ω) z.1)
  rw [← observedVoltage_eq ω z n]
  exact hz n hc

end ObservableVoltage

/-- The pathwise telescope over all named candidates, before conditioning
on the observations (paper lines 1146–1165). -/
theorem telescope_signedSpine_ae (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, ∀ hf : FiniteFibers ω, ∀ᵐ z ∂drawLaw ω hf,
      Telescope (observed ω z) (fun e ↦ Cut.signedSpineTraversal ω z.1 e.val) (traceKilledVoltage 0 ω) := by
  have hfin (n : ℕ) := ae_lt_top (measurable_spineEnvelope n) (lintegral_spineEnvelope_lt_top p n).ne
  filter_upwards [ae_all_iff.2 hfin] with ω hw hf
  filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf, Cut.namedSpineEdge_crossing_ae ω hf]
    with z hz hc n
  exact spine_hasSum_candidates ω z hz.1 (fun i ↦ (hc i).1) n (hw n).ne

end BRW.Five

#print axioms BRW.Five.not_telescopeEstimate_zero
#print axioms BRW.Five.telescope_signedSpine_ae
#print axioms BRW.Five.telescopeEstimate_proved

/-! ## Lemma 4.4 for a fixed positive real killing rate

The geometric event only concerns the spatial spine. We keep the rate outside
both almost-everywhere quantifiers when conditioning on the observation.
-/

namespace BRW.Five

open Cut

/-- The whole terminal list detects trace bonds, including bonds at leaves. -/
theorem terminal_bond_iff (ω : SpatialSample 5) (z : Draw ω) (x y : Site 5) :
    (∃ t ∈ (observed ω z).terminals, t.bond = s(x, y)) ↔
      (ambientTrace (TreeSet ω) (SiteMap ω)).Adj x y :=
  observedBond_iff ω z x y

private theorem envelope_index {η : ℝ} (hη : 0 < η) : ∃ n, killingRate n ≤ η := by
  have h : Tendsto killingRate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact (h.eventually (ge_mem_nhds hη)).exists

private theorem survival_antitone {δ η : ℝ} (hδ : 0 < δ) (hδη : δ ≤ η) :
    10 / (10 + η) ≤ 10 / (10 + δ) :=
  div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

private theorem survival_lt_one {η : ℝ} (hη : 0 < η) : 10 / (10 + η) < 1 :=
  (div_lt_one (by positivity)).2 (by linarith)

/-- A single event and, for each exponent m, a single time cutoff work
simultaneously for all positive rates. The prefactor is one. -/
theorem spineVoltageAt_uniform_bound (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, ∀ m : ℕ, ∀ᶠ N in atTop, ∀ (η : ℝ) (hη : 0 < η),
      |traceVoltageAt 0 ω η hη (spatialSpine 0 ω N)| ≤ (10 / (10 + η)) ^ m := by
  filter_upwards [ae_lt_top (measurable_spineEnvelope 0) (lintegral_spineEnvelope_lt_top p 0).ne]
    with ω hω m
  filter_upwards [(spatialSpine_escapes ω 0 hω.ne).eventually (eventually_ge_atTop m)]
    with N hN η hη
  rw [abs_of_nonneg (traceVoltageAt_mem_Icc 0 ω η hη _).1]
  exact (traceVoltageAt_le_pow ω η hη _).trans
    (pow_right_anti₀ (by positivity) (survival_lt_one hη).le hN)

/-- For every positive lower bound δ the cutoff for a given error is uniform
for η ≥ δ. The exponential decay factor depends on δ. -/
theorem spineVoltageAt_uniform (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N in atTop, ∀ (η : ℝ) (hη : 0 < η), δ ≤ η →
        |traceVoltageAt 0 ω η hη (spatialSpine 0 ω N)| < ε := by
  filter_upwards [spineVoltageAt_uniform_bound p] with ω hω δ hδ ε hε
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (survival_lt_one hδ)
  obtain ⟨m, hm⟩ := (h.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hω m] with N hN η hη hδη
  exact lt_of_le_of_lt ((hN η hη).trans
    (pow_le_pow_left₀ (by positivity) (survival_antitone hδ hδη) m)) hm

/-- One escape event, obtained at rate 1, suffices for all positive rates. -/
theorem spineVoltageAt_tendsto_allRates (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, ∀ (η : ℝ) (hη : 0 < η),
      Tendsto (fun N ↦ traceVoltageAt 0 ω η hη (spatialSpine 0 ω N)) atTop (𝓝 0) := by
  filter_upwards [spineVoltageAt_uniform p] with ω hω η hη
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hω η hη ε hε] with N hN
  simpa only [Real.dist_eq, sub_zero] using hN η hη le_rfl

def spineDropAt (ω : SpatialSample 5) (η : ℝ) (hη : 0 < η) (i : ℕ) : ℝ :=
  traceVoltageAt 0 ω η hη (spatialSpine 0 ω i) -
    traceVoltageAt 0 ω η hη (spatialSpine 0 ω (i + 1))

theorem sum_spineDropAt (ω : SpatialSample 5) (η : ℝ) (hη : 0 < η) (N : ℕ) :
    (∑ i ∈ Finset.range N, spineDropAt ω η hη i) =
      1 - traceVoltageAt 0 ω η hη (spatialSpine 0 ω N) := by
  unfold spineDropAt
  rw [Finset.sum_range_sub' (fun i ↦ traceVoltageAt 0 ω η hη (spatialSpine 0 ω i)),
    show spatialSpine 0 ω 0 = 0 from position_nil _ _, traceVoltageAt_root]

/-- Both endpoint voltages belong to [0, q^(d-1)] with natural subtraction.
This gives the absolute bound with constant one, even at the root. -/
theorem abs_spineDropAt_le_pow (ω : SpatialSample 5) (η : ℝ) (hη : 0 < η) (i : ℕ) :
    |spineDropAt ω η hη i| ≤ (10 / (10 + η)) ^ (graphNorm (spatialSpine 0 ω i) - 1) := by
  let x := spatialSpine 0 ω i
  let y := spatialSpine 0 ω (i + 1)
  have hnorm : graphNorm x ≤ graphNorm y + 1 :=
    graphNorm_le_of_mem_nbrFinset (lattice_neighbor (spine_adj ω i))
  have hu (z : Site 5) (hz : graphNorm x - 1 ≤ graphNorm z) :
      traceVoltageAt 0 ω η hη z ≤ (10 / (10 + η)) ^ (graphNorm x - 1) :=
    (traceVoltageAt_le_pow ω η hη z).trans
      (pow_right_anti₀ (by positivity) (survival_lt_one hη).le hz)
  have hx := hu x (Nat.sub_le _ _)
  have hy := hu y (by omega)
  unfold spineDropAt
  exact abs_le.mpr ⟨by linarith only [hy, (traceVoltageAt_mem_Icc 0 ω η hη x).1],
    by linarith only [hx, (traceVoltageAt_mem_Icc 0 ω η hη y).1]⟩

private theorem abs_spineDropAt_le (ω : SpatialSample 5) {η : ℝ} (hη : 0 < η)
    {n : ℕ} (hn : killingRate n ≤ η) (i : ℕ) :
    |spineDropAt ω η hη i| ≤ (2 / killingFactor n) *
      killingFactor n ^ graphNorm (spatialSpine 0 ω i) := by
  let d := graphNorm (spatialSpine 0 ω i)
  have hr := killingFactor_pos n
  have hpow : |spineDropAt ω η hη i| ≤ killingFactor n ^ (d - 1) :=
    (abs_spineDropAt_le_pow ω η hη i).trans (pow_le_pow_left₀ (by positivity)
      (survival_antitone (killingRate_pos n) hn) _)
  refine hpow.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, ← pow_succ]
  exact (pow_right_anti₀ hr.le (killingFactor_lt_one n).le
    (show d ≤ d - 1 + 1 by omega)).trans (le_mul_of_one_le_left (pow_nonneg hr.le _) (by norm_num))

/-- Integrable absolute domination on every interval bounded away from zero.
The envelope is chosen before the sample and works for every larger rate. -/
theorem spineDropAt_domination (p : CriticalOffspring) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : SpatialSample 5 → ℝ≥0∞, Measurable M ∧ (∫⁻ ω, M ω ∂spatialLaw p 5) < ⊤ ∧
      ∀ (ω : SpatialSample 5) (η : ℝ) (hη : 0 < η), δ ≤ η →
        (∑' i, ENNReal.ofReal |spineDropAt ω η hη i|) ≤ M ω := by
  obtain ⟨n, hn⟩ := envelope_index hδ
  exact ⟨spineEnvelope n, measurable_spineEnvelope n, lintegral_spineEnvelope_lt_top p n,
    fun ω _ hη hδη ↦ ENNReal.tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal
      (abs_spineDropAt_le ω hη (hn.trans hδη) i)⟩

theorem spineDropAt_hasSum (p : CriticalOffspring) (η : ℝ) (hη : 0 < η) :
    ∀ᵐ ω ∂spatialLaw p 5, HasSum (spineDropAt ω η hη) 1 := by
  obtain ⟨n, hn⟩ := envelope_index hη
  filter_upwards [ae_lt_top (measurable_spineEnvelope n) (lintegral_spineEnvelope_lt_top p n).ne,
    spineVoltageAt_tendsto_allRates p] with ω hω hboundary
  have ha : Summable (fun i ↦ |spineDropAt ω η hη i|) :=
    (summable_spineEnvelope ω n hω.ne).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (abs_spineDropAt_le ω hη hn)
  have hlim : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, spineDropAt ω η hη i) atTop (𝓝 1) := by
    simp_rw [sum_spineDropAt]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hboundary η hη)
  have hs := ha.of_abs.hasSum
  exact (tendsto_nhds_unique hs.tendsto_sum_nat hlim) ▸ hs

section AtRateObservation

attribute [local instance] telescopeStarTerminal telescopeTerminalMeasurable telescopeProductMeasurableEq
  telescopeSiteMeasurableEq

/-- The sign depends only on the orientation of the two terminals. -/
private theorem directedDrop_on_spine (ω : SpatialSample 5) (z : Draw ω)
    (hi : Function.Injective z.1) (h : Site 5 → ℝ) (i : ℕ) :
    directedDrop h (kestenRootSide ω.1 z.1 i) (namedSpineEdge ω z.1 i) =
      h (spatialSpine 0 ω i) - h (spatialSpine 0 ω (i+1)) := by
  let S := SiteMap ω
  let A := kestenRootSide ω.1 z.1 i
  let p := namedTerminal S z.1 (spineParentTerminal ω.1 i)
  let c := namedTerminal S z.1 (spineChildTerminal ω.1 i)
  have hp : p.carrier ∈ A := (mem_kestenRootSide_iff ω.1 z.1 hi i _).2 (spineParent_mem_rootSideStars _ _)
  have hc : c.carrier ∉ A := fun h ↦ spineChild_notMem_rootSideStars _ _
    ((mem_kestenRootSide_iff ω.1 z.1 hi i _).1 h)
  have hps : p.site = spatialSpine 0 ω i := by simp [p, S, namedTerminal, Terminal.site, spatialSpine]
  have hcs : c.site = spatialSpine 0 ω (i+1) := by simp [c, S, namedTerminal, Terminal.site, spatialSpine]
  have hne : p.site ≠ c.site := by
    rw [hps, hcs]
    exact (spine_adj ω i).ne
  have hop := (spineTerminals_truePair ω.1 i).opposite S
  have hpc : p.bond = s(p.site, c.site) := congrArg (fun x ↦ s(p.site, x)) hop.2.2
  have hcb : c.bond = p.bond := by
    rw [namedTerminal_bond, namedTerminal_bond]
    exact (hop.bond_eq S).symm
  have hends := Sym2.eq_iff.mp ((bondEnds_mk p.bond).trans hpc)
  change directedDrop _ A (if p.site = (bondEnds p.bond).1 then (p,c) else (c,p)) = _
  rcases hends with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [ite_eq_left hl.symm]
    simp [directedDrop, crossesInDirection, hp, hc, drop, hl, hr, hps, hcs]
  · rw [ite_eq_right (fun h ↦ hne (h.trans hl))]
    simp [directedDrop, crossesInDirection, hp, hc, drop, hcb, hl, hr, hps, hcs]

private theorem signedDropAt_on_spine (ω : SpatialSample 5) (z : Draw ω)
    (hi : Function.Injective z.1) (η : ℝ) (hη : 0 < η) (i : ℕ) :
    signedSpineTraversal ω z.1 (namedSpineEdge ω z.1 i) *
      drop (traceVoltageAt 0 ω η hη) (namedSpineEdge ω z.1 i).1.bond = spineDropAt ω η hη i := by
  let e := namedSpineEdge ω z.1 i
  have hone (b : Bool) : (∑' j, crossingTest (fun _ ↦ e) b (spineTestInput ω z j)) =
      crossingTest (fun _ ↦ e) b (spineTestInput ω z i) := by
    apply tsum_eq_single i
    intro j hj
    rw [crossingTest_const, ite_eq_right]
    exact fun h ↦ hj (namedSpineEdge_injective ω z.1 hi h.1)
  rw [signedSpineTraversal_eq_counts ω z.1 hi (observed ω z)]
  change ((∑' j, crossingTest (fun _ ↦ e) true (spineTestInput ω z j)).toReal -
    (∑' j, crossingTest (fun _ ↦ e) false (spineTestInput ω z j)).toReal) * _ = _
  rw [hone true, hone false, spineDropAt, ← directedDrop_on_spine ω z hi (traceVoltageAt 0 ω η hη) i]
  simp only [crossingTest_const, spineTestInput, e, eq_self, true_and, directedDrop]
  by_cases h : crossesInDirection (kestenRootSide ω.1 z.1 i) (namedSpineEdge ω z.1 i) true
  · simp [h, crossesInDirection_disjoint h]
  · by_cases h' : crossesInDirection (kestenRootSide ω.1 z.1 i) (namedSpineEdge ω z.1 i) false <;>
      simp [h, h']

/-- The pathwise identity before conditioning, indexed by named candidates.
Injective terminal names prevent counting a spine edge twice. -/
theorem telescope_signedSpine_at_rate (p : CriticalOffspring) (η : ℝ) (hη : 0 < η) :
    ∀ᵐ ω ∂spatialLaw p 5, ∀ hf : FiniteFibers ω, ∀ᵐ z ∂drawLaw ω hf,
      HasSum (fun e : Candidate (observed ω z) ↦
        signedSpineTraversal ω z.1 e.val * drop (traceVoltageAt 0 ω η hη) (project e)) 1 := by
  filter_upwards [spineDropAt_hasSum p η hη] with ω hs hf
  filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf, namedSpineEdge_crossing_ae ω hf]
    with z hz hcross
  have hi := hz.1
  have hc (i : ℕ) : namedSpineEdge ω z.1 i ∈ (observed ω z).pairs := (hcross i).1
  let edge (i : ℕ) : Candidate (observed ω z) := ⟨namedSpineEdge ω z.1 i, hc i⟩
  have hinj : Function.Injective edge := fun _ _ h ↦ namedSpineEdge_injective ω z.1 hi
    (congrArg Subtype.val h)
  have hsum := (hasSum_extend_zero hinj).2 hs
  refine hsum.congr_fun fun e ↦ ?_
  by_cases he : ∃ i, edge i = e
  · obtain ⟨i, rfl⟩ := he
    rw [hinj.extend_apply]
    exact signedDropAt_on_spine ω z hi η hη i
  · rw [Function.extend_apply' _ _ _ he]
    have hnone (b : Bool) : ¬∃ i, traversalAt ω z.1 i e.val b :=
      fun ⟨i, h⟩ ↦ he ⟨i, Subtype.ext h.1⟩
    simp [signedSpineTraversal, hnone]

/-- The two nonnegative tests for the signed voltage drop on an observed
candidate. The Boolean true selects the positive part. -/
def voltagePartAt (η : ℝ) (hη : 0 < η) (b : Bool) (t : TestInput) : ℝ≥0∞ :=
  if t.edge ∈ t.observations.pairs then
    let h := observedVoltageAt 0 (observedBond t.observations) η hη
    let v := directedDrop h t.rootSide t.edge
    ENNReal.ofReal (if b then v else -v)
  else 0

private theorem measurable_voltagePartAt (η : ℝ) (hη : 0 < η) (b : Bool) :
    measurableTest (voltagePartAt η hη b) := by
  have he : Measurable (fun c : TestCode ↦ c.2.2.2.2.2) := by fun_prop
  have ha : Measurable (fun c : TestCode ↦ c.2.2.2.2.1) := by fun_prop
  have hp : MeasurableSet {c : TestCode | (decodeTest c).edge ∈ (decodeTest c).observations.pairs} := by
    change MeasurableSet {c : TestCode | ∃ k, c.2.2.2.1 k = .inr c.2.2.2.2.2}
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    have hev : Measurable (fun c : TestCode ↦ c.2.2.2.1 k) := by fun_prop
    exact measurableSet_slot_eq hev he measurable_edgeCoordinates edgeCoordinates_injective
      (edgeCoordinates (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩))
  have hend (g : Site 5 × Site 5 → Site 5) :
      Measurable (fun c : TestCode ↦ g (bondEnds (decodeTest c).edge.1.bond)) :=
    (measurable_of_countable (fun xy : Site 5 × Site 5 ↦ g (bondEnds s(xy.1, xy.2)))).comp
      (measurable_terminalSites.comp (measurable_fst.comp he))
  have hm {x : TestCode → Site 5} (hx : Measurable x) :
      Measurable (fun c ↦ observedVoltageAt 0 (observedBond (decodeTest c).observations) η hη (x c)) :=
    measurable_observedVoltageAt 0 (B := fun c ↦ observedBond (decodeTest c).observations)
      measurableSet_observedBond_code η hη hx
  have hv : Measurable (fun c : TestCode ↦
      drop (observedVoltageAt 0 (observedBond (decodeTest c).observations) η hη) (decodeTest c).edge.1.bond) :=
    (hm (hend Prod.fst)).sub (hm (hend Prod.snd))
  have hd : Measurable (fun c : TestCode ↦ directedDrop
      (observedVoltageAt 0 (observedBond (decodeTest c).observations) η hη)
      (decodeTest c).rootSide (decodeTest c).edge) :=
    Measurable.ite (measurableSet_crosses_slots ha he true) hv
      (Measurable.ite (measurableSet_crosses_slots ha he false) hv.neg measurable_const)
  change Measurable (fun c : TestCode ↦ voltagePartAt η hη b (decodeTest c))
  cases b
  · exact Measurable.ite hp hd.neg.ennreal_ofReal measurable_const
  · exact Measurable.ite hp hd.ennreal_ofReal measurable_const

private theorem kestenValue_voltagePartAt (ω : SpatialSample 5) (hf : FiniteFibers ω)
    (η : ℝ) (hη : 0 < η) (b : Bool) {s : Set (Observations 5)} (hs : MeasurableSet s) :
    kestenValue (onObservation s (voltagePartAt η hη b)) ω =
      (∑' i, ENNReal.ofReal (if b then spineDropAt ω η hη i else -spineDropAt ω η hη i)) *
        observationGivenTree ω s := by
  unfold kestenValue observationGivenTree
  simp only [dite_eq_left (show FiniteFibers ω from hf)]
  change (∫⁻ z : Draw ω, ∑' i, onObservation s (voltagePartAt η hη b) (spineTestInput ω z i)
    ∂drawLaw ω hf) = _ * ((drawLaw ω hf).map (observed ω)) s
  rw [Measure.map_apply (measurable_observed ω) hs,
    ← lintegral_indicator_const (μ := drawLaw ω hf) (measurable_observed ω hs)]
  apply lintegral_congr_ae
  filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf, namedSpineEdge_crossing_ae ω hf]
    with z hz hc
  by_cases hin : observed ω z ∈ s
  · rw [Set.indicator_of_mem (show z ∈ observed ω ⁻¹' s from hin)]
    have hv := observedVoltageAt_eq 0 ω (B := observedBond (observed ω z))
      (terminal_bond_iff ω z) η hη
    apply tsum_congr
    intro i
    have hc' : namedSpineEdge ω z.1 i ∈ (observed ω z).pairs := (hc i).1
    simp only [onObservation, spineTestInput, ite_eq_left hin, voltagePartAt, ite_eq_left hc',
      hv, directedDrop_on_spine ω z hz.1, spineDropAt]
  · rw [Set.indicator_of_notMem (show z ∉ observed ω ⁻¹' s from hin)]
    simp [onObservation, spineTestInput, hin]

/-- Each part has finite integral under the observation law, even before
using root normalization to identify the difference of the two means. -/
theorem lintegral_voltagePartAt_lt_top {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (η : ℝ) (hη : 0 < η) (b : Bool) :
    (∫⁻ D, conditionalCutMean K (voltagePartAt η hη b) D ∂Q) < ⊤ := by
  obtain ⟨M, _, hfin, hM⟩ := spineDropAt_domination p η hη
  erw [← Measure.restrict_univ (μ := Q),
    hDis.setIntegral _ (measurable_voltagePartAt η hη b) _ MeasurableSet.univ]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [finite_bondTerminals_ae p (d := 5) (by decide) 0] with ω hf
  erw [kestenValue_voltagePartAt ω hf η hη b MeasurableSet.univ, observationGivenTree,
    dite_eq_left (show FiniteFibers ω from hf), Measure.map_apply (measurable_observed ω)
      MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
  refine (ENNReal.tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal ?_).trans (hM ω η hη le_rfl)
  cases b
  · exact neg_le_abs _
  · exact le_abs_self _

theorem integrable_conditional_voltagePartAt {p : CriticalOffspring}
    {Q : Measure (Observations 5)} {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K)
    (η : ℝ) (hη : 0 < η) (b : Bool) :
    Integrable (fun D ↦ (conditionalCutMean K (voltagePartAt η hη b) D).toReal) Q :=
  integrable_toReal_of_lintegral_ne_top (hDis.measurable_mean _ (measurable_voltagePartAt η hη b))
    (lintegral_voltagePartAt_lt_top hDis η hη b).ne

private theorem parts_of_hasSum_one {f : ℕ → ℝ} (hf : HasSum f 1) :
    (∑' i, ENNReal.ofReal (f i)) = (∑' i, ENNReal.ofReal (-f i)) + 1 := by
  have hp := hf.summable.tsum_ofReal_lt_top
  have hn : (∑' i, ENNReal.ofReal (-f i)) < ⊤ := hf.summable.neg.tsum_ofReal_lt_top
  have hs := ((hasSum_toReal_total hp).sub (hasSum_toReal_total hn)).congr_fun
    (fun i ↦ (toReal_signed_parts (f i)).symm)
  have he : (∑' i, ENNReal.ofReal (f i)).toReal =
      ((∑' i, ENNReal.ofReal (-f i)) + 1).toReal := by
    rw [ENNReal.toReal_add hn.ne ENNReal.one_ne_top, ENNReal.toReal_one]
    exact sub_eq_iff_eq_add'.mp (hs.unique hf)
  have ht := ENNReal.add_lt_top.mpr ⟨hn, ENNReal.one_lt_top⟩
  rw [← ENNReal.ofReal_toReal hp.ne, ← ENNReal.ofReal_toReal ht.ne, he]

/-- Conditional positive and negative parts for this fixed rate.
Equality on every measurable observation event identifies their difference. -/
theorem conditional_voltageParts_at_rate {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K)
    (η : ℝ) (hη : 0 < η) :
    ∀ᵐ D ∂Q, conditionalCutMean K (voltagePartAt η hη true) D =
      conditionalCutMean K (voltagePartAt η hη false) D + 1 ∧
      conditionalCutMean K (voltagePartAt η hη true) D < ⊤ ∧
      conditionalCutMean K (voltagePartAt η hη false) D < ⊤ := by
  let _ := observation_probability_of_rootNormalized hDis hNorm
  have hm (b : Bool) := hDis.measurable_mean _ (measurable_voltagePartAt η hη b)
  have hfin (b : Bool) := ae_lt_top' (hm b) (lintegral_voltagePartAt_lt_top hDis η hη b).ne
  refine Filter.Eventually.and ?_ ((hfin true).and (hfin false))
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (hm true) ((hm false).add aemeasurable_const)
  intro s hs _
  have he : ∀ᵐ ω ∂spatialLaw p 5, kestenValue (onObservation s (voltagePartAt η hη true)) ω =
      kestenValue (onObservation s (voltagePartAt η hη false)) ω + observationGivenTree ω s := by
    filter_upwards [finite_bondTerminals_ae p (d := 5) (by decide) 0, spineDropAt_hasSum p η hη]
      with ω hf hω
    rw [kestenValue_voltagePartAt ω hf η hη true hs, kestenValue_voltagePartAt ω hf η hη false hs]
    simp only [Bool.false_eq_true, ite_true, ite_false, parts_of_hasSum_one hω, add_mul, one_mul]
  simp only [Pi.add_apply]
  erw [lintegral_add_right _ measurable_const,
    hDis.setIntegral _ (measurable_voltagePartAt η hη true) _ hs,
    hDis.setIntegral _ (measurable_voltagePartAt η hη false) _ hs, lintegral_congr_ae he,
    lintegral_add_right' _ (aemeasurable_observationEvent hDis hNorm hs),
    ← observation_marginal_of_rootNormalized hDis hNorm hs]
  simp
  rfl

end AtRateObservation

/-- Allocate a signed drop v to the two directions through the marked edge. -/
private def crossingPart (D : Observations 5) (e : Candidate D) (v : ℝ) (m : CutMark) : ℝ≥0∞ :=
  let t : TestInput := ⟨D, m.rootSide, m.edge⟩
  ENNReal.ofReal v * crossingTest (fun _ ↦ e.val) true t +
    ENNReal.ofReal (-v) * crossingTest (fun _ ↦ e.val) false t

private def crossingPartMean (K : CutIntensity) (D : Observations 5) (e : Candidate D)
    (v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal v * conditionalCutMean K (crossingTest (fun _ ↦ e.val) true) D +
    ENNReal.ofReal (-v) * conditionalCutMean K (crossingTest (fun _ ↦ e.val) false) D

private theorem crossingPartMean_sub (K : CutIntensity) (D : Observations 5) (e : Candidate D)
    (v : ℝ) :
    (crossingPartMean K D e v).toReal - (crossingPartMean K D e (-v)).toReal =
      current K D e * v := by
  unfold crossingPartMean current spineCurrent
  rw [neg_neg]
  rcases le_total 0 v with hv | hv
  · simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hv), ENNReal.toReal_mul, ENNReal.toReal_ofReal hv]
    ring
  · simp [ENNReal.ofReal_eq_zero.mpr hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (neg_nonneg.mpr hv)]
    ring

/-- Every mark contributes to at most one candidate. Countability is only
needed when passing the nonnegative sum through the conditional integral. -/
private theorem voltagePartAt_decompose (K : CutIntensity) (D : Observations 5)
    (hc : D.pairs.Countable) (η : ℝ) (hη : 0 < η) (b : Bool) :
    Measurable (fun m : CutMark ↦ voltagePartAt η hη b ⟨D, m.rootSide, m.edge⟩) ∧
    conditionalCutMean K (voltagePartAt η hη b) D =
      ∑' e : Candidate D, crossingPartMean K D e
        (let v := drop (observedVoltageAt 0 (observedBond D) η hη) (project e)
         if b then v else -v) := by
  let _ : Countable (Candidate D) := hc.to_subtype
  let d (e : Candidate D) := drop (observedVoltageAt 0 (observedBond D) η hη) (project e)
  let v (e : Candidate D) := if b then d e else -d e
  have hm (e : Candidate D) : Measurable (crossingPart D e (v e)) :=
    (measurable_const.mul (measurable_mark_crossingTest D e.val true)).add
      (measurable_const.mul (measurable_mark_crossingTest D e.val false))
  have hparts (m : CutMark) : voltagePartAt η hη b ⟨D, m.rootSide, m.edge⟩ =
      ∑' e : Candidate D, crossingPart D e (v e) m := by
    by_cases h : m.edge ∈ D.pairs
    · let e : Candidate D := ⟨m.edge, h⟩
      have hz (a : Candidate D) (hne : a ≠ e) : crossingPart D a (v a) m = 0 := by
        have hne' : m.edge ≠ a.val := fun ha ↦ hne (Subtype.ext ha.symm)
        simp [crossingPart, crossingTest_const, hne']
      rw [tsum_eq_single e hz]
      by_cases hf : crossesInDirection m.rootSide m.edge true
      · simp [voltagePartAt, directedDrop, crossingPart, crossingTest_const, h, hf,
          crossesInDirection_disjoint hf, v, d, e, project]
      · by_cases hr : crossesInDirection m.rootSide m.edge false <;> cases b <;>
          simp [voltagePartAt, directedDrop, crossingPart, crossingTest_const, h, hf, hr, v, d, e, project]
    · have hz (e : Candidate D) : m.edge ≠ e.val := fun he ↦ h (he.symm ▸ e.property)
      simp [voltagePartAt, crossingPart, crossingTest_const, h, hz]
  unfold conditionalCutMean
  simp_rw [hparts]
  refine ⟨Measurable.tsum hm, ?_⟩
  rw [lintegral_tsum (fun e ↦ (hm e).aemeasurable)]
  apply tsum_congr
  intro e
  have ht := measurable_mark_crossingTest D e.val true
  have hf := measurable_mark_crossingTest D e.val false
  have hmul : Measurable (fun m : CutMark ↦ ENNReal.ofReal (v e) *
      crossingTest (fun _ ↦ e.val) true ⟨D, m.rootSide, m.edge⟩) := measurable_const.mul ht
  change (∫⁻ m, crossingPart D e (v e) m ∂K D) = crossingPartMean K D e (v e)
  simp only [crossingPart, crossingPartMean, conditionalCutMean]
  rw [lintegral_add_left hmul, lintegral_const_mul _ ht, lintegral_const_mul _ hf]

/-- Both parts are integrable against the actual conditional cut measure.
Only after obtaining finite totals do we subtract the two real series. -/
theorem telescope_at_rate_with_parts (p : CriticalOffspring) (K : CutIntensity)
    {Q : Measure (Observations 5)} (hDis : Cut.RepresentsCutIntensity p Q K)
    (hNorm : Cut.RootNormalized Q K) (η : ℝ) (hη : 0 < η) :
    AlmostEveryDraw p (fun ω D ↦
      (∀ b : Bool, Integrable (fun m : CutMark ↦
        (voltagePartAt η hη b ⟨D, m.rootSide, m.edge⟩).toReal) (K D)) ∧
      HasSum (fun e : Candidate D ↦
        current K D e * drop (traceVoltageAt 0 ω η hη) (project e)) 1) := by
  have ht := transfer_cut_observation_ae hDis (conditional_voltageParts_at_rate hDis hNorm η hη)
  filter_upwards [ht] with ω hω hf
  obtain ⟨_, hz⟩ := hω
  filter_upwards [hz] with z hz
  let D := observed ω z
  have hc : D.pairs.Countable :=
    (Set.to_countable (drawPairs z.2)).image (namedPair (SiteMap ω) z.1)
  have hd := voltagePartAt_decompose K D hc η hη
  have he : conditionalCutMean K (voltagePartAt η hη true) D =
      conditionalCutMean K (voltagePartAt η hη false) D + 1 := hz.1
  have hfin (b : Bool) : conditionalCutMean K (voltagePartAt η hη b) D < ⊤ := by
    cases b
    · exact hz.2.2
    · exact hz.2.1
  refine ⟨fun b ↦ integrable_toReal_of_lintegral_ne_top (hd b).1.aemeasurable (hfin b).ne, ?_⟩
  have hp := hfin true
  have hn := hfin false
  rw [(hd true).2, (hd false).2] at he
  rw [(hd true).2] at hp
  rw [(hd false).2] at hn
  have hs := ((hasSum_toReal_total hp).sub (hasSum_toReal_total hn)).congr_fun
    (fun e ↦ (crossingPartMean_sub K D e
      (drop (observedVoltageAt 0 (observedBond D) η hη) (project e))).symm)
  rw [he, ENNReal.toReal_add hn.ne ENNReal.one_ne_top, ENNReal.toReal_one, add_sub_cancel_left,
    observedVoltageAt_eq 0 ω (B := observedBond D) (terminal_bond_iff ω z) η hη] at hs
  exact hs

/-- Lemma 4.4, in the paper's orientation h(b⁻) - h(b⁺). -/
theorem telescope_at_rate (p : CriticalOffspring) (K : CutIntensity)
    {Q : Measure (Observations 5)} (hDis : Cut.RepresentsCutIntensity p Q K)
    (hNorm : Cut.RootNormalized Q K) (η : ℝ) (hη : 0 < η) :
    AlmostEveryDraw p (fun ω D ↦ HasSum (fun e : Candidate D ↦
      current K D e * drop (traceVoltageAt 0 ω η hη) (project e)) 1) := by
  filter_upwards [telescope_at_rate_with_parts p K hDis hNorm η hη] with ω hω hf
  exact (hω hf).mono fun _ hz ↦ hz.2

/-- Increments h(b⁺) - h(b⁻) sum to -1. -/
theorem telescope_increment_at_rate (p : CriticalOffspring) (K : CutIntensity)
    {Q : Measure (Observations 5)} (hDis : Cut.RepresentsCutIntensity p Q K)
    (hNorm : Cut.RootNormalized Q K) (η : ℝ) (hη : 0 < η) :
    AlmostEveryDraw p (fun ω D ↦ HasSum (fun e : Candidate D ↦ current K D e *
      (traceVoltageAt 0 ω η hη (bondEnds (project e)).2 -
        traceVoltageAt 0 ω η hη (bondEnds (project e)).1)) (-1)) := by
  filter_upwards [telescope_at_rate p K hDis hNorm η hη] with ω hω hf
  filter_upwards [hω hf] with z hz
  simpa only [drop, ← mul_neg, neg_sub] using hz.neg

theorem telescope_abs_at_rate (p : CriticalOffspring) (K : CutIntensity)
    {Q : Measure (Observations 5)} (hDis : Cut.RepresentsCutIntensity p Q K)
    (hNorm : Cut.RootNormalized Q K) (η : ℝ) (hη : 0 < η) :
    AlmostEveryDraw p (fun ω D ↦ Summable (fun e : Candidate D ↦
      |current K D e * drop (traceVoltageAt 0 ω η hη) (project e)|)) := by
  filter_upwards [telescope_at_rate p K hDis hNorm η hη] with ω hω hf
  exact (hω hf).mono fun _ hz ↦ hz.summable.abs

/-- Specialize before taking the countable intersection, at both levels
of the experiment. This gives the original input of transience_of_weighted. -/
theorem telescopeEstimate_of_at_rate (p : CriticalOffspring) (K : CutIntensity)
    {Q : Measure (Observations 5)} (hDis : Cut.RepresentsCutIntensity p Q K)
    (hNorm : Cut.RootNormalized Q K) : TelescopeEstimate p K := by
  have ht (n : ℕ) := telescope_at_rate p K hDis hNorm (killingRate n) (killingRate_pos n)
  unfold AlmostEveryDraw at ht
  filter_upwards [ae_all_iff.2 ht] with ω hω hf
  filter_upwards [ae_all_iff.2 (fun n ↦ hω n hf)] with z hz n
  simpa only [traceVoltageAt_killingRate] using hz n

end BRW.Five
