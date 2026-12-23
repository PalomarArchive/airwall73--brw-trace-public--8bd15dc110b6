module

public import BRW.TransienceConditional
public import BRW.ProofEmptyBondOccupation
public import BRW.ProofFullCubeGradient
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import BRW.ProofTelescopeEstimate
public import BRW.ProofZhuVisitDeficit

@[expose] public section

/-! Lemmas 4.7–4.9 of the paper, on the spatial Kesten law and its actual
terminal randomizations. -/

noncomputable section
open LatticeProb LatticeProb.Network MeasureTheory Filter
open scoped Classical ENNReal

namespace BRW.Five

private theorem cube_subset {x z : Site 5} {a b : ℝ} (ha : 0 ≤ a)
    (hab : dist z x + a ≤ b) : latticeCube x a ⊆ latticeCube z b := by
  have hb : 0 ≤ b := le_trans (add_nonneg dist_nonneg ha) hab
  intro v hv
  refine (mem_latticeCube_iff_dist_le z v hb).2 ?_
  exact (dist_triangle z x v).trans
    ((add_le_add le_rfl ((mem_latticeCube_iff_dist_le x v ha).1 hv)).trans hab)

private theorem full_mono {ω : SpatialSample 5} {P Q : Finset (Site 5)}
    (h : full ω Q) (hPQ : P ⊆ Q) : full ω P :=
  fun x hx v hv ha ↦ h x (hPQ hx) v (hPQ hv) ha

private theorem visited_ends {ω : SpatialSample 5} {x v : Site 5}
    (h : presentBond 0 ω x v) : x ∈ visitedSites 0 ω ∧ v ∈ visitedSites 0 ω := by
  obtain ⟨_, w, _, hw, hp, hpos⟩ := h
  rcases hpos with ⟨hpx, hwv⟩ | ⟨hpv, hwx⟩
  · exact ⟨⟨w.dropLast, hp, hpx⟩, ⟨w, hw, hwv⟩⟩
  · exact ⟨⟨w, hw, hwx⟩, ⟨w.dropLast, hp, hpv⟩⟩

private theorem localTime_ge_one_of_visited {ω : SpatialSample 5} {v : Site 5}
    (hv : v ∈ visitedSites 0 ω) : 1 ≤ particleLocalTime 0 ω v := by
  obtain ⟨w, hw, he⟩ := hv
  unfold particleLocalTime localTime
  simpa only [ite_eq_left (And.intro hw he)] using
    (ENNReal.le_tsum (f := fun w : List ℕ ↦
      if w ∈ (kestenTree ω.1 : Set (List ℕ)) ∧ position 0 ω.2 w = v then (1 : ℝ≥0∞) else 0) w)

private theorem mem_natCube {x v : Site 5} {u : ℕ} :
    v ∈ latticeCube x (u : ℝ) ↔ ∀ i, x i - (u : ℤ) ≤ v i ∧ v i ≤ x i + (u : ℤ) := by
  simp only [latticeCube, Int.floor_natCast, Finset.mem_Icc, Pi.le_def]
  exact forall_and.symm

private theorem card_natCube (x : Site 5) (u : ℕ) :
    (latticeCube x (u : ℝ)).card = (2 * u + 1) ^ 5 := by
  have hd (i : Fin 5) :
      (x i + (u : ℤ) + 1 - (x i - (u : ℤ))).toNat = 2 * u + 1 := by omega
  simp [latticeCube, Pi.card_Icc, Int.card_Icc, hd]

private theorem localTime_ge_one_of_full {ω : SpatialSample 5} {x v : Site 5} {u : ℕ}
    (hu : 1 ≤ u) (hfull : full ω (latticeCube x (u : ℝ)))
    (hv : v ∈ latticeCube x (u : ℝ)) : 1 ≤ particleLocalTime 0 ω v := by
  have h (i : Fin 5) := mem_natCube.mp hv i
  apply localTime_ge_one_of_visited
  by_cases ht : v 0 < x 0 + (u : ℤ)
  · have hm : v + unit 0 ∈ latticeCube x (u : ℝ) := by
      apply mem_natCube.mpr
      intro i
      obtain rfl | hi := eq_or_ne i 0
      · simp only [Pi.add_apply, unit, Pi.single_eq_same]
        have := h 0
        omega
      · simpa [unit, Pi.single_eq_of_ne hi] using h i
    exact (visited_ends (hfull v hv _ hm ⟨0, Or.inl rfl⟩)).1
  · have hm : v - unit 0 ∈ latticeCube x (u : ℝ) := by
      apply mem_natCube.mpr
      intro i
      obtain rfl | hi := eq_or_ne i 0
      · simp only [Pi.sub_apply, unit, Pi.single_eq_same]
        have := h 0
        omega
      · simpa [unit, Pi.single_eq_of_ne hi] using h i
    exact (visited_ends (hfull v hv _ hm ⟨0, Or.inr (by abel)⟩)).1

private theorem dyadic_rpow (k : ℕ) (a : ℝ) :
    ((2 : ℝ) ^ k) ^ a = ((2 : ℝ) ^ a) ^ k := by
  rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm (k : ℝ),
    Real.rpow_mul_natCast (by norm_num)]

private theorem ae_eventually_notMem_of_geometric {p : CriticalOffspring}
    {A : ℕ → Set (SpatialSample 5)} {C ρ : ℝ} (hρ : ‖ρ‖ < 1)
    (hA : ∀ k, spatialLaw p 5 (A k) ≤ ENNReal.ofReal (C * ρ ^ k)) :
    ∀ᵐ ω ∂spatialLaw p 5, ∀ᶠ k in atTop, ω ∉ A k := by
  apply ae_eventually_notMem
  exact ((ENNReal.tsum_le_tsum hA).trans_lt
    ((summable_geometric_of_norm_lt_one hρ).mul_left C).tsum_ofReal_lt_top).ne

/-- Lemma 4.7. A full cube with integer radius has radius strictly below
the displayed threshold, uniformly over centers in the dyadic shell. -/
theorem fullCubes_small_ae (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, ∀ᶠ k : ℕ in atTop,
      ∀ (x : Site 5) (u : ℕ), dist x 0 < 2 * (2 : ℝ) ^ k →
        full ω (latticeCube x (u : ℝ)) → (u : ℝ) < ((2 : ℝ) ^ k) ^ ((9 : ℝ) / 10) := by
  let V (k : ℕ) (ω : SpatialSample 5) :=
    ∑ v ∈ latticeCube 0 (3 * (2 : ℝ) ^ k), particleLocalTime 0 ω v
  let A (k : ℕ) : Set (SpatialSample 5) :=
    {ω | ENNReal.ofReal (((2 : ℝ) ^ k) ^ ((9 : ℝ) / 2)) ≤ V k ω}
  obtain ⟨C, hC, _, hmean⟩ := (meanOccupation p 5 (by decide)).2.1
  have hA (k : ℕ) : spatialLaw p 5 (A k) ≤
      ENNReal.ofReal ((C * 3^4) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ k) := by
    let r := (2 : ℝ) ^ k
    have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hV : Measurable (V k) :=
      Finset.measurable_sum _ (fun v _ ↦ measurable_particleLocalTime 0 v)
    have hT : 0 < r ^ ((9 : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
    calc
      _ ≤ (∫⁻ ω, V k ω ∂spatialLaw p 5) / ENNReal.ofReal (r ^ ((9 : ℝ) / 2)) :=
        meas_ge_le_lintegral_div hV.aemeasurable (ENNReal.ofReal_pos.mpr hT).ne'
          ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * (3 * r)^4) / ENNReal.ofReal (r ^ ((9 : ℝ) / 2)) := by
        gcongr
        exact hmean 0 0 (3 * r) (by linarith)
      _ = ENNReal.ofReal ((C * 3^4) * r ^ (-(1 : ℝ) / 2)) := by
        rw [← ENNReal.ofReal_div_of_pos hT]
        congr 1
        rw [mul_pow, ← mul_assoc, mul_div_assoc, ← Real.rpow_natCast r 4,
          ← Real.rpow_sub hr0]
        norm_num
      _ = _ := by rw [show r = (2 : ℝ)^k from rfl, dyadic_rpow]
  have hρ : ‖(2 : ℝ) ^ (-(1 : ℝ) / 2)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  filter_upwards [ae_eventually_notMem_of_geometric hρ hA] with ω hω
  filter_upwards [hω] with k hk x u hx hfull
  let r := (2 : ℝ)^k
  let t := r ^ ((9 : ℝ) / 10)
  let m := ⌈t⌉₊
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have ht : 0 < t := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) _
  have hm : 1 ≤ m := Nat.one_le_ceil_iff.mpr ht
  by_contra! hu
  have hmu : m ≤ u := Nat.ceil_le.mpr hu
  have hmr : (m : ℝ) ≤ r := by
    have htr : t ≤ r := Real.rpow_le_self_of_one_le hr (by norm_num)
    apply le_trans (b := (((2 : ℕ)^k : ℕ) : ℝ))
    · exact_mod_cast (Nat.ceil_le.mpr (by simpa [r] using htr) : m ≤ (2 : ℕ)^k)
    · push_cast
      rfl
  have hf : full ω (latticeCube x (m : ℝ)) := full_mono hfull
    (cube_subset (by positivity) (by rw [dist_self, zero_add]; exact_mod_cast hmu))
  have hsub : latticeCube x (m : ℝ) ⊆ latticeCube 0 (3 * r) :=
    cube_subset (by positivity) (by rw [dist_comm 0 x]; linarith)
  apply hk
  change ENNReal.ofReal (r ^ ((9 : ℝ) / 2)) ≤ V k ω
  have hpow : r ^ ((9 : ℝ) / 2) = t ^ 5 := by
    rw [show (9 : ℝ) / 2 = (9 / 10) * (5 : ℕ) by norm_num,
      Real.rpow_mul_natCast (zero_le_one.trans hr)]
  calc
    _ ≤ ENNReal.ofReal (((2 : ℝ) * m + 1) ^ 5) := by
      rw [hpow]
      apply ENNReal.ofReal_le_ofReal
      have htm : t ≤ (m : ℝ) := Nat.le_ceil _
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) m]
    _ = ∑ _v ∈ latticeCube x (m : ℝ), (1 : ℝ≥0∞) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_natCube]
      rw [← ENNReal.ofReal_natCast ((2 * m + 1)^5 : ℕ)]
      push_cast
      rfl
    _ ≤ ∑ v ∈ latticeCube x (m : ℝ), particleLocalTime 0 ω v :=
      Finset.sum_le_sum fun _ hv ↦ localTime_ge_one_of_full hm hf hv
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

def localTimeReal (ω : SpatialSample 5) (x : Site 5) : ℝ :=
  (particleLocalTime 0 ω x).toReal

private def FewTerminals (ω : SpatialSample 5) (r C : ℝ) : Prop :=
  ∀ z ∈ latticeCube 0 (3 * r), ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ 60 * r →
    ¬ full ω (latticeCube z (R : ℝ)) →
      ∑ v ∈ latticeCube z (R : ℝ), localTimeReal ω v ^ 2 ≤ C * (R : ℝ)^6 * (Real.log r)^3

private theorem measure_union_le_card {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Finset ι) (A : ι → Set Ω) {a : ℝ}
    (h : ∀ i ∈ F, μ (A i) ≤ ENNReal.ofReal a) :
    μ (⋃ i ∈ F, A i) ≤ ENNReal.ofReal ((F.card : ℝ) * a) := by
  calc
    _ ≤ ∑ i ∈ F, μ (A i) := measure_biUnion_finset_le F A
    _ ≤ ∑ _i ∈ F, ENNReal.ofReal a := Finset.sum_le_sum h
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) _)]

private theorem log_cube_radius_le {r R : ℝ} (hr : 2 ≤ r) (hR : 1 ≤ R) (hRr : R ≤ 60 * r) :
    Real.log (2 * R) ≤ 8 * Real.log r := by
  have h7 : (2 : ℝ)^7 ≤ r^7 := pow_le_pow_left₀ (by norm_num) hr 7
  have hcompare : 2 * R ≤ r^8 := calc
    _ ≤ 120 * r := by linarith
    _ ≤ r^7 * r := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ = _ := by ring
  calc
    _ ≤ Real.log (r^8) := Real.log_le_log (by positivity) hcompare
    _ = _ := by rw [Real.log_pow]; norm_num

/-- Lemma 4.8. The union is over cube centers, integer radii and the at most
ten outgoing neighbors of each vertex in a cube. -/
private theorem fewTerminals_ae (p : CriticalOffspring) (hEmpty : EmptyBondOccupation p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂spatialLaw p 5, ∀ᶠ k : ℕ in atTop, FewTerminals ω ((2 : ℝ)^k) C := by
  obtain ⟨A, hA, htail⟩ := emptyBondOccupation_unconditional hEmpty
  let C := 7200 * A^2
  let D := (7 : ℝ)^5 * 60 * 121^5 * 10 * A
  let rad (k : ℕ) := (2 : ℝ)^k
  let radii (k : ℕ) := Finset.Icc 1 (60 * (2 : ℕ)^k)
  let Q (z : Site 5) (R : ℕ) := latticeCube z (R : ℝ)
  let adjIn (z : Site 5) (R : ℕ) (x : Site 5) := (lattice 5).neighborFinset x ∩ Q z R
  let bad (k : ℕ) : Set (SpatialSample 5) := if k = 0 then ∅ else
    ⋃ z ∈ latticeCube 0 (3 * rad k), ⋃ R ∈ radii k, ⋃ x ∈ Q z R, ⋃ v ∈ adjIn z R x,
      largeOccupationAtMissingBond A 0 z x v R (30 * Real.log (rad k))
  have hρ : ‖(2 : ℝ) ^ (-(19 : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrad (k : ℕ) (hk : k ≠ 0) : 2 ≤ rad k := by
    simpa only [pow_one, rad] using
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (show 1 ≤ k by omega))
  have htailParam (k : ℕ) (hk : k ≠ 0) : 1 ≤ 30 * Real.log (rad k) := by
    have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) (hrad k hk)
    have hhalf := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
    norm_num at hhalf
    linarith
  have hradii (k R : ℕ) : R ∈ radii k ↔ 1 ≤ R ∧ (R : ℝ) ≤ 60 * rad k := by
    rw [Finset.mem_Icc]
    exact and_congr_right fun _ ↦ by dsimp [rad]; exact_mod_cast Iff.rfl
  have hmeasure (k : ℕ) :
      spatialLaw p 5 (bad k) ≤ ENNReal.ofReal (D * ((2 : ℝ)^ (-(19 : ℝ)))^k) := by
    by_cases hk : k = 0
    · simp [bad, hk]
    rw [show bad k = _ from ite_eq_right hk]
    let r := rad k
    have hr : 2 ≤ r := hrad k hk
    have hr0 : 0 < r := by linarith
    have hdecay : Real.exp (-(30 * Real.log r)) = (r^30)⁻¹ := by
      rw [Real.exp_neg, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log hr0]
    have hcenters : ((latticeCube (0 : Site 5) (3 * r)).card : ℝ) ≤ (7 * r)^5 :=
      (card_latticeCube_le _ (by positivity)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) 5)
    have hcardR : ((radii k).card : ℝ) = 60 * r := by
      simp [radii, Nat.card_Icc, r, rad]
    have hball (z : Site 5) (R : ℕ) (hR : R ∈ radii k) :
        ((Q z R).card : ℝ) ≤ (121 * r)^5 := by
      have hRr := ((hradii k R).mp hR).2
      exact (card_latticeCube_le _ (Nat.cast_nonneg _)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) 5)
    have hdeg (z : Site 5) (R : ℕ) (x : Site 5) : ((adjIn z R x).card : ℝ) ≤ 10 := by
      have hcard := Finset.card_le_card
        (Finset.inter_subset_left (s₁ := (lattice 5).neighborFinset x) (s₂ := Q z R))
      rw [SimpleGraph.card_neighborFinset_eq_degree, Graph.Zd.degree_eq] at hcard
      exact_mod_cast hcard
    calc
      _ ≤ ENNReal.ofReal ((7 * r)^5 * (60 * r * ((121 * r)^5 * (10 * (A * (r^30)⁻¹))))) := by
        refine (measure_union_le_card _ _ _ (fun z _ ↦ ?_)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcenters (by positivity)))
        refine (measure_union_le_card _ _ _ (fun R hR ↦ ?_)).trans (by rw [hcardR])
        refine (measure_union_le_card _ _ _ (fun x hx ↦ ?_)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hball z R hR) (by positivity)))
        refine (measure_union_le_card _ _ _ (fun v hv ↦ ?_)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hdeg z R x) (by positivity)))
        obtain ⟨hRv, hRr⟩ := (hradii k R).mp hR
        obtain ⟨hAdj, hvQ⟩ := Finset.mem_inter.mp hv
        simpa only [hdecay] using htail 0 z x v R (30 * Real.log r) (by exact_mod_cast hRv)
          (htailParam k hk) (((lattice 5).mem_neighborFinset x v).mp hAdj) hx hvQ
      _ = ENNReal.ofReal (D * (r^19)⁻¹) := by
        congr 1
        dsimp only [D]
        field_simp
      _ = _ := by
        rw [← Real.rpow_natCast r 19, ← Real.rpow_neg hr0.le, show r = (2 : ℝ)^k from rfl,
          dyadic_rpow, Nat.cast_ofNat]
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [(meanOccupation p 5 (by decide)).2.2 (0 : Site 5),
    ae_eventually_notMem_of_geometric hρ hmeasure] with ω hfin hgood
  filter_upwards [hgood, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have hk0 : k ≠ 0 := by omega
  let r := rad k
  have hr := hrad k hk0
  have hlog : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  intro z hz R hR hRr hmissing
  have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  obtain ⟨x, hx, v, hv, hadj, hnot⟩ :
      ∃ x ∈ Q z R, ∃ v ∈ Q z R, (lattice 5).Adj x v ∧ ¬ presentBond 0 ω x v := by
    simpa only [full, not_forall, not_imp, exists_prop] using hmissing
  have htailBound : ∑ u ∈ Q z R, particleLocalTime 0 ω u ^ 2 ≤
      ENNReal.ofReal ((A * (R : ℝ)^3 * Real.sqrt (Real.log (2 * (R : ℝ))) *
        (30 * Real.log r))^2) := by
    by_contra! hbad
    apply hk
    rw [show bad k = _ from ite_eq_right hk0]
    exact Set.mem_iUnion₂.mpr ⟨z, hz, Set.mem_iUnion₂.mpr ⟨R, (hradii k R).mpr ⟨hR, hRr⟩,
      Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion₂.mpr ⟨v,
        Finset.mem_inter.mpr ⟨((lattice 5).mem_neighborFinset x v).mpr hadj, hv⟩, hnot, hbad⟩⟩⟩⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htailBound
  rw [ENNReal.toReal_sum (fun v _ ↦ ENNReal.pow_ne_top (hfin v).ne),
    ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
  simp only [ENNReal.toReal_pow] at hreal
  change (∑ v ∈ Q z R, localTimeReal ω v ^ 2) ≤ _ at hreal
  have hlogR : 0 ≤ Real.log (2 * (R : ℝ)) := Real.log_nonneg (by linarith)
  refine hreal.trans ?_
  calc
    _ = (A^2 * (R : ℝ)^6 * (30 * Real.log r)^2) * Real.log (2 * (R : ℝ)) := by
      simp only [mul_pow, ← pow_mul, Real.sq_sqrt hlogR]
      ring
    _ ≤ (A^2 * (R : ℝ)^6 * (30 * Real.log r)^2) * (8 * Real.log r) :=
      mul_le_mul_of_nonneg_left (log_cube_radius_le hr hR' hRr) (by positivity)
    _ = _ := by dsimp only [C]; ring

private theorem projected_present (ω : SpatialSample 5) (z : Draw ω) {b : Bond}
    (hb : b ∈ Set.range (@project (observed ω z))) :
    presentBond 0 ω (bondEnds b).1 (bondEnds b).2 := by
  obtain ⟨e, rfl⟩ := hb
  obtain ⟨q, _, hq⟩ := e.property
  let t := q.1
  have hbond : t.bond (SiteMap ω) = project e := by
    change _ = e.val.1.bond
    rw [← hq]
    exact (namedTerminal_bond _ z.1 t).symm
  have he := t.property.1
  exact (ambientTrace_adj_iff _ _ _).mpr
    ⟨t.val.1, he.1, he.2.1, he.2.2, Sym2.eq_iff.mp (hbond.trans (bondEnds_mk _).symm)⟩

private theorem bondEnds_forward {b : Bond} (h : (lattice 5).Adj (bondEnds b).1 (bondEnds b).2) :
    ∃ i : Fin 5, (bondEnds b).2 = (bondEnds b).1 + unit i := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, hi⟩
  · apply ((not_lt_of_ge (bondEnds_order b)) ?_).elim
    rw [hi]
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · simp [unit, Pi.single_eq_of_ne (ne_of_lt hj)]
    · simp [unit]

private theorem bondEnds_dist_le_one {b : Bond} (h : (lattice 5).Adj (bondEnds b).1 (bondEnds b).2) :
    dist (bondEnds b).1 (bondEnds b).2 ≤ 1 := by
  obtain ⟨i, hi⟩ := bondEnds_forward h
  rw [hi, dist_self_add_right, unit, Pi.norm_single]
  norm_num

private theorem shell_dist_bounds {b : Bond} {k : ℕ} (hk : 1 ≤ k) (hb : shellIndex b = k) :
    (2 : ℝ)^k ≤ dist (bondEnds b).1 0 ∧ dist (bondEnds b).1 0 < 2 * (2 : ℝ)^k := by
  let d := dist (bondEnds b).1 0
  change Nat.log 2 ⌊d⌋₊ = k at hb
  have hfloor : ⌊d⌋₊ ≠ 0 := by
    intro h
    rw [h, Nat.log_zero_right] at hb
    omega
  have hl : (2 : ℕ)^k ≤ ⌊d⌋₊ := Nat.pow_le_of_le_log hfloor hb.ge
  have hu : ⌊d⌋₊ < (2 : ℕ)^(k+1) := Nat.lt_pow_of_log_lt (by decide) (by omega)
  constructor
  · exact (by exact_mod_cast hl : (2 : ℝ)^k ≤ (⌊d⌋₊ : ℝ)).trans (Nat.floor_le dist_nonneg)
  · rw [mul_comm, ← pow_succ]
    exact_mod_cast (Nat.floor_lt' (by positivity : (2 : ℕ)^(k+1) ≠ 0)).mp hu

private theorem terminals_sq_le (ω : SpatialSample 5) (z : Draw ω) (hf : FiniteFibers ω)
    (hfin : ∀ x, particleLocalTime 0 ω x < ∞) (hz : Function.Injective z.1) (b : Bond) :
    terminals (observed ω z) b ^ 2 ≤
      8 * (localTimeReal ω (bondEnds b).1 ^ 2 + localTimeReal ω (bondEnds b).2 ^ 2) := by
  let x := (bondEnds b).1
  let v := (bondEnds b).2
  let N := bondTerminalNumber (TreeSet ω) (SiteMap ω) b
  have hcount : terminals (observed ω z) b = (N : ℝ) := by
    unfold terminals observed observeDraw
    exact_mod_cast observed_terminal_count (SiteMap ω) (root_mem_ordinaryTree _) z.1 hz (drawPairs z.2) b
  have hcast : (N : ℝ≥0∞) = ((bondTerminals (TreeSet ω) (SiteMap ω) b).encard : ℝ≥0∞) := by
    rw [← (hf b).cast_ncard_eq]
    simp [N, bondTerminalNumber]
  have hle : (N : ℝ≥0∞) ≤ 2 * (particleLocalTime 0 ω x + particleLocalTime 0 ω v) := by
    rw [hcast, ← bondEnds_mk b, encard_bondTerminals]
    exact terminalCount_le _ _ _ _
  have htop : 2 * (particleLocalTime 0 ω x + particleLocalTime 0 ω v) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨(hfin x).ne, (hfin v).ne⟩)
  have hN := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (hfin x).ne (hfin v).ne] at hN
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hN
  change (N : ℝ) ≤ 2 * (localTimeReal ω x + localTimeReal ω v) at hN
  rw [hcount]
  calc
    _ ≤ (2 * (localTimeReal ω x + localTimeReal ω v))^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
    _ ≤ _ := by
      change _ ≤ 8 * (localTimeReal ω x ^ 2 + localTimeReal ω v ^ 2)
      nlinarith only [sq_nonneg (localTimeReal ω x - localTimeReal ω v)]

private theorem sum_endpoint_le (F : Finset Bond) (Q : Finset (Site 5)) (l r : Bond → Site 5)
    (hbond : ∀ b, s(l b, r b) = b)
    (hmem : ∀ b ∈ F, l b ∈ Q) (hadj : ∀ b ∈ F, (lattice 5).Adj (l b) (r b))
    (f : Site 5 → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ b ∈ F, f (l b) ≤ 10 * ∑ x ∈ Q, f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := l) hmem (fun b ↦ f (l b)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let U := F.filter (fun b ↦ l b = x)
  have hl (b) (hb : b ∈ U) : l b = x := (Finset.mem_filter.mp hb).2
  have hU : U.image r ⊆ (lattice 5).neighborFinset x := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact ((lattice 5).mem_neighborFinset x _).mpr
      (hl b hb ▸ hadj b (Finset.mem_filter.mp hb).1)
  have hinj : Set.InjOn r U := by
    intro b hb c hc he
    calc
      b = s(l b, r b) := (hbond b).symm
      _ = s(l c, r c) := by rw [hl b hb, hl c hc, he]
      _ = c := hbond c
  have hcard := Finset.card_le_card hU
  rw [Finset.card_image_of_injOn hinj, SimpleGraph.card_neighborFinset_eq_degree,
    Graph.Zd.degree_eq] at hcard
  calc
    ∑ b ∈ U, f (l b) = ∑ _b ∈ U, f x := Finset.sum_congr rfl (fun b hb ↦ by rw [hl b hb])
    _ = (U.card : ℝ) * f x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf x)

private theorem sum_terminals_sq_le (D : Observations 5) (L : Site 5 → ℝ)
    (F : Finset Bond) (Q : Finset (Site 5))
    (hmem : ∀ b ∈ F, (bondEnds b).1 ∈ Q ∧ (bondEnds b).2 ∈ Q)
    (hadj : ∀ b ∈ F, (lattice 5).Adj (bondEnds b).1 (bondEnds b).2)
    (hterm : ∀ b, terminals D b ^ 2 ≤ 8 * (L (bondEnds b).1 ^ 2 + L (bondEnds b).2 ^ 2)) :
    ∑ b ∈ F, terminals D b ^ 2 ≤ 160 * ∑ x ∈ Q, L x ^ 2 := by
  have hl := sum_endpoint_le F Q (fun b ↦ (bondEnds b).1) (fun b ↦ (bondEnds b).2)
    bondEnds_mk (fun b hb ↦ (hmem b hb).1) hadj (fun x ↦ L x ^ 2) (fun _ ↦ sq_nonneg _)
  have hr := sum_endpoint_le F Q (fun b ↦ (bondEnds b).2) (fun b ↦ (bondEnds b).1)
    (fun b ↦ Sym2.eq_swap.trans (bondEnds_mk b)) (fun b hb ↦ (hmem b hb).2)
    (fun b hb ↦ (hadj b hb).symm) (fun x ↦ L x ^ 2) (fun _ ↦ sq_nonneg _)
  calc
    _ ≤ ∑ b ∈ F, 8 * (L (bondEnds b).1 ^ 2 + L (bondEnds b).2 ^ 2) :=
      Finset.sum_le_sum fun b _ ↦ hterm b
    _ ≤ _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; linarith

private theorem mem_sideCube {a x : Site 5} {s m : ℕ} :
    x ∈ sideCube a s m ↔
      ∀ i, a i - (m : ℤ) ≤ x i ∧ x i ≤ a i + (s : ℤ) - 1 + (m : ℤ) := by
  simp only [sideCube, Finset.mem_Icc, Pi.le_def]
  exact forall_and.symm

private theorem sideCube_near {a x y : Site 5} {s m : ℕ}
    (hx : x ∈ sideCube a s 0) (hy : y ∈ sideCube a s m) : dist x y ≤ (s : ℝ) + m := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Int.dist_eq']
  have hxi := mem_sideCube.mp hx i
  have hyi := mem_sideCube.mp hy i
  exact_mod_cast (show |x i - y i| ≤ (s : ℤ) + m from abs_le.mpr ⟨by omega, by omega⟩)

private theorem corner_mem_sideCube (a : Site 5) {s : ℕ} (hs : 1 ≤ s) : a ∈ sideCube a s 0 := by
  apply mem_sideCube.mpr
  intro i
  omega

private def meshIndex (s : ℕ) (x : Site 5) : Site 5 := fun i ↦ x i / (s : ℤ)

private def meshCorner (s : ℕ) (w : Site 5) : Site 5 := fun i ↦ (s : ℤ) * w i

private theorem mem_mesh_sideCube (x : Site 5) {s : ℕ} (hs : 1 ≤ s) :
    x ∈ sideCube (meshCorner s (meshIndex s x)) s 0 := by
  apply mem_sideCube.mpr
  intro i
  have hs' : (0 : ℤ) < s := by omega
  have hlow := Int.ediv_mul_le (x i) hs'.ne'
  have hhigh := (Int.ediv_lt_iff_lt_mul hs').mp (show x i / (s : ℤ) < x i / (s : ℤ) + 1 by omega)
  dsimp [meshCorner, meshIndex]
  rw [add_mul, one_mul, mul_comm (x i / (s : ℤ)) (s : ℤ)] at hhigh
  rw [mul_comm] at hlow
  omega

private theorem mesh_overlap_index {s : ℕ} (hs : 1 ≤ s) {x w : Site 5}
    (hx : x ∈ sideCube (meshCorner s w) s (2 * s)) :
    w ∈ latticeCube (meshIndex s x) (2 : ℝ) := by
  change w ∈ latticeCube (meshIndex s x) ((2 : ℕ) : ℝ)
  apply mem_natCube.mpr
  intro i
  have hs' : (0 : ℤ) < s := by omega
  have ⟨hl, hh⟩ := mem_sideCube.mp hx i
  simp only [meshCorner, Nat.cast_mul, Nat.cast_ofNat] at hl hh
  have h₁ : w i - 2 ≤ x i / (s : ℤ) := (Int.le_ediv_iff_mul_le hs').mpr (by
    rw [show (w i - 2) * (s : ℤ) = (s : ℤ) * w i - 2 * (s : ℤ) by ring]
    exact hl)
  have h₂ : x i / (s : ℤ) < w i + 3 := (Int.ediv_lt_iff_lt_mul hs').mpr (by
    rw [show (w i + 3) * (s : ℤ) = (s : ℤ) * w i + (s : ℤ) + 2 * (s : ℤ) by ring]
    omega)
  dsimp only [meshIndex]
  omega

private def siteEnergy (ω : SpatialSample 5) (n : ℕ) (x : Site 5) : ℝ :=
  if hx : x ∈ visitedSites 0 ω then
    ∑ v ∈ (spatialTrace 0 ω).neighborFinset ⟨x, hx⟩,
      (traceKilledVoltage 0 ω n x - traceKilledVoltage 0 ω n v.val) ^ 2
  else 0

private theorem siteEnergy_nonneg (ω : SpatialSample 5) (n : ℕ) (x : Site 5) :
    0 ≤ siteEnergy ω n x := by
  unfold siteEnergy
  split
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact le_rfl

private theorem boxEnergy_le_siteEnergy (ω : SpatialSample 5) (n : ℕ) (Q : Finset (Site 5))
    (hfull : full ω Q) : latticeBoxEnergy Q (traceKilledVoltage 0 ω n) ≤ ∑ x ∈ Q, siteEnergy ω n x := by
  apply Finset.sum_le_sum
  intro x hx
  let I := Finset.univ.filter (fun i : Fin 5 ↦ x + unit i ∈ Q)
  have hpresent (i) (hi : i ∈ I) : presentBond 0 ω x (x + unit i) :=
    hfull x hx _ (Finset.mem_filter.mp hi).2 ⟨i, Or.inl rfl⟩
  rw [← Finset.sum_filter]
  change (∑ i ∈ I, _) ≤ _
  by_cases hxV : x ∈ visitedSites 0 ω
  · rw [siteEnergy, dite_eq_left hxV]
    let f (i : Fin 5) : visitedSites 0 ω :=
      if hi : i ∈ I then ⟨x + unit i, (visited_ends (hpresent i hi)).2⟩ else ⟨x, hxV⟩
    have hval (i) (hi : i ∈ I) : (f i).val = x + unit i := by simp [f, hi]
    apply Finset.sum_le_sum_of_injOn f
    · intro i hi j hj he
      have heq := (hval i hi).symm.trans ((congrArg Subtype.val he).trans (hval j hj))
      by_contra hij
      have hc := congrFun heq i
      simp [unit, Pi.single_eq_of_ne hij] at hc
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      apply ((spatialTrace 0 ω).mem_neighborFinset _ _).mpr
      change presentBond 0 ω x (f i).val
      rw [hval i hi]
      exact hpresent i hi
    · intro i hi
      rw [hval i hi]
    · exact fun _ _ _ ↦ sq_nonneg _
  · rw [siteEnergy, dite_eq_right hxV]
    refine le_of_eq (Finset.sum_eq_zero fun i hi ↦ ?_)
    exact (hxV (visited_ends (hpresent i hi)).1).elim

private theorem siteEnergy_sum_le (ω : SpatialSample 5) (n : ℕ) (Q : Finset (Site 5)) :
    ∑ x ∈ Q, siteEnergy ω n x ≤ 2 * traceEnergy ω n := by
  let G := spatialTrace 0 ω
  let h := killedVoltage G (traceRoot 0 ω) n
  let S := Q.subtype (· ∈ visitedSites 0 ω)
  have hrow (x : visitedSites 0 ω) :
      (∑ v ∈ G.neighborFinset x, unitCond G x v * (h x - h v)^2) = siteEnergy ω n x.val := by
    rw [siteEnergy, dite_eq_left x.property]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [unitCond, ite_eq_left ((G.mem_neighborFinset x v).mp hv), one_mul,
      traceKilledVoltage_coe, h, G]
  have hrows : energyOn G (unitCond G) S h = ∑ x ∈ S, siteEnergy ω n x.val := by
    rw [energyOn_eq_sum]
    exact Finset.sum_congr rfl (fun x _ ↦ hrow x)
  have hE := energyOn_half_le_killedVoltageEnergy G (traceRoot 0 ω) n S
  change energyOn G (unitCond G) S h / 2 ≤ traceEnergy ω n at hE
  rw [hrows, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter] at hE
  have hrestrict :
      (∑ x ∈ Q, if x ∈ visitedSites 0 ω then siteEnergy ω n x else 0) =
        ∑ x ∈ Q, siteEnergy ω n x := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ visitedSites 0 ω
    · simp [hx]
    · simp [hx, siteEnergy]
  rw [hrestrict] at hE
  linarith only [hE]

/-- The enlarged mesh cubes cover each vertex at most 5^5 times. The
ordered trace energy bounds the sum of all positive-direction box energies. -/
private theorem sum_mesh_energy_le (ω : SpatialSample 5) (n : ℕ) (W : Finset (Site 5))
    {s : ℕ} (hs : 1 ≤ s) (hfull : ∀ w ∈ W, full ω (sideCube (meshCorner s w) s (2*s))) :
    ∑ w ∈ W, latticeBoxEnergy (sideCube (meshCorner s w) s (2*s)) (traceKilledVoltage 0 ω n) ≤
      (2 * 5^5) * traceEnergy ω n := by
  let Q (w : Site 5) := sideCube (meshCorner s w) s (2*s)
  let U := W.biUnion Q
  let e := siteEnergy ω n
  have hcard (x : Site 5) : (W.filter (fun w ↦ x ∈ Q w)).card ≤ 5^5 := by
    have hsub : W.filter (fun w ↦ x ∈ Q w) ⊆ latticeCube (meshIndex s x) ((2 : ℕ) : ℝ) :=
      fun w hw ↦ mesh_overlap_index hs (Finset.mem_filter.mp hw).2
    simpa only [card_natCube] using Finset.card_le_card hsub
  calc
    _ ≤ ∑ w ∈ W, ∑ x ∈ Q w, e x := Finset.sum_le_sum fun w hw ↦
      boxEnergy_le_siteEnergy ω n _ (hfull w hw)
    _ = ∑ w ∈ W, ∑ x ∈ U, if x ∈ Q w then e x else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [← Finset.sum_filter]
      congr 1
      ext x
      rw [Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨Finset.mem_biUnion.mpr ⟨w, hw, hx⟩, hx⟩, And.right⟩
    _ = ∑ x ∈ U, ∑ w ∈ W, if x ∈ Q w then e x else 0 := Finset.sum_comm
    _ ≤ ∑ x ∈ U, (5 : ℝ)^5 * e x := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard x) (siteEnergy_nonneg ω n x)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm (2 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (siteEnergy_sum_le ω n U) (by positivity)

private theorem sum_small_radius_bonds_le (ω : SpatialSample 5) (D : Observations 5) (n : ℕ)
    (F : Finset Bond) {r C : ℝ} (hr : 1 ≤ r) (hC : 0 < C) (hfew : FewTerminals ω r C)
    (hproj : ∀ b ∈ F, b ∈ Set.range (@project D))
    (hcenter : ∀ b ∈ F, dist (bondEnds b).1 0 < 2 * r)
    (hmiss : ∀ b ∈ F, ¬ full ω (latticeCube (bondEnds b).1 16))
    (hadj : ∀ b ∈ F, (lattice 5).Adj (bondEnds b).1 (bondEnds b).2)
    (hterm : ∀ b, terminals D b ^ 2 ≤
      8 * (localTimeReal ω (bondEnds b).1 ^ 2 + localTimeReal ω (bondEnds b).2 ^ 2))
    (hpart : FiniteBondEnergy D (traceKilledVoltage 0 ω) (traceEnergy ω)) :
    ∑ b ∈ F, terminals D b ^ 2 * drop (traceKilledVoltage 0 ω n) b ^ 2 ≤
      (16 * C * 16^6) * (Real.log r)^3 * traceEnergy ω n := by
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have hsingle (b : Bond) (hb : b ∈ F) :
      terminals D b ^ 2 ≤ (16 * C * 16^6) * (Real.log r)^3 := by
    let x := (bondEnds b).1
    let v := (bondEnds b).2
    let Q := latticeCube x 16
    have hx : x ∈ latticeCube 0 (3 * r) :=
      (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by
        rw [dist_comm]
        linarith [hcenter b hb])
    have hxQ : x ∈ Q := (mem_latticeCube_iff_dist_le _ _ (by norm_num)).mpr (by simp)
    have hvQ : v ∈ Q := (mem_latticeCube_iff_dist_le _ _ (by norm_num)).mpr
      ((bondEnds_dist_le_one (hadj b hb)).trans (by norm_num))
    have hocc : ∑ u ∈ Q, localTimeReal ω u ^ 2 ≤ C * 16^6 * (Real.log r)^3 :=
      hfew x hx 16 (by decide) (by norm_num; linarith) (hmiss b hb)
    have hL (v : Site 5) (hv : v ∈ Q) : localTimeReal ω v ^ 2 ≤ C * 16^6 * (Real.log r)^3 :=
      (Finset.single_le_sum (f := fun u ↦ localTimeReal ω u ^ 2)
        (fun _ _ ↦ sq_nonneg _) hv).trans hocc
    exact (hterm b).trans (by linarith [hL x hxQ, hL v hvQ])
  calc
    _ ≤ ∑ b ∈ F, ((16 * C * 16^6) * (Real.log r)^3) * drop (traceKilledVoltage 0 ω n) b ^ 2 :=
      Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right (hsingle b hb) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hpart n F hproj) (by positivity)

/-- At one mesh size, sum the cube bounds using finite fibers of the mesh
index. The ball of radius 33s contains the missing bond and the group's endpoints. -/
private theorem sum_mesh_bonds_le (ω : SpatialSample 5) (D : Observations 5) (n : ℕ)
    (F : Finset Bond) {r C A : ℝ} {s : ℕ} (hs : 1 ≤ s) (hsr : 16 * (s : ℝ) < r)
    (hC : 0 < C) (hA : 0 < A) (hfew : FewTerminals ω r C)
    (hwhere : ∀ b ∈ F, r ≤ dist (bondEnds b).1 0 ∧ dist (bondEnds b).1 0 < 2 * r)
    (hband : ∀ b ∈ F, full ω (latticeCube (bondEnds b).1 ((16 * s : ℕ) : ℝ)) ∧
      ¬ full ω (latticeCube (bondEnds b).1 ((32 * s : ℕ) : ℝ)))
    (hadj : ∀ b ∈ F, (lattice 5).Adj (bondEnds b).1 (bondEnds b).2)
    (hterm : ∀ b, terminals D b ^ 2 ≤
      8 * (localTimeReal ω (bondEnds b).1 ^ 2 + localTimeReal ω (bondEnds b).2 ^ 2))
    (hgrad : FullCubeGradient ω (traceKilledVoltage 0 ω) A) :
    ∑ b ∈ F, terminals D b ^ 2 * drop (traceKilledVoltage 0 ω n) b ^ 2 ≤
      (160 * C * 33^6 * A * (2 * 5^5)) * (s : ℝ) * (Real.log r)^3 * traceEnergy ω n := by
  let w (b : Bond) := meshIndex s (bondEnds b).1
  let W := F.image w
  let box (j : Site 5) := sideCube (meshCorner s j) s (2*s)
  let energy (j : Site 5) := latticeBoxEnergy (box j) (traceKilledVoltage 0 ω n)
  let R := 33 * s
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hr : 1 ≤ r := by linarith
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hRr : (R : ℝ) ≤ 60 * r := by
    dsimp only [R]
    push_cast
    linarith
  have hgeom (j : Site 5) (hj : j ∈ W) :
      (0 : Site 5) ∉ box j ∧ full ω (box j) ∧ meshCorner s j ∈ latticeCube 0 (3 * r) ∧
        ¬ full ω (latticeCube (meshCorner s j) (R : ℝ)) := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    let x := (bondEnds b).1
    let a := meshCorner s (w b)
    have hx : x ∈ sideCube a s 0 := mem_mesh_sideCube _ hs
    have ha := corner_mem_sideCube a hs
    have hax : dist a x ≤ (s : ℝ) := by simpa using sideCube_near ha hx
    have hax' : dist a 0 < 3 * r := by linarith [(hwhere b hb).2, dist_triangle a x 0]
    have hfull : full ω (box (w b)) := by
      refine full_mono (hband b hb).1 (fun v hv ↦ ?_)
      refine (mem_latticeCube_iff_dist_le x v (by positivity)).mpr ?_
      have hd := sideCube_near hx hv
      push_cast at hd ⊢
      linarith
    have hroot : (0 : Site 5) ∉ box (w b) := by
      intro hzero
      have hd := sideCube_near hx hzero
      push_cast at hd
      linarith [(hwhere b hb).1]
    refine ⟨hroot, hfull, (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
      (by rw [dist_comm]; exact hax'.le), ?_⟩
    intro hf
    apply (hband b hb).2
    refine full_mono hf (cube_subset (by positivity) ?_)
    dsimp only [R]
    push_cast
    linarith
  have hgroups (j : Site 5) (hj : j ∈ W) :
      ∑ b ∈ F.filter (fun b ↦ w b = j), terminals D b ^ 2 * drop (traceKilledVoltage 0 ω n) b ^ 2 ≤
        (160 * C * 33^6 * A) * (s : ℝ) * (Real.log r)^3 * energy j := by
    let B := F.filter (fun b ↦ w b = j)
    let a := meshCorner s j
    let Q := latticeCube a (R : ℝ)
    obtain ⟨hroot, hfull, ha, hmiss⟩ := hgeom j hj
    have hbase (b) (hb : b ∈ B) : (bondEnds b).1 ∈ sideCube a s 0 := by
      have hm := mem_mesh_sideCube (bondEnds b).1 hs
      change (bondEnds b).1 ∈ sideCube (meshCorner s (w b)) s 0 at hm
      rwa [(Finset.mem_filter.mp hb).2] at hm
    have hAdj (b) (hb : b ∈ B) := hadj b (Finset.mem_filter.mp hb).1
    have hends (b) (hb : b ∈ B) : (bondEnds b).1 ∈ Q ∧ (bondEnds b).2 ∈ Q := by
      have hd : dist a (bondEnds b).1 ≤ (s : ℝ) := by
        simpa using sideCube_near (corner_mem_sideCube a hs) (hbase b hb)
      have ht := dist_triangle a (bondEnds b).1 (bondEnds b).2
      have hv := bondEnds_dist_le_one (hAdj b hb)
      have hm (v) (h : dist a v ≤ (s : ℝ) + 1) : v ∈ Q := by
        refine (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (h.trans ?_)
        dsimp only [R]
        push_cast
        linarith
      exact ⟨hm _ (by linarith), hm _ (by linarith)⟩
    have hocc := hfew a ha R hR hRr hmiss
    have hsum : ∑ b ∈ B, terminals D b ^ 2 ≤ 160 * (C * (R : ℝ)^6 * (Real.log r)^3) :=
      (sum_terminals_sq_le D (localTimeReal ω) B Q hends hAdj hterm).trans
        (mul_le_mul_of_nonneg_left hocc (by norm_num))
    have hdrop (b) (hb : b ∈ B) :
        drop (traceKilledVoltage 0 ω n) b ^ 2 ≤ A / (s : ℝ)^5 * energy j := by
      obtain ⟨i, hi⟩ := bondEnds_forward (hAdj b hb)
      rw [drop, hi]
      exact hgrad n a s hs hroot hfull _ (hbase b hb) i
    have henergy : 0 ≤ energy j := by
      dsimp only [energy, latticeBoxEnergy]
      exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun i _ ↦ by split <;> positivity
    calc
      ∑ b ∈ B, terminals D b ^ 2 * drop (traceKilledVoltage 0 ω n) b ^ 2 ≤
          ∑ b ∈ B, terminals D b ^ 2 * (A / (s : ℝ)^5 * energy j) :=
        Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hdrop b hb) (sq_nonneg _)
      _ = (∑ b ∈ B, terminals D b ^ 2) * (A / (s : ℝ)^5 * energy j) := by rw [Finset.sum_mul]
      _ ≤ (160 * (C * (R : ℝ)^6 * (Real.log r)^3)) * (A / (s : ℝ)^5 * energy j) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = _ := by
        dsimp only [R]
        push_cast
        have hne : (s : ℝ) ≠ 0 := by positivity
        field_simp
  rw [← Finset.sum_fiberwise_of_maps_to (g := w)
    (fun _ ↦ Finset.mem_image_of_mem w)
    (fun b ↦ terminals D b ^ 2 * drop (traceKilledVoltage 0 ω n) b ^ 2)]
  calc
    _ ≤ ∑ j ∈ W, (160 * C * 33^6 * A) * (s : ℝ) * (Real.log r)^3 * energy j :=
      Finset.sum_le_sum hgroups
    _ = ((160 * C * 33^6 * A) * (s : ℝ) * (Real.log r)^3) * ∑ j ∈ W, energy j := by
      rw [Finset.mul_sum]
    _ ≤ ((160 * C * 33^6 * A) * (s : ℝ) * (Real.log r)^3) * ((2 * 5^5) * traceEnergy ω n) :=
      mul_le_mul_of_nonneg_left (sum_mesh_energy_le ω n W hs fun j hj ↦ (hgeom j hj).2.1)
        (by positivity)
    _ = _ := by ring

private def fullAtScale (ω : SpatialSample 5) (x : Site 5) (j : ℕ) : Prop :=
  full ω (latticeCube x ((16 * (2 : ℕ)^j : ℕ) : ℝ))

private def fullRadiusBand (ω : SpatialSample 5) (x : Site 5) : ℕ :=
  if h : ∃ j, ¬ fullAtScale ω x j then Nat.find h - 1 else 0

private theorem fullRadiusBand_spec {ω : SpatialSample 5} {x : Site 5} {k : ℕ}
    (hbase : fullAtScale ω x 0) (hfail : ¬ fullAtScale ω x (k+1)) :
    let j := fullRadiusBand ω x
    j ≤ k ∧ fullAtScale ω x j ∧ ¬ fullAtScale ω x (j+1) := by
  let H : ∃ j, ¬ fullAtScale ω x j := ⟨k+1, hfail⟩
  have hpos : 0 < Nat.find H := Nat.find_pos H |>.mpr (not_not.mpr hbase)
  have hle : Nat.find H ≤ k+1 := Nat.find_min' H hfail
  have ht : Nat.find H - 1 + 1 = Nat.find H := by omega
  rw [fullRadiusBand, dite_eq_left H]
  exact ⟨by omega, not_not.mp (Nat.find_min H (by omega)), ht ▸ Nat.find_spec H⟩

private theorem sum_dyadic_scales_le (J : Finset ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hJ : ∀ j ∈ J, (2 : ℝ)^j ≤ t) : ∑ j ∈ J, (2 : ℝ)^j ≤ 2 * t := by
  by_cases h : J.Nonempty
  · let m := J.max' h
    have hm : m ∈ J := Finset.max'_mem J h
    have hsubset : J ⊆ Finset.range (m+1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J j hj))
    calc
      _ ≤ ∑ j ∈ Finset.range (m+1), (2 : ℝ)^j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ ↦ by positivity)
      _ ≤ 2 * (2 : ℝ)^m := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), pow_succ, show (2 : ℝ) - 1 = 1 by norm_num,
          div_one]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (hJ m hm) (by norm_num)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    positivity

/-- Lemma 4.9 from Lemma 4.2, the mean occupation estimate, and the proved
full-cube gradient bound. The deterministic estimates hold for all killing
indices on the same spatial event. -/
theorem shellEstimate_of_emptyBondOccupation (p : CriticalOffspring)
    (hEmpty : EmptyBondOccupation p) : ShellEstimate p := by
  obtain ⟨C, hC, hFew⟩ := fewTerminals_ae p hEmpty
  obtain ⟨A, hA, hGrad⟩ := fullCubeGradientEstimate_proved
  filter_upwards [fullCubes_small_ae p, hFew, (meanOccupation p 5 (by decide)).2.2 (0 : Site 5)]
    with ω hFull hFew hfin hf
  filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf] with z hz
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hFull.and (hFew.and (eventually_ge_atTop (1 : ℕ))))
  let Csmall := 16 * C * 16^6
  let Clarge := 160 * C * 33^6 * A * (2 * 5^5)
  have hCsmall : 0 < Csmall := by dsimp [Csmall]; positivity
  have hClarge : 0 < Clarge := by dsimp [Clarge]; positivity
  refine ⟨K, Csmall + 2 * Clarge, by positivity, ?_⟩
  intro n k hk F hF
  obtain ⟨hsmall, hfew, hk1⟩ := hK k hk
  let D := observed ω z
  let r := (2 : ℝ)^k
  let t := r ^ ((9 : ℝ) / 10)
  let x (b : Bond) := (bondEnds b).1
  let value (b : Bond) := terminals D b ^ 2 * drop (traceKilledVoltage 0 ω n) b ^ 2
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have ht : 1 ≤ t := Real.one_le_rpow hr (by norm_num)
  have htr : t ≤ r := Real.rpow_le_self_of_one_le hr (by norm_num)
  have hE : 0 ≤ traceEnergy ω n := killedVoltageEnergy_nonneg _ _ _
  have hwhere (b : Bond) (hb : b ∈ F) : r ≤ dist (x b) 0 ∧ dist (x b) 0 < 2 * r :=
    shell_dist_bounds hk1 (hF b hb).2
  have hadj (b : Bond) (hb : b ∈ F) : (lattice 5).Adj (x b) (bondEnds b).2 :=
    (projected_present ω z (hF b hb).1).1
  have hterm := terminals_sq_le ω z hf hfin hz.1
  have hpart := observeDraw_finiteBondEnergy ω z.1 z.2
  let B := F.filter (fun b ↦ fullAtScale ω (x b) 0)
  let S := F.filter (fun b ↦ ¬ fullAtScale ω (x b) 0)
  let scale (b : Bond) := fullRadiusBand ω (x b)
  let J := (Finset.range (k+1)).filter (fun j ↦ (2 : ℝ)^j ≤ t)
  have hsmallSum : ∑ b ∈ S, value b ≤ Csmall * (Real.log r)^3 * traceEnergy ω n :=
    sum_small_radius_bonds_le ω D n S hr hC hfew
      (fun b hb ↦ (hF b (Finset.mem_filter.mp hb).1).1)
      (fun b hb ↦ (hwhere b (Finset.mem_filter.mp hb).1).2)
      (fun b hb ↦ by simpa [fullAtScale] using (Finset.mem_filter.mp hb).2)
      (fun b hb ↦ hadj b (Finset.mem_filter.mp hb).1) hterm hpart
  have hfit (b : Bond) (hb : b ∈ F) (j : ℕ) (hj : fullAtScale ω (x b) j) :
      16 * (2 : ℝ)^j < t := by
    have h := hsmall (x b) (16 * (2 : ℕ)^j) (hwhere b hb).2 hj
    change (((16 * (2 : ℕ)^j : ℕ) : ℝ)) < t at h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hclass (b : Bond) (hb : b ∈ B) :
      scale b ∈ J ∧ fullAtScale ω (x b) (scale b) ∧ ¬ fullAtScale ω (x b) (scale b + 1) := by
    obtain ⟨hbF, hbfull⟩ := Finset.mem_filter.mp hb
    have hfail : ¬ fullAtScale ω (x b) (k+1) := by
      intro h
      have hlt := hfit b hbF (k+1) h
      rw [pow_succ] at hlt
      change 16 * (r * 2) < t at hlt
      linarith
    obtain ⟨hle, hlo, hhi⟩ := fullRadiusBand_spec hbfull hfail
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), ?_⟩, hlo, hhi⟩
    have hlt := hfit b hbF (scale b) hlo
    linarith [show 0 ≤ (2 : ℝ)^(scale b) by positivity]
  have hband (j : ℕ) :
      ∑ b ∈ B.filter (fun b ↦ scale b = j), value b ≤
        Clarge * (2 : ℝ)^j * (Real.log r)^3 * traceEnergy ω n := by
    let T := B.filter (fun b ↦ scale b = j)
    by_cases hT : T.Nonempty
    · have hTspec (b : Bond) (hb : b ∈ T) :
          b ∈ F ∧ fullAtScale ω (x b) j ∧ ¬ fullAtScale ω (x b) (j+1) := by
        obtain ⟨hbB, hj⟩ := Finset.mem_filter.mp hb
        have h := (hclass b hbB).2
        rw [hj] at h
        exact ⟨(Finset.mem_filter.mp hbB).1, h⟩
      obtain ⟨b, hb⟩ := hT
      have hsr := (hfit b (hTspec b hb).1 j (hTspec b hb).2.1).trans_le htr
      have hsr' : 16 * (((2 : ℕ)^j : ℕ) : ℝ) < r := by exact_mod_cast hsr
      have hpow : 16 * (2 : ℕ)^(j+1) = 32 * (2 : ℕ)^j := by rw [pow_succ]; ring
      have hband' (b : Bond) (hb : b ∈ T) :
          full ω (latticeCube (x b) ((16 * (2 : ℕ)^j : ℕ) : ℝ)) ∧
            ¬ full ω (latticeCube (x b) ((32 * (2 : ℕ)^j : ℕ) : ℝ)) := by
        simpa only [fullAtScale, hpow] using (hTspec b hb).2
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        sum_mesh_bonds_le ω D n T (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))) hsr'
          hC hA hfew (fun b hb ↦ hwhere b (hTspec b hb).1) hband'
          (fun b hb ↦ hadj b (hTspec b hb).1) hterm (hGrad ω)
    · change (∑ b ∈ T, value b) ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]
      positivity
  have hlargeSum : ∑ b ∈ B, value b ≤ (2 * Clarge) * t * (Real.log r)^3 * traceEnergy ω n := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := scale) (fun b hb ↦ (hclass b hb).1) value]
    calc
      _ ≤ ∑ j ∈ J, Clarge * (2 : ℝ)^j * (Real.log r)^3 * traceEnergy ω n :=
        Finset.sum_le_sum fun j _ ↦ hband j
      _ = (Clarge * (Real.log r)^3 * traceEnergy ω n) * ∑ j ∈ J, (2 : ℝ)^j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ ↦ by ring)
      _ ≤ (Clarge * (Real.log r)^3 * traceEnergy ω n) * (2 * t) :=
        mul_le_mul_of_nonneg_left
          (sum_dyadic_scales_le J (by linarith) fun j hj ↦ (Finset.mem_filter.mp hj).2) (by positivity)
      _ = _ := by ring
  change (∑ b ∈ F, value b) ≤ (Csmall + 2 * Clarge) * t * (Real.log r)^3 * traceEnergy ω n
  calc
    _ = (∑ b ∈ S, value b) + ∑ b ∈ B, value b := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not F (fun b ↦ fullAtScale ω (x b) 0) value).symm
    _ ≤ Csmall * (Real.log r)^3 * traceEnergy ω n +
        (2 * Clarge) * t * (Real.log r)^3 * traceEnergy ω n := add_le_add hsmallSum hlargeSum
    _ ≤ Csmall * t * (Real.log r)^3 * traceEnergy ω n +
        (2 * Clarge) * t * (Real.log r)^3 * traceEnergy ω n := by
      gcongr
      exact le_mul_of_one_le_right hCsmall.le ht
    _ = _ := by ring

/-- Lemma 4.9 with the visiting input cited in line 963 of the paper.
The proposition is isolated as ZhuVisitBondDeficit in ProofEmptyBondOccupation. -/
theorem shellEstimate_proved (p : CriticalOffspring) (hVisit : ZhuVisitBondDeficit p) :
    BRW.Five.ShellEstimate p :=
  shellEstimate_of_emptyBondOccupation p (emptyBondOccupation_of_zhuVisit hVisit)

#print axioms fullCubes_small_ae
#print axioms shellEstimate_of_emptyBondOccupation
#print axioms shellEstimate_proved

end BRW.Five

namespace BRW.Five

/-- The half-open shell of initial sites, in the lattice supremum metric. -/
def shellSites (k : ℕ) : Finset (Site 5) :=
  let r := (2 : ℝ)^k
  (latticeCube 0 (2*r)).filter fun x ↦ r ≤ dist x 0 ∧ dist x 0 < 2*r

theorem mem_shellSites {k : ℕ} {x : Site 5} :
    x ∈ shellSites k ↔ (2 : ℝ)^k ≤ dist x 0 ∧ dist x 0 < 2 * (2 : ℝ)^k := by
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨?_, h⟩⟩
  exact (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by rw [dist_comm]; exact h.2.le)

/-- The parent terminal alone witnesses the trace bond when the child is a leaf. -/
theorem presentBond_of_terminals_ne_zero (ω : SpatialSample 5) (z : Draw ω) {b : Bond}
    (hb : terminals (observed ω z) b ≠ 0) :
    presentBond 0 ω (bondEnds b).1 (bondEnds b).2 := by
  have hn : ((observed ω z).terminalsOn b).ncard ≠ 0 := by
    unfold terminals at hb
    exact_mod_cast hb
  obtain ⟨t, ht, htb⟩ := Set.nonempty_of_ncard_ne_zero hn
  exact (terminal_bond_iff ω z _ _).mp ⟨t, ht, htb.trans (bondEnds_mk b).symm⟩

private theorem forward_ends (x : Site 5) (i : Fin 5) :
    bondEnds s(x, x + unit i) = (x, x + unit i) := by
  rcases Sym2.eq_iff.mp (bondEnds_mk s(x, x + unit i)) with h | h
  · exact Prod.ext h.1 h.2
  · have hle := bondEnds_order s(x, x + unit i)
    rw [h.1, h.2] at hle
    apply (not_lt_of_ge hle ?_).elim
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · simp [unit, Pi.single_eq_of_ne (ne_of_lt hj)]
    · simp [unit]

private def forwardBond (p : Site 5 × Fin 5) : Bond := s(p.1, p.1 + unit p.2)

private theorem forwardBond_injective : Function.Injective forwardBond := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have h := congrArg bondEnds he
  simp only [forwardBond, forward_ends, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hij : i = j := by
    by_contra hne
    have hc := congrFun h i
    simp [unit, Pi.single_eq_of_ne hne] at hc
  rw [hij]

private def forwardBonds (Q : Finset (Site 5)) : Finset Bond :=
  (Q ×ˢ Finset.univ).image forwardBond

private theorem mem_forwardBonds {Q : Finset (Site 5)} {b : Bond} :
    b ∈ forwardBonds Q ↔ (bondEnds b).1 ∈ Q ∧ (lattice 5).Adj (bondEnds b).1 (bondEnds b).2 := by
  constructor
  · intro hb
    obtain ⟨⟨x,i⟩, hp, rfl⟩ := Finset.mem_image.mp hb
    simp only [forwardBond, forward_ends]
    exact ⟨(Finset.mem_product.mp hp).1, i, Or.inl rfl⟩
  · rintro ⟨hx, ha⟩
    obtain ⟨i, hi⟩ := bondEnds_forward ha
    refine Finset.mem_image.mpr ⟨((bondEnds b).1,i), Finset.mem_product.mpr
      ⟨hx, Finset.mem_univ _⟩, ?_⟩
    simp only [forwardBond, ← hi, bondEnds_mk]

private theorem sum_forwardBonds (Q : Finset (Site 5)) (f : Bond → ℝ) :
    ∑ b ∈ forwardBonds Q, f b = ∑ x ∈ Q, ∑ i : Fin 5, f s(x, x + unit i) := by
  rw [forwardBonds, Finset.sum_image forwardBond_injective.injOn, Finset.sum_product]
  rfl

private def boxBonds (Q : Finset (Site 5)) : Finset Bond :=
  (forwardBonds Q).filter fun b ↦ (bondEnds b).2 ∈ Q

private theorem boxEnergy_eq_sum (Q : Finset (Site 5)) (h : Site 5 → ℝ) :
    latticeBoxEnergy Q h = ∑ b ∈ boxBonds Q, drop h b ^ 2 := by
  rw [boxBonds, Finset.sum_filter, sum_forwardBonds]
  simp only [drop, forward_ends, latticeBoxEnergy]

/-- Charge each physical bond once in the union, with multiplicity at most
5^5 by the mesh indices of the boxes containing its initial site. -/
private theorem mesh_energy_at_rate (ω : SpatialSample 5) (η : ℝ) (hη : 0 < η)
    (W : Finset (Site 5)) {s : ℕ} (hs : 1 ≤ s)
    (hfull : ∀ w ∈ W, full ω (sideCube (meshCorner s w) s (2*s))) :
    ∑ w ∈ W, latticeBoxEnergy (sideCube (meshCorner s w) s (2*s)) (traceVoltageAt 0 ω η hη) ≤
      5^5 * traceEnergyAt 0 ω η hη := by
  let B (w : Site 5) := boxBonds (sideCube (meshCorner s w) s (2*s))
  let U := W.biUnion B
  let e (b : Bond) := drop (traceVoltageAt 0 ω η hη) b ^ 2
  have hU (b) (hb : b ∈ U) : presentBond 0 ω (bondEnds b).1 (bondEnds b).2 := by
    obtain ⟨w, hw, hbw⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨hx, hy⟩ := Finset.mem_filter.mp hbw
    obtain ⟨hmem, ha⟩ := mem_forwardBonds.mp hx
    exact hfull w hw _ hmem _ hy ha
  have hcard (b : Bond) : (W.filter (fun w ↦ b ∈ B w)).card ≤ 5^5 := by
    have hsub : W.filter (fun w ↦ b ∈ B w) ⊆
        latticeCube (meshIndex s (bondEnds b).1) ((2 : ℕ) : ℝ) := by
      intro w hw
      have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).2).1
      exact mesh_overlap_index hs (mem_forwardBonds.mp hb).1
    simpa only [card_natCube] using Finset.card_le_card hsub
  calc
    _ = ∑ w ∈ W, ∑ b ∈ U, if b ∈ B w then e b else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      have heq : U.filter (fun b ↦ b ∈ B w) = B w := by
        ext b
        rw [Finset.mem_filter]
        exact ⟨And.right, fun hb ↦ ⟨Finset.mem_biUnion.mpr ⟨w, hw, hb⟩, hb⟩⟩
      rw [boxEnergy_eq_sum, ← Finset.sum_filter, heq]
    _ = ∑ b ∈ U, ∑ w ∈ W, if b ∈ B w then e b else 0 := Finset.sum_comm
    _ ≤ ∑ b ∈ U, (5 : ℝ)^5 * e b := by
      apply Finset.sum_le_sum
      intro b _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard b) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (energyOn_traceBonds_atRate ω η hη U hU) (by norm_num)

/-- Step 1. A missing bond in the radius 16 cube also lies in the radius
17 cube. Only bonds with nonzero terminal count need the energy bound. -/
private theorem small_radius_at_rate (ω : SpatialSample 5) (z : Draw ω) (η : ℝ) (hη : 0 < η)
    (F : Finset Bond) {r C : ℝ} (hr : 1 ≤ r) (hC : 0 < C) (hfew : FewTerminals ω r C)
    (hcenter : ∀ b ∈ F, dist (bondEnds b).1 0 < 2*r)
    (hmiss : ∀ b ∈ F, ¬ full ω (latticeCube (bondEnds b).1 16))
    (hterm : ∀ b, terminals (observed ω z) b ^ 2 ≤
      8 * (localTimeReal ω (bondEnds b).1 ^ 2 + localTimeReal ω (bondEnds b).2 ^ 2)) :
    ∑ b ∈ F, terminals (observed ω z) b ^ 2 * drop (traceVoltageAt 0 ω η hη) b ^ 2 ≤
      (16 * C * 17^6) * (Real.log r)^3 * traceEnergyAt 0 ω η hη := by
  let D := observed ω z
  let S := F.filter fun b ↦ terminals D b ≠ 0
  have hp (b) (hb : b ∈ S) : presentBond 0 ω (bondEnds b).1 (bondEnds b).2 :=
    presentBond_of_terminals_ne_zero ω z (Finset.mem_filter.mp hb).2
  have hsingle (b) (hb : b ∈ S) : terminals D b ^ 2 ≤ (16 * C * 17^6) * (Real.log r)^3 := by
    have hbF := (Finset.mem_filter.mp hb).1
    let x := (bondEnds b).1
    let Q := latticeCube x 17
    have hx : x ∈ latticeCube 0 (3*r) := (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
      (by rw [dist_comm]; linarith [hcenter b hbF])
    have hnot : ¬ full ω Q := fun h ↦ hmiss b hbF
      (full_mono h (cube_subset (by norm_num) (by rw [dist_self]; norm_num)))
    have hocc : ∑ v ∈ Q, localTimeReal ω v ^ 2 ≤ C * 17^6 * (Real.log r)^3 :=
      hfew x hx 17 (by decide) (by norm_num; linarith) hnot
    have hL (v : Site 5) (hv : dist x v ≤ 17) :
        localTimeReal ω v ^ 2 ≤ C * 17^6 * (Real.log r)^3 :=
      (Finset.single_le_sum (f := fun u ↦ localTimeReal ω u ^ 2) (fun _ _ ↦ sq_nonneg _)
        ((mem_latticeCube_iff_dist_le x v (by norm_num)).mpr hv)).trans hocc
    have hv := (bondEnds_dist_le_one (hp b hb).1).trans (by norm_num : (1 : ℝ) ≤ 17)
    exact (hterm b).trans (by linarith only [hL x (by simp), hL _ hv])
  have hlog := Real.log_nonneg hr
  calc
    _ = ∑ b ∈ S, terminals D b ^ 2 * drop (traceVoltageAt 0 ω η hη) b ^ 2 := by
      symm
      apply Finset.sum_filter_of_ne
      intro b _ he hz
      exact he (by rw [hz]; ring)
    _ ≤ ∑ b ∈ S, ((16 * C * 17^6) * (Real.log r)^3) * drop (traceVoltageAt 0 ω η hη) b ^ 2 :=
      Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right (hsingle b hb) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (energyOn_traceBonds_atRate ω η hη S hp) (by positivity)

/-- Steps 2 and 3. Use any initial site in the group as the center of both
concentric cubes. Its radius 32s cube contains all endpoints and a missing bond. -/
private theorem mesh_band_at_rate (ω : SpatialSample 5) (D : Observations 5) (η : ℝ) (hη : 0 < η)
    (F : Finset Bond) {r C A : ℝ} {s : ℕ} (hs : 1 ≤ s) (hsr : 16 * (s : ℝ) < r)
    (hC : 0 < C) (hA : 0 < A) (hfew : FewTerminals ω r C)
    (hwhere : ∀ b ∈ F, r ≤ dist (bondEnds b).1 0 ∧ dist (bondEnds b).1 0 < 2*r)
    (hband : ∀ b ∈ F, full ω (latticeCube (bondEnds b).1 ((16 * s : ℕ) : ℝ)) ∧
      ¬ full ω (latticeCube (bondEnds b).1 ((32 * s : ℕ) : ℝ)))
    (hadj : ∀ b ∈ F, (lattice 5).Adj (bondEnds b).1 (bondEnds b).2)
    (hterm : ∀ b, terminals D b ^ 2 ≤
      8 * (localTimeReal ω (bondEnds b).1 ^ 2 + localTimeReal ω (bondEnds b).2 ^ 2))
    (hgrad : ∀ a : Site 5,
      let Q := sideCube a s (2*s)
      let h := traceVoltageAt 0 ω η hη
      (0 : Site 5) ∉ Q → full ω Q → ∀ x ∈ sideCube a s 0, ∀ i : Fin 5,
        (h x - h (x + unit i))^2 ≤ A / (s : ℝ)^5 * latticeBoxEnergy Q h) :
    ∑ b ∈ F, terminals D b ^ 2 * drop (traceVoltageAt 0 ω η hη) b ^ 2 ≤
      (160 * C * 32^6 * A * 5^5) * (s : ℝ) * (Real.log r)^3 * traceEnergyAt 0 ω η hη := by
  let w (b : Bond) := meshIndex s (bondEnds b).1
  let W := F.image w
  let box (j : Site 5) := sideCube (meshCorner s j) s (2*s)
  let h := traceVoltageAt 0 ω η hη
  let energy (j : Site 5) := latticeBoxEnergy (box j) h
  let value (b : Bond) := terminals D b ^ 2 * drop h b ^ 2
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hr : 1 ≤ r := by linarith
  have hlog := Real.log_nonneg hr
  have hgroup (j : Site 5) (hj : j ∈ W) :
      full ω (box j) ∧ ∑ b ∈ F.filter (fun b ↦ w b = j), value b ≤
        (160 * C * 32^6 * A) * (s : ℝ) * (Real.log r)^3 * energy j := by
    let B := F.filter (fun b ↦ w b = j)
    let a := meshCorner s j
    obtain ⟨b₀, hb₀, he⟩ := Finset.mem_image.mp hj
    let x := (bondEnds b₀).1
    let Q := latticeCube x ((32 * s : ℕ) : ℝ)
    have hbase (b) (hb : b ∈ B) : (bondEnds b).1 ∈ sideCube a s 0 := by
      have hm := mem_mesh_sideCube (bondEnds b).1 hs
      change (bondEnds b).1 ∈ sideCube (meshCorner s (w b)) s 0 at hm
      rwa [(Finset.mem_filter.mp hb).2] at hm
    have hx := hbase b₀ (Finset.mem_filter.mpr ⟨hb₀, he⟩)
    have hfull : full ω (box j) := by
      refine full_mono (hband b₀ hb₀).1 fun v hv ↦ ?_
      refine (mem_latticeCube_iff_dist_le x v (by positivity)).mpr ?_
      have hd := sideCube_near hx hv
      push_cast at hd ⊢
      linarith
    refine ⟨hfull, ?_⟩
    have hroot : (0 : Site 5) ∉ box j := by
      intro hzero
      have hd := sideCube_near hx hzero
      push_cast at hd
      linarith [(hwhere b₀ hb₀).1]
    have hx3 : x ∈ latticeCube 0 (3*r) := (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
      (by rw [dist_comm]; linarith [(hwhere b₀ hb₀).2])
    have hocc := hfew x hx3 (32*s) (by omega) (by push_cast; linarith) (hband b₀ hb₀).2
    have hAdj (b) (hb : b ∈ B) := hadj b (Finset.mem_filter.mp hb).1
    have hends (b) (hb : b ∈ B) : (bondEnds b).1 ∈ Q ∧ (bondEnds b).2 ∈ Q := by
      have hd : dist x (bondEnds b).1 ≤ (s : ℝ) := by
        simpa using sideCube_near hx (hbase b hb)
      have hv := bondEnds_dist_le_one (hAdj b hb)
      have ht := dist_triangle x (bondEnds b).1 (bondEnds b).2
      constructor <;> apply (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr <;>
        push_cast <;> linarith
    have hsum := (sum_terminals_sq_le D (localTimeReal ω) B Q hends hAdj hterm).trans
      (mul_le_mul_of_nonneg_left hocc (by norm_num))
    have hdrop (b) (hb : b ∈ B) : drop h b ^ 2 ≤ A / (s : ℝ)^5 * energy j := by
      obtain ⟨i, hi⟩ := bondEnds_forward (hAdj b hb)
      rw [drop, hi]
      exact hgrad a hroot hfull _ (hbase b hb) i
    have he0 : 0 ≤ energy j := Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split <;> positivity
    calc
      _ ≤ ∑ b ∈ B, terminals D b ^ 2 * (A / (s : ℝ)^5 * energy j) :=
        Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hdrop b hb) (sq_nonneg _)
      _ = (∑ b ∈ B, terminals D b ^ 2) * (A / (s : ℝ)^5 * energy j) := by rw [Finset.sum_mul]
      _ ≤ (160 * (C * ((32*s : ℕ) : ℝ)^6 * (Real.log r)^3)) * (A / (s : ℝ)^5 * energy j) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = _ := by
        push_cast
        have hne : (s : ℝ) ≠ 0 := by positivity
        field_simp
  rw [← Finset.sum_fiberwise_of_maps_to (g := w) (fun _ ↦ Finset.mem_image_of_mem w) value]
  calc
    _ ≤ ∑ j ∈ W, (160 * C * 32^6 * A) * (s : ℝ) * (Real.log r)^3 * energy j :=
      Finset.sum_le_sum fun j hj ↦ (hgroup j hj).2
    _ ≤ ((160 * C * 32^6 * A) * (s : ℝ) * (Real.log r)^3) *
        (5^5 * traceEnergyAt 0 ω η hη) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mesh_energy_at_rate ω η hη W hs fun j hj ↦ (hgroup j hj).1) (by positivity)
    _ = _ := by ring

/-- Lemma 4.9. The constant precedes the spatial law. The cutoff precedes
the draw, and the geometric event works for every positive rate. -/
theorem shell_allRates (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂spatialLaw p 5, ∃ k₀ : ℕ,
      ∀ hf : FiniteFibers ω, ∀ᵐ z ∂drawLaw ω hf,
      ∀ k ≥ k₀, ∀ (η : ℝ) (hη : 0 < η),
        let r := (2 : ℝ)^k
        let h := traceVoltageAt 0 ω η hη
        (∑ x ∈ shellSites k, ∑ i : Fin 5,
          (terminals (observed ω z) s(x, x + unit i))^2 *
            (drop h s(x, x + unit i))^2) ≤
          C * r^((9 : ℝ)/10) * (Real.log r)^3 * traceEnergyAt 0 ω η hη := by
  obtain ⟨C, hC, hFew⟩ := fewTerminals_ae p
    (emptyBondOccupation_of_zhuVisit (visitBondDeficit_reffree p))
  obtain ⟨A, hA, hGrad⟩ := fullCubeGradient_allRates
  let Csmall := 16 * C * 17^6
  let Clarge := 160 * C * 32^6 * A * 5^5
  have hCsmall : 0 < Csmall := by dsimp [Csmall]; positivity
  have hClarge : 0 < Clarge := by dsimp [Clarge]; positivity
  refine ⟨Csmall + 2 * Clarge, by positivity, ?_⟩
  filter_upwards [fullCubes_small_ae p, hFew, (meanOccupation p 5 (by decide)).2.2 (0 : Site 5)]
    with ω hFull hFew hfin
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hFull.and hFew)
  refine ⟨max K 1, fun hf ↦ ?_⟩
  filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf] with z hz k hk η hη
  obtain ⟨hsmall, hfew⟩ := hK k ((le_max_left _ _).trans hk)
  let D := observed ω z
  let r := (2 : ℝ)^k
  let t := r ^ ((9 : ℝ) / 10)
  let E := traceEnergyAt 0 ω η hη
  let x (b : Bond) := (bondEnds b).1
  let value (b : Bond) := terminals D b ^ 2 * drop (traceVoltageAt 0 ω η hη) b ^ 2
  let F := forwardBonds (shellSites k)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hlog := Real.log_nonneg hr
  have ht : 1 ≤ t := Real.one_le_rpow hr (by norm_num)
  have htr : t ≤ r := Real.rpow_le_self_of_one_le hr (by norm_num)
  have hE : 0 ≤ E := traceEnergyAt_nonneg 0 ω η hη
  have hwhere (b) (hb : b ∈ F) : r ≤ dist (x b) 0 ∧ dist (x b) 0 < 2*r :=
    mem_shellSites.mp (mem_forwardBonds.mp hb).1
  have hterm := terminals_sq_le ω z hf hfin hz.1
  let S := F.filter (fun b ↦ ¬ fullAtScale ω (x b) 0)
  let B := F.filter (fun b ↦ fullAtScale ω (x b) 0)
  have hS : ∑ b ∈ S, value b ≤ Csmall * (Real.log r)^3 * E :=
    small_radius_at_rate ω z η hη S hr hC hfew
      (fun b hb ↦ (hwhere b (Finset.mem_filter.mp hb).1).2)
      (fun b hb ↦ by simpa [fullAtScale] using (Finset.mem_filter.mp hb).2) hterm
  -- Partition the remaining bonds by their last full dyadic scale.
  let scale (b : Bond) := fullRadiusBand ω (x b)
  let J := B.image scale
  have hfit (b) (hb : b ∈ F) (j : ℕ) (hj : fullAtScale ω (x b) j) :
      16 * (2 : ℝ)^j < t := by
    have h := hsmall (x b) (16 * (2 : ℕ)^j) (hwhere b hb).2 hj
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hclass (b) (hb : b ∈ B) :
      fullAtScale ω (x b) (scale b) ∧ ¬ fullAtScale ω (x b) (scale b + 1) := by
    obtain ⟨hbF, hbfull⟩ := Finset.mem_filter.mp hb
    have hfail : ¬ fullAtScale ω (x b) (k+1) := by
      intro h
      have hlt := hfit b hbF (k+1) h
      rw [pow_succ] at hlt
      change 16 * (r * 2) < t at hlt
      linarith
    exact (fullRadiusBand_spec hbfull hfail).2
  have hsize (j : ℕ) (hj : j ∈ J) : 16 * (2 : ℝ)^j < t := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact hfit b (Finset.mem_filter.mp hb).1 _ (hclass b hb).1
  have hband (j : ℕ) (hj : j ∈ J) :
      ∑ b ∈ B.filter (fun b ↦ scale b = j), value b ≤
        Clarge * (2 : ℝ)^j * (Real.log r)^3 * E := by
    let T := B.filter (fun b ↦ scale b = j)
    have hmem (b) (hb : b ∈ T) : b ∈ F :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    have hsr : 16 * (((2 : ℕ)^j : ℕ) : ℝ) < r := by exact_mod_cast (hsize j hj).trans_le htr
    have hs : 1 ≤ (2 : ℕ)^j := one_le_pow₀ (by decide)
    have hgeom (b) (hb : b ∈ T) :
        full ω (latticeCube (x b) ((16 * (2 : ℕ)^j : ℕ) : ℝ)) ∧
          ¬ full ω (latticeCube (x b) ((32 * (2 : ℕ)^j : ℕ) : ℝ)) := by
      obtain ⟨hbB, he⟩ := Finset.mem_filter.mp hb
      have hpow : 16 * (2 : ℕ)^(j+1) = 32 * (2 : ℕ)^j := by rw [pow_succ]; ring
      simpa only [he, fullAtScale, hpow] using hclass b hbB
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      mesh_band_at_rate ω D η hη T hs hsr hC hA hfew (fun b hb ↦ hwhere b (hmem b hb))
        hgeom (fun b hb ↦ (mem_forwardBonds.mp (hmem b hb)).2) hterm
        (fun a ↦ hGrad ω η hη a _ hs)
  -- The geometric sum is over the occupied scales, each at most t.
  have hJ : ∑ j ∈ J, (2 : ℝ)^j ≤ 2 * t := by
    apply sum_dyadic_scales_le J (zero_le_one.trans ht)
    intro j hj
    linarith only [hsize j hj, show 0 ≤ (2 : ℝ)^j by positivity]
  have hB : ∑ b ∈ B, value b ≤ (2 * Clarge) * t * (Real.log r)^3 * E := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := scale)
      (fun _ ↦ Finset.mem_image_of_mem scale) value]
    calc
      _ ≤ ∑ j ∈ J, Clarge * (2 : ℝ)^j * (Real.log r)^3 * E := Finset.sum_le_sum hband
      _ = (Clarge * (Real.log r)^3 * E) * ∑ j ∈ J, (2 : ℝ)^j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ ↦ by ring)
      _ ≤ (Clarge * (Real.log r)^3 * E) * (2 * t) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ b ∈ F, value b := (sum_forwardBonds (shellSites k) value).symm
    _ = (∑ b ∈ B, value b) + ∑ b ∈ S, value b :=
      (Finset.sum_filter_add_sum_filter_not F (fun b ↦ fullAtScale ω (x b) 0) value).symm
    _ ≤ (2 * Clarge) * t * (Real.log r)^3 * E + Csmall * t * (Real.log r)^3 * E := by
      refine add_le_add hB (hS.trans ?_)
      gcongr
      exact le_mul_of_one_le_right hCsmall.le ht
    _ = (Csmall + 2 * Clarge) * t * (Real.log r)^3 * E := by ring

/-- Recover the sequence and finite projected subsets required by the
existing transience proof. Shell zero belongs to the finite inner region. -/
theorem shellEstimate_of_allRates (p : CriticalOffspring) : ShellEstimate p := by
  obtain ⟨C, hC, hShell⟩ := shell_allRates p
  filter_upwards [hShell] with ω hω hf
  obtain ⟨K, hK⟩ := hω
  filter_upwards [hK hf] with z hz
  refine ⟨max K 1, C, hC, ?_⟩
  intro n k hk F hF
  have hsub : F ⊆ forwardBonds (shellSites k) := by
    intro b hb
    obtain ⟨hp, hi⟩ := hF b hb
    exact mem_forwardBonds.mpr ⟨mem_shellSites.mpr (shell_dist_bounds ((le_max_right _ _).trans hk) hi),
      (projected_present ω z hp).1⟩
  let value (b : Bond) := terminals (observed ω z) b ^ 2 * drop (traceKilledVoltage 0 ω n) b ^ 2
  calc
    _ ≤ ∑ b ∈ forwardBonds (shellSites k), value b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = ∑ x ∈ shellSites k, ∑ i : Fin 5, value s(x, x + unit i) := sum_forwardBonds _ _
    _ ≤ _ := hz k ((le_max_left _ _).trans hk) (killingRate n) (killingRate_pos n)

end BRW.Five
