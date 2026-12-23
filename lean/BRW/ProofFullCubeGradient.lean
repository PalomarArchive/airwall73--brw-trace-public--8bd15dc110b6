module

public import BRW.FiveUpstreamStatements
public import LatticeProb.Graph.Zd
public import LatticeProb.Network.Dirichlet
public import LatticeProb.Walk.GreenAndPotential.GreenPointwise
public import LatticeProb.Walk.SimpleRandomWalkKernels.SRWGreenGrad

@[expose] public section

/-!
# Gradient bound in a full cube

The trace Dirichlet form gives the killed equation by varying one vertex.
The square of a coordinate difference is subharmonic wherever the equation
has constant coefficients. Reflection bounds the Green function at a box
face, and averaging the resulting exit-shell estimates yields the volume
factor in Lemma 4.5.
-/

noncomputable section
open LatticeProb LatticeProb.Network
open scoped Classical ENNReal Topology

namespace BRW.Five

private def finiteKilledEnergy {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (η : ℝ) (S : Finset V) (f : V → ℝ) : ℝ :=
  energyOn G (unitCond G) S f / 2 + η * ∑ y ∈ S, (f y) ^ 2

private theorem penalizedTraceEnergy_eq_iSup {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (η : ℝ) (f : V → ℝ) :
    penalizedTraceEnergy G η f = ⨆ S : Finset V, ENNReal.ofReal (finiteKilledEnergy G η S f) := by
  change (⨆ S : Finset V, ENNReal.ofReal
    (∑ x ∈ S, ((∑ y ∈ G.neighborFinset x, unitCond G x y * (f x - f y) ^ 2) / 2
        + η * (f x) ^ 2))) = _
  simp only [finiteKilledEnergy, energyOn_eq_sum, Finset.sum_add_distrib,
    Finset.sum_div, Finset.mul_sum]

private theorem finiteKilledEnergy_mono {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {η : ℝ} (hη : 0 ≤ η) (f : V → ℝ) {S T : Finset V} (hST : S ⊆ T) :
    finiteKilledEnergy G η S f ≤ finiteKilledEnergy G η T f := by
  exact add_le_add
    (div_le_div_of_nonneg_right (energyOn_mono_set isCond_unitCond hST f) (by norm_num))
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hST (fun y _ _ => sq_nonneg (f y))) hη)

/-- The Euler–Lagrange equation for the killed voltage at a vertex away from the root. -/
private theorem killedVoltage_laplacian {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (o : V) (n : ℕ) (x : V) (hx : x ≠ o) :
    netLaplacian G (unitCond G) (killedVoltage G o n) x =
      killingRate n * killedVoltage G o n x := by
  let h := killedVoltage G o n
  let η := killingRate n
  let B : Finset V := {x}
  let A : ℝ := (G.degree x : ℝ) + η
  let b := η * h x - netLaplacian G (unitCond G) h x
  change netLaplacian G (unitCond G) h x = η * h x
  by_contra he
  have hb : b ≠ 0 := sub_ne_zero.mpr (fun h => he h.symm)
  have hη : 0 < η := killingRate_pos n
  have hA : 0 < A := by dsimp [A]; positivity
  let t := -b / A
  let gain := b ^ 2 / A
  have hgain : 0 < gain := div_pos (sq_pos_of_ne_zero hb) hA
  let v (y : V) : ℝ := if y = x then t else 0
  have hv (y : V) (hy : y ∉ B) : v y = 0 := ite_eq_right (by simpa [B] using hy)
  have hvx : v x = t := ite_eq_left rfl
  have hvo : (h + v) o = 1 := by
    rw [Pi.add_apply, hv o (by simpa [B] using hx.symm), add_zero]
    exact killedVoltage_root G o n
  have hLap : netLaplacian G (unitCond G) v x = -(G.degree x : ℝ) * t := by
    rw [netLaplacian_unitCond, LatticeProb.Graph.laplacian]
    calc
      _ = ∑ y ∈ G.neighborFinset x, -t := by
        refine Finset.sum_congr rfl (fun y hy => ?_)
        rw [hv y (by simpa [B] using ((G.mem_neighborFinset x y).mp hy).ne.symm), hvx,
          zero_sub]
      _ = _ := by simp [SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hlocal (S : Finset V) (hNS : nbhd G B ⊆ S) :
      finiteKilledEnergy G η S (h + v) + gain = finiteKilledEnergy G η S h := by
    have hBS : B ⊆ S := (subset_nbhd B).trans hNS
    have hnb (y : V) (hy : y ∈ B) (z : V) (hyz : G.Adj y z) : z ∈ S :=
      hNS (mem_nbhd_of_adj hy hyz)
    have hxS := hBS (Finset.mem_singleton_self x)
    have hform : formOn G (unitCond G) S h v = -2 * (t * netLaplacian G (unitCond G) h x) := by
      rw [formOn_eq_neg_two_mul isCond_unitCond S B h v hv hBS hnb]
      simp [B, hvx]
    have henergy : energyOn G (unitCond G) S v = 2 * (G.degree x : ℝ) * t ^ 2 := by
      rw [energyOn_eq_neg_two_mul isCond_unitCond S B v hv hBS hnb]
      simp only [B, Finset.sum_singleton, hvx, hLap]
      ring
    have hsquare :
        ∑ y ∈ S, ((h + v) y) ^ 2 = (∑ y ∈ S, (h y) ^ 2) + (2 * t * h x + t ^ 2) := by
      calc
        _ = ∑ y ∈ S, ((h y) ^ 2 + if y = x then 2 * t * h x + t ^ 2 else 0) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hy : y = x
          · subst y
            rw [Pi.add_apply, hvx, ite_eq_left rfl]
            ring
          · rw [Pi.add_apply, hv y (by simpa [B] using hy), ite_eq_right hy, add_zero, add_zero]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hxS]
    have hgain_eq : 2 * t * b + t ^ 2 * A + gain = 0 := by
      dsimp only [t, gain]
      field_simp
      ring
    simp only [finiteKilledEnergy, energyOn_add, hform, henergy, hsquare]
    dsimp only [b, A] at hgain_eq
    linarith only [hgain_eq]
  have hcompare : penalizedTraceEnergy G η (h + v) + ENNReal.ofReal gain ≤
      penalizedTraceEnergy G η h := by
    rw [penalizedTraceEnergy_eq_iSup G η (h + v), ENNReal.iSup_add]
    refine iSup_le (fun S => ?_)
    let T := S ∪ nbhd G B
    have hST : S ⊆ T := Finset.subset_union_left
    have hNS : nbhd G B ⊆ T := Finset.subset_union_right
    have hnonneg : 0 ≤ finiteKilledEnergy G η T (h + v) := by
      unfold finiteKilledEnergy
      exact add_nonneg
        (div_nonneg (energyOn_nonneg isCond_unitCond T (h + v)) (by norm_num))
        (mul_nonneg hη.le (Finset.sum_nonneg (fun y _ => sq_nonneg ((h + v) y))))
    calc
      _ ≤ ENNReal.ofReal (finiteKilledEnergy G η T (h + v)) + ENNReal.ofReal gain :=
        add_le_add_left (ENNReal.ofReal_le_ofReal (finiteKilledEnergy_mono G hη.le _ hST)) _
      _ = ENNReal.ofReal (finiteKilledEnergy G η T h) := by
        rw [← ENNReal.ofReal_add hnonneg hgain.le, hlocal T hNS]
      _ ≤ _ := by
        rw [penalizedTraceEnergy_eq_iSup]
        exact le_iSup (fun S => ENNReal.ofReal (finiteKilledEnergy G η S h)) T
  have hmin := killedVoltage_minimizes G o n (h + v) hvo
  have hfinite := killedVoltage_penalized_ne_top G o n
  have hle := (add_le_add_left hmin (ENNReal.ofReal gain)).trans hcompare
  exact (not_le.mpr (ENNReal.lt_add_right hfinite (ENNReal.ofReal_pos.mpr hgain).ne')) hle

private theorem lattice_laplacian (f : Site 5 → ℝ) (x : Site 5) :
    netLaplacian (lattice 5) (unitCond (lattice 5)) f x = nbrSum f x - 10 * f x := by
  have hsum := LatticeProb.Graph.Zd.walkOp_eq f x
  unfold LatticeProb.Graph.walkOp LatticeProb.walkOp at hsum
  rw [LatticeProb.Graph.Zd.degree_eq] at hsum
  norm_num at hsum
  have hsum_eq : (∑ y ∈ (lattice 5).neighborFinset x, f y) = nbrSum f x := by
    linarith only [hsum]
  rw [netLaplacian_unitCond, LatticeProb.Graph.laplacian, Finset.sum_sub_distrib,
    hsum_eq, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, LatticeProb.Graph.Zd.degree_eq, nsmul_eq_mul]
  norm_num

private theorem visited_of_present {ω : SpatialSample 5} {x y : Site 5}
    (h : presentBond 0 ω x y) : x ∈ visitedSites 0 ω ∧ y ∈ visitedSites 0 ω := by
  obtain ⟨_, w, _, hw, hp, hpos⟩ := h
  rcases hpos with ⟨hpx, hwy⟩ | ⟨hpy, hwx⟩
  · exact ⟨⟨w.dropLast, hp, hpx⟩, ⟨w, hw, hwy⟩⟩
  · exact ⟨⟨w, hw, hwx⟩, ⟨w.dropLast, hp, hpy⟩⟩

private theorem traceKilledVoltage_nbrSum {ω : SpatialSample 5} {Q : Finset (Site 5)}
    (hfull : full ω Q) (hroot : (0 : Site 5) ∉ Q) (n : ℕ) {x : Site 5}
    (hx : x ∈ Q) (hnb : ∀ y, (lattice 5).Adj x y → y ∈ Q) :
    nbrSum (traceKilledVoltage 0 ω n) x = (10 + killingRate n) * traceKilledVoltage 0 ω n x := by
  let G := spatialTrace 0 ω
  have hadj : (lattice 5).Adj x (x + unit 0) := ⟨0, Or.inl rfl⟩
  have hxV := (visited_of_present (hfull x hx _ (hnb _ hadj) hadj)).1
  let xv : visitedSites 0 ω := ⟨x, hxV⟩
  let emb : visitedSites 0 ω ↪ Site 5 := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (G.neighborFinset xv).map emb = (lattice 5).neighborFinset x := by
    ext y
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨yv, hy, rfl⟩
      exact hy.1
    · intro hy
      have hbond := hfull x hx y (hnb y hy) hy
      exact ⟨⟨y, (visited_of_present hbond).2⟩, hbond, rfl⟩
  have hLap : netLaplacian G (unitCond G) (killedVoltage G (traceRoot 0 ω) n) xv =
      netLaplacian (lattice 5) (unitCond (lattice 5)) (traceKilledVoltage 0 ω n) x := by
    rw [netLaplacian_unitCond, netLaplacian_unitCond, LatticeProb.Graph.laplacian,
      LatticeProb.Graph.laplacian, ← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    change _ = traceKilledVoltage 0 ω n y.val - traceKilledVoltage 0 ω n xv.val
    rw [traceKilledVoltage_coe, traceKilledVoltage_coe]
  have hne : xv ≠ traceRoot 0 ω := by
    intro he
    have hx0 : x = 0 := congrArg Subtype.val he
    exact hroot (hx0 ▸ hx)
  have hEq := killedVoltage_laplacian G (traceRoot 0 ω) n xv hne
  rw [hLap, lattice_laplacian, ← traceKilledVoltage_coe 0 ω n xv] at hEq
  change _ = killingRate n * traceKilledVoltage 0 ω n x at hEq
  linarith only [hEq]

private def centeredBox (r : ℕ) : Finset (Site 5) :=
  Finset.Icc (fun _ => -(r : ℤ)) (fun _ => (r : ℤ))

private theorem mem_centeredBox {r : ℕ} {z : Site 5} :
    z ∈ centeredBox r ↔ ∀ i, -(r : ℤ) ≤ z i ∧ z i ≤ (r : ℤ) := by
  simp only [centeredBox, Finset.mem_Icc, Pi.le_def, forall_and]

private theorem zero_mem_centeredBox (r : ℕ) : (0 : Site 5) ∈ centeredBox r := by
  rw [mem_centeredBox]
  intro i
  simp

private theorem centeredBox_mono {r s : ℕ} (h : r ≤ s) : centeredBox r ⊆ centeredBox s := by
  intro z hz
  rw [mem_centeredBox] at hz ⊢
  intro i
  have := hz i
  omega

private theorem unit_bounds (i j : Fin 5) : 0 ≤ (unit i) j ∧ (unit i) j ≤ 1 := by
  by_cases h : j = i <;> simp [unit, h]

private theorem neighbor_mem_centeredBox_succ {r : ℕ} {x y : Site 5}
    (hx : x ∈ centeredBox r) (hxy : (lattice 5).Adj x y) : y ∈ centeredBox (r + 1) := by
  rw [mem_centeredBox] at hx ⊢
  obtain ⟨i, rfl | rfl⟩ := LatticeProb.Graph.Zd.adj_iff.mp hxy <;>
    intro j <;> have h := hx j <;> have hu := unit_bounds i j <;>
    simp only [Pi.add_apply, Pi.sub_apply, Nat.cast_add, Nat.cast_one] <;> omega

private theorem nbrSum_subtract (f g : Site 5 → ℝ) (z : Site 5) :
    nbrSum (fun y => f y - g y) z = nbrSum f z - nbrSum g z := by
  unfold nbrSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem nbrSum_translate (f : Site 5 → ℝ) (a z : Site 5) :
    nbrSum (fun y => f (a + y)) z = nbrSum f (a + z) := by
  simp only [nbrSum, add_assoc, add_sub_assoc]

private theorem nbrSum_freeGreen (z : Site 5) :
    nbrSum (srwGreenInf 5) z = 10 * (srwGreenInf 5 z - if z = 0 then 1 else 0) := by
  have hs (y : Site 5) := summable_srwHeat (d := 5) (by decide) y
  have hts :
      nbrSum (srwGreenInf 5) z = ∑' n : ℕ, nbrSum (srwHeat 5 n) z := by
    simp only [nbrSum, srwGreenInf]
    rw [Summable.tsum_finsetSum
      (fun (i : Fin 5) _ => (hs (z + unit i)).add (hs (z - unit i)))]
    exact Finset.sum_congr rfl (fun i _ => ((hs (z + unit i)).tsum_add (hs (z - unit i))).symm)
  have ht (n : ℕ) : nbrSum (srwHeat 5 n) z = 10 * srwHeat 5 (n + 1) z := by
    rw [srwHeat_succ, LatticeProb.walkOp]
    norm_num
    ring
  rw [hts, tsum_congr ht, tsum_mul_left]
  have hz := (hs z).tsum_eq_zero_add
  simp only [srwHeat_zero] at hz
  change srwGreenInf 5 z = _ at hz
  linarith only [hz]

private theorem freeGreen_laplacian (c z : Site 5) :
    netLaplacian (lattice 5) (unitCond (lattice 5)) (fun y => srwGreenInf 5 (y - c)) z =
      -10 * (if z = c then 1 else 0) := by
  have ht : nbrSum (fun y => srwGreenInf 5 (y - c)) z = nbrSum (srwGreenInf 5) (z - c) := by
    simpa only [sub_eq_neg_add] using nbrSum_translate (srwGreenInf 5) (-c) z
  rw [lattice_laplacian, ht, nbrSum_freeGreen]
  simp only [sub_eq_zero]
  ring

private def flipCoordinate (i : Fin 5) (z : Site 5) : Site 5 :=
  Function.update z i (-z i)

private theorem srwHeat_flipCoordinate (i : Fin 5) (z : Site 5) (n : ℕ) :
    srwHeat 5 n (flipCoordinate i z) = srwHeat 5 n z := by
  rw [srwHeat_eq_sched (by decide : 0 < 5) n (flipCoordinate i z),
    srwHeat_eq_sched (by decide : 0 < 5) n z]
  congr 1
  refine Finset.sum_congr rfl (fun c _ => Finset.prod_congr rfl (fun j _ => ?_))
  by_cases hji : j = i
  · subst j
    simp only [flipCoordinate, Function.update_self, S1]
    rw [show (![-z i] : Site 1) = -(![z i] : Site 1) by
      funext k
      fin_cases k
      rfl, srwHeat_neg]
  · simp [flipCoordinate, Function.update_of_ne hji]

private theorem srwGreenInf_flipCoordinate (i : Fin 5) (z : Site 5) :
    srwGreenInf 5 (flipCoordinate i z) = srwGreenInf 5 z :=
  tsum_congr (srwHeat_flipCoordinate i z)

private theorem srwHeat_reflected_le (i : Fin 5) (p : ℤ) (n : ℕ) {z : Site 5}
    (hz : (0 < p ∧ z i ≤ p) ∨ (p < 0 ∧ p ≤ z i)) :
    srwHeat 5 n (z - (2 * p) • unit i) ≤ srwHeat 5 n z := by
  induction n generalizing z with
  | zero =>
      have hne : z - (2 * p) • unit i ≠ 0 := by
        intro he
        have hi := congrFun he i
        simp only [Pi.sub_apply, Pi.smul_apply, unit, Pi.single_eq_same, smul_eq_mul, mul_one,
          Pi.zero_apply] at hi
        rcases hz with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [srwHeat_zero, ite_eq_right hne]
      exact srwHeat_nonneg 0 z
  | succ n ih =>
      by_cases he : z i = p
      · have hflip : z - (2 * p) • unit i = flipCoordinate i z := by
          funext k
          by_cases hk : k = i
          · subst k
            simp [flipCoordinate, unit, he]
            ring
          · simp [flipCoordinate, Function.update_of_ne hk, unit, Pi.single_eq_of_ne hk]
        rw [hflip, srwHeat_flipCoordinate]
      · rw [srwHeat_succ, srwHeat_succ, LatticeProb.walkOp, LatticeProb.walkOp]
        apply div_le_div_of_nonneg_right _ (by positivity)
        unfold nbrSum
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [show z - (2 * p) • unit i + unit k = z + unit k - (2 * p) • unit i by abel,
          show z - (2 * p) • unit i - unit k = z - unit k - (2 * p) • unit i by abel]
        have hk := unit_bounds k i
        apply add_le_add <;> apply ih <;> simp only [Pi.add_apply, Pi.sub_apply]
        all_goals rcases hz with ⟨hp, hz⟩ | ⟨hp, hz⟩
        all_goals first | exact Or.inl ⟨hp, by omega⟩ | exact Or.inr ⟨hp, by omega⟩

/-- The free Green function minus its image across the plane `z i = p`.
The normalization matches the network Laplacian, which sums ten differences. -/
private def reflectedGreen (i : Fin 5) (p : ℤ) (z : Site 5) : ℝ :=
  (1 / 10) * (srwGreenInf 5 z - srwGreenInf 5 (z - (2 * p) • unit i))

private theorem reflectedGreen_nonneg (i : Fin 5) (p : ℤ) {z : Site 5}
    (hz : (0 < p ∧ z i ≤ p) ∨ (p < 0 ∧ p ≤ z i)) :
    0 ≤ reflectedGreen i p z := by
  unfold reflectedGreen
  refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
  exact (summable_srwHeat (by decide : 3 ≤ 5) _).tsum_le_tsum
    (fun n => srwHeat_reflected_le i p n hz) (summable_srwHeat (by decide : 3 ≤ 5) _)

private def boxGreen (r : ℕ) : Site 5 → ℝ :=
  LatticeProb.Graph.killedGreenReal (lattice 5) (centeredBox r : Set (Site 5)) 0

private theorem boxGreen_nonneg (r : ℕ) (z : Site 5) : 0 ≤ boxGreen r z := by
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (centeredBox r)
  exact killedGreenReal_nonneg (LatticeProb.Graph.Zd.latticeConnected 5) (centeredBox r) hq 0 z

private theorem boxGreen_zero {r : ℕ} {z : Site 5} (hz : z ∉ centeredBox r) :
    boxGreen r z = 0 := by
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (centeredBox r)
  exact killedGreenReal_eq_zero_of_not_mem (LatticeProb.Graph.Zd.latticeConnected 5)
    (centeredBox r) hq hz 0

private theorem boxGreen_laplacian {r : ℕ} {z : Site 5} (hz : z ∈ centeredBox r) :
    netLaplacian (lattice 5) (unitCond (lattice 5)) (boxGreen r) z =
      -(if z = 0 then 1 else 0) := by
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (centeredBox r)
  rw [netLaplacian_unitCond]
  have hL := laplacian_killedGreenReal (LatticeProb.Graph.Zd.latticeConnected 5) (centeredBox r)
    (zero_mem_centeredBox r) hq hz
  by_cases h : z = 0 <;> simpa [boxGreen, h] using hL

private theorem boxGreen_le_reflected {r : ℕ} (i : Fin 5) (p : ℤ)
    (hp : p = (r : ℤ) + 1 ∨ p = -(r : ℤ) - 1) {z : Site 5} (hz : z ∈ centeredBox r) :
    boxGreen r z ≤ reflectedGreen i p z := by
  let T := centeredBox (r + 1)
  let f (y : Site 5) := if y ∈ T then reflectedGreen i p y else 0
  have hnonneg (y : Site 5) : 0 ≤ f y := by
    dsimp only [f]
    by_cases hy : y ∈ T
    · rw [ite_eq_left hy]
      apply reflectedGreen_nonneg
      have h := mem_centeredBox.mp hy i
      rcases hp with hp | hp
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · rw [ite_eq_right hy]
  have hf (y : Site 5) (hy : y ∈ centeredBox r) :
      netLaplacian (lattice 5) (unitCond (lattice 5)) f y = -(if y = 0 then 1 else 0) := by
    have hyT : y ∈ T := centeredBox_mono (Nat.le_succ _) hy
    have hloc : netLaplacian (lattice 5) (unitCond (lattice 5)) f y =
        netLaplacian (lattice 5) (unitCond (lattice 5)) (reflectedGreen i p) y := by
      unfold netLaplacian
      refine Finset.sum_congr rfl (fun w hw => ?_)
      have hwT : w ∈ T := neighbor_mem_centeredBox_succ hy ((SimpleGraph.mem_neighborFinset
        (lattice 5) y w).mp hw)
      simp [f, hyT, hwT]
    have hne : y ≠ (2 * p) • unit i := by
      intro he
      have hi := congrFun he i
      have hb := mem_centeredBox.mp hy i
      simp only [Pi.smul_apply, unit, Pi.single_eq_same, smul_eq_mul, mul_one] at hi
      rcases hp with hp | hp <;> omega
    have hfree : netLaplacian (lattice 5) (unitCond (lattice 5)) (srwGreenInf 5) y =
        -10 * (if y = 0 then 1 else 0) := by
      simpa only [sub_zero] using freeGreen_laplacian 0 y
    rw [hloc]
    change netLaplacian (lattice 5) (unitCond (lattice 5))
      (fun z => (1 / 10) * (srwGreenInf 5 z - srwGreenInf 5 (z - (2 * p) • unit i))) y = _
    rw [netLaplacian_smul, netLaplacian_sub, hfree, freeGreen_laplacian, ite_eq_right hne]
    ring
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (centeredBox r)
  have hcompare := le_of_harmonicOn (LatticeProb.Graph.Zd.latticeConnected 5)
    isCond_unitCond (centeredBox r) ∅ (fun y => boxGreen r y - f y) 0 hq
    (fun y hy _ => by rw [netLaplacian_sub, boxGreen_laplacian hy, hf y hy, sub_self])
    (fun y hy => by rw [boxGreen_zero hy, zero_sub]; exact neg_nonpos.mpr (hnonneg y))
    (by simp)
  have hzT : z ∈ T := centeredBox_mono (Nat.le_succ _) hz
  simpa [f, hzT, sub_nonpos] using hcompare z

private theorem exists_freeGreen_gradient :
    ∃ C : ℝ, 0 < C ∧ ∀ y z : Site 5, (lattice 5).Adj y z →
      |srwGreenInf 5 y - srwGreenInf 5 z| ≤ C / (1 + (graphNorm y : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hgrad⟩ := exists_srwGreen_gradient 5 (by decide)
  refine ⟨C, hC, fun y z hyz => ?_⟩
  have hmem := LatticeProb.Graph.Zd.mem_nbrFinset.mpr (LatticeProb.Graph.Zd.adj_iff.mp hyz)
  have hlim := ((tendsto_srwGreen (by decide : 3 ≤ 5) y).sub
    (tendsto_srwGreen (by decide : 3 ≤ 5) z)).abs
  have hle := le_of_tendsto' hlim (fun m => hgrad m y z hmem)
  rw [show (1 - ((5 : ℕ) : ℝ)) = -(4 : ℝ) by norm_num,
    Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← div_eq_mul_inv] at hle
  exact hle

/-- A point one step from a face has killed Green function bounded by two
free Green function differences in the normal direction. -/
private theorem boxGreen_face_bound {C : ℝ} (hC : 0 < C)
    (hgrad : ∀ y z : Site 5, (lattice 5).Adj y z →
      |srwGreenInf 5 y - srwGreenInf 5 z| ≤ C / (1 + (graphNorm y : ℝ)) ^ 4)
    {r : ℕ} {y : Site 5} (hy : y ∈ centeredBox r) (i : Fin 5) (sign : ℤ)
    (hsign : sign = 1 ∨ sign = -1) (hface : y i = sign * (r : ℤ)) :
    boxGreen r y ≤ (2 * C / 10) / ((r : ℝ) + 1) ^ 4 := by
  let p := sign * ((r : ℤ) + 1)
  let e : Site 5 := sign • unit i
  have hp : p = (r : ℤ) + 1 ∨ p = -(r : ℤ) - 1 := by
    rcases hsign with rfl | rfl
    · left
      simp [p]
    · right
      simp [p]
      ring
  have he (z : Site 5) : (lattice 5).Adj z (z + e) := by
    apply LatticeProb.Graph.Zd.adj_iff.mpr
    refine ⟨i, ?_⟩
    rcases hsign with rfl | rfl
    · left
      simp [e]
    · right
      simp [e, sub_eq_add_neg]
  have hrefl : y - (2 * p) • unit i = flipCoordinate i (y + e + e) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [flipCoordinate, e, p, unit, hface]
      ring
    · simp [flipCoordinate, e, Function.update_of_ne hk, unit, Pi.single_eq_of_ne hk]
  have hdecay (z : Site 5) (hz : (r : ℤ) ≤ |z i|) :
      |srwGreenInf 5 z - srwGreenInf 5 (z + e)| ≤ C / ((r : ℝ) + 1) ^ 4 := by
    have hnorm : r ≤ graphNorm z := by
      have hle : r ≤ (z i).natAbs := by rwa [← Int.natCast_natAbs, Nat.cast_le] at hz
      exact hle.trans (Finset.single_le_sum (fun j _ => Nat.zero_le ((z j).natAbs))
        (Finset.mem_univ i))
    have hreal : (r : ℝ) ≤ (graphNorm z : ℝ) := by exact_mod_cast hnorm
    exact (hgrad z (z + e) (he z)).trans
      (div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) _))
  have h₁ : (r : ℤ) ≤ |y i| := by
    rw [hface]
    rcases hsign with rfl | rfl <;> simp
  have h₂ : (r : ℤ) ≤ |(y + e) i| := by
    have heval : (y + e) i = sign * ((r : ℤ) + 1) := by
      simp [e, unit, hface]
      ring
    have habs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
    rw [heval, abs_mul, habs, one_mul, abs_of_nonneg (by omega)]
    omega
  have hbound := boxGreen_le_reflected i p hp hy
  unfold reflectedGreen at hbound
  rw [hrefl, srwGreenInf_flipCoordinate] at hbound
  have hstep₁ := (le_abs_self _).trans (hdecay y h₁)
  have hstep₂ := (le_abs_self _).trans (hdecay (y + e) h₂)
  rw [show (2 * C / 10) / ((r : ℝ) + 1) ^ 4 =
    (1 / 10) * (C / ((r : ℝ) + 1) ^ 4 + C / ((r : ℝ) + 1) ^ 4) by ring]
  linarith only [hbound, hstep₁, hstep₂]

private theorem exists_face_of_adj_outside {r : ℕ} {y z : Site 5}
    (hy : y ∈ centeredBox r) (hz : z ∉ centeredBox r) (hyz : (lattice 5).Adj y z) :
    ∃ i, y i = (r : ℤ) ∨ y i = -(r : ℤ) := by
  rw [mem_centeredBox] at hy hz
  push Not at hz
  obtain ⟨j, hj⟩ := hz
  obtain ⟨i, rfl | rfl⟩ := LatticeProb.Graph.Zd.adj_iff.mp hyz
  · refine ⟨i, Or.inl ?_⟩
    by_cases hji : j = i
    · subst j
      have hi := hy i
      simp only [Pi.add_apply, unit, Pi.single_eq_same] at hj
      omega
    · simp only [Pi.add_apply, unit, Pi.single_eq_of_ne hji, add_zero] at hj
      have := hy j
      omega
  · refine ⟨i, Or.inr ?_⟩
    by_cases hji : j = i
    · subst j
      have hi := hy i
      simp only [Pi.sub_apply, unit, Pi.single_eq_same] at hj
      omega
    · simp only [Pi.sub_apply, unit, Pi.single_eq_of_ne hji, sub_zero] at hj
      have := hy j
      omega

private theorem boxGreen_boundary_laplacian_le {C : ℝ} (hC : 0 < C)
    (hgrad : ∀ y z : Site 5, (lattice 5).Adj y z →
      |srwGreenInf 5 y - srwGreenInf 5 z| ≤ C / (1 + (graphNorm y : ℝ)) ^ 4)
    {r : ℕ} {z : Site 5} (hz : z ∉ centeredBox r) :
    netLaplacian (lattice 5) (unitCond (lattice 5)) (boxGreen r) z ≤
      2 * C / ((r : ℝ) + 1) ^ 4 := by
  let K := (2 * C / 10) / ((r : ℝ) + 1) ^ 4
  have hK (y : Site 5) (hzy : (lattice 5).Adj z y) : boxGreen r y ≤ K := by
    by_cases hy : y ∈ centeredBox r
    · obtain ⟨i, hi | hi⟩ := exists_face_of_adj_outside hy hz hzy.symm
      · exact boxGreen_face_bound hC hgrad hy i 1 (Or.inl rfl) (by simpa using hi)
      · exact boxGreen_face_bound hC hgrad hy i (-1) (Or.inr rfl) (by simpa using hi)
    · rw [boxGreen_zero hy]
      dsimp [K]
      positivity
  rw [lattice_laplacian, boxGreen_zero hz, mul_zero, sub_zero]
  calc
    nbrSum (boxGreen r) z ≤ ∑ _ : Fin 5, (K + K) := by
      refine Finset.sum_le_sum (fun i _ => add_le_add ?_ ?_)
      · exact hK _ ⟨i, Or.inl rfl⟩
      · exact hK _ (LatticeProb.Graph.Zd.adj_iff.mpr ⟨i, Or.inr rfl⟩)
    _ = _ := by simp [nsmul_eq_mul, K]; ring

/-- Green's identity bounds a nonnegative subharmonic function at the centre by
its values on the exit shell, weighted by the outward flux of the killed Green function. -/
private theorem subharmonic_shell_bound {C : ℝ} (hC : 0 < C)
    (hgrad : ∀ y z : Site 5, (lattice 5).Adj y z →
      |srwGreenInf 5 y - srwGreenInf 5 z| ≤ C / (1 + (graphNorm y : ℝ)) ^ 4)
    {u : Site 5 → ℝ} (hu : ∀ z, 0 ≤ u z) (r : ℕ)
    (hsub : ∀ z ∈ centeredBox r, 10 * u z ≤ nbrSum u z) :
    u 0 ≤ (2 * C / ((r : ℝ) + 1) ^ 4) * ∑ z ∈ centeredBox (r + 1) \ centeredBox r, u z := by
  let G := lattice 5
  let B := centeredBox r
  let T := centeredBox (r + 1)
  let S := nbhd G T
  let w (z : Site 5) := if z ∈ T then u z else 0
  let g := boxGreen r
  have hBT : B ⊆ T := centeredBox_mono (Nat.le_succ _)
  have hTS : T ⊆ S := subset_nbhd T
  have hTnb (y : Site 5) (hy : y ∈ T) (z : Site 5) (hyz : G.Adj y z) : z ∈ S :=
    mem_nbhd_of_adj hy hyz
  have hwT (z : Site 5) (hz : z ∈ T) : w z = u z := ite_eq_left hz
  have hwL (z : Site 5) (hz : z ∈ B) :
      netLaplacian G (unitCond G) w z = netLaplacian G (unitCond G) u z := by
    unfold netLaplacian
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [hwT z (hBT hz), hwT y (neighbor_mem_centeredBox_succ hz
      ((G.mem_neighborFinset z y).mp hy))]
  have hleft := formOn_eq_neg_two_mul (G := G) isCond_unitCond S B w g
    (fun z hz => boxGreen_zero hz) (hBT.trans hTS) (fun y hy z hyz => hTnb y (hBT hy) z hyz)
  have hright := formOn_eq_neg_two_mul (G := G) isCond_unitCond S T g w
    (fun z hz => ite_eq_right hz) hTS hTnb
  have hsum_nonneg : 0 ≤ ∑ z ∈ T, w z * netLaplacian G (unitCond G) g z := by
    have hpos : 0 ≤ ∑ z ∈ B, g z * netLaplacian G (unitCond G) w z := by
      apply Finset.sum_nonneg
      intro z hz
      apply mul_nonneg (boxGreen_nonneg r z)
      rw [hwL z hz, lattice_laplacian]
      exact sub_nonneg.mpr (hsub z hz)
    linarith only [hleft, hright, hpos, formOn_comm (G := G) (unitCond G) S w g]
  have hinner : (∑ z ∈ B, w z * netLaplacian G (unitCond G) g z) = -u 0 := by
    calc
      _ = ∑ z ∈ B, (if z = 0 then -u 0 else 0) := by
        refine Finset.sum_congr rfl (fun z hz => ?_)
        rw [hwT z (hBT hz), boxGreen_laplacian hz]
        split_ifs with h
        · subst z
          ring
        · ring
      _ = _ := by rw [Finset.sum_ite_eq', ite_eq_left (zero_mem_centeredBox r)]
  rw [← Finset.sum_sdiff hBT, hinner] at hsum_nonneg
  calc
    u 0 ≤ ∑ z ∈ T \ B, w z * netLaplacian G (unitCond G) g z := by linarith only [hsum_nonneg]
    _ ≤ ∑ z ∈ T \ B, (2 * C / ((r : ℝ) + 1) ^ 4) * u z := by
      refine Finset.sum_le_sum (fun z hz => ?_)
      obtain ⟨hzT, hzB⟩ := Finset.mem_sdiff.mp hz
      rw [hwT z hzT, mul_comm (u z)]
      exact mul_le_mul_of_nonneg_right (boxGreen_boundary_laplacian_le hC hgrad hzB) (hu z)
    _ = _ := (Finset.mul_sum ..).symm

private theorem subharmonic_box_mean {C : ℝ} (hC : 0 < C)
    (hgrad : ∀ y z : Site 5, (lattice 5).Adj y z →
      |srwGreenInf 5 y - srwGreenInf 5 z| ≤ C / (1 + (graphNorm y : ℝ)) ^ 4)
    {u : Site 5 → ℝ} (hu : ∀ z, 0 ≤ u z) {s : ℕ} (hs : 1 ≤ s)
    (hsub : ∀ z ∈ centeredBox (s - 1), 10 * u z ≤ nbrSum u z) :
    u 0 ≤ (64 * C / (s : ℝ) ^ 5) * ∑ z ∈ centeredBox s, u z := by
  let radii := Finset.Ico (s / 2) s
  let shell (r : ℕ) := centeredBox (r + 1) \ centeredBox r
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hpos (r : ℕ) : 0 < ((r : ℝ) + 1) ^ 4 := by positivity
  have hbound (r : ℕ) (hr : r ∈ radii) :
      u 0 ≤ (32 * C / (s : ℝ) ^ 4) * ∑ z ∈ shell r, u z := by
    have hrange := Finset.mem_Ico.mp hr
    have hsize : (s : ℝ) ≤ 2 * ((r : ℝ) + 1) := by
      exact_mod_cast (show s ≤ 2 * (r + 1) by omega)
    have hcoef : 2 * C / ((r : ℝ) + 1) ^ 4 ≤ 32 * C / (s : ℝ) ^ 4 := by
      apply (div_le_div_iff₀ (hpos r) (by positivity)).mpr
      have hp := pow_le_pow_left₀ hspos.le hsize 4
      rw [mul_pow] at hp
      norm_num at hp
      nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * C by positivity)]
    exact (subharmonic_shell_bound hC hgrad hu r
      (fun z hz => hsub z (centeredBox_mono (by omega) hz))).trans
      (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg (fun z _ => hu z)))
  have hdisj : (radii : Set ℕ).PairwiseDisjoint shell := by
    intro r _ t _ hne
    refine Finset.disjoint_left.mpr (fun z hz hz' => ?_)
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hz₁', hz₂'⟩ := Finset.mem_sdiff.mp hz'
    rcases lt_or_gt_of_ne hne with h | h
    · exact hz₂' (centeredBox_mono (by omega) hz₁)
    · exact hz₂ (centeredBox_mono (by omega) hz₁')
  have hunion : radii.biUnion shell ⊆ centeredBox s := by
    intro z hz
    obtain ⟨r, hr, hz⟩ := Finset.mem_biUnion.mp hz
    have hr' := (Finset.mem_Ico.mp hr).2
    exact centeredBox_mono (by omega) (Finset.mem_sdiff.mp hz).1
  have htotal : (∑ r ∈ radii, ∑ z ∈ shell r, u z) ≤ ∑ z ∈ centeredBox s, u z := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hunion (fun z _ _ => hu z)
  have hsum : (radii.card : ℝ) * u 0 ≤ (32 * C / (s : ℝ) ^ 4) * ∑ z ∈ centeredBox s, u z := by
    calc
      _ = ∑ _ ∈ radii, u 0 := by simp [nsmul_eq_mul]
      _ ≤ ∑ r ∈ radii, (32 * C / (s : ℝ) ^ 4) * ∑ z ∈ shell r, u z :=
        Finset.sum_le_sum hbound
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htotal (by positivity)
  have hcard : (s : ℝ) ≤ 2 * (radii.card : ℝ) := by
    exact_mod_cast (show s ≤ 2 * radii.card by dsimp [radii]; rw [Nat.card_Ico]; omega)
  calc
    u 0 = ((s : ℝ) * u 0) / s := by field_simp
    _ ≤ (2 * ((32 * C / (s : ℝ) ^ 4) * ∑ z ∈ centeredBox s, u z)) / s := by
      have hm := mul_le_mul_of_nonneg_right hcard (hu 0)
      exact div_le_div_of_nonneg_right (by linarith only [hm, hsum]) hspos.le
    _ = _ := by field_simp; ring

private theorem mem_fivefold_of_offset {a x z : Site 5} {s r : ℕ}
    (hx : x ∈ sideCube a s 0) (hz : z ∈ centeredBox r) (hr : r ≤ 2 * s) :
    x + z ∈ sideCube a s (2 * s) := by
  rw [mem_centeredBox] at hz
  simp only [sideCube, Finset.mem_Icc, Pi.le_def, Nat.cast_zero, sub_zero, add_zero] at hx ⊢
  constructor <;> intro i <;> have hl := hx.1 i <;> have hu := hx.2 i <;>
    have hb := hz i <;> simp only [Pi.add_apply, Nat.cast_mul, Nat.cast_ofNat] <;> omega

private theorem sq_nbrSum_le (v : Site 5 → ℝ) (z : Site 5) :
    (nbrSum v z) ^ 2 ≤ 10 * nbrSum (fun y => (v y) ^ 2) z := by
  simp only [nbrSum_eq_sum_dir]
  simpa [Fintype.card_prod] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a : Dir 5 => v (z + dirVec a)))

theorem fullCubeGradientEstimate_proved : BRW.Five.FullCubeGradientEstimate := by
  obtain ⟨C, hC, hgrad⟩ := exists_freeGreen_gradient
  refine ⟨64 * C, by positivity, ?_⟩
  intro ω
  unfold FullCubeGradient
  intro n a s hs
  dsimp only
  intro hroot hfull x hx i
  let Q := sideCube a s (2 * s)
  let f := traceKilledVoltage 0 ω n
  let v (z : Site 5) := f (x + z) - f (x + (z + unit i))
  let u (z : Site 5) := (v z) ^ 2
  have hvoltage (z : Site 5) (hz : z ∈ centeredBox s) :
      nbrSum f (x + z) = (10 + killingRate n) * f (x + z) := by
    apply traceKilledVoltage_nbrSum hfull hroot n (mem_fivefold_of_offset hx hz (by omega))
    intro y hy
    obtain ⟨j, rfl | rfl⟩ := LatticeProb.Graph.Zd.adj_iff.mp hy
    · rw [add_assoc]
      exact mem_fivefold_of_offset hx
        (neighbor_mem_centeredBox_succ hz ⟨j, Or.inl rfl⟩) (by omega)
    · rw [add_sub_assoc]
      exact mem_fivefold_of_offset hx
        (neighbor_mem_centeredBox_succ hz (LatticeProb.Graph.Zd.adj_iff.mpr ⟨j, Or.inr rfl⟩))
        (by omega)
  have hsub (z : Site 5) (hz : z ∈ centeredBox (s - 1)) : 10 * u z ≤ nbrSum u z := by
    have hz' : z ∈ centeredBox s := centeredBox_mono (by omega) hz
    have hzi : z + unit i ∈ centeredBox s := centeredBox_mono (by omega)
      (neighbor_mem_centeredBox_succ hz ⟨i, Or.inl rfl⟩)
    have hswap (y : Site 5) : x + unit i + y = x + (y + unit i) := by abel
    have heq : nbrSum v z = (10 + killingRate n) * v z := by
      calc
        nbrSum v z = nbrSum (fun y => f (x + y) - f (x + unit i + y)) z := by simp only [v, hswap]
        _ = nbrSum f (x + z) - nbrSum f (x + (z + unit i)) := by
          rw [nbrSum_subtract, nbrSum_translate, nbrSum_translate, hswap]
        _ = _ := by rw [hvoltage z hz', hvoltage (z + unit i) hzi]; unfold v; ring
    have hj := sq_nbrSum_le v z
    rw [heq, mul_pow] at hj
    have hsq : (10 : ℝ) ^ 2 ≤ (10 + killingRate n) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_right (killingRate_pos n).le) _
    have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (v z))
    change 10 * (v z) ^ 2 ≤ nbrSum (fun y => (v y) ^ 2) z
    linarith only [hm, hj]
  have henergy : (∑ z ∈ centeredBox s, u z) ≤ latticeBoxEnergy Q f := by
    unfold latticeBoxEnergy
    refine Finset.sum_le_sum_of_injOn (fun z => x + z)
      (fun _ _ _ _ h => add_left_cancel h) ?_ ?_ ?_
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact mem_fivefold_of_offset hx hz (by omega)
    · intro z hz
      have hzi : (x + z) + unit i ∈ Q := by
        rw [add_assoc]
        exact mem_fivefold_of_offset hx
          (neighbor_mem_centeredBox_succ hz ⟨i, Or.inl rfl⟩) (by omega)
      let e (j : Fin 5) : ℝ :=
        if (x + z) + unit j ∈ Q then (f (x + z) - f ((x + z) + unit j)) ^ 2 else 0
      have he : u z = e i := by
        dsimp only [e]
        rw [ite_eq_left hzi, add_assoc]
      rw [he]
      exact Finset.single_le_sum (f := e) (fun j _ => by dsimp [e]; split_ifs <;> positivity)
        (Finset.mem_univ i)
    · exact fun y _ _ => Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
  have hmean := subharmonic_box_mean hC hgrad (fun z => sq_nonneg (v z)) hs hsub
  have hcoef : 0 ≤ 64 * C / (s : ℝ) ^ 5 := by positivity
  simpa only [u, v, add_zero, zero_add] using
    hmean.trans (mul_le_mul_of_nonneg_left henergy hcoef)

#print axioms fullCubeGradientEstimate_proved

end BRW.Five

namespace BRW.Five

/-- Every neighbour is present in a full neighbourhood, so the trace
Laplacian becomes the same constant-coefficient lattice operator at both ends. -/
private theorem traceVoltageAt_nbrSum {ω : SpatialSample 5} {Q : Finset (Site 5)}
    (hfull : full ω Q) (hroot : (0 : Site 5) ∉ Q) (η : ℝ) (hη : 0 < η) {x : Site 5}
    (hx : x ∈ Q) (hnb : ∀ y, (lattice 5).Adj x y → y ∈ Q) :
    nbrSum (traceVoltageAt 0 ω η hη) x = (10 + η) * traceVoltageAt 0 ω η hη x := by
  let G := spatialTrace 0 ω
  have hadj : (lattice 5).Adj x (x + unit 0) := ⟨0, Or.inl rfl⟩
  have hxV := (visited_of_present (hfull x hx _ (hnb _ hadj) hadj)).1
  let xv : visitedSites 0 ω := ⟨x, hxV⟩
  let emb : visitedSites 0 ω ↪ Site 5 := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (G.neighborFinset xv).map emb = (lattice 5).neighborFinset x := by
    ext y
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨yv, hy, rfl⟩
      exact hy.1
    · intro hy
      have hbond := hfull x hx y (hnb y hy) hy
      exact ⟨⟨y, (visited_of_present hbond).2⟩, hbond, rfl⟩
  have hLap : netLaplacian G (unitCond G) (voltageAt G (traceRoot 0 ω) η hη) xv =
      netLaplacian (lattice 5) (unitCond (lattice 5)) (traceVoltageAt 0 ω η hη) x := by
    rw [netLaplacian_unitCond, netLaplacian_unitCond, LatticeProb.Graph.laplacian,
      LatticeProb.Graph.laplacian, ← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    change _ = traceVoltageAt 0 ω η hη y.val - traceVoltageAt 0 ω η hη xv.val
    rw [traceVoltageAt_coe, traceVoltageAt_coe]
  have hne : xv ≠ traceRoot 0 ω := by
    intro he
    have hx0 : x = 0 := congrArg Subtype.val he
    exact hroot (hx0 ▸ hx)
  have hEq := voltageAt_laplacian G (traceRoot 0 ω) η hη hne
  rw [hLap, lattice_laplacian, ← traceVoltageAt_coe 0 ω η hη xv] at hEq
  change _ = η * traceVoltageAt 0 ω η hη x at hEq
  linarith only [hEq]

/-- Lemma 4.5 for all positive killing rates. The Green gradient constant
is chosen before the sample, the rate and the cube. -/
theorem fullCubeGradient_allRates :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : SpatialSample 5) (η : ℝ) (hη : 0 < η)
      (a : Site 5) (s : ℕ), 1 ≤ s →
      let Q := sideCube a s (2*s)
      let h := traceVoltageAt 0 ω η hη
      (0 : Site 5) ∉ Q → full ω Q → ∀ x ∈ sideCube a s 0, ∀ i : Fin 5,
        (h x - h (x + unit i))^2 ≤ C / (s : ℝ)^5 * latticeBoxEnergy Q h := by
  obtain ⟨C, hC, hgrad⟩ := exists_freeGreen_gradient
  refine ⟨64 * C, by positivity, ?_⟩
  intro ω η hη a s hs
  dsimp only
  intro hroot hfull x hx i
  let Q := sideCube a s (2 * s)
  let f := traceVoltageAt 0 ω η hη
  let v (z : Site 5) := f (x + z) - f (x + (z + unit i))
  let u (z : Site 5) := (v z) ^ 2
  have hvoltage (z : Site 5) (hz : z ∈ centeredBox s) :
      nbrSum f (x + z) = (10 + η) * f (x + z) := by
    apply traceVoltageAt_nbrSum hfull hroot η hη (mem_fivefold_of_offset hx hz (by omega))
    intro y hy
    obtain ⟨j, rfl | rfl⟩ := LatticeProb.Graph.Zd.adj_iff.mp hy
    · rw [add_assoc]
      exact mem_fivefold_of_offset hx
        (neighbor_mem_centeredBox_succ hz ⟨j, Or.inl rfl⟩) (by omega)
    · rw [add_sub_assoc]
      exact mem_fivefold_of_offset hx
        (neighbor_mem_centeredBox_succ hz (LatticeProb.Graph.Zd.adj_iff.mpr ⟨j, Or.inr rfl⟩))
        (by omega)
  have hsub (z : Site 5) (hz : z ∈ centeredBox (s - 1)) : 10 * u z ≤ nbrSum u z := by
    have hz' : z ∈ centeredBox s := centeredBox_mono (by omega) hz
    have hzi : z + unit i ∈ centeredBox s := centeredBox_mono (by omega)
      (neighbor_mem_centeredBox_succ hz ⟨i, Or.inl rfl⟩)
    have hswap (y : Site 5) : x + unit i + y = x + (y + unit i) := by abel
    have heq : nbrSum v z = (10 + η) * v z := by
      calc
        nbrSum v z = nbrSum (fun y => f (x + y) - f (x + unit i + y)) z := by simp only [v, hswap]
        _ = nbrSum f (x + z) - nbrSum f (x + (z + unit i)) := by
          rw [nbrSum_subtract, nbrSum_translate, nbrSum_translate, hswap]
        _ = _ := by rw [hvoltage z hz', hvoltage (z + unit i) hzi]; unfold v; ring
    have hj := sq_nbrSum_le v z
    rw [heq, mul_pow] at hj
    have hsq : (10 : ℝ) ^ 2 ≤ (10 + η) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_right hη.le) _
    have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (v z))
    change 10 * (v z) ^ 2 ≤ nbrSum (fun y => (v y) ^ 2) z
    linarith only [hm, hj]
  have henergy : (∑ z ∈ centeredBox s, u z) ≤ latticeBoxEnergy Q f := by
    unfold latticeBoxEnergy
    refine Finset.sum_le_sum_of_injOn (fun z => x + z)
      (fun _ _ _ _ h => add_left_cancel h) ?_ ?_ ?_
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact mem_fivefold_of_offset hx hz (by omega)
    · intro z hz
      have hzi : (x + z) + unit i ∈ Q := by
        rw [add_assoc]
        exact mem_fivefold_of_offset hx
          (neighbor_mem_centeredBox_succ hz ⟨i, Or.inl rfl⟩) (by omega)
      let e (j : Fin 5) : ℝ :=
        if (x + z) + unit j ∈ Q then (f (x + z) - f ((x + z) + unit j)) ^ 2 else 0
      have he : u z = e i := by
        dsimp only [e]
        rw [ite_eq_left hzi, add_assoc]
      rw [he]
      exact Finset.single_le_sum (f := e) (fun j _ => by dsimp [e]; split_ifs <;> positivity)
        (Finset.mem_univ i)
    · exact fun y _ _ => Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
  have hmean := subharmonic_box_mean hC hgrad (fun z => sq_nonneg (v z)) hs hsub
  have hcoef : 0 ≤ 64 * C / (s : ℝ) ^ 5 := by positivity
  simpa only [u, v, add_zero, zero_add] using
    hmean.trans (mul_le_mul_of_nonneg_left henergy hcoef)

end BRW.Five
