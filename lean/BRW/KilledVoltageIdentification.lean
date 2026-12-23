module

public import BRW.KilledTraceVoltage
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-! Identification of the variational voltage with the first-step hitting
probabilities of the walk with killing conductance η at each vertex. -/

noncomputable section
open LatticeProb LatticeProb.Network Filter
open scoped ENNReal Topology Classical

namespace BRW

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

private def siteCost (η : ℝ) (f : V → ℝ) (x : V) :=
  (∑ y ∈ G.neighborFinset x, unitCond G x y * (f x - f y) ^ 2) / 2 + η * (f x) ^ 2

private theorem siteCost_nonneg {η : ℝ} (hη : 0 ≤ η) (f : V → ℝ) (x : V) :
    0 ≤ siteCost G η f x :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun y _ =>
    mul_nonneg ((isCond_unitCond (G := G)).nonneg x y) (sq_nonneg _)) (by norm_num))
    (mul_nonneg hη (sq_nonneg _))

private theorem energy_eq_tsum_siteCost {η : ℝ} (hη : 0 ≤ η) (f : V → ℝ) :
    penalizedTraceEnergy G η f = ∑' x, ENNReal.ofReal (siteCost G η f x) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  unfold penalizedTraceEnergy
  congr 1
  ext S : 1
  exact ENNReal.ofReal_sum_of_nonneg fun x _ => siteCost_nonneg G hη f x

private theorem sum_siteCost (η : ℝ) (f : V → ℝ) (S : Finset V) :
    ∑ x ∈ S, siteCost G η f x = energyOn G (unitCond G) S f / 2 + η * ∑ x ∈ S, (f x)^2 := by
  simp only [siteCost, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, energyOn_eq_sum]

private theorem compare_on_finite_set {η : ℝ} (hη : 0 ≤ η) (S : Finset V) (f g : V → ℝ)
    (hfin : penalizedTraceEnergy G η f ≠ ⊤)
    (hmin : penalizedTraceEnergy G η f ≤ penalizedTraceEnergy G η g)
    (heq : ∀ x, x ∉ S → siteCost G η g x = siteCost G η f x) :
    ∑ x ∈ S, siteCost G η f x ≤ ∑ x ∈ S, siteCost G η g x := by
  let F (h : V → ℝ) (x : V) := ENNReal.ofReal (siteCost G η h x)
  have hsplit (h : V → ℝ) : ∑ x ∈ S, F h x + ∑' x : ↥(S : Set V)ᶜ, F h x =
      penalizedTraceEnergy G η h :=
    (ENNReal.sum_add_tsum_compl S _).trans (energy_eq_tsum_siteCost G hη h).symm
  have htail : (∑' x : ↥(S : Set V)ᶜ, F g x) = ∑' x : ↥(S : Set V)ᶜ, F f x :=
    tsum_congr fun x => congrArg ENNReal.ofReal (heq x x.property)
  have htailfin : (∑' x : ↥(S : Set V)ᶜ, F f x) ≠ ⊤ := by
    intro htop
    apply hfin
    rw [← hsplit f, htop, add_top]
  rw [← hsplit f, ← hsplit g, htail] at hmin
  have h := (ENNReal.add_le_add_iff_right htailfin).mp hmin
  change ∑ x ∈ S, ENNReal.ofReal (siteCost G η f x) ≤
    ∑ x ∈ S, ENNReal.ofReal (siteCost G η g x) at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => siteCost_nonneg G hη f x),
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ => siteCost_nonneg G hη g x)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun x _ => siteCost_nonneg G hη g x)).mp h

/-- The first variation at a single vertex of the graph gives equation
(killedharm) of §4.1, with counting measure in the killing term. -/
theorem killedVoltage_harmonic (o : V) (n : ℕ) {x : V} (hxo : x ≠ o) :
    ((G.degree x : ℝ) + killingRate n) * killedVoltage G o n x =
      ∑ y ∈ G.neighborFinset x, killedVoltage G o n y := by
  let h := killedVoltage G o n
  let η := killingRate n
  let S := nbhd G {x}
  have hxS : x ∈ S := subset_nbhd _ (Finset.mem_singleton_self _)
  let L := netLaplacian G (unitCond G) h x
  have hquad (t : ℝ) :
      0 ≤ ((G.degree x : ℝ) + η) * (t*t) + (2 * (η * h x - L)) * t + 0 := by
    let d (v : V) := if v = x then t else 0
    have hd : ∀ u, u ∉ ({x} : Finset V) → d u = 0 := by
      intro u hu
      simp [d, show u ≠ x from fun hu' => hu (hu' ▸ Finset.mem_singleton_self _)]
    have hsum : ∑ u ∈ S, siteCost G η h u ≤ ∑ u ∈ S, siteCost G η (h + d) u := by
      apply compare_on_finite_set G (killingRate_pos n).le S h (h+d)
        (killedVoltage_penalized_ne_top G o n)
        (killedVoltage_minimizes G o n (h+d) (by simp [h, d, hxo.symm, killedVoltage_root]))
      intro u hu
      have hux : u ≠ x := fun hu' => hu (hu' ▸ hxS)
      have ht (v) (hv : v ∈ G.neighborFinset u) : d v = 0 := by
        have hvx : v ≠ x := by
          intro he
          subst v
          exact hu (mem_nbhd_of_adj (Finset.mem_singleton_self x) ((G.mem_neighborFinset u x).mp hv).symm)
        simp [d, hvx]
      unfold siteCost
      simp only [Pi.add_apply, show d u = 0 by simp [d,hux], add_zero]
      rw [Finset.sum_congr rfl fun v hv => by rw [ht v hv, add_zero]]
    have hsupp (v) (hv : v ∈ ({x} : Finset V)) (z) (hz : G.Adj v z) : z ∈ S :=
      mem_nbhd_of_adj hv hz
    have hcross : formOn G (unitCond G) S h d = -2 * (t * L) := by
      rw [formOn_eq_neg_two_mul isCond_unitCond S {x} h d hd (subset_nbhd _) hsupp]
      simp [d,L]
    have hLap : netLaplacian G (unitCond G) d x = -((G.degree x : ℝ) * t) := by
      rw [netLaplacian_unitCond, Graph.laplacian]
      have hterm (y) (hy : y ∈ G.neighborFinset x) : d y - d x = -t := by
        simp [d, ((G.mem_neighborFinset x y).mp hy).ne.symm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      ring
    have hdE : energyOn G (unitCond G) S d = 2 * ((G.degree x : ℝ) * t^2) := by
      rw [energyOn_eq_neg_two_mul isCond_unitCond S {x} d hd (subset_nbhd _) hsupp]
      simp only [Finset.sum_singleton, hLap]
      simp [d]
      ring
    have hmass : ∑ v ∈ S, ((h+d) v)^2 = (∑ v ∈ S, (h v)^2) + (2 * h x * t + t^2) := by
      calc
        _ = ∑ v ∈ S, ((h v)^2 + if v = x then 2 * h x * t + t^2 else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v = x
          · simp [Pi.add_apply, d,hv]
            ring
          · simp [Pi.add_apply, d,hv]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq' S x, ite_eq_left hxS]
    rw [sum_siteCost, sum_siteCost, energyOn_add, hcross, hdE, hmass] at hsum
    linarith only [hsum]
  have hdisc := discrim_le_zero hquad
  simp only [discrim, mul_zero, sub_zero] at hdisc
  have hz : η * h x = L := by linarith only [(sq_nonpos_iff _).mp hdisc]
  dsimp only [L] at hz
  rw [netLaplacian_unitCond, Graph.laplacian, Finset.sum_sub_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at hz
  change ((G.degree x : ℝ) + η) * h x = _
  change ((G.degree x : ℝ) + η) * h x = ∑ y ∈ G.neighborFinset x, h y
  linarith

/-- Finite-horizon probability of hitting the absorbing root before the
cemetery. A move from a nonroot vertex has probability
1 / (deg(x) + η) for each neighbour and η / (deg(x) + η) for killing.
The cemetery has hitting probability zero and therefore drops out of the sum. -/
def hitBeforeKillingBy (η : ℝ) (o : V) : ℕ → V → ℝ
  | 0, x => if x = o then 1 else 0
  | k+1, x => if x = o then 1 else
      (∑ y ∈ G.neighborFinset x, hitBeforeKillingBy η o k y) / ((G.degree x : ℝ) + η)

private theorem compare_hitting_recursion {η : ℝ} (hη : 0 < η) {N : ℝ} (hN : 0 ≤ N)
    (hdeg : ∀ x, (G.degree x : ℝ) ≤ N) (o : V) (f : V → ℝ) (hroot : f o = 1)
    (harm : ∀ x, x ≠ o → ((G.degree x : ℝ) + η) * f x = ∑ y ∈ G.neighborFinset x, f y)
    {M : ℝ} (hM : 0 ≤ M) (habs : ∀ x, |f x| ≤ M) (k : ℕ) (x : V) :
    |f x - hitBeforeKillingBy G η o k x| ≤ M * (N / (N+η)) ^ k := by
  let r := N / (N+η)
  have hr : 0 ≤ r := div_nonneg hN (by linarith)
  change _ ≤ M * r ^ k
  induction k generalizing x with
  | zero =>
      by_cases hxo : x = o
      · subst x
        simpa [hitBeforeKillingBy, hroot] using hM
      · simpa [hitBeforeKillingBy, hxo] using habs x
  | succ k ih =>
      by_cases hxo : x = o
      · subst x
        simpa [hitBeforeKillingBy, hroot] using mul_nonneg hM (pow_nonneg hr (k+1))
      have hden : 0 < (G.degree x : ℝ) + η := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hη
      have hf : f x = (∑ y ∈ G.neighborFinset x, f y) / ((G.degree x : ℝ) + η) :=
        (eq_div_iff hden.ne').mpr (by simpa [mul_comm] using harm x hxo)
      have hratio : (G.degree x : ℝ) / ((G.degree x : ℝ) + η) ≤ r := by
        apply (div_le_div_iff₀ hden (show 0 < N+η by linarith)).mpr
        nlinarith [mul_le_mul_of_nonneg_right (hdeg x) hη.le]
      rw [hitBeforeKillingBy, ite_eq_right hxo, hf, ← sub_div, ← Finset.sum_sub_distrib,
        abs_div, abs_of_pos hden]
      calc
        _ ≤ (∑ y ∈ G.neighborFinset x, |f y - hitBeforeKillingBy G η o k y|) /
            ((G.degree x : ℝ) + η) := div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hden.le
        _ ≤ (∑ _ ∈ G.neighborFinset x, M * r^k) / ((G.degree x : ℝ) + η) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ih y) hden.le
        _ = (M * r^k) * ((G.degree x : ℝ) / ((G.degree x : ℝ) + η)) := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]; ring
        _ ≤ (M * r^k) * r := mul_le_mul_of_nonneg_left hratio (mul_nonneg hM (pow_nonneg hr _))
        _ = _ := by ring

/-- Each bounded normalized solution of the killed harmonic equation is
the limit of the first-step hitting recursion on a bounded-degree graph. -/
theorem hitBeforeKillingBy_tendsto {η : ℝ} (hη : 0 < η) {N : ℝ} (hN : 0 ≤ N)
    (hdeg : ∀ x, (G.degree x : ℝ) ≤ N) (o : V) (f : V → ℝ) (hroot : f o = 1)
    (harm : ∀ x, x ≠ o → ((G.degree x : ℝ) + η) * f x = ∑ y ∈ G.neighborFinset x, f y)
    {M : ℝ} (hM : 0 ≤ M) (habs : ∀ x, |f x| ≤ M) (x : V) :
    Tendsto (fun k => hitBeforeKillingBy G η o k x) atTop (𝓝 (f x)) := by
  have hden : 0 < N + η := by linarith
  have hr := div_nonneg hN hden.le
  have hr1 : N / (N+η) < 1 := (div_lt_one hden).mpr (by linarith)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
  · intro k
    simpa [Real.dist_eq, abs_sub_comm] using
      compare_hitting_recursion G hη hN hdeg o f hroot harm hM habs k x
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).const_mul M

theorem bounded_killed_harmonic_unique {η : ℝ} (hη : 0 < η) {N : ℝ} (hN : 0 ≤ N)
    (hdeg : ∀ x, (G.degree x : ℝ) ≤ N) (o : V) {f g : V → ℝ}
    (hf : f o = 1) (hg : g o = 1)
    (hfH : ∀ x, x ≠ o → ((G.degree x : ℝ) + η) * f x = ∑ y ∈ G.neighborFinset x, f y)
    (hgH : ∀ x, x ≠ o → ((G.degree x : ℝ) + η) * g x = ∑ y ∈ G.neighborFinset x, g y)
    (hfB : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M) (hgB : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M) :
    f = g := by
  obtain ⟨M, hM, hfM⟩ := hfB
  obtain ⟨N', hN', hgN⟩ := hgB
  funext x
  exact tendsto_nhds_unique (hitBeforeKillingBy_tendsto G hη hN hdeg o f hf hfH hM hfM x)
    (hitBeforeKillingBy_tendsto G hη hN hdeg o g hg hgH hN' hgN x)

theorem trace_degree_le {d : ℕ} (y : Site d) (ω : SpatialSample d) (x : visitedSites y ω) :
    (spatialTrace y ω).degree x ≤ 2*d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, traceNeighborFinset_eq]
  unfold traceNeighbors
  apply le_trans (Finset.card_filter_le _ _)
  rw [Finset.card_subtype]
  apply le_trans (Finset.card_filter_le _ _)
  unfold nbrFinset
  calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin d, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = _ := by simp [mul_comm]

/-- On the actual trace, the killed voltage is the limit of the
finite-horizon hitting probabilities. In five dimensions the uniform
maximum degree is ten. -/
theorem trace_hitBeforeKillingBy_tendsto {d : ℕ} (y : Site d) (ω : SpatialSample d) (n : ℕ)
    (x : visitedSites y ω) :
    Tendsto (fun k => hitBeforeKillingBy (spatialTrace y ω) (killingRate n) (traceRoot y ω) k x)
      atTop (𝓝 (traceKilledVoltage y ω n x.val)) := by
  rw [traceKilledVoltage_coe]
  apply hitBeforeKillingBy_tendsto _ (killingRate_pos n) (N := (2*d : ℕ)) (by positivity)
    (fun v => by exact_mod_cast trace_degree_le y ω v) _ _ (killedVoltage_root ..)
    (fun _ hx => killedVoltage_harmonic _ _ _ hx) (M := 1) zero_le_one
  intro v
  have h := killedVoltage_mem_Icc (spatialTrace y ω) (traceRoot y ω) n v
  simpa only [abs_of_nonneg h.1] using h.2

end BRW

namespace BRW

section Voltage
variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (o : V) (η : ℝ) (hη : 0 < η)

theorem voltageAt_harmonic {x : V} (hx : x ≠ o) :
    ((G.degree x : ℝ) + η) * voltageAt G o η hη x =
      ∑ y ∈ G.neighborFinset x, voltageAt G o η hη y := by
  have he := voltageAt_laplacian G o η hη hx
  rw [netLaplacian_unitCond, Graph.laplacian, Finset.sum_sub_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at he
  linarith only [he]

theorem hitBeforeKillingBy_tendsto_voltageAt {N : ℝ} (hN : 0 ≤ N)
    (hdeg : ∀ x, (G.degree x : ℝ) ≤ N) (x : V) :
    Tendsto (fun k => hitBeforeKillingBy G η o k x) atTop (𝓝 (voltageAt G o η hη x)) := by
  apply hitBeforeKillingBy_tendsto G hη hN hdeg o _ (voltageAt_root ..)
    (fun _ hx => voltageAt_harmonic G o η hη hx) (M := 1) zero_le_one
  intro v
  have hv := voltageAt_mem_Icc G o η hη v
  simpa only [abs_of_nonneg hv.1] using hv.2

/-- A lower bound on the number of steps to the root gives the decay in §4.1.
The distance may be any integer function dropping by at most one per edge. -/
theorem voltageAt_le_pow {N : ℝ} (hN : 0 ≤ N) (hdeg : ∀ u, (G.degree u : ℝ) ≤ N)
    (r : V → ℕ) (ho : r o = 0) (hstep : ∀ u v, G.Adj u v → r u ≤ r v + 1)
    (x : V) : voltageAt G o η hη x ≤ (N / (N + η)) ^ r x := by
  let a := N / (N + η)
  have hden := add_pos_of_nonneg_of_pos hN hη
  have ha : 0 ≤ a := div_nonneg hN hden.le
  suffices ∀ m u, m ≤ r u → voltageAt G o η hη u ≤ a ^ m from this _ x le_rfl
  intro m
  induction m with
  | zero =>
    intro u _
    simpa only [pow_zero] using (voltageAt_mem_Icc G o η hη u).2
  | succ m ih =>
    intro u hu
    have hne : u ≠ o := by rintro rfl; omega
    have hd : 0 < (G.degree u : ℝ) + η := by positivity
    have hratio : (G.degree u : ℝ) / ((G.degree u : ℝ) + η) ≤ a := by
      apply (div_le_div_iff₀ hd hden).mpr
      nlinarith only [mul_le_mul_of_nonneg_right (hdeg u) hη.le]
    calc
      _ = (∑ v ∈ G.neighborFinset u, voltageAt G o η hη v) / ((G.degree u : ℝ) + η) :=
        (eq_div_iff hd.ne').mpr (by rw [mul_comm, voltageAt_harmonic G o η hη hne])
      _ ≤ (∑ _v ∈ G.neighborFinset u, a ^ m) / ((G.degree u : ℝ) + η) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v hv => ih v ?_) hd.le
        have := hstep u v ((G.mem_neighborFinset u v).mp hv)
        omega
      _ = a ^ m * ((G.degree u : ℝ) / ((G.degree u : ℝ) + η)) := by
        rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
        ring
      _ ≤ a ^ (m + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left hratio (pow_nonneg ha _)

end Voltage

/-- The exponent is the lattice graph norm, written as the sum of coordinate
absolute values so that this result only needs the elementary lattice imports. -/
theorem Five.traceVoltageAt_le_pow (ω : SpatialSample 5) (η : ℝ) (hη : 0 < η) (x : Site 5) :
    traceVoltageAt 0 ω η hη x ≤ (10 / (10 + η)) ^ (∑ i, (x i).natAbs) := by
  by_cases hx : x ∈ visitedSites 0 ω
  · let r (u : visitedSites 0 ω) := ∑ i, (u.val i).natAbs
    have step (u v : visitedSites 0 ω) (huv : (spatialTrace 0 ω).Adj u v) : r u ≤ r v + 1 := by
      obtain ⟨i, hi⟩ := (show (lattice 5).Adj u.val v.val from huv.1)
      have hcoord (j : Fin 5) :
          (u.val j).natAbs ≤ (v.val j).natAbs + if j = i then 1 else 0 := by
        rcases hi with hi | hi <;> rw [hi] <;> by_cases hj : j = i <;>
          simp [unit, hj] <;> omega
      simpa [r, Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcoord j)
    exact (traceVoltageAt_coe 0 ω η hη ⟨x, hx⟩).trans_le
      (voltageAt_le_pow _ _ η hη (N := 10) (by norm_num)
        (fun u => by exact_mod_cast trace_degree_le 0 ω u) r
        (by simp [r, traceRoot]) step ⟨x, hx⟩)
  · rw [traceVoltageAt, dite_eq_right hx]
    positivity

section Observation

variable {d : ℕ}

/-- The observation is used only through its bond predicate. On real draws it is
the existence of a terminal on the bond, including a lone leaf terminal. -/
def observedNeighborsAt (B : Site d → Site d → Prop) (x : Site d) : Finset (Site d) :=
  (nbrFinset x).filter (B x)

def observedHorizonAt (y : Site d) (B : Site d → Site d → Prop) (η : ℝ) : ℕ → Site d → ℝ
  | 0, x => if x = y then 1 else 0
  | k+1, x => if x = y then 1 else
    (∑ z ∈ observedNeighborsAt B x, observedHorizonAt y B η k z) /
      ((observedNeighborsAt B x).card + η)

def observedVoltageAt (y : Site d) (B : Site d → Site d → Prop)
    (η : ℝ) (_hη : 0 < η) (x : Site d) : ℝ :=
  limsup (fun k => observedHorizonAt y B η k x) atTop

/-- Fixed-rate measurability on any coding of bond observations. -/
theorem measurable_observedVoltageAt {Ω : Type*} [MeasurableSpace Ω]
    (y : Site d) {B : Ω → Site d → Site d → Prop}
    (hB : ∀ u v, MeasurableSet {c | B c u v}) (η : ℝ) (hη : 0 < η)
    {x : Ω → Site d} (hx : Measurable x) :
    Measurable (fun c => observedVoltageAt y (B c) η hη (x c)) := by
  have hfin (k : ℕ) (u : Site d) : Measurable (fun c => observedHorizonAt y (B c) η k u) := by
    induction k generalizing u with
    | zero => exact measurable_const
    | succ k ih =>
      by_cases hu : u = y
      · simpa only [observedHorizonAt, ite_eq_left hu] using
          (measurable_const : Measurable (fun _ : Ω => (1 : ℝ)))
      rw [show (fun c => observedHorizonAt y (B c) η (k+1) u) =
          (fun c => (∑ v ∈ nbrFinset u, if B c u v then observedHorizonAt y (B c) η k v else 0) /
            ((∑ v ∈ nbrFinset u, if B c u v then (1 : ℝ) else 0) + η)) by
        funext c
        rw [observedHorizonAt, ite_eq_right hu, observedNeighborsAt, Finset.sum_filter,
          Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        simp only [Nat.cast_one]]
      apply Measurable.div
      · exact Finset.measurable_sum _ fun v _ => Measurable.ite (hB u v) (ih v) measurable_const
      · exact (Finset.measurable_sum _ fun v _ =>
          Measurable.ite (hB u v) measurable_const measurable_const).add measurable_const
  apply Measurable.limsup
  intro k
  exact (measurable_from_prod_countable_left
    (f := fun (c, v) => observedHorizonAt y (B c) η k v) (hfin k)).comp (measurable_id.prodMk hx)

variable (y : Site d) (ω : SpatialSample d) {B : Site d → Site d → Prop}
    (hB : ∀ u v, B u v ↔ (ambientTrace (kestenTree ω.1) (position y ω.2)).Adj u v)
    (η : ℝ) (hη : 0 < η)

theorem trace_hitBeforeKillingBy_tendsto_atRate (x : visitedSites y ω) :
    Tendsto (fun k => hitBeforeKillingBy (spatialTrace y ω) η (traceRoot y ω) k x)
      atTop (𝓝 (traceVoltageAt y ω η hη x.val)) := by
  rw [traceVoltageAt_coe]
  exact hitBeforeKillingBy_tendsto_voltageAt _ _ η hη (N := (2*d : ℕ))
    (by positivity) (fun v => by exact_mod_cast trace_degree_le y ω v) x

private theorem visited_of_ambient (u v : Site d)
    (h : (ambientTrace (kestenTree ω.1) (position y ω.2)).Adj u v) : v ∈ visitedSites y ω := by
  obtain ⟨w, _, hw, hp, huv | hvu⟩ := h.2
  · exact ⟨w, hw, huv.2⟩
  · exact ⟨w.dropLast, hp, hvu.1⟩

include hB

theorem observedNeighborsAt_eq (x : visitedSites y ω) :
    observedNeighborsAt B x.val =
      ((spatialTrace y ω).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext v
  simp only [observedNeighborsAt, Finset.mem_filter, hB, Finset.mem_map,
    Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨⟨v, visited_of_ambient y ω _ _ h⟩, h, rfl⟩
  · rintro ⟨u, h, rfl⟩
    have ht := (mem_traceNeighbors_iff y ω x u).mpr h
    exact ⟨Finset.mem_subtype.mp (Finset.mem_filter.mp ht).1, h⟩

theorem observedHorizonAt_coe (k : ℕ) (x : visitedSites y ω) :
    observedHorizonAt y B η k x.val =
      hitBeforeKillingBy (spatialTrace y ω) η (traceRoot y ω) k x := by
  have hroot (v : visitedSites y ω) : v.val = y ↔ v = traceRoot y ω := by
    change v.val = (traceRoot y ω).val ↔ v = traceRoot y ω
    exact Subtype.ext_iff.symm
  induction k generalizing x with
  | zero => simp only [observedHorizonAt, hitBeforeKillingBy, hroot]; split_ifs <;> rfl
  | succ k ih =>
    simp only [observedHorizonAt, hitBeforeKillingBy, hroot, observedNeighborsAt_eq y ω hB,
      Finset.sum_map, Function.Embedding.coeFn_mk, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree, ih]
    split_ifs <;> rfl

theorem observedHorizonAt_tendsto (x : Site d) :
    Tendsto (fun k => observedHorizonAt y B η k x) atTop (𝓝 (traceVoltageAt y ω η hη x)) := by
  by_cases hx : x ∈ visitedSites y ω
  · let v : visitedSites y ω := ⟨x, hx⟩
    exact (trace_hitBeforeKillingBy_tendsto_atRate y ω η hη v).congr
      fun k => (observedHorizonAt_coe y ω hB η k v).symm
  · have hxy : x ≠ y := fun h => hx (h ▸ (traceRoot y ω).property)
    have hn : observedNeighborsAt B x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hx (visited_of_ambient y ω _ _ ((hB x z).mp (Finset.mem_filter.mp hz).2).symm)
    have hz (k : ℕ) : observedHorizonAt y B η k x = 0 := by
      cases k <;> simp [observedHorizonAt, hxy, hn]
    simp [hz, traceVoltageAt, hx]

theorem observedVoltageAt_eq (η : ℝ) (hη : 0 < η) :
    observedVoltageAt y B η hη = traceVoltageAt y ω η hη :=
  funext fun x => (observedHorizonAt_tendsto y ω hB η hη x).limsup_eq

/-- One deterministic bond reading works for every rate and every starting site.
The path-space version of the last equality is in KilledHittingLaw. -/
theorem traceVoltageAt_eq_hitting_limit :
    ∀ (η : ℝ) (hη : 0 < η), observedVoltageAt y B η hη = traceVoltageAt y ω η hη ∧
      ∀ x : visitedSites y ω,
        (∀ k, observedHorizonAt y B η k x.val =
          hitBeforeKillingBy (spatialTrace y ω) η (traceRoot y ω) k x) ∧
        Tendsto (fun k => hitBeforeKillingBy (spatialTrace y ω) η (traceRoot y ω) k x)
          atTop (𝓝 (traceVoltageAt y ω η hη x.val)) :=
  fun η hη => ⟨observedVoltageAt_eq y ω hB η hη, fun x =>
    ⟨fun k => observedHorizonAt_coe y ω hB η k x, trace_hitBeforeKillingBy_tendsto_atRate y ω η hη x⟩⟩

end Observation
end BRW
