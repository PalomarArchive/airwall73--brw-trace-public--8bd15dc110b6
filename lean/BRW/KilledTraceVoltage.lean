module

public import BRW.TraceCapacityCriterion
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! The variational characterization of the killed voltage in §4.1.
With killing conductance η at each site, minimize E(f) + η ∑ f² subject to
f(o) = 1. The interval-valued competitors form a compact product after
pinning the root. Each finite partial energy is continuous on this product.
Taking their supremum includes infinite energies in the comparison. -/

noncomputable section
open LatticeProb LatticeProb.Network Filter
open scoped ENNReal Topology

namespace BRW

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

def rowCost (η : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  (∑ y ∈ G.neighborFinset x, unitCond G x y * (f x - f y) ^ 2) / 2 + η * (f x) ^ 2

/-- Extended Dirichlet energy plus the killing term, defined by all finite
sums over vertices. Setting η = 0 gives the physical Dirichlet energy. -/
def penalizedTraceEnergy (η : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  ⨆ S : Finset V, ENNReal.ofReal (∑ x ∈ S, rowCost G η f x)

private theorem rowCost_nonneg {η : ℝ} (hη : 0 ≤ η) (f : V → ℝ) (x : V) :
    0 ≤ rowCost G η f x := by
  apply add_nonneg _ (mul_nonneg hη (sq_nonneg _))
  exact div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg
    ((isCond_unitCond (G := G)).nonneg x y) (sq_nonneg _)) (by norm_num)

private theorem energy_lsc (η : ℝ) : LowerSemicontinuous (penalizedTraceEnergy G η) := by
  apply lowerSemicontinuous_iSup
  intro S
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  unfold rowCost
  fun_prop

private def clip (a : ℝ) := min (max a 0) 1

private theorem clip_lipschitz (a b : ℝ) : |clip a - clip b| ≤ |a - b| := by
  have h := abs_min_sub_min_le_max (max a 0) 1 (max b 0) 1
  simp only [sub_self, abs_zero] at h
  exact h.trans (max_le (abs_max_sub_max_le_abs a b 0) (abs_nonneg (a - b)))

private theorem energy_clip_le {η : ℝ} (hη : 0 ≤ η) (f : V → ℝ) :
    penalizedTraceEnergy G η (clip ∘ f) ≤ penalizedTraceEnergy G η f := by
  unfold penalizedTraceEnergy
  apply iSup_mono
  intro S
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ((isCond_unitCond (G := G)).nonneg x y)
    exact sq_le_sq.mpr (clip_lipschitz (f x) (f y))
  · apply mul_le_mul_of_nonneg_left _ hη
    apply sq_le_sq.mpr
    simpa [clip, Function.comp_def] using clip_lipschitz (f x) 0

theorem exists_voltage (o : V) (η : ℝ) (hη : 0 ≤ η) :
    ∃ h : V → ℝ, h o = 1 ∧ (∀ x, h x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ f : V → ℝ, f o = 1 → penalizedTraceEnergy G η h ≤ penalizedTraceEnergy G η f := by
  let K := ((Set.univ : Set V).pi fun _ => Set.Icc (0:ℝ) 1) ∩ {f : V → ℝ | f o = 1}
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right (isClosed_eq (continuous_apply o) continuous_const)
  have hne : K.Nonempty := ⟨fun _ => 1, (fun _ _ => ⟨zero_le_one, le_rfl⟩), rfl⟩
  obtain ⟨h, hh, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hK
    ((energy_lsc G η).lowerSemicontinuousOn K)
  refine ⟨h, hh.2, fun x => hh.1 x (Set.mem_univ x), fun f hf => ?_⟩
  have hclip : clip ∘ f ∈ K := by
    refine ⟨fun x _ => ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩, ?_⟩
    simp [Function.comp_def, hf, clip]
  exact ((isMinOn_iff.mp hmin) _ hclip).trans (energy_clip_le G hη f)

/-- The sequence of killing conductances tends to zero through positive values. -/
def killingRate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem killingRate_pos (n : ℕ) : 0 < killingRate n := by unfold killingRate; positivity

/-- A variational killed voltage on the fixed graph at ηₙ = 1/(n+1). -/
def killedVoltage (o : V) (n : ℕ) : V → ℝ :=
  Classical.choose (exists_voltage G o (killingRate n) (killingRate_pos n).le)

theorem killedVoltage_root (o : V) (n : ℕ) : killedVoltage G o n o = 1 :=
  (Classical.choose_spec (exists_voltage G o (killingRate n) (killingRate_pos n).le)).1

theorem killedVoltage_mem_Icc (o : V) (n : ℕ) (x : V) :
    killedVoltage G o n x ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec (exists_voltage G o (killingRate n) (killingRate_pos n).le)).2.1 x

theorem killedVoltage_minimizes (o : V) (n : ℕ) (f : V → ℝ) (hf : f o = 1) :
    penalizedTraceEnergy G (killingRate n) (killedVoltage G o n) ≤
      penalizedTraceEnergy G (killingRate n) f :=
  (Classical.choose_spec (exists_voltage G o (killingRate n) (killingRate_pos n).le)).2.2 f hf

private theorem finite_test_bound {η : ℝ} (hη : 0 ≤ η) (C : Finset V) (f : V → ℝ)
    (hf : ∀ x, x ∉ C → f x = 0) :
    penalizedTraceEnergy G η f ≤ ENNReal.ofReal
      (energyOn G (unitCond G) (nbhd G C) f / 2 + η * ∑ x ∈ C, (f x) ^ 2) := by
  classical
  let N := nbhd G C
  have hz (x : V) (hx : x ∉ N) : rowCost G η f x = 0 := by
    have hx0 := hf x (fun hxC => hx (subset_nbhd C hxC))
    have hy0 (y) (hy : y ∈ G.neighborFinset x) : f y = 0 := hf y fun hyC =>
      hx (mem_nbhd_of_adj hyC ((G.mem_neighborFinset x y).mp hy).symm)
    unfold rowCost
    rw [Finset.sum_eq_zero (fun y hy => by simp [hx0, hy0 y hy]), hx0]
    simp
  apply iSup_le
  intro S
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ x ∈ S ∪ N, rowCost G η f x := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left (fun x _ _ => rowCost_nonneg G hη f x)
    _ = ∑ x ∈ N, rowCost G η f x := (Finset.sum_subset Finset.subset_union_right
      (fun x _ hx => hz x hx)).symm
    _ = _ := by
      simp only [rowCost, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, energyOn_eq_sum]
      rw [show ∑ x ∈ N, f x ^ 2 = ∑ x ∈ C, f x ^ 2 from
        (Finset.sum_subset (subset_nbhd C) (fun x _ hx => by simp [hf x hx])).symm]

private theorem physical_le_penalized {η : ℝ} (hη : 0 ≤ η) (h : V → ℝ) :
    penalizedTraceEnergy G 0 h ≤ penalizedTraceEnergy G η h := by
  unfold penalizedTraceEnergy
  apply iSup_mono
  intro S
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum fun x _ => ?_
  unfold rowCost
  simp only [zero_mul, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg hη (sq_nonneg _))

/-- The killed voltage has finite penalized energy; the root delta is
an admissible finite-energy competitor. -/
theorem killedVoltage_penalized_ne_top (o : V) (n : ℕ) :
    penalizedTraceEnergy G (killingRate n) (killedVoltage G o n) ≠ ⊤ := by
  classical
  let f (x : V) : ℝ := if x = o then 1 else 0
  have hm := killedVoltage_minimizes G o n f (by simp [f])
  have hF := finite_test_bound G (killingRate_pos n).le ({o} : Finset V) f
    (fun x hx => by simp [f, show x ≠ o from fun h => hx (h ▸ Finset.mem_singleton_self _)])
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm.trans hF)

theorem killedVoltage_energy_ne_top (o : V) (n : ℕ) :
    penalizedTraceEnergy G 0 (killedVoltage G o n) ≠ ⊤ :=
  ne_top_of_le_ne_top (killedVoltage_penalized_ne_top G o n)
    (physical_le_penalized G (killingRate_pos n).le _)

def killedVoltageEnergy (o : V) (n : ℕ) : ℝ :=
  (penalizedTraceEnergy G 0 (killedVoltage G o n)).toReal

theorem killedVoltageEnergy_nonneg (o : V) (n : ℕ) : 0 ≤ killedVoltageEnergy G o n :=
  ENNReal.toReal_nonneg

/-- Every finite partial energy is bounded by the full physical energy. -/
theorem energyOn_half_le_killedVoltageEnergy (o : V) (n : ℕ) (S : Finset V) :
    energyOn G (unitCond G) S (killedVoltage G o n) / 2 ≤ killedVoltageEnergy G o n := by
  let h := killedVoltage G o n
  have hbound : ENNReal.ofReal (energyOn G (unitCond G) S h / 2) ≤ penalizedTraceEnergy G 0 h := by
    calc
      _ = ENNReal.ofReal (∑ x ∈ S, rowCost G 0 h x) := by
        simp [rowCost, energyOn_eq_sum, Finset.sum_div]
      _ ≤ _ := le_iSup (fun T : Finset V => ENNReal.ofReal (∑ x ∈ T, rowCost G 0 h x)) S
  have hnn := div_nonneg (energyOn_nonneg (G := G) isCond_unitCond S h) (by norm_num : (0:ℝ) ≤ 2)
  have hc := ENNReal.toReal_mono (killedVoltage_energy_ne_top G o n) hbound
  rw [ENNReal.toReal_ofReal hnn] at hc
  change energyOn G (unitCond G) S h / 2 ≤ (penalizedTraceEnergy G 0 (killedVoltage G o n)).toReal
  exact hc

theorem killedVoltageEnergy_le_test (o : V) (n : ℕ) (C : Finset V) (f : V → ℝ)
    (hf : ∀ x, x ∉ C → f x = 0) (ho : f o = 1) :
    killedVoltageEnergy G o n ≤ energyOn G (unitCond G) (nbhd G C) f / 2 +
      killingRate n * ∑ x ∈ C, (f x) ^ 2 := by
  have h := (physical_le_penalized G (killingRate_pos n).le _).trans
    ((killedVoltage_minimizes G o n f ho).trans (finite_test_bound G (killingRate_pos n).le C f hf))
  have hnn := energyOn_nonneg (G := G) isCond_unitCond (nbhd G C) f
  have hη := killingRate_pos n
  simpa [killedVoltageEnergy, ENNReal.toReal_ofReal (by positivity :
    0 ≤ energyOn G (unitCond G) (nbhd G C) f / 2 + killingRate n * ∑ x ∈ C, (f x) ^ 2)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- Step 6 of Theorem 4.11, taking ηₙ down to zero for each fixed finite test. -/
theorem rootEnergyLowerBound_of_killedVoltageEnergy {o : V}
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ killedVoltageEnergy G o n) : RootEnergyLowerBound G o := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun C f hf ho => ?_⟩
  have ht : Tendsto killingRate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (tendsto_const_nhds (x := energyOn G (unitCond G) (nbhd G C) f / 2)).add
    (ht.mul_const (∑ x ∈ C, (f x) ^ 2))
  simpa using ge_of_tendsto' hlim (fun n => (h n).trans (killedVoltageEnergy_le_test G o n C f hf ho))

/-- Zero extension of the trace voltage for bond differences on the lattice. -/
def traceKilledVoltage {d : ℕ} (y : Site d) (ω : SpatialSample d) (n : ℕ) (x : Site d) : ℝ := by
  classical
  exact if hx : x ∈ visitedSites y ω then killedVoltage (spatialTrace y ω) (traceRoot y ω) n ⟨x,hx⟩ else 0

@[simp] theorem traceKilledVoltage_coe {d : ℕ} (y : Site d) (ω : SpatialSample d) (n : ℕ)
    (x : visitedSites y ω) :
    traceKilledVoltage y ω n x.val = killedVoltage (spatialTrace y ω) (traceRoot y ω) n x := by
  simp [traceKilledVoltage, x.property]

end BRW

namespace BRW

open scoped Classical

section GraphVoltage
variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (o : V)

/-- Use the same variational choice at every positive conductance, including ηₙ. -/
def voltageAt (η : ℝ) (hη : 0 < η) : V → ℝ :=
  Classical.choose (exists_voltage G o η hη.le)

variable (η : ℝ) (hη : 0 < η)

theorem voltageAt_root : voltageAt G o η hη o = 1 :=
  (Classical.choose_spec (exists_voltage G o η hη.le)).1

theorem voltageAt_mem_Icc (x : V) : voltageAt G o η hη x ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec (exists_voltage G o η hη.le)).2.1 x

theorem voltageAt_minimizes (f : V → ℝ) (hf : f o = 1) :
    penalizedTraceEnergy G η (voltageAt G o η hη) ≤ penalizedTraceEnergy G η f :=
  (Classical.choose_spec (exists_voltage G o η hη.le)).2.2 f hf

theorem voltageAt_penalized_ne_top :
    penalizedTraceEnergy G η (voltageAt G o η hη) ≠ ⊤ := by
  let f (x : V) : ℝ := if x = o then 1 else 0
  have hm := voltageAt_minimizes G o η hη f (by simp [f])
  have hF := finite_test_bound G hη.le {o} f (fun x hx => by
    simp only [Finset.mem_singleton] at hx
    simp [f, hx])
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm.trans hF)

theorem voltageAt_energy_ne_top :
    penalizedTraceEnergy G 0 (voltageAt G o η hη) ≠ ⊤ :=
  ne_top_of_le_ne_top (voltageAt_penalized_ne_top G o η hη)
    (physical_le_penalized G hη.le _)

/-- A one-site perturbation changes only the rows in the closed neighbourhood.
Cancel the common tail before comparing the two real quadratic polynomials. -/
private theorem voltageAt_local_min (S : Finset V) (g : V → ℝ) (hg : g o = 1)
    (heq : ∀ u ∉ S, rowCost G η g u = rowCost G η (voltageAt G o η hη) u) :
    let F (f : V → ℝ) := energyOn G (unitCond G) S f / 2 + η * ∑ u ∈ S, f u ^ 2
    F (voltageAt G o η hη) ≤ F g := by
  let h := voltageAt G o η hη
  let tail (f : V → ℝ) := ∑' u : ↥(S : Set V)ᶜ, ENNReal.ofReal (rowCost G η f u)
  have split (f : V → ℝ) :
      ENNReal.ofReal (∑ u ∈ S, rowCost G η f u) + tail f = penalizedTraceEnergy G η f := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => rowCost_nonneg G hη.le f u)]
    unfold tail
    rw [ENNReal.sum_add_tsum_compl S (fun u => ENNReal.ofReal (rowCost G η f u)),
      ENNReal.tsum_eq_iSup_sum, penalizedTraceEnergy]
    exact iSup_congr fun T =>
      (ENNReal.ofReal_sum_of_nonneg (fun u _ => rowCost_nonneg G hη.le f u)).symm
  have ht : tail g = tail h := tsum_congr fun u => congrArg ENNReal.ofReal (heq u u.property)
  have hfin : tail h ≠ ⊤ := by
    apply ne_top_of_le_ne_top (voltageAt_penalized_ne_top G o η hη)
    rw [← split h]
    exact le_add_self
  have hm := voltageAt_minimizes G o η hη g hg
  rw [← split h, ← split g, ht, ENNReal.add_le_add_iff_right hfin,
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun u _ => rowCost_nonneg G hη.le g u)] at hm
  simpa only [rowCost, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    energyOn_eq_sum, h] using hm

/-- First variation in the common dependency of the hitting and cube proofs. -/
theorem voltageAt_laplacian {x : V} (hx : x ≠ o) :
    netLaplacian G (unitCond G) (voltageAt G o η hη) x = η * voltageAt G o η hη x := by
  let h := voltageAt G o η hη
  let S := nbhd G {x}
  let A := (G.degree x : ℝ) + η
  let L := netLaplacian G (unitCond G) h x
  let b := η * h x - L
  have hA : 0 < A := by unfold A; positivity
  have hquad (t : ℝ) : 0 ≤ A * t^2 + 2 * b * t := by
    let v (u : V) : ℝ := if u = x then t else 0
    have hv (u : V) (hu : u ∉ ({x} : Finset V)) : v u = 0 :=
      ite_eq_right (by simpa using hu)
    have hxS : x ∈ S := subset_nbhd _ (Finset.mem_singleton_self _)
    have hsupp (u) (hu : u ∈ ({x} : Finset V)) (z) (hz : G.Adj u z) : z ∈ S :=
      mem_nbhd_of_adj hu hz
    have ho : (h + v) o = 1 := by simp [h, v, hx.symm, voltageAt_root]
    have hm := voltageAt_local_min G o η hη S (h + v) ho (by
      intro u hu
      have hu0 : v u = 0 := hv u (fun he => hu (subset_nbhd _ he))
      have hz0 (z) (hz : z ∈ G.neighborFinset u) : v z = 0 :=
        hv z fun he => hu (hsupp z he u ((G.mem_neighborFinset u z).mp hz).symm)
      simp only [rowCost, Pi.add_apply, hu0, add_zero, h]
      rw [Finset.sum_congr rfl fun z hz => by rw [hz0 z hz, add_zero]])
    have hcross : formOn G (unitCond G) S h v = -2 * (t * L) := by
      rw [formOn_eq_neg_two_mul isCond_unitCond S {x} h v hv (subset_nbhd _) hsupp]
      simp [v, L]
    have hLap : netLaplacian G (unitCond G) v x = -((G.degree x : ℝ) * t) := by
      rw [netLaplacian_unitCond, Graph.laplacian]
      have hterm (y) (hy : y ∈ G.neighborFinset x) : v y - v x = -t := by
        simp [v, ((G.mem_neighborFinset x y).mp hy).ne.symm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        SimpleGraph.card_neighborFinset_eq_degree]
      ring
    have hvE : energyOn G (unitCond G) S v = 2 * ((G.degree x : ℝ) * t^2) := by
      rw [energyOn_eq_neg_two_mul isCond_unitCond S {x} v hv (subset_nbhd _) hsupp,
        Finset.sum_singleton, hLap]
      simp [v]
      ring
    have hmass : ∑ u ∈ S, ((h+v) u)^2 = (∑ u ∈ S, (h u)^2) + (2 * h x * t + t^2) := by
      calc
        _ = ∑ u ∈ S, ((h u)^2 + if u = x then 2 * h x * t + t^2 else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u = x <;> simp [v, hu]
          ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq' S x, ite_eq_left hxS]
    dsimp only at hm
    rw [energyOn_add, hcross, hvE, hmass] at hm
    dsimp only [A, b, h]
    dsimp only [h] at hm
    linarith only [hm]
  have hb : b = 0 := by
    have ht := hquad (-b / A)
    field_simp at ht
    nlinarith
  exact (sub_eq_zero.mp hb).symm

@[simp] theorem voltageAt_killingRate (n : ℕ) :
    voltageAt G o (killingRate n) (killingRate_pos n) = killedVoltage G o n := rfl

end GraphVoltage

/-- Short name for the original sequence of zero-extended voltages. -/
abbrev traceVoltage {d : ℕ} (y : Site d) (ω : SpatialSample d) := traceKilledVoltage y ω

/-- Zero extension to the lattice, with the rate fixed before choosing the voltage. -/
def traceVoltageAt {d : ℕ} (y : Site d) (ω : SpatialSample d)
    (η : ℝ) (hη : 0 < η) (x : Site d) : ℝ :=
  if hx : x ∈ visitedSites y ω then
    voltageAt (spatialTrace y ω) (traceRoot y ω) η hη ⟨x, hx⟩ else 0

/-- Physical energy of the positive-rate minimizer. The ground edges are omitted. -/
def traceEnergyAt {d : ℕ} (y : Site d) (ω : SpatialSample d)
    (η : ℝ) (hη : 0 < η) : ℝ :=
  (penalizedTraceEnergy (spatialTrace y ω) 0
    (voltageAt (spatialTrace y ω) (traceRoot y ω) η hη)).toReal

section Trace
variable {d : ℕ} (y : Site d) (ω : SpatialSample d) (η : ℝ) (hη : 0 < η)

@[simp] theorem traceVoltageAt_coe (x : visitedSites y ω) :
    traceVoltageAt y ω η hη x.val = voltageAt (spatialTrace y ω) (traceRoot y ω) η hη x := by
  simp [traceVoltageAt, x.property]

theorem traceVoltageAt_root : traceVoltageAt y ω η hη y = 1 :=
  (traceVoltageAt_coe y ω η hη (traceRoot y ω)).trans (voltageAt_root ..)

theorem traceVoltageAt_mem_Icc (x : Site d) : traceVoltageAt y ω η hη x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold traceVoltageAt
  split
  · exact voltageAt_mem_Icc ..
  · exact ⟨le_rfl, zero_le_one⟩

theorem traceEnergyAt_nonneg : 0 ≤ traceEnergyAt y ω η hη := ENNReal.toReal_nonneg

theorem ofReal_traceEnergyAt :
    ENNReal.ofReal (traceEnergyAt y ω η hη) = penalizedTraceEnergy (spatialTrace y ω) 0
      (voltageAt (spatialTrace y ω) (traceRoot y ω) η hη) :=
  ENNReal.ofReal_toReal (voltageAt_energy_ne_top _ _ η hη)

theorem energyOn_half_le_traceEnergyAt (S : Finset (visitedSites y ω)) :
    energyOn (spatialTrace y ω) (unitCond (spatialTrace y ω)) S
      (voltageAt (spatialTrace y ω) (traceRoot y ω) η hη) / 2 ≤ traceEnergyAt y ω η hη := by
  apply (ENNReal.ofReal_le_ofReal_iff (traceEnergyAt_nonneg y ω η hη)).mp
  rw [ofReal_traceEnergyAt]
  let G := spatialTrace y ω
  let h := voltageAt G (traceRoot y ω) η hη
  refine le_trans ?_ (le_iSup (fun T : Finset (visitedSites y ω) =>
    ENNReal.ofReal (∑ x ∈ T, rowCost G 0 h x)) S)
  simp [rowCost, energyOn_eq_sum, Finset.sum_div, h, G]

@[simp] theorem traceVoltageAt_killingRate (n : ℕ) :
    traceVoltageAt y ω (killingRate n) (killingRate_pos n) = traceKilledVoltage y ω n := rfl

@[simp] theorem traceEnergyAt_killingRate (n : ℕ) :
    traceEnergyAt y ω (killingRate n) (killingRate_pos n) =
      killedVoltageEnergy (spatialTrace y ω) (traceRoot y ω) n := rfl

end Trace
end BRW
