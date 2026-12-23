module

public import BRW.SimplifiedLocalRecords
import all BRW.OrdinaryPoint
import all BRW.SimplifiedAnnulus

@[expose] public section

/-! The outer face of a real-radius lattice annulus may differ from that at
the integer part of the radius. We compare the actual endpoint mixtures. -/

noncomputable section
open MeasureTheory LatticeProb Finset Filter
open scoped ENNReal Classical Topology

namespace BRW.Simplified
namespace Local

variable {d : ℕ}

/-- The exact lattice annulus at a real radius. -/
def realAnnulus (d : ℕ) (r : ℝ) := latticeCube (0 : Site d) (2*r) \ latticeCube 0 r

/-- The part added to the outer cube between n and n+1/2. -/
def outerLayer (d n : ℕ) :=
  latticeCube (0 : Site d) ((2*n+1 : ℕ) : ℝ) \ latticeCube 0 ((2*n : ℕ) : ℝ)

/-- Monotonicity of concentric closed lattice cubes. -/
theorem cube_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    latticeCube (0 : Site d) a ⊆ latticeCube 0 b := fun _ hz ↦
  (mem_latticeCube_iff_dist_le _ _ (ha.trans hab)).mpr (((mem_latticeCube_iff_dist_le _ _ ha).mp hz).trans hab)

/-- The inner cube changes only at integer radii. -/
theorem cube_floor {r : ℝ} (hr : 0 ≤ r) :
    latticeCube (0 : Site d) r = latticeCube 0 (⌊r⌋₊ : ℝ) := by
  simp only [latticeCube, Int.floor_natCast, Int.natCast_floor_eq_floor hr]

/-- The integer annulus is included in the real annulus. The extra endpoints lie
in one outer layer and also in the next integer annulus. -/
theorem realAnnulus_comparison {r : ℝ} (hr : 1 ≤ r) :
    let n := ⌊r⌋₊
    spineAnnulus d n ⊆ realAnnulus d r ∧
    realAnnulus d r \ spineAnnulus d n ⊆ outerLayer d n ∧
    realAnnulus d r \ spineAnnulus d n ⊆ spineAnnulus d (n+1) := by
  let n := ⌊r⌋₊
  have hn : (n : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hu : r < (n : ℝ)+1 := Nat.lt_floor_add_one r
  have hn1 : 1 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hr)
  have hi := cube_floor (d := d) (show 0 ≤ r by linarith)
  have h2 : ⌊2*r⌋₊ ≤ 2*n+1 := by
    have h := Nat.floor_le (show 0 ≤ 2*r by linarith)
    have hlt : (⌊2*r⌋₊ : ℝ) < (2*n+2 : ℕ) := by push_cast; linarith
    have : ⌊2*r⌋₊ < 2*n+2 := by exact_mod_cast hlt
    omega
  have hb : latticeCube (0 : Site d) (2*r) ⊆ latticeCube 0 ((2*n+1 : ℕ) : ℝ) := by
    rw [cube_floor (show 0 ≤ 2*r by linarith)]
    exact cube_subset (by positivity) (by exact_mod_cast h2)
  have hbase : spineAnnulus d n ⊆ realAnnulus d r := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨cube_subset (by positivity) (by linarith : 2*(n:ℝ) ≤ 2*r) hz₁, hi ▸ hz₂⟩
  have hrest : realAnnulus d r \ spineAnnulus d n ⊆ outerLayer d n := by
    intro z hz
    obtain ⟨hreal, hnat⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp hreal
    apply Finset.mem_sdiff.mpr
    refine ⟨hb hz₁, fun hh ↦ hnat (Finset.mem_sdiff.mpr ⟨?_, hi ▸ hz₂⟩)⟩
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh
  refine ⟨hbase, hrest, fun z hz ↦ ?_⟩
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp (hrest hz)
  apply Finset.mem_sdiff.mpr
  constructor
  · exact cube_subset (by positivity) (by push_cast; linarith : ((2*n+1 : ℕ):ℝ) ≤ 2*((n+1:ℕ):ℝ)) hz₁
  · intro hh
    exact hz₂ (cube_subset (by positivity) (by exact_mod_cast (show n+1 ≤ 2*n by omega)) hh)

/-- Exact cube cardinality at an integer radius in the maximum norm. -/
theorem cube_card (d n : ℕ) :
    ((latticeCube (0 : Site d) (n : ℝ)).card : ℝ) = (2*(n:ℝ)+1)^d := by
  simp only [latticeCube, Int.floor_natCast, Pi.card_Icc, Int.card_Icc, Pi.zero_apply,
    zero_add, zero_sub, Nat.cast_prod]
  have h : (((n : ℤ)+1-(-(n:ℤ))).toNat : ℝ) = 2*(n:ℝ)+1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- At most a constant times nᵈ⁻¹ sites occur on the extra face. -/
theorem outerLayer_card (d n : ℕ) (hn : 1 ≤ n) :
    ((outerLayer d n).card : ℝ) ≤ 2*d*(7*(n:ℝ))^(d-1) := by
  have hsub : latticeCube (0 : Site d) ((2*n:ℕ):ℝ) ⊆ latticeCube 0 ((2*n+1:ℕ):ℝ) :=
    cube_subset (by positivity) (by exact_mod_cast (Nat.le_succ (2*n)))
  rw [outerLayer, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), cube_card, cube_card]
  push_cast
  let a : ℝ := 2*(2*(n:ℝ)+1)+1
  let b : ℝ := 2*(2*(n:ℝ))+1
  change a^d-b^d ≤ _
  have hab : b ≤ a := by dsimp [a,b]; linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hx := abs_pow_sub_pow_le (a := a) (b := b) (n := d)
  rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_left hab, show a-b=2 by dsimp [a,b]; ring,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine (le_abs_self _).trans (hx.trans ?_)
  gcongr
  dsimp [a]; linarith

open private green_real from BRW.OrdinaryPoint
open private supDist_le_graph from BRW.SimplifiedAnnulus

/-- The total unnormalised endpoint mass on the extra face is only O(n). -/
theorem outerLayer_green [NeZero d] (hd : 5 ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ}, 0 < n →
      (∑ z ∈ outerLayer d n, (srwGreen (0 : Site d) z).toReal) ≤ B*n := by
  obtain ⟨k, rfl⟩ : ∃ k, d=k+4 := ⟨d-4, by omega⟩
  obtain ⟨C, hC, hb⟩ := exists_srwGreenInf_le k
  refine ⟨2*(k+4:ℕ)*7^(k+3)*C, by positivity, fun {n} hn ↦ ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp (z : Site (k+4)) (hz : z ∈ outerLayer (k+4) n) :
      (srwGreen 0 z).toReal ≤ C/(n:ℝ)^(k+2) := by
    have hfar : ((2*n:ℕ):ℝ) < dist (0 : Site (k+4)) z := lt_of_not_ge fun hh ↦
      (Finset.mem_sdiff.mp hz).2 ((mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr hh)
    have hs := supDist_le_graph z
    have hg : 0 ≤ srwGreenInf (k+4) (0-z) := tsum_nonneg fun j ↦ srwHeat_nonneg j _
    rw [green_real (by omega), ENNReal.toReal_ofReal hg]
    refine (hb _).trans ?_
    apply div_le_div_of_nonneg_left hC.le (by positivity)
    apply pow_le_pow_left₀ hn'.le
    simp only [zero_sub, graphNorm_neg]
    push_cast at hfar
    linarith
  calc
    _ ≤ ∑ _z ∈ outerLayer (k+4) n, C/(n:ℝ)^(k+2) := sum_le_sum hp
    _ ≤ (2*(k+4:ℕ)*(7*(n:ℝ))^(k+3))*(C/(n:ℝ)^(k+2)) := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using outerLayer_card (k+4) n hn) (by positivity)
    _ = _ := by rw [mul_pow, pow_succ (n:ℝ) (k+2)]; field_simp

/-- The unnormalised mixture over a finite set of allowed endpoints. -/
def cloud [NeZero d] (p : CriticalOffspring) (S : Finset (Site d)) : Measure (SpineRecord d) :=
  ∑ z ∈ S, endpointMeasure p z

/-- Total mass at nonzero endpoints is the sum of their Green masses. -/
theorem cloud_univ [NeZero d] (p : CriticalOffspring) (S : Finset (Site d)) (h : 0 ∉ S) :
    cloud p S Set.univ = ∑ z ∈ S, srwGreen 0 z := by
  rw [cloud, Measure.finsetSum_apply]
  exact sum_congr rfl fun z hz ↦ endpointMeasure_univ p (fun e ↦ h (e ▸ hz))

/-- Restricting the set of permitted endpoints decreases the entire mixture measure. -/
theorem cloud_mono [NeZero d] (p : CriticalOffspring) {S T : Finset (Site d)} (h : S ⊆ T) :
    cloud p S ≤ cloud p T := sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ Measure.le_iff'.mpr (by simp))

/-- Green mass of each nonzero endpoint is finite in transient dimensions. -/
theorem cloud_finite [NeZero d] (hd : 3 ≤ d) (p : CriticalOffspring) (S : Finset (Site d))
    (hs : 0 ∉ S) : IsFiniteMeasure (cloud p S) := by
  constructor
  rw [cloud_univ p S hs]
  exact ENNReal.sum_lt_top.mpr fun z _ ↦ (green_real hd 0 z) ▸ ENNReal.ofReal_lt_top

/-- At positive integer radius the total cloud mass is the original normalization. -/
theorem cloud_nat_univ [NeZero d] (p : CriticalOffspring) (n : ℕ) :
    cloud p (spineAnnulus d n) Set.univ = annulusGreen n (0 : Site d) := by
  apply cloud_univ
  exact fun h ↦ (Finset.mem_sdiff.mp h).2 ((mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by simp))

/-- Separating the extra endpoints recovers the unnormalised real-radius measure. -/
theorem cloud_split [NeZero d] (p : CriticalOffspring) {r : ℝ} (hr : 1 ≤ r) :
    let S := realAnnulus d r
    let T := spineAnnulus d ⌊r⌋₊
    cloud p S = cloud p T + cloud p (S \ T) := by
  dsimp only
  unfold cloud
  rw [add_comm, Finset.sum_sdiff (realAnnulus_comparison hr).1]

/-- An elementary bound for perturbing the normalized mass of an event. -/
theorem normalized_mass_diff {a b x y : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hyb : y ≤ b) :
    |(x+y)/(a+b)-x/a| ≤ b/a := by
  have hab : 0 < a+b := by positivity
  rw [show (x+y)/(a+b)-x/a = (a*y-b*x)/(a*(a+b)) by field_simp; ring,
    abs_div, abs_of_pos (mul_pos ha hab), div_le_iff₀ (mul_pos ha hab),
    show b/a*(a*(a+b)) = b*(a+b) by field_simp]
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg ha.le hy, mul_nonneg hb hx, mul_nonneg hb (sub_nonneg.mpr hxa),
    mul_nonneg ha.le (sub_nonneg.mpr hyb), sq_nonneg b]

/-- Adding a finite measure changes every event probability by at most its
total mass divided by the original mass. -/
theorem normalized_event_diff {α : Type*} [MeasurableSpace α] (μ ξ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ξ] (hμ : 0 < μ Set.univ) (s : Set α) :
    |(((μ+ξ) Set.univ)⁻¹ • (μ+ξ)).real s - ((μ Set.univ)⁻¹ • μ).real s| ≤
      ξ.real Set.univ / μ.real Set.univ := by
  simp only [Measure.real, Measure.smul_apply, smul_eq_mul, Measure.add_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top ξ _), ← div_eq_inv_mul]
  exact normalized_mass_diff (ENNReal.toReal_pos hμ.ne' (measure_ne_top μ _)) ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (measureReal_mono (Set.subset_univ s) (μ := μ))
    (measureReal_mono (Set.subset_univ s) (μ := ξ))

end Local
open Local

/-- The §2.2 endpoint mixture using both exact real cube radii r and 2r. -/
def realSpineLaw {d : ℕ} [NeZero d] (p : CriticalOffspring) (r : ℝ) : Measure (SpineRecord d) :=
  (cloud p (realAnnulus d r) Set.univ)⁻¹ • cloud p (realAnnulus d r)

variable {d : ℕ} [NeZero d]

open private green_real from BRW.OrdinaryPoint

/-- At integer radii the real-radius law agrees with the original finite-spine law. -/
theorem realSpineLaw_nat (p : CriticalOffspring) (n : ℕ) :
    realSpineLaw (d := d) p n = finiteSpineLaw p n := by
  change (cloud p (spineAnnulus d n) Set.univ)⁻¹ • _ = _
  rw [cloud_nat_univ]
  rfl

/-- The cone of additional endpoint mass costs O(1/n) in total variation,
uniformly over every event of the whole finite addressed tree. -/
theorem realSpineLaw_rounding (p : CriticalOffspring) (hd : 5 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ s : Set (SpineRecord d),
    |(realSpineLaw p r).real s - (finiteSpineLaw p ⌊r⌋₊).real s| ≤ A / ⌊r⌋₊ := by
  obtain ⟨B, hB, hface⟩ := outerLayer_green hd
  obtain ⟨c, _, hc, _, hnorm⟩ := annulusGreen_quadratic_of_five_le hd
  refine ⟨B/c, div_pos hB hc, fun {r} hr s ↦ ?_⟩
  let n := ⌊r⌋₊
  let S := realAnnulus d r
  let T := spineAnnulus d n
  let μ := cloud p T
  let ξ := cloud p (S \ T)
  have hn : 0 < n := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hr)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h0 {a : ℝ} (ha : 0 ≤ a) : (0 : Site d) ∈ latticeCube 0 a :=
    (mem_latticeCube_iff_dist_le _ _ ha).mpr (by simpa using ha)
  have hex : (0 : Site d) ∉ S \ T := fun hz ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2 (h0 (by linarith))
  let _ : IsFiniteMeasure μ := cloud_finite (by omega) p T (fun hz ↦ (Finset.mem_sdiff.mp hz).2 (h0 (by positivity)))
  let _ : IsFiniteMeasure ξ := cloud_finite (by omega) p _ hex
  have hμ : μ Set.univ = annulusGreen n (0 : Site d) := cloud_nat_univ p n
  have hp : 0 < μ Set.univ := hμ ▸ (annulusGreen_pos_lt_top (by omega) hn _).1
  have hden : c*(n:ℝ)^2 ≤ μ.real Set.univ := by rw [Measure.real, hμ]; exact (hnorm hn).1
  have hnum : ξ.real Set.univ ≤ B*n := by
    rw [Measure.real, show ξ Set.univ = _ from cloud_univ p (S \ T) hex,
      ENNReal.toReal_sum (fun z _ ↦ (green_real (by omega : 3 ≤ d) 0 z) ▸ ENNReal.ofReal_ne_top)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (realAnnulus_comparison hr).2.1
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans (hface hn)
  change |((cloud p S Set.univ)⁻¹ • cloud p S).real s -
    ((annulusGreen n (0 : Site d))⁻¹ • μ).real s| ≤ B/c/(n:ℝ)
  rw [show cloud p S = μ+ξ from cloud_split p hr, ← hμ]
  refine (normalized_event_diff μ ξ hp s).trans ?_
  calc
    _ ≤ (B*n)/(c*(n:ℝ)^2) := div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by field_simp

/-- The exact real-radius mixture is a probability law at every radius at least one. -/
theorem realSpineLaw_isProbability (p : CriticalOffspring) (hd : 3 ≤ d) {r : ℝ} (hr : 1 ≤ r) :
    IsProbabilityMeasure (realSpineLaw (d := d) p r) := by
  let S := realAnnulus d r
  have h0 : (0 : Site d) ∉ S := fun hz ↦ (Finset.mem_sdiff.mp hz).2
    ((mem_latticeCube_iff_dist_le _ _ (by linarith)).mpr (by simp; linarith))
  let _ := cloud_finite hd p S h0
  have hn : 0 < ⌊r⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hr)
  have hle := Measure.le_iff'.mp (cloud_mono p (realAnnulus_comparison (d := d) hr).1) Set.univ
  rw [cloud_nat_univ] at hle
  exact ⟨ENNReal.inv_mul_cancel ((annulusGreen_pos_lt_top hd hn _).1.trans_le hle).ne'
    (measure_ne_top (cloud p S) Set.univ)⟩

/-- Lemma 2.2 for all real radii tending to infinity and every measurable test
of the full local record, including independent names. -/
theorem realLocalRecord_totalVariation (p : CriticalOffspring) (hd : 5 ≤ d)
    (Q : Finset (Site d)) (ι : Type*) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ s, MeasurableSet s →
      |((realSpineLaw p r).prod (nameLaw ι)).real
          (Prod.map (fullRead Q ∘ finiteWindow (withNeighbours Q)) id ⁻¹' s) -
        ((spatialLaw p d).prod (nameLaw ι)).real
          (Prod.map (fullRead Q ∘ kestenWindow (withNeighbours Q)) id ⁻¹' s)| < ε := by
  obtain ⟨A, hA, hround⟩ := realSpineLaw_rounding p hd
  obtain ⟨N, hN⟩ := exists_nat_gt (A / (ε/2))
  have hh : 0 < ε/2 := by positivity
  have hf : Tendsto (fun r : ℝ ↦ ⌊r⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [hf.eventually (fullLocalRecord_totalVariation p hd Q ι hh),
    hf.eventually (eventually_ge_atTop N), eventually_ge_atTop (1:ℝ)] with r hlocal hbig hr
  have hn : 0 < ⌊r⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hr)
  have hn' : (0:ℝ) < ⌊r⌋₊ := by exact_mod_cast hn
  have hNr : (N:ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast hbig
  have hsmall : A / (⌊r⌋₊ : ℝ) < ε/2 := (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hh).mp (hN.trans_le hNr)])
  let f := fullRead Q ∘ finiteWindow (withNeighbours Q)
  have hmeas : Measurable f := (measurable_fullRead Q).comp (measurable_finiteWindow _)
  let _ := realSpineLaw_isProbability p (d := d) (by omega) hr
  let _ := finiteSpineLaw_isProbability p (d := d) (by omega) hn
  intro s hs
  have he := marked_event_diff (realSpineLaw p r) (finiteSpineLaw p ⌊r⌋₊) (nameLaw ι)
    f f hmeas hmeas (div_nonneg hA.le hn'.le) (fun t _ ↦ hround hr (f ⁻¹' t)) s hs
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (he.trans_lt hsmall) (hlocal s hs)).trans_eq (by ring))

/-- Uniform two-annulus domination of the real-radius law. The second integer
annulus carries the single extra face of the real annulus. -/
theorem realSpineLaw_le_adjacent (p : CriticalOffspring) (hd : 5 ≤ d) :
    ∃ U : ℝ≥0∞, U ≠ ⊤ ∧ ∀ {r : ℝ}, 1 ≤ r →
      realSpineLaw (d := d) p r ≤ finiteSpineLaw p ⌊r⌋₊ + U • finiteSpineLaw p (⌊r⌋₊+1) := by
  obtain ⟨c,C,hc,hC,hnorm⟩ := annulusGreen_quadratic_of_five_le hd
  refine ⟨ENNReal.ofReal (4*C/c), ENNReal.ofReal_ne_top, fun {r} hr ↦ ?_⟩
  let n := ⌊r⌋₊
  let g := fun k ↦ annulusGreen k (0 : Site d)
  have hn : 0 < n := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hr)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hmass (k : ℕ) (hk : 0 < k) := annulusGreen_pos_lt_top (by omega : 3 ≤ d) hk (0 : Site d)
  have hcancel (k : ℕ) (hk : 0 < k) : cloud p (spineAnnulus d k) = g k • finiteSpineLaw p k := by
    change _ = g k • ((g k)⁻¹ • cloud p _)
    rw [smul_smul, ENNReal.mul_inv_cancel (hmass k hk).1.ne' (hmass k hk).2.ne, one_smul]
  have hratio : (g n)⁻¹ * g (n+1) ≤ ENNReal.ofReal (4*C/c) := by
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hmass n hn).1.ne')
      (hmass _ (by omega)).2.ne) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_inv_mul, ENNReal.toReal_ofReal (by positivity)]
    have hp : 0 < (g n).toReal := ENNReal.toReal_pos (hmass n hn).1.ne' (hmass n hn).2.ne
    have hl := (hnorm hn).1
    have hu := (hnorm (R := n+1) (by omega)).2 (0 : Site d)
    push_cast at hu
    have hs : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
    apply (div_le_div_iff₀ hp hc).mpr
    calc
      _ ≤ (C*((n:ℝ)+1)^2)*c := mul_le_mul_of_nonneg_right hu hc.le
      _ ≤ (C*(4*(n:ℝ)^2))*c := by gcongr
      _ = 4*C*(c*(n:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have hge := Measure.le_iff'.mp (cloud_mono p (realAnnulus_comparison (d := d) hr).1) Set.univ
  rw [cloud_nat_univ] at hge
  have hcloud : cloud p (realAnnulus d r) ≤ cloud p (spineAnnulus d n) + cloud p (spineAnnulus d (n+1)) := by
    rw [cloud_split p hr]
    exact add_le_add le_rfl (cloud_mono p (realAnnulus_comparison (d := d) hr).2.2)
  apply Measure.le_iff'.mpr
  intro s
  change (cloud p (realAnnulus d r) Set.univ)⁻¹ * cloud p (realAnnulus d r) s ≤ _
  calc
    _ ≤ (g n)⁻¹ * ((cloud p (spineAnnulus d n) + cloud p (spineAnnulus d (n+1))) s) :=
      mul_le_mul' (ENNReal.inv_le_inv.mpr hge) (Measure.le_iff'.mp hcloud s)
    _ = (finiteSpineLaw p n) s + ((g n)⁻¹*g (n+1)) * (finiteSpineLaw p (n+1)) s := by
      rw [hcancel n hn, hcancel (n+1) (by omega), Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
      simp only [smul_eq_mul, mul_add, ← mul_assoc,
        show (g n)⁻¹ * g n = 1 from ENNReal.inv_mul_cancel (hmass n hn).1.ne' (hmass n hn).2.ne, one_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_left hratio _)

/-- Small uniform integer-radius tail expectations give small expectations for
the same nonnegative observable at every real radius at least one. -/
theorem realSpineLaw_small_integral (p : CriticalOffspring) (hd : 5 ≤ d) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ f : SpineRecord d → ℝ≥0∞,
      (∀ {n : ℕ}, 0 < n → (∫⁻ x, f x ∂finiteSpineLaw p n) < δ) →
      ∀ {r : ℝ}, 1 ≤ r → (∫⁻ x, f x ∂realSpineLaw p r) < ε := by
  obtain ⟨U, hU, hdom⟩ := realSpineLaw_le_adjacent p hd
  obtain ⟨δ, hδ, hsmall⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 1+U) (by finiteness) hε.ne'
  refine ⟨δ, by exact_mod_cast hδ, fun f hf {r} hr ↦ ?_⟩
  have hn : 0 < ⌊r⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hr)
  calc
    _ ≤ ∫⁻ x, f x ∂(finiteSpineLaw p ⌊r⌋₊ + U • finiteSpineLaw p (⌊r⌋₊+1)) :=
      lintegral_mono' (hdom hr) le_rfl
    _ ≤ δ + U * δ := by
      rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      exact add_le_add (hf hn).le (mul_le_mul_right (hf (by omega)).le _)
    _ < ε := by simpa only [mul_add, mul_one, mul_comm (δ : ℝ≥0∞) U] using hsmall

/-- The box counts in Lemma 2.2 are uniformly integrable over the whole
family of real annulus radii r ≥ 1. -/
theorem realBoxCount_uniformIntegrable (p : CriticalOffspring) (hd : 5 ≤ d) (Q : Finset (Site d))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ K : ℕ, ∀ {r : ℝ}, 1 ≤ r →
    (∫⁻ x, if (K : ℝ≥0∞) < boxCount Q x then boxCount Q x else 0 ∂realSpineLaw p r) < ε := by
  obtain ⟨δ,hδ,h⟩ := realSpineLaw_small_integral p hd hε
  obtain ⟨K,hK⟩ := boxCount_uniformIntegrable p hd Q hδ
  exact ⟨K, h _ hK⟩

/-- Expected visits from late spinal bushes vanish in a fixed box uniformly
over all real annulus radii r ≥ 1. -/
theorem realSpineTail_mean (p : CriticalOffspring) (hd : 5 ≤ d) (Q : Finset (Site d))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ {r : ℝ}, 1 ≤ r →
      (∫⁻ x, finiteSpineTail Q n x ∂realSpineLaw p r) < ε := by
  obtain ⟨δ,hδ,h⟩ := realSpineLaw_small_integral p hd hε
  filter_upwards [finiteSpineTail_mean p hd Q hδ] with n hn
  exact h _ hn

end BRW.Simplified
