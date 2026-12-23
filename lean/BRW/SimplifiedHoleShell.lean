module

public import BRW.SimplifiedSmallDisplacement
import all BRW.ProofEmptyBondOccupation
import all BRW.ProofShellEstimate

@[expose] public section

/-! The union bound in the small-displacement part of §5.3, using precisely
the tail asserted in Lemma 5.2. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Five
open private measurableSet_missingBond from BRW.ProofEmptyBondOccupation
open private measure_union_le_card from BRW.ProofShellEstimate

/-- The event in (5.2), written using the squared occupation norm to include
infinite local times as extended nonnegative values. -/
def holeEvent (z x y : Site 5) (r t : ℝ) : Set (SpatialSample 5) :=
  {ω | ¬ presentBond 0 ω x y ∧ ENNReal.ofReal ((t*r^3)^2) <
    ∑ w ∈ latticeCube z r, particleLocalTime 0 ω w ^ 2}

/-- The missing bond and the occupation test are measurable on the original tree. -/
theorem measurableSet_holeEvent (z x y : Site 5) (r t : ℝ) : MeasurableSet (holeEvent z x y r t) :=
  (measurableSet_missingBond x y 0).inter (measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun w _ ↦ (measurable_particleLocalTime 0 w).pow_const 2))

/-- The exact no-logarithm tail of Lemma 5.2 for all specified lattice bonds
in all cubes of the five-dimensional Kesten tree. -/
def MissingBondTail (p : CriticalOffspring) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (z x y : Site 5) (r t : ℝ), 1 ≤ r → 1 ≤ t →
    (lattice 5).Adj x y → x ∈ latticeCube z r → y ∈ latticeCube z r →
      spatialLaw p 5 (holeEvent z x y r t) ≤ ENNReal.ofReal (C*Real.exp (-c*t))

/-- One event controls all small integer scales and all bonds simultaneously
throughout a shell. It depends only on the underlying Kesten tree. -/
def shellHoleEvent (R t : ℝ) : Set (SpatialSample 5) :=
  ⋃ z ∈ shellSites R, ⋃ k ∈ Icc 1 ⌊2*R⌋₊, ⋃ x ∈ latticeCube z (5*(k:ℝ)),
    ⋃ y ∈ (lattice 5).neighborFinset x ∩ latticeCube z (5*(k:ℝ)), holeEvent z x y (5*k) t

/-- The simultaneous shell test can be used for restriction and conditioning. -/
theorem measurableSet_shellHoleEvent (R t : ℝ) : MeasurableSet (shellHoleEvent R t) :=
  MeasurableSet.iUnion fun z ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _k ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun y ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_holeEvent z x y _ t

/-- Counting centers, integer scales, vertices and their ten neighbours
costs O(R¹¹) in the simultaneous test, for any one-bond probability bound. -/
theorem shellHole_union (p : CriticalOffspring) (R t a : ℝ) (hr : 2 ≤ R) (ha : 0 ≤ a)
    (h : ∀ (z : Site 5) (k : ℕ), 1 ≤ k → (k:ℝ) ≤ 2*R → ∀ x ∈ latticeCube z (5*(k:ℝ)),
      ∀ y ∈ latticeCube z (5*(k:ℝ)), (lattice 5).Adj x y →
        spatialLaw p 5 (holeEvent z x y (5*k) t) ≤ ENNReal.ofReal a) :
    spatialLaw p 5 (shellHoleEvent R t) ≤ ENNReal.ofReal ((5^5*2*21^5*10)*R^11*a) := by
  have hp : 0 < R := by linarith
  let Q (z : Site 5) (k : ℕ) := latticeCube z (5*(k:ℝ))
  let rad := Icc 1 ⌊2*R⌋₊
  have hcent : ((shellSites R).card : ℝ) ≤ (5*R)^5 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ((card_latticeCube_le (0 : Site 5) (r := 2*R)
      (by positivity)).trans (pow_le_pow_left₀ (by positivity) (by linarith) 5))
  have hkcard : (rad.card : ℝ) ≤ 2*R := by simpa [rad,Nat.card_Icc] using (Nat.floor_le (by positivity : 0 ≤ 2*R))
  have hkbound (k : ℕ) (hk : k ∈ rad) : (k:ℝ) ≤ 2*R := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))
  have hball z k (hk : k ∈ rad) : ((Q z k).card : ℝ) ≤ (21*R)^5 :=
    (card_latticeCube_le z (r := 5*(k:ℝ)) (by positivity)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith [hkbound k hk]) 5)
  have hdeg z k x : (((lattice 5).neighborFinset x ∩ Q z k).card : ℝ) ≤ 10 := by
    have hh := card_le_card (inter_subset_left (s₁ := (lattice 5).neighborFinset x) (s₂ := Q z k))
    rw [SimpleGraph.card_neighborFinset_eq_degree,Graph.Zd.degree_eq] at hh
    exact_mod_cast hh
  unfold shellHoleEvent
  calc
    _ ≤ ENNReal.ofReal ((5*R)^5 * (2*R * ((21*R)^5 * (10*a)))) := by
      refine (measure_union_le_card _ _ _ (fun z _ ↦ ?_)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcent (by positivity)))
      refine (measure_union_le_card _ _ _ (fun k hk ↦ ?_)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hkcard (by positivity)))
      refine (measure_union_le_card _ _ _ (fun x hx ↦ ?_)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hball z k hk) (by positivity)))
      refine (measure_union_le_card _ _ _ (fun y hy ↦ ?_)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hdeg z k x) (by positivity)))
      obtain ⟨hadj,hy'⟩ := mem_inter.mp hy
      exact h z k (mem_Icc.mp hk).1 (hkbound k hk) x hx y hy' (((lattice 5).mem_neighborFinset x y).mp hadj)
    _ = _ := by congr 1; ring

/-- Lemma 5.2 implies a simultaneous O(R⁻³⁰) probability bound for the
exceptional shell event. The constants are uniform for every real R ≥ 2. -/
theorem shellHole_probability (p : CriticalOffspring) (htail : MissingBondTail p) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ R : ℝ, 2 ≤ R →
      spatialLaw p 5 (shellHoleEvent R (A*Real.log R)) ≤ ENNReal.ofReal (D*(R^30)⁻¹) := by
  obtain ⟨C,c,hC,hc,h⟩ := htail
  let A := 2+41/c
  let D := 5^5*2*21^5*10*C
  refine ⟨A,D,by dsimp [A]; positivity,by dsimp [D]; positivity,fun R hr ↦ ?_⟩
  have hp : 0 < R := by linarith
  have hl : 1/2 ≤ Real.log R := by
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
    have hR := Real.log_le_log (by norm_num : 0 < (2:ℝ)) hr
    norm_num at h2; linarith
  have hA : 2 ≤ A := le_add_of_nonneg_right (by positivity)
  have ht : 1 ≤ A*Real.log R := by nlinarith [mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ Real.log R)]
  have hdec : Real.exp (-c*(A*Real.log R)) ≤ (R^41)⁻¹ := by
    rw [← Real.exp_log hp,← Real.exp_nat_mul,← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [Real.log_exp]
    have he : c*A = 2*c+41 := by dsimp [A]; field_simp
    change -c*(A*Real.log R) ≤ -(41*Real.log R)
    have hcoef : (41:ℝ) ≤ c*A := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hcoef (by linarith : 0 ≤ Real.log R)]
  apply (shellHole_union p R (A*Real.log R) (C*(R^41)⁻¹) hr (by positivity) ?_).trans_eq
  · congr 1; dsimp [D]; field_simp
  · intro z k hk _ x hx y hy ha
    have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    exact (h z x y _ _ (by linarith) ht ha hx hy).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdec hC.le))

/-- Outside the exceptional event each actual small-scale column cube has
occupation square at most (125t)² s⁶. -/
theorem smallSite_occupation (p : CriticalOffspring) : ∀ᵐ q ∂shiftExperiment p,
    ∀ (R t : ℝ), 1 ≤ R → q.1.1 ∉ shellHoleEvent R t →
    ∀ z ∈ smallShiftSites (shiftObservation q) R, let s := shiftScale (shiftObservation q) z
      (∑ w ∈ latticeCube z (5*s), ((particleLocalTime 0 q.1.1 w).toReal)^2) ≤ (125*t)^2*s^6 := by
  filter_upwards [shiftObservation_good_draw p,(shiftExperiment_tree p).quasiMeasurePreserving.ae
    ((meanOccupation p 5 (by decide)).2.2 (0 : Site 5))] with q hd hf
  obtain ⟨u,_,_,hu⟩ := hd
  rw [hu]
  intro R t hr hgood z hz
  let D := observed q.1.1 u
  let k := 1+shiftHeight D z
  have hs : shiftScale D z = (k:ℝ) := by simp [k,shiftScale]
  obtain ⟨x,hx,y,hy,ha,hmiss⟩ := smallSite_missing _ u hr hz
  have hsmall : shiftScale D z < shellShiftScale R := (mem_filter.mp hz).2
  have hk : k ∈ Icc 1 ⌊2*R⌋₊ := mem_Icc.mpr ⟨by dsimp [k]; omega,
    Nat.le_floor (hs ▸ hsmall.le.trans (shellShiftScale_bounds hr).2.1)⟩
  have he : q.1.1 ∉ holeEvent z x y (5*(k:ℝ)) t := fun hh ↦ hgood
    (Set.mem_iUnion₂.mpr ⟨z,(mem_filter.mp hz).1,Set.mem_iUnion₂.mpr ⟨k,hk,
      Set.mem_iUnion₂.mpr ⟨x,by simpa only [← hs] using hx,Set.mem_iUnion₂.mpr
        ⟨y,mem_inter.mpr ⟨((lattice 5).mem_neighborFinset x y).mpr ha,by simpa only [← hs] using hy⟩,hh⟩⟩⟩⟩)
  have h := le_of_not_gt fun hh ↦ he ⟨hmiss,hh⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_sum (fun w _ ↦ ENNReal.pow_ne_top (hf w).ne),ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
  simp only [ENNReal.toReal_pow] at hreal
  change (∑ w ∈ latticeCube z (5*shiftScale D z), _) ≤ _
  rw [hs]
  exact hreal.trans_eq (by ring)

end BRW.Simplified
