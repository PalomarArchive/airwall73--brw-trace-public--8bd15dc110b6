module

public import BRW.SimplifiedDimerPublicCutMass
public import BRW.SimplifiedDimerCylinderExchange
public import BRW.SimplifiedDimerPublicSigma

@[expose] public section

/-! Proposition 6.2 of the simplified manuscript. The complete published marked Kesten observation satisfies unit-conductance exchange on the infinite contracted ray. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

attribute [local instance] publicCutSigma

/-- Equality of the two finite measures on the entire public observation at each fixed root-side cutoff. -/
theorem bounded_public_exchange (p : CriticalOffspring) (hd : 5≤d) (t : ℕ) :
    let hdim : 2≤d := by omega
    selectedCutLaw p hdim t=resampledCutLaw p hdim t := by
  let hdim : 2≤d := by omega
  apply publicCutMeasure_ext _ _ (ne_top_of_le_ne_top (ENNReal.natCast_ne_top t) (selectedCutLaw_mass p hdim t))
  intro L
  have mc : MeasurableSet (probeCylinder L) := measurable_probe_list L _ (fun q ↦ q.measurable_holds)
  have meas : Measurable (cylinderScore L) := measurable_const.ite mc measurable_const
  let h := cylinderScore L
  have mass (ν : Measure (PublicCutData d)) : (∫⁻ P, h P ∂ν)=ν (probeCylinder L) := by
    simpa only [h,cylinderScore,Set.indicator_apply,Pi.one_apply] using (lintegral_indicator_one (μ := ν) mc)
  have eq := public_ray_integrals p hd t h meas
  have ray := ray_cylinder_exchange p hd t L
  exact (mass _).symm.trans (eq.1.trans (ray.trans (eq.2.symm.trans (mass _))))

omit [NeZero d] in
/-- Monotone count cutoffs exhaust every term of a nonnegative series, independently of its summability. -/
theorem exhaust_cut_series (P : ℕ → Prop) (size : ℕ → ℕ) (g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, if P n then g n else 0)=⨆ t : ℕ, ∑' n : ℕ, if P n ∧ size n≤t then g n else 0 := by
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le; intro K
    apply le_iSup_of_le (K.sup size)
    calc
      _ = ∑ n ∈ K, if P n ∧ size n≤K.sup size then g n else 0 := by
        apply Finset.sum_congr rfl; intro n hn; simp [Finset.le_sup (f := size) hn]
      _ ≤ _ := ENNReal.sum_le_tsum K
  · apply iSup_le; intro t; apply ENNReal.tsum_le_tsum; intro n
    by_cases hn : P n <;> simp [hn]; split <;> simp

/-- Remove the root-size cutoff on the true marked tree, preserving the nonnegative expectation on either side of the exchange. -/
theorem exhaust_ray_integral (p : CriticalOffspring) (hd : 5≤d) (bd : Bool) (h : PublicCutData d → ℝ≥0∞) (mh : Measurable h) :
    let hdim : 2≤d := by omega
    (∫⁻ Z, ∑' n : ℕ, if freeRayStep hdim Z n then rayScoreAt bd hdim h Z n else 0 ∂markedInputLaw p hdim)=
      ⨆ t : ℕ, ∫⁻ Z, boundedRayMass bd hdim t h Z ∂markedInputLaw p hdim := by
  let hdim : 2≤d := by omega
  have inc (Z : MarkedInput d) : Monotone (fun t ↦ boundedRayMass bd hdim t h Z) := by
    intro i j hle; apply ENNReal.tsum_le_tsum; intro n
    by_cases z : (freeRayStep hdim Z n ∧ (rayRootKeys Z.1 n).ncard ≤ i)
    · simp [z,And.intro z.1 (z.2.trans hle)]
    · simp [z]
  calc
    _ = ∫⁻ Z, ⨆ t : ℕ, boundedRayMass bd hdim t h Z ∂markedInputLaw p hdim :=
      lintegral_congr fun Z ↦ exhaust_cut_series _ _ _
    _ = _ := lintegral_iSup' (fun t ↦ aemeasurable_boundedRayMass p hd t bd h mh) (.of_forall inc)

/-- Proposition 6.2. On the original high-dimensional marked Kesten tree,
every nonnegative measurable function of the whole published observation,
the root-side set of colony names, and the oriented physical bond has the
same expected sum over free ray edges after uniform resampling on each boundary. -/
theorem infinite_ray_exchange (p : CriticalOffspring) (hd : 6≤d) (Φ : PublicCutData d → ℝ≥0∞)
    (meas : @Measurable _ _ (publicCutSigma d) _ Φ) :
    let hdim : 2≤d := by omega
    (∫⁻ Z, ∑' n : ℕ, if freeRayStep hdim Z n then
        Φ (sampledObservation hdim Z,rayRootNames Z n,namedRayBond Z n) else 0 ∂markedInputLaw p hdim)=
      ∫⁻ Z, ∑' n : ℕ, if freeRayStep hdim Z n then ((rayBoundary hdim Z n).ncard : ℝ≥0∞)⁻¹ *
        ∑' e : rayBoundary hdim Z n, Φ (sampledObservation hdim Z,rayRootNames Z n,e.val) else 0 ∂markedInputLaw p hdim := by
  let h5 : 5≤d := by omega
  let hdim : 2≤d := by omega
  apply (exhaust_ray_integral p h5 false Φ meas).trans
  apply Eq.trans _ (exhaust_ray_integral p h5 true Φ meas).symm
  apply iSup_congr; intro t
  have eq := public_ray_integrals p h5 t Φ meas
  exact eq.1.symm.trans ((congrArg (fun ν : Measure (PublicCutData d) ↦ ∫⁻ P, Φ P ∂ν) (bounded_public_exchange p h5 t)).trans eq.2)

end BRW.Simplified.Dimer
