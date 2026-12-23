module

public import BRW.SimplifiedDimerChartPairing

@[expose] public section

/-! Uniform resampling of the genuine physical bond, summed over all cuts
in the finite marked endpoint experiment. The same residual inventory
and all of its surviving marks are used at every alternative. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Uniform boundary average for each cut of the same marked endpoint
draw. The boundary index distinguishes the two ends and every lattice
bond separately. -/
def endpointResampledCount (hd : 2≤d) (z : Site d)
    (B : (n : ℕ) → (F : NamedForestInventory hd n) → F.Join → Set (Fin n → Name)) (Y : EndpointDraw d) : ℝ≥0∞ :=
  ∑' (n : ℕ) (t : (T : NamedTreeInventory hd n) × NamedCut T),
    (Fintype.card t.2.forest.Join : ℝ≥0∞)⁻¹ * ∑ e : t.2.forest.Join,
      (t.2.readEvent z (B n t.2.forest e)).indicator (fun _ ↦ 1) Y

/-- Integrating the resampled count gives exactly the same marked
two-tree simplex sum, over all residual forests, as counting the actual
bond once. -/
theorem resampled_forest_cut_density (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (B : (n : ℕ) → (F : NamedForestInventory hd n) → F.Join → Set (Fin n → Name))
    (meas : ∀ n F e, MeasurableSet (B n F e)) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∫⁻ Y, endpointResampledCount hd z B Y ∂μ)=
    (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2) * ∑' n : ℕ, ∑' F : NamedForestInventory hd n, ∑ e : F.Join, F.simplexMass p z (B n F e) := by
  let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
  let k := 2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2
  let H (n) (t : (T : NamedTreeInventory hd n) × NamedCut T) (f : (F : NamedForestInventory hd n) × F.Join) :=
    (Fintype.card f.1.Join : ℝ≥0∞)⁻¹ * ∑ e : f.1.Join, μ (t.2.readEvent z (B n f.1 e))
  let read (n) (t : (T : NamedTreeInventory hd n) × NamedCut T) (Y : EndpointDraw d) :=
    (Fintype.card t.2.forest.Join : ℝ≥0∞)⁻¹ * ∑ e : t.2.forest.Join, (t.2.readEvent z (B n t.2.forest e)).indicator (fun _ ↦ (1:ℝ≥0∞)) Y
  have mr (n t) : Measurable (read n t) := measurable_const.mul (Finset.measurable_fun_sum _ fun e _ ↦ measurable_const.indicator (t.2.measurable_readEvent z (meas n _ e)))
  have value (n t) : (∫⁻ Y, read n t Y ∂μ)=H n t ((markedCutRejoin hd n) t) := by
    unfold read H
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun e _ ↦ measurable_const.indicator (t.2.measurable_readEvent z (meas n _ e)))]
    rw [lintegral_finsetSum _ (fun e _ ↦ measurable_const.indicator (t.2.measurable_readEvent z (meas n _ e)))]
    apply congrArg (fun s : ℝ≥0∞ ↦ (Fintype.card t.2.forest.Join : ℝ≥0∞)⁻¹*s)
    exact sum_congr rfl fun e _ ↦ lintegral_indicator_one (t.2.measurable_readEvent z (meas n _ e))
  have block (n : ℕ) (F : NamedForestInventory hd n) :
      (∑ q : F.Join, (Fintype.card F.Join : ℝ≥0∞)⁻¹ * ∑ e : F.Join, k * F.simplexMass p z (B n F e))=
        k*∑ e : F.Join, F.simplexMass p z (B n F e) := by
    rcases isEmpty_or_nonempty F.Join with h|h
    · let _ := h; simp
    · let _ := h
      have hn : (Fintype.card F.Join : ℝ≥0∞)≠0 := by exact_mod_cast (Fintype.card_ne_zero (α := F.Join))
      rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _),one_mul,Finset.mul_sum]
  dsimp only
  change (∫⁻ Y, ∑' n, ∑' t, read n t Y ∂μ)=k*_
  rw [lintegral_tsum (fun n ↦ (Measurable.tsum (mr n)).aemeasurable),←ENNReal.tsum_mul_left]
  apply tsum_congr; intro n
  rw [lintegral_tsum (fun t ↦ (mr n t).aemeasurable)]
  trans ∑' t, H n t ((markedCutRejoin hd n) t)
  · exact tsum_congr (value n)
  rw [←(markedCutRejoin hd n).symm.tsum_eq (fun t ↦ H n t ((markedCutRejoin hd n) t))]
  simp only [Equiv.apply_symm_apply]
  trans ∑' f : (F : NamedForestInventory hd n) × F.Join, (Fintype.card f.1.Join : ℝ≥0∞)⁻¹ * ∑ e : f.1.Join, k*f.1.simplexMass p z (B n f.1 e)
  · apply tsum_congr; rintro ⟨F,q⟩; unfold H
    apply congrArg (fun s : ℝ≥0∞ ↦ (Fintype.card F.Join : ℝ≥0∞)⁻¹*s)
    exact sum_congr rfl fun e _ ↦ F.freeCut_probability p z q (meas n F e)
  rw [ENNReal.tsum_sigma',←ENNReal.tsum_mul_left]
  apply tsum_congr; intro F; rw [tsum_fintype]; exact block n F

/-- Finite unit-conductance exchange under the original marked μ_z,
including every free root-to-tip edge and any Borel name test of the
residual forest and a candidate bond. -/
theorem native_endpoint_exchange (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (B : (n : ℕ) → (F : NamedForestInventory hd n) → F.Join → Set (Fin n → Name))
    (meas : ∀ n F e, MeasurableSet (B n F e)) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∫⁻ Y, endpointCutCount hd z (fun n _ c ↦ B n c.forest c.candidate) Y ∂μ)=
      ∫⁻ Y, endpointResampledCount hd z B Y ∂μ :=
  (native_forest_cut_density p hd z B meas).trans (resampled_forest_cut_density p hd z B meas).symm

/-- The actual finite observation is unchanged when erasing the selected
free physical bond, even at named vertices with other fixed edges. -/
theorem NamedCut.observation {n : ℕ} {hd : 2≤d} {T : NamedTreeInventory hd n} (c : NamedCut T) (a : Fin n → Name) :
    rankedObservation hd T.root T.table (fun i ↦ (T.marks i).val) a=
      rankedObservation hd c.forest.root c.forest.table (fun i ↦ (c.forest.marks i).val) a := by
  let obs (G : NamedTreeInventory hd n) := rankedObservation hd G.root G.table (fun i ↦ (G.marks i).val) a
  exact (congrArg obs c.join_after_cut).symm.trans (c.forest.rejoin_observation c.candidate a)

/-- Specialize the finite original-endpoint exchange to the manuscript's
public observation, its root-side set of names and a directed physical
bond. The left observation reads the original uncut tree. -/
theorem native_public_exchange (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (Φ : MarkedObservation d → (Set Name × Name × Name × Site d × Site d) → Prop)
    (meas : ∀ n (F : NamedForestInventory hd n) (e : F.Join),
      MeasurableSet {a | Φ (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a) (F.publicCut e a)}) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∫⁻ Y, endpointCutCount hd z (fun _ T c ↦ {a | Φ (rankedObservation hd T.root T.table (fun i ↦ (T.marks i).val) a) (c.forest.publicCut c.candidate a)}) Y ∂μ)=
      ∫⁻ Y, endpointResampledCount hd z (fun _ F e ↦ {a | Φ (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a) (F.publicCut e a)}) Y ∂μ := by
  let A (n) (T : NamedTreeInventory hd n) (c : NamedCut T) := {a | Φ (rankedObservation hd T.root T.table (fun i ↦ (T.marks i).val) a) (c.forest.publicCut c.candidate a)}
  let B (n) (F : NamedForestInventory hd n) (e : F.Join) := {a | Φ (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a) (F.publicCut e a)}
  have h : A=(fun n _ c ↦ B n c.forest c.candidate) := by
    funext n T c; ext a; change Φ _ _ ↔ Φ _ _; rw [c.observation a]
  change (∫⁻ Y, endpointCutCount hd z A Y ∂_)=(∫⁻ Y, endpointResampledCount hd z B Y ∂_)
  rw [h]; exact native_endpoint_exchange p hd z B meas

end BRW.Simplified.Dimer
