module

public import BRW.MergedLocalBounds

@[expose] public section

/-! Dec23 Lemma 3.2, last paragraph. Marked events and signed local
sums use the same extra experiment on both sides. The box controlling
the absolute value may differ from the observation window. -/

noncomputable section
open MeasureTheory LatticeProb Filter
open scoped ENNReal Topology Classical
namespace BRW.Merged
open Simplified Simplified.Local

variable {d : ℕ} [NeZero d] {Z : Type*} [MeasurableSpace Z] (η : Measure Z) [IsProbabilityMeasure η]
  (p : CriticalOffspring) (hd : 5 ≤ d) (Q B : Finset (Site d))

include hd in
theorem window_marks {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ s, MeasurableSet s →
      |((finiteSpineLaw p R).prod η).real (Prod.map (finiteWindow Q) id ⁻¹' s) -
        ((spatialLaw p d).prod η).real (Prod.map (kestenWindow Q) id ⁻¹' s)| < ε := by
  have hhalf : 0 < ε/2 := by positivity
  filter_upwards [spatialWindow_totalVariation p hd Q hhalf, eventually_ge_atTop 1] with R h hR s hs
  let _ := finiteSpineLaw_isProbability (d := d) p (by omega) hR
  exact (marked_event_diff _ _ η _ _ (measurable_finiteWindow Q) (measurable_kestenWindow Q)
    hhalf.le (fun t ht ↦ (h t ht).le) s hs).trans_lt (by linarith)

include hd in
theorem local_sum_limit {F : Window d × Z → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : 0 < C)
    (hfinite : ∀ R : ℕ, 0 < R → ∀ᵐ w ∂(finiteSpineLaw p R).prod η,
      ENNReal.ofReal |F (finiteWindow Q w.1,w.2)| ≤ ENNReal.ofReal C * boxCount B w.1)
    (hlimit : ∀ᵐ w ∂(spatialLaw p d).prod η,
      ENNReal.ofReal |F (kestenWindow Q w.1,w.2)| ≤ ENNReal.ofReal C * particleCount B w.1) :
    Tendsto (fun R : ℕ ↦ ∫ w, F (finiteWindow Q w.1,w.2) ∂(finiteSpineLaw p R).prod η)
      atTop (𝓝 (∫ w, F (kestenWindow Q w.1,w.2) ∂(spatialLaw p d).prod η)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let f := Prod.map (finiteWindow Q) (id : Z → Z)
  let g := Prod.map (kestenWindow Q) (id : Z → Z)
  have hf : Measurable f := (measurable_finiteWindow Q).prodMap measurable_id
  have hg : Measurable g := (measurable_kestenWindow Q).prodMap measurable_id
  let μ (n : ℕ) := (finiteSpineLaw (d := d) p (n+1)).prod η
  let ν := (spatialLaw p d).prod η
  let _ : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ by
    let _ := finiteSpineLaw_isProbability (d := d) p (by omega) (Nat.succ_pos n)
    unfold μ
    infer_instance
  have onePart (G : Window d × Z → ℝ) (hG : Measurable G) (hpos : 0 ≤ G)
      (hle : ∀ a, |G a| ≤ |F a|) :
      (∀ n, Integrable (G ∘ f) (μ n)) ∧ Integrable (G ∘ g) ν ∧
      Tendsto (fun n ↦ ∫ w, G (f w) ∂μ n) atTop (𝓝 (∫ w, G (g w) ∂ν)) := by
    have hv (R) (hR : 0 < R) : ∀ᵐ w ∂(finiteSpineLaw p R).prod η,
        ENNReal.ofReal |G (f w)| ≤ ENNReal.ofReal C * boxCount B w.1 :=
      (hfinite R hR).mono fun w hw ↦ (ENNReal.ofReal_le_ofReal (hle (f w))).trans hw
    have h₁ (n) : Integrable (G ∘ f) (μ n) := by
      let _ := finiteSpineLaw_isProbability (d := d) p (by omega) (Nat.succ_pos n)
      exact integrable_from_count (measurable_box B) (finite_box_mean p hd B (Nat.succ_pos n))
        (hG.comp hf) (hv _ (Nat.succ_pos n))
    have h₂ : Integrable (G ∘ g) ν :=
      integrable_from_count (measurable_count B) (count_mean p hd B) (hG.comp hg)
        (hlimit.mono fun w hw ↦ (ENNReal.ofReal_le_ofReal (hle (g w))).trans hw)
    refine ⟨h₁,h₂,unbounded_limit μ ν (hG.comp hf) (hG.comp hg) (fun _ ↦ hpos _) (fun _ ↦ hpos _)
      ?_ h₁ h₂ (count_UI p hd B hC hv)⟩
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (window_marks η p hd Q hε)] with n hn
    rw [Real.dist_eq]
    exact hn {v | t ≤ G v} (measurableSet_le measurable_const hG)
  let P := fun v ↦ max (F v) 0
  let N := fun v ↦ max (-F v) 0
  obtain ⟨hp,hp',tp⟩ := onePart P (hF.max measurable_const) (fun _ ↦ le_max_right _ _) (fun v ↦ by
    rw [abs_of_nonneg (show 0 ≤ P v from le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _))
  obtain ⟨hn,hn',tn⟩ := onePart N (hF.neg.max measurable_const) (fun _ ↦ le_max_right _ _) (fun v ↦ by
    rw [abs_of_nonneg (show 0 ≤ N v from le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _))
  have he (v) : F v = P v - N v := by dsimp [P,N]; grind
  change Tendsto (fun n ↦ ∫ w, F (f w) ∂μ n) atTop (𝓝 (∫ w, F (g w) ∂ν))
  simp_rw [he]
  have ee n : (∫ w, P (f w) - N (f w) ∂μ n) =
      (∫ w, P (f w) ∂μ n) - (∫ w, N (f w) ∂μ n) := integral_sub (hp n) (hn n)
  simp_rw [ee]
  erw [integral_sub hp' hn']
  exact tp.sub tn

end BRW.Merged
