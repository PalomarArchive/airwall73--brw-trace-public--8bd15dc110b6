module

public import BRW.RecurrenceCanonicalNetwork
public import BRW.RecurrencePublicExchange

@[expose] public section

/-! Proposition 5.6, Step 4. Count ordered pairs at a given root side,
retaining the public record. A switch may change the index on the ray.
For fixed labels each ordered-pair event has mass at most one. -/

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace BRW.Recurrence
variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)

/-- Some ray index selects the first label at this side, and the second
label crosses the same cut. The diagonal is included. -/
def cutPairEvent (A : Finset ℕ) (e f : ℕ) : Set (MarkedSample d) :=
  {z | (∃ n, (gamma W).side z n = A ∧ (gamma W).rayEdge z n = e) ∧
    f ∈ (gamma W).boundary z A}

private theorem crossing_public (A : Finset ℕ) (f : ℕ) :
    MeasurableSet[observedSpace W] {z | f ∈ (gamma W).boundary z A} :=
  (gamma_observable W).boundary A (measurableSet_mem_finset f)

theorem measurableSet_cutPairEvent (A : Finset ℕ) (e f : ℕ) :
    MeasurableSet (cutPairEvent W A e f) := by
  refine MeasurableSet.inter ?_
    (observedSpace_le W (measurable_observe W) _ (crossing_public W A f))
  change MeasurableSet {z : MarkedSample d | ∃ n, (gamma W).side z n = A ∧ (gamma W).rayEdge z n = e}
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n ↦ ?_
  exact (((gamma_observable W).side n) (measurableSet_singleton A)).inter
    (((gamma_observable W).rayEdge n) (measurableSet_singleton e))

private theorem ray_mem_boundary (z : MarkedSample d) (n : ℕ) :
    (gamma W).rayEdge z n ∈ (gamma W).boundary z ((gamma W).side z n) := by
  let D := gamma W
  apply (D.mem_boundary ..).mpr
  rcases D.ray_endpoints z n with ⟨ht, hh⟩ | ⟨hh, ht⟩
  · exact Or.inl ⟨ht ▸ D.ray_inside z n, hh ▸ D.ray_outside z n⟩
  · exact Or.inr ⟨hh ▸ D.ray_inside z n, ht ▸ D.ray_outside z n⟩

/-- The distribution of the observation restricted to an ordered-pair event. -/
def cutPairLaw (A : Finset ℕ) (e f : ℕ) : Measure (PublicData d) :=
  ((markedLaw p d).restrict (cutPairEvent W A e f)).map (fun z ↦ observe z W)

instance (A : Finset ℕ) (e f : ℕ) : IsFiniteMeasure (cutPairLaw W A e f) :=
  inferInstanceAs (IsFiniteMeasure (Measure.map _ ((markedLaw p d).restrict _)))

theorem cutPairLaw_apply (A : Finset ℕ) (e f : ℕ) {s : Set (PublicData d)} (hs : MeasurableSet s) :
    cutPairLaw W A e f s =
      markedLaw p d ((fun z ↦ observe z W) ⁻¹' s ∩ cutPairEvent W A e f) := by
  rw [cutPairLaw, Measure.map_apply (measurable_observe W) hs,
    Measure.restrict_apply ((measurable_observe W) hs)]

private def pairSum (F : Finset ℕ → ℕ → ℕ → MarkedSample d → ℝ≥0∞) (z : MarkedSample d) :=
  ∑' n, ∑ f ∈ (gamma W).boundary z ((gamma W).side z n),
    F ((gamma W).side z n) ((gamma W).rayEdge z n) f z

private theorem pairSum_sections (F : Finset ℕ → ℕ → ℕ → MarkedSample d → ℝ≥0∞)
    (z : MarkedSample d) :
    pairSum W F z = ∑' (A : Finset ℕ) (e : ℕ) (f : ℕ),
      (cutPairEvent W A e f).indicator (F A e f) z := by
  let ix (n : ℕ) := ((gamma W).side z n, (gamma W).rayEdge z n)
  have hi : Function.Injective ix :=
    fun _ _ h ↦ (markedGraph W).edge_injective z (congrArg Prod.snd h)
  let g (a : Finset ℕ × ℕ) := ∑' f, (cutPairEvent W a.1 a.2 f).indicator (F a.1 a.2 f) z
  have hg : Function.support g ⊆ Set.range ix := by
    intro a ha
    by_contra hn
    apply ha
    apply ENNReal.tsum_eq_zero.mpr
    intro f
    apply Set.indicator_of_notMem
    rintro ⟨⟨n,hA,he⟩,_⟩
    exact hn ⟨n,Prod.ext hA he⟩
  calc
    _ = ∑' n, g (ix n) := by
      apply tsum_congr
      intro n
      let B := (gamma W).boundary z ((gamma W).side z n)
      have hm (f : ℕ) : z ∈ cutPairEvent W (ix n).1 (ix n).2 f ↔ f ∈ B :=
        ⟨And.right, fun h ↦ ⟨⟨n,rfl,rfl⟩,h⟩⟩
      symm
      unfold g
      rw [tsum_eq_sum (s := B) (fun f hf ↦ Set.indicator_of_notMem (fun h ↦ hf ((hm f).mp h)) _)]
      exact Finset.sum_congr rfl fun f hf ↦ Set.indicator_of_mem ((hm f).mpr hf) _
    _ = ∑' a, g a := hi.tsum_eq hg
    _ = _ := ENNReal.tsum_prod'

private theorem integral_pairSum (F : Finset ℕ → ℕ → ℕ → MarkedSample d → ℝ≥0∞)
    (hF : ∀ A e f, Measurable (F A e f)) :
    ∫⁻ z, pairSum W F z ∂markedLaw p d =
      ∑' (A : Finset ℕ) (e : ℕ) (f : ℕ), ∫⁻ z in cutPairEvent W A e f, F A e f z ∂markedLaw p d := by
  simp_rw [pairSum_sections]
  have hm A e f := (hF A e f).indicator (measurableSet_cutPairEvent W A e f)
  rw [lintegral_tsum (fun A ↦ (Measurable.tsum
    (fun e ↦ Measurable.tsum (hm A e))).aemeasurable)]
  apply tsum_congr
  intro A
  rw [lintegral_tsum (fun e ↦ (Measurable.tsum (hm A e)).aemeasurable)]
  apply tsum_congr
  intro e
  rw [lintegral_tsum (fun f ↦ (hm A e f).aemeasurable)]
  exact tsum_congr fun f ↦ lintegral_indicator (measurableSet_cutPairEvent W A e f) _

private theorem setIntegral_swap
    (h : ∀ A e f, cutPairLaw W A e f = cutPairLaw W A f e)
    (A : Finset ℕ) (e f : ℕ) (F : MarkedSample d → ℝ≥0∞) (hF : Measurable[observedSpace W] F) :
    ∫⁻ z in cutPairEvent W A e f, F z ∂markedLaw p d =
      ∫⁻ z in cutPairEvent W A f e, F z ∂markedLaw p d := by
  obtain ⟨g,hg,rfl⟩ : ∃ g : PublicData d → ℝ≥0∞, Measurable g ∧ F = g ∘ (fun z ↦ observe z W) :=
    hF.exists_eq_measurable_comp
  change (∫⁻ z, g (observe z W) ∂_) = ∫⁻ z, g (observe z W) ∂_
  rw [← lintegral_map hg (measurable_observe W), ← lintegral_map hg (measurable_observe W)]
  exact congrArg (fun μ ↦ ∫⁻ q, g q ∂μ) (h A e f)

theorem publicUniformExchange_of_cutPairLaw
    (h : ∀ A e f, cutPairLaw W A e f = cutPairLaw W A f e) :
    PublicUniformExchange W (gamma W) := by
  apply (publicUniformExchange_iff ..).mpr
  intro Φ hΦ
  let D := gamma W
  let F (A : Finset ℕ) (e : ℕ) (z : MarkedSample d) :=
    ((D.boundary z A).card : ℝ≥0∞)⁻¹ * Φ A e z
  have hm A e : Measurable[observedSpace W] (F A e) :=
    ((measurable_of_countable (fun B : Finset ℕ ↦ (B.card : ℝ≥0∞)⁻¹)).comp
      ((gamma_observable W).boundary A)).mul (hΦ A e)
  have hm' A e := (hm A e).mono (observedSpace_le W (measurable_observe W)) le_rfl
  have left : D.raySum Φ = pairSum W (fun A e _ ↦ F A e) := by
    funext z
    apply tsum_congr
    intro n
    have hpos := D.cutSize_pos z n
    simp only [Finset.sum_const, nsmul_eq_mul, F]
    change _ = (D.cutSize z n : ℝ≥0∞) * ((D.cutSize z n : ℝ≥0∞)⁻¹ * _)
    rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne')
      (ENNReal.natCast_ne_top _), one_mul]
  have right : D.cutAverage Φ = pairSum W (fun A _ f ↦ F A f) := by
    funext z
    apply tsum_congr
    intro n
    exact Finset.mul_sum ..
  rw [left,right,integral_pairSum W _ (fun A e _ ↦ hm' A e),
    integral_pairSum W _ (fun A _ f ↦ hm' A f)]
  apply tsum_congr
  intro A
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun f ↦ tsum_congr fun e ↦ setIntegral_swap W h A e f _ (hm A e)

private def singleTest (A : Finset ℕ) (e : ℕ) (T : Set (MarkedSample d)) :
    RecurrenceRayData.ExchangeTest (MarkedSample d) :=
  fun A' j ↦ if A' = A ∧ j = e then T.indicator 1 else 0

private theorem raySum_singleTest (A : Finset ℕ) (e : ℕ) (T : Set (MarkedSample d))
    (z : MarkedSample d) :
    (gamma W).raySum (singleTest A e T) z =
      (T ∩ {w | ∃ n, (gamma W).side w n = A ∧ (gamma W).rayEdge w n = e}).indicator 1 z := by
  by_cases h : ∃ n, (gamma W).side z n = A ∧ (gamma W).rayEdge z n = e
  · obtain ⟨n,hA,he⟩ := h
    unfold RecurrenceRayData.raySum
    rw [tsum_eq_single n]
    · by_cases hz : z ∈ T <;>
        simp [singleTest, hA, he, Set.indicator, hz, show ∃ m,
          (gamma W).side z m = A ∧ (gamma W).rayEdge z m = e from ⟨n,hA,he⟩]
    · intro m hmn
      have hn : (gamma W).rayEdge z m ≠ e := fun hm ↦ hmn
        ((markedGraph W).edge_injective z (hm.trans he.symm))
      simp [singleTest,hn]
  · have hn (n : ℕ) := not_exists.mp h n
    simp [RecurrenceRayData.raySum,singleTest,hn,Set.indicator]

theorem cutPairLaw_swap_of_publicUniformExchange
    (h : PublicUniformExchange W (gamma W)) (A : Finset ℕ) (e f : ℕ) :
    cutPairLaw W A e f = cutPairLaw W A f e := by
  ext s hs
  let D := gamma W
  let S := (fun z ↦ observe z W) ⁻¹' s
  let T := {z | z ∈ S ∧ e ∈ D.boundary z A ∧ f ∈ D.boundary z A}
  have hT : MeasurableSet[observedSpace W] T :=
    ((comap_measurable (fun z ↦ observe z W)) hs).inter
      ((crossing_public W A e).inter (crossing_public W A f))
  have htest (j : ℕ) := (publicUniformExchange_iff ..).mp h (singleTest A j T) (by
    let : MeasurableSpace (MarkedSample d) := observedSpace W
    intro A' i
    unfold singleTest
    split
    · exact measurable_one.indicator hT
    · exact measurable_zero)
  have avg : D.cutAverage (singleTest A e T) = D.cutAverage (singleTest A f T) := by
    funext z
    apply tsum_congr
    intro n
    by_cases hA : D.side z n = A
    · by_cases hz : z ∈ T
      · have he := hz.2.1
        have hf := hz.2.2
        simp [singleTest, hA, ite_apply, he, hf]
      · simp [singleTest,hA,ite_apply,Set.indicator_of_notMem hz]
    · simp [singleTest,hA]
  have side (j l : ℕ)
      (ht : ∀ z, z ∈ T ↔ z ∈ S ∧ j ∈ D.boundary z A ∧ l ∈ D.boundary z A) :
      (∫⁻ z, D.raySum (singleTest A j T) z ∂markedLaw p d) = cutPairLaw W A j l s := by
    have sets : T ∩ {w | ∃ n, D.side w n = A ∧ D.rayEdge w n = j} = S ∩ cutPairEvent W A j l := by
      ext z
      constructor
      · rintro ⟨hz, hn⟩
        exact ⟨((ht z).mp hz).1, hn, ((ht z).mp hz).2.2⟩
      · rintro ⟨hz, hn, hl⟩
        obtain ⟨n,hA,hj⟩ := hn
        exact ⟨(ht z).mpr ⟨hz,hA ▸ hj ▸ ray_mem_boundary W z n,hl⟩,n,hA,hj⟩
    simp_rw [show D = gamma W from rfl, raySum_singleTest]
    rw [sets, lintegral_indicator_one (((measurable_observe W) hs).inter (measurableSet_cutPairEvent ..)),
      cutPairLaw_apply W A j l hs]
  rw [← side e f (fun _ ↦ Iff.rfl), ← side f e (fun _ ↦ by dsimp [T]; tauto),
    htest e, htest f, avg]

/-- The full nonnegative test identity is equivalent to symmetry of a
family of finite measures indexed by one finite side and two labels. -/
theorem publicUniformExchange_iff_cutPairLaw :
    PublicUniformExchange W (gamma W) ↔ ∀ A e f, cutPairLaw W A e f = cutPairLaw W A f e :=
  ⟨cutPairLaw_swap_of_publicUniformExchange W, publicUniformExchange_of_cutPairLaw W⟩

end BRW.Recurrence

#print axioms BRW.Recurrence.publicUniformExchange_iff_cutPairLaw
