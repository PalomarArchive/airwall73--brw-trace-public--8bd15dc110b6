module

public import BRW.SimplifiedLocal

@[expose] public section

/-! Incident edges and auxiliary uniform names in the full box record of §2.2. -/

noncomputable section
open MeasureTheory LatticeProb Filter
open scoped ENNReal Classical Topology

namespace BRW.Simplified
namespace Local

variable {d : ℕ}

/-- The spatial window needed to read both endpoints of every edge incident to Q. -/
def withNeighbours (Q : Finset (Site d)) := Q ∪ Q.biUnion nbrFinset

/-- Both endpoints of any incident lattice edge occur in the enlarged window. -/
theorem endpoints_mem_withNeighbours (Q : Finset (Site d)) {x y : Site d}
    (hxy : (lattice d).Adj x y) (h : x ∈ Q ∨ y ∈ Q) : x ∈ withNeighbours Q ∧ y ∈ withNeighbours Q := by
  have one {u v : Site d} (hu : u ∈ Q) (ha : (lattice d).Adj u v) : v ∈ withNeighbours Q := by
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨u, hu, Finset.mem_biUnion.mpr ?_⟩
    obtain ⟨i, hi | hi⟩ := ha
    · exact ⟨i, Finset.mem_univ _, by simp [hi]⟩
    · exact ⟨i, Finset.mem_univ _, by simp [hi]⟩
  rcases h with hx | hy
  · exact ⟨Finset.mem_union_left _ hx, one hx hxy⟩
  · exact ⟨one hy hxy.symm, Finset.mem_union_left _ hy⟩

/-- Keep the two sites and spine flags of a parent-child edge incident to Q. -/
def incident (Q : Finset (Site d)) (a b : Unit ⊕ (Site d × Bool)) :
    Unit ⊕ ((Site d × Bool) × (Site d × Bool)) :=
  match a, b with
  | .inr u, .inr v => if u.1 ∈ Q ∨ v.1 ∈ Q then .inr (u, v) else .inl ()
  | _, _ => .inl ()

/-- Vertices in Q and the incident directed parent-child edges indexed by their
child words. The empty word is the root. Spine edges are precisely those with
a spine-marked child. The two positions distinguish all directions. -/
def fullRead (Q : Finset (Site d)) (u : Window d) :
    Window d × (List ℕ → Unit ⊕ ((Site d × Bool) × (Site d × Bool))) :=
  (fun w ↦ match u w with
    | .inl _ => .inl ()
    | .inr v => if v.1 ∈ Q then .inr v else .inl (),
   fun w ↦ if w = [] then .inl () else incident Q (u w.dropLast) (u w))

/-- The full box record is measurable on its enlarged spatial window. -/
theorem measurable_fullRead (Q : Finset (Site d)) : Measurable (fullRead Q) := by
  let _ : MeasurableSingletonClass (Unit ⊕ (Site d × Bool)) := ⟨fun a ↦ by
    cases a with
    | inl u => simpa using (show MeasurableSet ((Sum.inl : Unit → Unit ⊕ (Site d × Bool)) '' {u}) from
        (measurableSet_singleton u).inl_image)
    | inr v => simpa using (show MeasurableSet ((Sum.inr : Site d × Bool → Unit ⊕ (Site d × Bool)) '' {v}) from
        (measurableSet_singleton v).inr_image)⟩
  have read (w : List ℕ) : Measurable (fun u : Window d ↦ u w) := measurable_pi_apply w
  apply Measurable.prodMk <;> apply measurable_pi_iff.mpr <;> intro w
  · let mask : Unit ⊕ (Site d × Bool) → Unit ⊕ (Site d × Bool) := fun c ↦ match c with
      | .inl _ => .inl ()
      | .inr v => if v.1 ∈ Q then .inr v else .inl ()
    exact (measurable_of_countable mask).comp (read w)
  · by_cases hw : w = []
    · simp [hw]
    · simp only [hw, ite_false]
      exact (measurable_of_countable (Function.uncurry (incident Q))).comp
        ((read w.dropLast).prodMk (read w))

/-- An eventwise probability comparison persists after drawing independent
marks from any common probability law, by integration over the marks. -/
theorem marked_event_le {α β γ ζ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace ζ] (μ : Measure α) (ν : Measure β) (η : Measure ζ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (f : α → γ) (g : β → γ) (hf : Measurable f) (hg : Measurable g) (c : ℝ≥0∞)
    (h : ∀ s : Set γ, MeasurableSet s → μ (f ⁻¹' s) ≤ ν (g ⁻¹' s) + c)
    (s : Set (γ × ζ)) (hs : MeasurableSet s) :
    μ.prod η (Prod.map f id ⁻¹' s) ≤ ν.prod η (Prod.map g id ⁻¹' s) + c := by
  rw [Measure.prod_apply_symm ((hf.prodMap measurable_id) hs),
    Measure.prod_apply_symm ((hg.prodMap measurable_id) hs)]
  calc
    _ ≤ ∫⁻ z, ν ((fun x ↦ (x,z)) ⁻¹' (Prod.map g id ⁻¹' s)) + c ∂η := by
      exact lintegral_mono fun z ↦ h ((fun a ↦ (a,z)) ⁻¹' s) ((measurable_id.prodMk measurable_const) hs)
    _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

/-- A uniform total-variation bound is preserved when the same independent mark
law is used on the two samples. -/
theorem marked_event_diff {α β γ ζ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace ζ] (μ : Measure α) (ν : Measure β) (η : Measure ζ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (f : α → γ) (g : β → γ) (hf : Measurable f) (hg : Measurable g) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ s : Set γ, MeasurableSet s → |μ.real (f ⁻¹' s) - ν.real (g ⁻¹' s)| ≤ a)
    (s : Set (γ × ζ)) (hs : MeasurableSet s) :
    |(μ.prod η).real (Prod.map f id ⁻¹' s) - (ν.prod η).real (Prod.map g id ⁻¹' s)| ≤ a := by
  have castLe {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
      x ≤ y + ENNReal.ofReal a ↔ x.toReal ≤ y.toReal + a := by
    rw [← ENNReal.toReal_le_toReal hx (ENNReal.add_ne_top.mpr ⟨hy, ENNReal.ofReal_ne_top⟩),
      ENNReal.toReal_add hy ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha]
  have h₁ (t) (ht : MeasurableSet t) : μ (f ⁻¹' t) ≤ ν (g ⁻¹' t) + ENNReal.ofReal a := by
    apply (castLe (measure_ne_top μ _) (measure_ne_top ν _)).mpr
    have hn := (abs_le.mp (h t ht)).2
    simp only [Measure.real] at hn
    linarith
  have h₂ (t) (ht : MeasurableSet t) : ν (g ⁻¹' t) ≤ μ (f ⁻¹' t) + ENNReal.ofReal a := by
    apply (castLe (measure_ne_top ν _) (measure_ne_top μ _)).mpr
    have hn := (abs_le.mp (h t ht)).1
    simp only [Measure.real] at hn
    linarith
  have hl := (castLe (measure_ne_top (μ.prod η) _) (measure_ne_top (ν.prod η) _)).mp
    (marked_event_le μ ν η f g hf hg _ h₁ s hs)
  have hr := (castLe (measure_ne_top (ν.prod η) _) (measure_ne_top (μ.prod η) _)).mp
    (marked_event_le ν μ η g f hg hf _ h₂ s hs)
  unfold Measure.real
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Local
open Local

/-- Lemma 2.2, full box records including all incident edges, the root, directed
spine and independent names. The full independent name field is available to
the test, so in particular it may read only the names of the visible objects. -/
theorem fullLocalRecord_totalVariation {d : ℕ} [NeZero d] (p : CriticalOffspring)
    (hd : 5 ≤ d) (Q : Finset (Site d)) (ι : Type*) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ s, MeasurableSet s →
      |((finiteSpineLaw p R).prod (nameLaw ι)).real
          (Prod.map (fullRead Q ∘ finiteWindow (withNeighbours Q)) id ⁻¹' s) -
        ((spatialLaw p d).prod (nameLaw ι)).real
          (Prod.map (fullRead Q ∘ kestenWindow (withNeighbours Q)) id ⁻¹' s)| < ε := by
  let f := fullRead Q ∘ finiteWindow (withNeighbours Q)
  let g := fullRead Q ∘ kestenWindow (withNeighbours Q)
  have hf : Measurable f := (measurable_fullRead Q).comp (measurable_finiteWindow _)
  have hg : Measurable g := (measurable_fullRead Q).comp (measurable_kestenWindow _)
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [spatialWindow_totalVariation p hd (withNeighbours Q) hhalf, eventually_ge_atTop 1] with R hR hpos
  let μ := finiteSpineLaw (d := d) p R
  let _ : IsProbabilityMeasure μ := finiteSpineLaw_isProbability p (by omega) hpos
  intro s hs
  exact (marked_event_diff μ (spatialLaw p d) (nameLaw ι) f g hf hg hhalf.le
    (fun t ht ↦ (hR _ ((measurable_fullRead Q) ht)).le) s hs).trans_lt (by linarith)

end BRW.Simplified
