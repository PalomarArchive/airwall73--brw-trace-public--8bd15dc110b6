module

public import BRW.SimplifiedDimerBoundaryWindow
public import BRW.MeanOccupation

@[expose] public section

/-! Measurable uniform boundary sampling at a bounded Kesten ray cut.
Address pairs enumerate colonies once, independently of the number of
particles at either dimer. Physical bonds are oriented out of the cut. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

/-- An address for a directed physical candidate, distinguishing both
owners and both actual sites of the lattice bond. -/
abbrev BoundaryKey (d : ℕ) := List ℕ × List ℕ × Site d × Site d

/-- Read the two public names on an addressed physical candidate. -/
def nameBond (f : List ℕ → Name) (e : BoundaryKey d) : Name × Name × Site d × Site d := (f e.1,f e.2.1,e.2.2)

/-- A boundary edge of the spatial window in countable owner coordinates,
with any number of particle witnesses for each owner. -/
def boundaryKeys (Q : Finset (Site d)) (W : Window d) (v : List ℕ) : Set (BoundaryKey d) :=
  {e | ∃ w u x y, ¬v <+: w ∧ v <+: u ∧ windowSite W w=some x ∧ windowSite W u=some y ∧
    x∈Q ∧ e.2.2.1∈Q ∧ e.2.2∈bonds (base x) (base y) ∧ windowOwner W w=e.1 ∧ windowOwner W u=e.2.1}

/-- Membership of each physical boundary index is Borel in the full
spatial record, including windows with repeated particle visits. -/
theorem measurable_boundary_key (Q : Finset (Site d)) (v : List ℕ) (e : BoundaryKey d) :
    MeasurableSet {W | e∈boundaryKeys Q W v} := by
  change MeasurableSet {W : Window d | ∃ w u x y, _}
  simp only [Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun w ↦ .iUnion fun u ↦ .iUnion fun x ↦ .iUnion fun y ↦
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((measurableSet_windowSite w x).inter ((measurableSet_windowSite u y).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((measurableSet_eq_fun (measurable_windowOwner w) measurable_const).inter
        (measurableSet_eq_fun (measurable_windowOwner u) measurable_const))))))))

/-- Exactly the named physical candidates of the original local reader
are obtained by applying the one shared vector of names to these keys. -/
theorem nameBond_image (Q : Finset (Site d)) (W : Window d) (f : List ℕ → Name) (v : List ℕ) :
    nameBond f '' boundaryKeys Q W v=windowBoundary Q W f v := by
  ext e; constructor
  · rintro ⟨k,⟨w,u,x,y,h₁,h₂,a,b,h₃,h₄,h₅,c,l⟩,rfl⟩
    exact ⟨w,u,x,y,h₁,h₂,a,b,h₃,h₄,h₅,congrArg f c,congrArg f l⟩
  · rintro ⟨w,u,x,y,h₁,h₂,a,b,h₃,h₄,h₅,c,l⟩
    exact ⟨(windowOwner W w,windowOwner W u,e.2.2),⟨w,u,x,y,h₁,h₂,a,b,h₃,h₄,h₅,rfl,rfl⟩,Prod.ext c (Prod.ext l rfl)⟩

/-- Each named physical boundary edge is counted once under injective
names, even when several different genealogical particles witness it. -/
def windowBoundaryEquiv (Q : Finset (Site d)) (W : Window d) (f : List ℕ → Name) (inj : Function.Injective f) (v : List ℕ) :
    boundaryKeys Q W v ≃ windowBoundary Q W f v :=
  (Equiv.Set.imageOfInjOn (nameBond f) _ (fun _ _ _ _ h ↦ Prod.ext (inj (congrArg Prod.fst h))
    (Prod.ext (inj (congrArg (fun e ↦ e.2.1) h)) (congrArg (fun e ↦ e.2.2) h)))).trans
    (Equiv.subtypeEquivRight (fun e ↦ Set.ext_iff.mp (nameBond_image Q W f v) e))

/-- A window score summed over all of its distinct physical candidates. -/
def keyedBoundarySum (Q : Finset (Site d)) (W : Window d) (v : List ℕ) (g : BoundaryKey d → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' e, if e∈boundaryKeys Q W v then g e else 0

/-- Expected score under the uniform choice among its physical boundary
candidates, with the empty-boundary contribution given by zero. -/
def keyedBoundaryAverage (Q : Finset (Site d)) (W : Window d) (v : List ℕ) (g : BoundaryKey d → ℝ≥0∞) : ℝ≥0∞ :=
  (keyedBoundarySum Q W v (fun _ ↦ 1))⁻¹ * keyedBoundarySum Q W v g

/-- A uniformly resampled bounded score remains bounded on every input
window, including the null exceptional inputs of the spatial laws. -/
theorem keyedBoundaryAverage_le (Q : Finset (Site d)) (W : Window d) (v : List ℕ) (g : BoundaryKey d → ℝ≥0∞) (hg : ∀ e, g e≤1) :
    keyedBoundaryAverage Q W v g≤1 := by
  unfold keyedBoundaryAverage
  calc
    _ ≤ (keyedBoundarySum Q W v (fun _ ↦ 1))⁻¹ * keyedBoundarySum Q W v (fun _ ↦ 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); apply ENNReal.tsum_le_tsum; intro e; by_cases h : e∈boundaryKeys Q W v <;> simp [h,hg]
    _ ≤ 1 := ENNReal.inv_mul_le_one _

/-- Joint measurability of the local uniform average when each candidate
score can also read the full marked and named window. -/
theorem measurable_boundary_average (Q : Finset (Site d)) (v : List ℕ)
    (g : MarkedWindowRecord d → BoundaryKey d → ℝ≥0∞) (hm : ∀ e, Measurable (fun Y ↦ g Y e)) :
    Measurable (fun Y : MarkedWindowRecord d ↦ keyedBoundaryAverage Q Y.1.1 v (g Y)) := by
  have sumMeas (h : MarkedWindowRecord d → BoundaryKey d → ℝ≥0∞) (hh : ∀ e, Measurable (fun Y ↦ h Y e)) :
      Measurable (fun Y : MarkedWindowRecord d ↦ keyedBoundarySum Q Y.1.1 v (h Y)) := by
    apply Measurable.tsum; intro e; exact (hh e).ite ((measurable_fst.comp measurable_fst) (measurable_boundary_key Q v e)) measurable_const
  exact (sumMeas (fun _ _ ↦ 1) (fun _ ↦ measurable_const)).inv.mul (sumMeas g hm)

/-- The root-side physical boundary is finite almost surely for every
bounded actual ray cut in dimension at least five. -/
theorem finite_ray_boundary (p : CriticalOffspring) (hd : 5≤d) :
    ∀ᵐ Z ∂markedInputLaw p (by omega : 2≤d), ∀ n t, externalRayStep Z.1 n → (rayRootKeys Z.1 n).ncard≤t →
      (rayBoundary (by omega) Z n).Finite := by
  let hdim : 2≤d := by omega
  let _ : IsProbabilityMeasure (seedLaw p hdim) := by unfold seedLaw; infer_instance
  have good : ∀ᵐ Z ∂markedInputLaw p hdim, Function.Injective Z.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (names_injective_ae (List ℕ)))
  filter_upwards [good,Measure.quasiMeasurePreserving_fst.ae (finite_particles_at_all_sites p (by omega : 4<d) 0),
    Measure.quasiMeasurePreserving_fst.ae (Recurrence.spatial_spine_root_sides_finite_ae p d)] with Z inj particles sides n t ext bound
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let V := cutWindow Q
  let W := kestenWindow V Z.1
  let words := ⋃ x∈(V : Set (Site d)), {w : List ℕ | w∈kestenTree Z.1.1 ∧ position 0 Z.1.2 w=x}
  have fw : words.Finite := V.finite_toSet.biUnion fun x _ ↦ particles x
  let K := (words.image (fun w ↦ Z.2.1 (windowOwner W w)))
  have fk : K.Finite := fw.image _
  have subset : windowBoundary Q W Z.2.1 (spine Z.1.1 (n+1))⊆K ×ˢ (K ×ˢ ((Q:Set (Site d)) ×ˢ (withNeighbours Q:Set (Site d)))) := by
    rintro e ⟨w,u,x,y,_,_,hx,hy,_,eq,bond,ne,me⟩
    obtain ⟨hw,sx,bx⟩ := (windowSite_kesten ..).mp hx
    obtain ⟨hu,sy,by'⟩ := (windowSite_kesten ..).mp hy
    exact ⟨⟨w,Set.mem_iUnion₂.mpr ⟨x,bx,hw,sx⟩,ne⟩,⟨u,Set.mem_iUnion₂.mpr ⟨y,by',hu,sy⟩,me⟩,
      eq,(endpoints_mem_withNeighbours Q (physicalBond_fields bond).2.2 (.inl eq)).2⟩
  rw [←window_boundary_eq hdim Z n t ext inj ((sides n).image _) bound]
  exact (fk.prod (fk.prod (Q.finite_toSet.prod (withNeighbours Q).finite_toSet))).subset subset

/-- The average read on addressed coordinates is precisely the uniform
sum on the *public* directed physical boundary, with its real cardinal. -/
theorem ray_boundary_average (hd : 2≤d) (Z : MarkedInput d) (n t : ℕ) (ext : externalRayStep Z.1 n)
    (inj : Function.Injective Z.2.1) (fin : (rayRootKeys Z.1 n).Finite) (cut : (rayRootKeys Z.1 n).ncard≤t)
    (finite : (rayBoundary hd Z n).Finite) (g : Name × Name × Site d × Site d → ℝ≥0∞) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    keyedBoundaryAverage Q (kestenWindow (cutWindow Q) Z.1) (spine Z.1.1 (n+1)) (g ∘ nameBond Z.2.1)=
      ((rayBoundary hd Z n).ncard : ℝ≥0∞)⁻¹ * ∑' e : rayBoundary hd Z n, g e.val := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let W := kestenWindow (cutWindow Q) Z.1
  let v := spine Z.1.1 (n+1)
  let A := boundaryKeys Q W v
  let D := rayBoundary hd Z n
  let equiv := (windowBoundaryEquiv Q W Z.2.1 inj v).trans (Equiv.subtypeEquivRight (fun e ↦ Set.ext_iff.mp (window_boundary_eq hd Z n t ext inj fin cut) e))
  have sums (h : Name × Name × Site d × Site d → ℝ≥0∞) : keyedBoundarySum Q W v (h ∘ nameBond Z.2.1)=∑' e : D, h e.val := by
    have r := tsum_subtype A (h ∘ nameBond Z.2.1)
    change (∑' e, if e∈A then (h ∘ nameBond Z.2.1) e else 0)=_
    simpa only [Set.indicator_apply] using r.symm.trans (equiv.tsum_eq (fun e : D ↦ h e.val))
  dsimp only; unfold keyedBoundaryAverage
  have card : keyedBoundarySum Q W v (fun _ ↦ 1)=(D.ncard : ℝ≥0∞) := by
    let _ := finite.fintype
    simpa [D,tsum_fintype,Function.comp_def] using sums (fun _ ↦ 1)
  rw [card,sums]

end BRW.Simplified.Dimer
