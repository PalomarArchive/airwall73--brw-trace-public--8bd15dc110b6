module

public import BRW.SimplifiedDimerForestReconstruction
public import BRW.SimplifiedDimerChartNames
public import BRW.SimplifiedDimerNativeExchange

@[expose] public section

/-! Full high-dimensional finite pairing on one native endpoint draw
and one draw of the two ordinary trees. Each physical boundary bond and
each original free edge carries an arbitrary nonnegative public score. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {n d : ℕ} [NeZero d] {hd : 2≤d}

/-- Score one eligible physical endpoint cut with the genuine sorted
name vector when its whole marked tree occurs at the specified sites. -/
def NamedCut.score {T : NamedTreeInventory hd n} (_c : NamedCut T) (z : Site d) (g : (Fin n → Name) → ℝ≥0∞) (Y : EndpointDraw d) :=
  if h : formalPlacement hd z T.root T.tip T.table then (T.chart h.1).reader.score (zeroNames n) g Y else 0

/-- Score one physical alternative on a whole residual forest realized
by the two independent ordinary trees. All alternatives use the same names. -/
def NamedForestInventory.score (F : NamedForestInventory hd n) (z : Site d) (g : (Fin n → Name) → ℝ≥0∞) (Y : ForestDraw d) :=
  if h : formalPlacement hd z F.root F.tip F.table then (F.rankedOrdinary z h).reader.score (zeroNames n) g Y else 0

/-- Measurability of a physical cut score under the original endpoint law. -/
theorem NamedCut.measurable_score {T : NamedTreeInventory hd n} (c : NamedCut T) (z : Site d) {g : (Fin n → Name) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (c.score z g) := by
  change Measurable (fun Y ↦ c.score z g Y)
  by_cases h : formalPlacement hd z T.root T.tip T.table
  · simpa only [NamedCut.score,dite_eq_left h] using (T.chart h.1).reader.measurable_score (zeroNames n) hg
  · simpa only [NamedCut.score,dite_eq_right h] using (measurable_const : Measurable (fun _ : EndpointDraw d ↦ (0:ℝ≥0∞)))

/-- Measurability of any joint-name score for a whole ordinary pair. -/
theorem NamedForestInventory.measurable_score (F : NamedForestInventory hd n) (z : Site d) {g : (Fin n → Name) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (F.score z g) := by
  change Measurable (fun Y ↦ F.score z g Y)
  by_cases h : formalPlacement hd z F.root F.tip F.table
  · simpa only [NamedForestInventory.score,dite_eq_left h] using (F.rankedOrdinary z h).reader.measurable_score (zeroNames n) hg
  · simpa only [NamedForestInventory.score,dite_eq_right h] using (measurable_const : Measurable (fun _ : ForestDraw d ↦ (0:ℝ≥0∞)))

/-- A fixed physical reattachment has the manuscript's density relative
to the original two-ordinary-tree chart for every nonnegative Borel
function of all its names. -/
theorem NamedForestInventory.rejoin_integral (F : NamedForestInventory hd n) (p : CriticalOffspring) (z : Site d)
    (q : F.Join) (g : (Fin n → Name) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ Y, (F.freeCut q).score z g Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)))=
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*∫⁻ Y, F.score z g Y ∂markedForestLaw p hd := by
  let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
  let ν := markedForestLaw p hd
  have _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have inj : ∀ᵐ Y ∂μ, Function.Injective Y.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (names_injective_ae (List ℕ)))
  have ij : ∀ᵐ Y ∂ν, Function.Injective Y.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (names_injective_ae (List ℕ)))
  by_cases h : formalPlacement hd z F.root F.tip F.table
  · have yes : formalPlacement hd z (F.joinedInventory q).root (F.joinedInventory q).tip (F.joinedInventory q).table := (F.join_formal_iff q z).mpr h
    simp only [NamedCut.score,NamedForestInventory.score,dite_eq_left yes,dite_eq_left h]
    apply ((F.joinedInventory q).chart yes.1).reader.compare (F.rankedOrdinary z h).reader μ ν (zeroNames n) inj ij _ _ g hg
    intro B hm; exact F.actual_forest_pairing p z h q hm
  · have no : ¬formalPlacement hd z (F.joinedInventory q).root (F.joinedInventory q).tip (F.joinedInventory q).table := mt (F.join_formal_iff q z).mp h
    simp [NamedCut.score,NamedForestInventory.score,no,h]

/-- A single endpoint draw summed over all its realized pointed marked
inventories. A cut score may read its whole marked tree. -/
def markedEndpointCutSum (hd : 2≤d) (z : Site d)
    (g : (n : ℕ) → (T : NamedTreeInventory hd n) → NamedCut T → (Fin n → Name) → ℝ≥0∞) (Y : EndpointDraw d) :=
  ∑' (n : ℕ) (t : (T : NamedTreeInventory hd n) × NamedCut T), t.2.score z (g n t.1 t.2) Y

/-- Sum over all physical boundary bonds on the single original draw
of the two independent marked ordinary trees. -/
def markedForestBoundarySum (hd : 2≤d) (z : Site d)
    (g : (n : ℕ) → (F : NamedForestInventory hd n) → F.Join → (Fin n → Name) → ℝ≥0∞) (Y : ForestDraw d) :=
  ∑' (n : ℕ) (F : NamedForestInventory hd n), ∑ q : F.Join, F.score z (g n F q) Y

/-- On both original probability spaces the entire count is recovered
by native reattachment with coefficient 2d ε². The chosen directed bond
and the marked residual forest may both be tested jointly with the names. -/
theorem original_marked_pairing (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (g : (n : ℕ) → (F : NamedForestInventory hd n) → F.Join → (Fin n → Name) → ℝ≥0∞) (hg : ∀ n F q, Measurable (g n F q)) :
    (∫⁻ Y, markedEndpointCutSum hd z (fun n _ c ↦ g n c.forest c.candidate) Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)))=
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2) * ∫⁻ Y, markedForestBoundarySum hd z g Y ∂markedForestLaw p hd := by
  let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
  let ν := markedForestLaw p hd
  let k := 2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2
  let L (n) (t : (T : NamedTreeInventory hd n) × NamedCut T) := t.2.score z (g n t.2.forest t.2.candidate)
  let R (n) (F : NamedForestInventory hd n) (q : F.Join) := F.score z (g n F q)
  have hl (n t) : Measurable (L n t) := t.2.measurable_score z (hg n _ _)
  have hr (n F q) : Measurable (R n F q) := F.measurable_score z (hg n F q)
  have pair (n) (f : (F : NamedForestInventory hd n) × F.Join) : (∫⁻ Y, L n ((markedCutRejoin hd n).symm f) Y ∂μ)=k*∫⁻ Y, R n f.1 f.2 Y ∂ν := by
    have eq := congrArg (fun v : (F : NamedForestInventory hd n) × F.Join ↦ g n v.1 v.2) ((markedCutRejoin hd n).apply_symm_apply f)
    change (∫⁻ Y, (f.1.freeCut f.2).score z (g n (f.1.freeCut f.2).forest (f.1.freeCut f.2).candidate) Y ∂μ)=_
    rw [show g n (f.1.freeCut f.2).forest (f.1.freeCut f.2).candidate=g n f.1 f.2 from eq]
    exact f.1.rejoin_integral p z f.2 _ (hg n f.1 f.2)
  change (∫⁻ Y, ∑' n, ∑' t, L n t Y ∂μ)=k*∫⁻ Y, ∑' n, ∑' F, ∑ q, R n F q Y ∂ν
  rw [lintegral_tsum (fun n ↦ (Measurable.tsum (hl n)).aemeasurable),
    lintegral_tsum (fun n ↦ (Measurable.tsum (fun F ↦ Finset.measurable_fun_sum _ fun q _ ↦ hr n F q)).aemeasurable),←ENNReal.tsum_mul_left]
  apply tsum_congr; intro n
  rw [lintegral_tsum (fun t ↦ (hl n t).aemeasurable),←(markedCutRejoin hd n).symm.tsum_eq (fun t ↦ ∫⁻ Y, L n t Y ∂μ)]
  trans ∑' f : (F : NamedForestInventory hd n) × F.Join, k*∫⁻ Y, R n f.1 f.2 Y ∂ν
  · exact tsum_congr (pair n)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_sigma',lintegral_tsum (fun F ↦ (Finset.measurable_fun_sum _ (fun q _ ↦ hr n F q)).aemeasurable)]
  apply congrArg (fun v : ℝ≥0∞ ↦ k*v)
  exact tsum_congr fun F ↦ by rw [tsum_fintype,lintegral_finsetSum _ (fun q _ ↦ hr n F q)]

/-- The high-dimensional marked finite pairing, with the full public
observation of the original endpoint, the actual root-side names, and
one directed physical edge. This is the nonnegative-test version. -/
theorem marked_path_forest_pairlaw (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (Φ : MarkedObservation d → (Set Name × Name × Name × Site d × Site d) → ℝ≥0∞)
    (meas : ∀ n (F : NamedForestInventory hd n) (q : F.Join), Measurable (fun a ↦ Φ (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a) (F.publicCut q a))) :
    let g := fun n (F : NamedForestInventory hd n) (q : F.Join) a ↦ Φ (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a) (F.publicCut q a)
    (∫⁻ Y, markedEndpointCutSum hd z (fun _ T c a ↦ Φ (rankedObservation hd T.root T.table (fun i ↦ (T.marks i).val) a) (c.forest.publicCut c.candidate a)) Y
      ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)))=
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2) * ∫⁻ Y, markedForestBoundarySum hd z g Y ∂markedForestLaw p hd := by
  dsimp only
  let A (n) (T : NamedTreeInventory hd n) (c : NamedCut T) a := Φ (rankedObservation hd T.root T.table (fun i ↦ (T.marks i).val) a) (c.forest.publicCut c.candidate a)
  let g (n) (F : NamedForestInventory hd n) (q : F.Join) a := Φ (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a) (F.publicCut q a)
  have eq : A=(fun n _ c ↦ g n c.forest c.candidate) := by funext n T c a; unfold A g; rw [c.observation a]
  change (∫⁻ Y, markedEndpointCutSum hd z A Y ∂_)=_*∫⁻ Y, markedForestBoundarySum hd z g Y ∂_
  rw [eq]; exact original_marked_pairing p hd z g meas

end BRW.Simplified.Dimer
