module

public import BRW.SimplifiedDimerAddressCutReadout
public import BRW.SimplifiedDimerCutWindowSum
public import BRW.SimplifiedDimerBoundaryLimit

@[expose] public section

/-! Annular free-edge exchange in a spatial cutoff. Both sides read the same original address-labelled marks and use the actual boundary of every eligible cut. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- The finite and infinite experiments use this same spatial readout for the selected physical bond of each cut slot. -/
def windowSelected (φ : MarkedWindowRecord d → List ℕ × ℕ → Name × Name × Site d × Site d → ℝ≥0∞)
    (Y : MarkedWindowRecord d) (u : List ℕ × ℕ) := φ Y u (windowBond Y.1.1 Y.2.1 u)

/-- If a local reader implements a residual-forest score on each true
candidate, the sums over all actual selected bonds and all uniformly
resampled bonds have equal annular integrals. The hypotheses call for
pointwise reading of individual edges and measurable name tests. -/
theorem annular_local_exchange (p : CriticalOffspring) (hd : 2≤d) (t : ℕ)
    (g : (n : ℕ) → (F : NamedForestInventory hd n) → F.Join → (Fin n → Name) → ℝ≥0∞)
    (hg : ∀ n F e, Measurable (g n F e))
    (φ : MarkedWindowRecord d → List ℕ × ℕ → Name × Name × Site d × Site d → ℝ≥0∞)
    (read : ∀ (b : EndpointCode d) (C : RankedChart hd) (a : C.shape.Assignment hd) (f : List ℕ → Name)
      (U : (List ℕ × Table d) → Finset ℕ),
      let δ := formalExitDir hd
      let Q := latticeCube (0 : Site d) (2*(t:ℝ))
      let B := cutWindow Q
      let V : MarkedWindowRecord d := (fullRead B (finiteWindow (withNeighbours B) (b.record δ)),f,U)
      C.shape.gapKey hd a C.gap=b.1.exitWord → b.sample δ∈C.shape.realEvent hd a → U∈C.shape.addressSeedEvent hd a →
      position 0 (b.steps δ) b.1.exitWord∉B → ∀ (c : NamedCut C.inventory), (cutIndices c.forest.graph c.forest.root).card≤t →
        ∀ q : c.forest.Join, φ V (parentSlot (C.particleKey a c.far)) (nameBond f (C.candidateKey a c q))=
          g C.count c.forest q (fun i ↦ f (C.particleKey a i))) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    let B := cutWindow Q
    let obs := Prod.map (fullRead B ∘ finiteWindow (withNeighbours B)) (id : ((List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)) → _)
    ∀ᶠ R : ℝ in Filter.atTop,
      (∫⁻ Y, freeSlotSum hd Q t (windowSelected φ) (obs Y) ∂(realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)))=
        ∫⁻ Y, freeSlotSum hd Q t (windowResample Q φ) (obs Y) ∂(realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)) := by
  let δ := formalExitDir hd
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let obs := Prod.map (fullRead B ∘ finiteWindow (withNeighbours B)) (id : ((List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)) → _)
  let G (n : ℕ) (F : NamedForestInventory hd n) (q : F.Join) (v : Fin n → Name) :=
    if (cutIndices F.graph F.root).card≤t then g n F q v else 0
  have mG (n F e) : Measurable (G n F e) := by
    unfold G; split <;> first | exact hg .. | exact measurable_const
  dsimp only
  filter_upwards [annular_vacancy_outside p hd B] with R vacancy
  let μ : Measure (EndpointDraw d) := (realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
  have hc := marked_annulus_ae p hd R _ (fun z _ ↦ addressed_cut_readout p hd z)
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have hv : ∀ᵐ Y ∂μ, ∃ c : EndpointCode d, Y.1=c.record δ ∧ position 0 (c.steps δ) c.1.exitWord∉B :=
    Measure.quasiMeasurePreserving_fst.ae vacancy
  let L := fun n (T : NamedTreeInventory hd n) (c : NamedCut T) ↦ G n c.forest c.candidate
  let H := fun n (T : NamedTreeInventory hd n) (c : NamedCut T) (v : Fin n → Name) ↦
    (Fintype.card c.forest.Join : ℝ≥0∞)⁻¹ * ∑ q : c.forest.Join, G n c.forest q v
  have matchBoth : ∀ᵐ Y ∂μ, freeSlotSum hd Q t (windowSelected φ) (obs Y)=addressCutSum hd (terminalSite Y.1) L Y ∧
      freeSlotSum hd Q t (windowResample Q φ) (obs Y)=addressCutSum hd (terminalSite Y.1) H Y := by
    filter_upwards [hc,hv] with Y ⟨b,C,a,eq,gap,real,marks,calcSum⟩ ⟨b',eq',away⟩
    have same : b'=b := endpointCode_record_injective δ (eq'.symm.trans eq)
    subst b'
    let V := obs Y
    let W := finiteWindow B (b.record δ)
    have sites : V.1.1=W := by change (fullRead B (finiteWindow (withNeighbours B) Y.1)).1=_; rw [eq,finite_fullRead_sites]
    have measureCut (c : NamedCut C.inventory) (h : (cutIndices c.forest.graph c.forest.root).card≤t) (q : c.forest.Join) :
        φ V (parentSlot (C.particleKey a c.far)) (nameBond Y.2.1 (C.candidateKey a c q))=g _ _ q (fun i ↦ Y.2.1 (C.particleKey a i)) := by
      have act := read b C a Y.2.1 Y.2.2 gap real marks away c h q
      change φ (fullRead B (finiteWindow (withNeighbours B) Y.1),Y.2.1,Y.2.2) _ _=_
      simpa only [eq] using act
    have reindex (f : MarkedWindowRecord d → List ℕ × ℕ → ℝ≥0∞) :
        freeSlotSum hd Q t f V=∑' c : NamedCut C.inventory, if (cutIndices c.forest.graph c.forest.root).card≤t then f V (parentSlot (C.particleKey a c.far)) else 0 := by
      unfold freeSlotSum; rw [sites]
      exact C.endpoint_slot_sum a b δ gap real Y.2.2 marks t away (f V)
    constructor
    · rw [calcSum L]
      change freeSlotSum hd Q t (windowSelected φ) V=_
      rw [reindex]; apply tsum_congr; intro c
      by_cases h : (cutIndices c.forest.graph c.forest.root).card≤t
      · simp only [L,G,ite_eq_left h,windowSelected,sites]
        exact (congrArg (φ V (parentSlot (C.particleKey a c.far))) (C.window_selected_bond a b δ gap real c t h Y.2.1)).trans (measureCut c h _)
      · simp only [L,G,ite_eq_right h]
    · rw [calcSum H]
      change freeSlotSum hd Q t (windowResample Q φ) V=_
      rw [reindex]; apply tsum_congr; intro c
      by_cases h : (cutIndices c.forest.graph c.forest.root).card≤t
      · simp only [H,G,ite_eq_left h,windowResample,sites]
        obtain ⟨u,k,key,_⟩ := C.child_slot a _ real (C.native_cut_side a _ real c).1
        have word : (parentSlot (C.particleKey a c.far)).1++[(parentSlot (C.particleKey a c.far)).2]=C.particleKey a c.far := by rw [key,parentSlot_child]
        rw [word,C.window_boundary_average a b δ gap real c t h]
        exact congrArg (_ * ·) (Finset.sum_congr rfl fun q _ ↦ measureCut c h q)
      · simp [G,H,h]
  exact (lintegral_congr_ae (matchBoth.mono fun _ h ↦ h.1)).trans
    ((address_annular_exchange p hd R G mG).trans (lintegral_congr_ae (matchBoth.mono fun _ h ↦ h.2.symm)))

end BRW.Simplified.Dimer
