module

public import BRW.SimplifiedDimerWindowPorts
public import BRW.SimplifiedRealRadius

@[expose] public section

/-! Measurable mark sampling on a full dimer window. The same marking
seeds can be used before and after the spatial local limit. -/

noncomputable section
open MeasureTheory LatticeProb Finset Filter
open scoped ENNReal Classical Topology
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The event that a fixed word appears at a prescribed site in a spatial record. -/
theorem measurableSet_windowSite (w : List ℕ) (x : Site d) : MeasurableSet {W : Window d | windowSite W w=some x} := by
  let C : Set (Unit ⊕ (Site d × Bool)) := Sum.inr '' ({(x,false),(x,true)} : Set (Site d × Bool))
  have hm : MeasurableSet C := ((measurableSet_singleton (x,true)).insert (x,false)).inr_image
  convert (show Measurable (fun W : Window d ↦ W w) from measurable_pi_apply w) hm using 1
  ext W; change windowSite W w=some x ↔ W w∈C
  cases h : W w with
  | inl u => simp [C,windowSite,h]
  | inr v => obtain ⟨y,b⟩ := v; cases b <;> simp [C,windowSite,h]

/-- Eligibility of a key and both physical sites of that port are measurable in the local particle record. -/
theorem measurableSet_windowPort (hd : 2≤d) (a : Site d) (r : List ℕ) (q : PortKey) (xy : Site d × Site d) :
    MeasurableSet {W : Window d | windowPort hd W a r q xy} := by
  cases q with
  | none => exact .const _
  | some q =>
    obtain ⟨u,v⟩ := q
    exact (measurableSet_windowSite u xy.1).inter ((measurableSet_windowSite v xy.2).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (((measurable_windowOwner u) (measurableSet_singleton r)).inter (.const _)))))

/-- Physical table of a colony based at a specified dimer, tested solely on the finite spatial record. -/
def windowMatches (hd : 2≤d) (W : Window d) (a : Site d) (r : List ℕ) (T : Table d) : Prop :=
  T.1=a ∧ (∀ q : PortKey, (∃ xy, windowPort hd W a r q xy) ↔ Encodable.encode q∈T.2.1) ∧
    ∀ b : T.2.1, ∃ q : PortKey, Encodable.encode q=b.val ∧ windowPort hd W a r q ((T.2.2 b).inside,(T.2.2 b).outside)

/-- On a Kesten window containing the whole dimer and its incident bonds a prescribed local table matches exactly when the original table matches. -/
theorem windowMatches_kesten (hd : 2≤d) (B : Finset (Site d)) (ω : SpatialSample d) (r : List ℕ) (a : Site d)
    (hr : base (position 0 ω.2 r)=a) (hB : withNeighbours (sites a)⊆B) (T : Table d) :
    windowMatches hd (kestenWindow B ω) a r T ↔ Matches hd ω r T := by
  unfold windowMatches Matches
  simp_rw [windowPort_kesten hd B ω r a hr hB]
  rw [hr]
  constructor
  · rintro ⟨ha,hi,hb⟩
    refine ⟨ha,fun q ↦ ?_,fun b ↦ ?_⟩
    · simpa using hi q
    · obtain ⟨q,he,_,hh⟩ := hb b; exact ⟨q,he,hh.symm⟩
  · rintro ⟨ha,hi,hb⟩
    refine ⟨ha,fun q ↦ by simpa using hi q,fun b ↦ ?_⟩
    obtain ⟨q,he,hh⟩ := hb b; exact ⟨q,he,(hi q).mpr (he.symm ▸ b.property),hh.symm⟩

/-- Read all mark kernels from one local record, with the same countable table choice used on the original tree. -/
def windowTable (hd : 2≤d) (W : Window d) (a : Site d) (r : List ℕ) : Table d :=
  if h : ∃ T, windowMatches hd W a r T then h.choose else ⟨0,∅,fun i ↦ (notMem_empty _ i.property).elim⟩

/-- The entire local table reader recovers the one actually used for drawing Kesten marks. -/
theorem windowTable_kesten (hd : 2≤d) (B : Finset (Site d)) (ω : SpatialSample d) (r : List ℕ) (a : Site d)
    (hr : base (position 0 ω.2 r)=a) (hB : withNeighbours (sites a)⊆B) :
    windowTable hd (kestenWindow B ω) a r=readTable hd ω r := by
  have eq := funext fun T ↦ propext (windowMatches_kesten hd B ω r a hr hB T)
  unfold windowTable readTable
  rw [eq]

/-- Every spatial window, including its measurable owner/port events, accepts the same array of independent names and table-indexed mark seeds in total variation at large real radii. -/
theorem marked_window_totalVariation (p : CriticalOffspring) (hd : 5≤d) (Q : Finset (Site d)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop, ∀ A, MeasurableSet A →
      |((realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p (by omega : 2≤d)))).real
        (Prod.map (fullRead Q ∘ finiteWindow (withNeighbours Q)) id ⁻¹' A) -
       (markedInputLaw p (by omega : 2≤d)).real (Prod.map (fullRead Q ∘ kestenWindow (withNeighbours Q)) id ⁻¹' A)| < ε := by
  let hd' : 2≤d := by omega
  let _ : IsProbabilityMeasure (seedLaw p hd') := by unfold seedLaw; infer_instance
  let f := fullRead Q ∘ finiteWindow (withNeighbours Q)
  let g := fullRead Q ∘ kestenWindow (withNeighbours Q)
  have hf := (measurable_fullRead Q).comp (measurable_finiteWindow (withNeighbours Q))
  have hg := (measurable_fullRead Q).comp (measurable_kestenWindow (withNeighbours Q))
  have he : 0<ε/2 := by positivity
  filter_upwards [realLocalRecord_totalVariation p hd Q (List ℕ) he,eventually_ge_atTop (1:ℝ)] with R hh hR A hA
  let _ := realSpineLaw_isProbability (d := d) p (by omega) hR
  have names (t) (ht : MeasurableSet t) := (hh (Prod.fst ⁻¹' t) (measurable_fst ht)).le
  have unmarked (t) (ht : MeasurableSet t) : |(realSpineLaw p R).real (f ⁻¹' t)-(spatialLaw p d).real (g ⁻¹' t)|≤ε/2 := by
    have eq {α β : Type} (u : α → β) (s : Set β) : Prod.map u (id : (List ℕ → Name) → _) ⁻¹' (Prod.fst ⁻¹' s) = (u ⁻¹' s) ×ˢ Set.univ := by ext; simp
    have hh' := names t ht
    rw [eq f t,eq g t] at hh'
    simpa only [Measure.real,Measure.prod_prod,measure_univ,mul_one] using hh'
  exact (marked_event_diff (realSpineLaw p R) (spatialLaw p d) ((nameLaw (List ℕ)).prod (seedLaw p hd'))
    f g hf hg he.le unmarked A hA).trans_lt (by linarith)

end BRW.Simplified.Dimer
