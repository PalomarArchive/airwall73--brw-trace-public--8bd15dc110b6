module

public import BRW.SimplifiedDimerWindowMarks

@[expose] public section

/-! Measurable readout of the actual random mark at each dimer from local
particle data, the independent names, and the common mark seed field. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

/-- A real or formal incidence key determines at most one ordered physical bond in a window. -/
theorem windowPort_unique (hd : 2≤d) (W : Window d) (a : Site d) (r : List ℕ) (q : PortKey)
    {u v : Site d × Site d} (hu : windowPort hd W a r q u) (hv : windowPort hd W a r q v) : u=v := by
  cases q with
  | none => exact hu.2.trans hv.2.symm
  | some q => exact Prod.ext (Option.some.inj (hu.1.symm.trans hv.1)) (Option.some.inj (hu.2.1.symm.trans hv.2.1))

/-- The local data determine at most one full finite incidence table at a visible colony. -/
theorem windowMatches_unique {hd : 2≤d} {W : Window d} {a : Site d} {r : List ℕ} {T U : Table d}
    (h : windowMatches hd W a r T) (k : windowMatches hd W a r U) : T=U := by
  obtain ⟨b,I,P⟩ := T; obtain ⟨c,J,Q⟩ := U
  obtain rfl : b=c := h.1.trans k.1.symm
  have sub {A B : Table d} (ha : windowMatches hd W a r A) (hb : windowMatches hd W a r B) : A.2.1⊆B.2.1 := by
    intro i hi; obtain ⟨q,hq,hh⟩ := ha.2.2 ⟨i,hi⟩
    change Encodable.encode q=i at hq
    rw [← hq]; exact (hb.2.1 q).mp ⟨_,hh⟩
  obtain rfl : I=J := Subset.antisymm (sub h k) (sub k h)
  congr 2; funext i
  obtain ⟨q,hq,hh⟩ := h.2.2 i
  obtain ⟨u,hu,hv⟩ := k.2.2 i
  obtain rfl := Encodable.encode_injective (hq.trans hu.symm)
  exact port_ext (windowPort_unique hd W a r q hh hv)

/-- Matching any countable table code is a measurable event on the local record. -/
theorem measurableSet_windowMatches (hd : 2≤d) (a : Site d) (r : List ℕ) (T : Table d) :
    MeasurableSet {W | windowMatches hd W a r T} := by
  have eligible q : MeasurableSet {W | ∃ xy, windowPort hd W a r q xy} := by
    simp only [Set.ofPred_exists]; exact .iUnion fun xy ↦ measurableSet_windowPort hd a r q xy
  have rows : MeasurableSet {W | ∀ q, (∃ xy, windowPort hd W a r q xy) ↔ Encodable.encode q∈T.2.1} := by
    simp only [Set.ofPred_forall]; apply MeasurableSet.iInter; intro q
    by_cases h : Encodable.encode q∈T.2.1
    · simpa [h] using eligible q
    · simpa [h,Set.compl_ofPred] using (eligible q).compl
  have values : MeasurableSet {W | ∀ b : T.2.1, ∃ q : PortKey, Encodable.encode q=b.val ∧ windowPort hd W a r q ((T.2.2 b).inside,(T.2.2 b).outside)} := by
    simp only [Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_and]
    exact .iInter fun _ ↦ .iUnion fun q ↦ (MeasurableSet.const _).inter (measurableSet_windowPort hd a r q _)
  exact (MeasurableSet.const _).inter (rows.inter values)

/-- The complete countable table reader at a fixed dimer and word is measurable. -/
theorem measurable_windowTable (hd : 2≤d) (a : Site d) (r : List ℕ) :
    Measurable (fun W ↦ windowTable hd W a r) := by
  let E (W : Window d) (T : Table d) := windowMatches hd W a r T
  have hm (T) : MeasurableSet {W | E W T} := measurableSet_windowMatches hd a r T
  have hsome : MeasurableSet {W | ∃ T, E W T} := by simp only [Set.ofPred_exists]; exact .iUnion hm
  let fallback : Table d := ⟨0,∅,fun i ↦ (notMem_empty _ i.property).elim⟩
  apply measurable_to_countable'; intro T
  have pre : (fun W ↦ windowTable hd W a r) ⁻¹' {T} = {W | E W T} ∪ ({W | ∃ U, E W U}ᶜ ∩ {W | fallback=T}) := by
    ext W
    change windowTable hd W a r=T ↔ E W T ∨ (¬∃ U, E W U) ∧ fallback=T
    by_cases he : ∃ U, E W U
    · obtain ⟨U,hu⟩ := he
      have eq : windowTable hd W a r=U := by rw [windowTable,dite_eq_left (show ∃ V, windowMatches hd W a r V from ⟨U,hu⟩)]; exact windowMatches_unique (Classical.choose_spec _) hu
      rw [eq]; exact ⟨fun h ↦ .inl (h ▸ hu),fun h ↦ h.elim (windowMatches_unique hu) (fun k ↦ (k.1 ⟨_,hu⟩).elim)⟩
    · simp [windowTable,E,he,fallback,show ¬E W T from fun h ↦ he ⟨T,h⟩] at *
  rw [pre]; exact (hm T).union (hsome.compl.inter (.const _))

/-- The single mark draw read from this local incidence table. -/
def windowMarks (hd : 2≤d) (a : Site d) (r : List ℕ) (W : Window d) (U : (List ℕ × Table d) → Finset ℕ) : Finset ℕ :=
  U (r,windowTable hd W a r)

/-- Measurability of the full local mark even though its law changes with the realised particle table. -/
theorem measurable_windowMarks (hd : 2≤d) (a : Site d) (r : List ℕ) :
    Measurable (fun Y : Window d × ((List ℕ × Table d) → Finset ℕ) ↦ windowMarks hd a r Y.1 Y.2) :=
  (measurable_from_prod_countable_right (f := fun y : Table d × ((List ℕ × Table d) → Finset ℕ) ↦ y.2 (r,y.1))
    (fun T ↦ measurable_pi_apply (r,T))).comp (((measurable_windowTable hd a r).comp measurable_fst).prodMk measurable_snd)

/-- On a Kesten sample this window uses precisely the original colony mark, for every possible seed realization. -/
theorem windowMarks_kesten (hd : 2≤d) (B : Finset (Site d)) (ω : SpatialSample d) (r : List ℕ) (a : Site d)
    (hr : base (position 0 ω.2 r)=a) (hB : withNeighbours (sites a)⊆B) (U : (List ℕ × Table d) → Finset ℕ) :
    windowMarks hd a r (kestenWindow B ω) U=sampleMarks hd ω U r := by
  rw [windowMarks,windowTable_kesten hd B ω r a hr hB]; rfl

end BRW.Simplified.Dimer
