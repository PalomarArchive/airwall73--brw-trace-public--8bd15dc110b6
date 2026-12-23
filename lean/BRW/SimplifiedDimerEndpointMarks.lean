module

public import BRW.SimplifiedDimerEndpointDensity
public import BRW.SimplifiedDimerAssignmentRecovery

@[expose] public section

/-! A full marked configuration as an event on the product of the actual
endpoint, its independent names and the independent marking seeds. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The prescribed finite port table at one particular labelled colony. -/
def BranchShape.tableAt : (S : BranchShape d) → S.Nodes → Table d
  | .vacant,i => nomatch i
  | .colony T _ _ _,none => T
  | .colony _ _ _ ch,some ⟨i,k⟩ => (ch i).tableAt k

/-- The marked incidence labels at this colony, including formal incidences. -/
def BranchShape.marksAt : (S : BranchShape d) → S.Nodes → Finset ℕ
  | .vacant,i => nomatch i
  | .colony _ _ J _,none => J.val
  | .colony _ _ _ ch,some ⟨i,k⟩ => (ch i).marksAt k

/-- Both configuration masses and conditional marking probabilities factor over the actual list of colony nodes. -/
theorem BranchShape.node_products (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d) : ∀ [Fintype S.Nodes],
    S.mass p hd=(∏ i, markedFactor p hd (S.tableAt i) (S.marksAt i)) ∧
    S.markProb p hd=∏ i, tableMarkMeasure p hd (S.tableAt i) {S.marksAt i} := by
  induction S with
  | vacant =>
    intro instV
    let _ : IsEmpty (BranchShape.vacant (d := d)).Nodes := inferInstanceAs (IsEmpty Empty)
    simp [mass,markProb]
  | colony T j J ch ih =>
    intro instT
    let _ (i : ↥(T.2.1.erase j.val)) : Fintype (ch i).Nodes := Fintype.ofFinite _
    have product {M : Type} [CommMonoid M] (f : (BranchShape.colony T j J ch).Nodes → M) :
        (∏ i, f i)=f none * ∏ i, ∏ k, f (some ⟨i,k⟩) := by
      let e : Option ((i : ↥(T.2.1.erase j.val)) × (ch i).Nodes) ≃ (BranchShape.colony T j J ch).Nodes := Equiv.refl _
      calc
        (∏ i, f i) = ∏ k, f (e k) := (e.prod_comp f).symm
        _ = f none * ∏ k, f (some k) := Fintype.prod_option (fun k ↦ f (e k))
        _ = _ := congrArg (f none * ·) (Fintype.prod_sigma (fun k ↦ f (some k)))
    rw [product,product,mass,markProb]
    simp only [tableAt,marksAt,fun i ↦ (ih i).1,fun i ↦ (ih i).2, and_self]

/-- All required marks tested in a single draw, at their actual occurrence addresses and prescribed tables. -/
def BranchShape.seedEvent (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) :
    Set ((List ℕ × Table d) → Finset ℕ) := {U | ∀ i, U (S.nodeKey hd a i,S.tableAt i)=S.marksAt i}

/-- Simultaneous marks at the listed colonies form a measurable event on the same independent mark field. -/
theorem BranchShape.measurable_seedEvent (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) :
    MeasurableSet (S.seedEvent hd a) := by
  unfold seedEvent; simp only [Set.ofPred_forall]
  exact .iInter fun i ↦ measurable_pi_apply (S.nodeKey hd a i,S.tableAt i) (measurableSet_singleton _)

/-- The single product seed draw produces exactly the marking factor of this configuration. -/
theorem BranchShape.seedEvent_mass (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) :
    seedLaw p hd (S.seedEvent hd a)=S.markProb p hd := by
  let _ : Fintype S.Nodes := Fintype.ofFinite _
  let k (i : S.Nodes) := (S.nodeKey hd a i,S.tableAt i)
  have hk : Function.Injective k := fun _ _ he ↦ S.nodeKey_injective hd a (congrArg Prod.fst he)
  let Q := Set.pi (Set.univ : Set S.Nodes) fun i ↦ {S.marksAt i}
  have hm : MeasurableSet Q := .pi (Set.to_countable _) fun _ _ ↦ measurableSet_singleton _
  have H := congrArg (fun μ : Measure (S.Nodes → Finset ℕ) ↦ μ Q)
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun q : List ℕ × Table d ↦ tableMarkMeasure p hd q.2) hk)
  have eval : Measurable (fun (U : (List ℕ × Table d) → Finset ℕ) i ↦ U (k i)) := Measurable.of_eval fun i ↦ measurable_pi_apply (k i)
  rw [Measure.map_apply eval hm] at H
  have ev : (fun (U : (List ℕ × Table d) → Finset ℕ) i ↦ U (k i)) ⁻¹' Q=S.seedEvent hd a := by
    ext U; simp [Q,Set.mem_pi,seedEvent,k]
  rw [ev] at H
  unfold seedLaw
  rw [H]
  dsimp only [Q]
  rw [Measure.infinitePi_eq_pi,Measure.pi_pi]
  exact (S.node_products p hd).2.symm

/-- A complete assigned occurrence at the distinguished slot, expressed solely on the original endpoint record. -/
def BranchShape.fitsEndpoint (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (v : S.Gaps) (δ : Dir d)
    (R : SpineRecord d) : Prop := ∃ c : EndpointCode d, R=c.record δ ∧ S.gapKey hd a v=c.1.exitWord ∧ c.sample δ∈S.realEvent hd a

/-- Recognizing this occurrence and then reading its mark probability gives the previously integrated endpoint test. -/
theorem BranchShape.endpointOccurrence_fits (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd)
    (v : S.Gaps) (δ : Dir d) (R : SpineRecord d) :
    S.endpointOccurrence p hd a v δ R=if S.fitsEndpoint hd a v δ R then S.markProb p hd else 0 := by
  by_cases h : ∃ c : EndpointCode d, R=c.record δ
  · obtain ⟨c,rfl⟩ := h
    have row : S.fitsEndpoint hd a v δ (c.record δ) ↔ S.gapKey hd a v=c.1.exitWord ∧ c.sample δ∈S.realEvent hd a := by
      constructor
      · rintro ⟨b,hb,hh⟩; exact (endpointCode_record_injective δ hb) ▸ hh
      · intro hh; exact ⟨c,rfl,hh⟩
    rw [endpointOccurrence,codeTest_record,S.occurrence_eq_indicator]
    by_cases he : S.gapKey hd a v=c.1.exitWord <;> by_cases hw : c.sample δ∈S.realEvent hd a <;> simp [row,he,hw]
  · have hn : ¬S.fitsEndpoint hd a v δ R := fun ⟨c,hc,_⟩ ↦ h ⟨c,hc⟩
    rw [ite_eq_right hn,endpointOccurrence,codeTest,ENNReal.tsum_eq_zero]
    exact fun c ↦ Set.indicator_of_notMem (fun hh ↦ h ⟨c,Set.mem_singleton_iff.mp hh⟩) _

end BRW.Simplified.Dimer
