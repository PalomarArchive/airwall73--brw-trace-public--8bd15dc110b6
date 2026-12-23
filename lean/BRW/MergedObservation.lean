module

public import BRW.MergedHits
public import BRW.MergedSuccessEvent
public import BRW.SimplifiedDimerPublicSigma
public import BRW.SimplifiedDimerCutMeasures

@[expose] public section

/-! The regular conditional probability on the full marked dimer sample.
Although names are continuous, the observed dimer and fixed-edge lists
at any specified sites are finite, so countably many tests suffice. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer

attribute [local instance] publicCutSigma

variable {d : ℕ} [NeZero d]

scoped instance obsSpace (d : ℕ) : MeasurableSpace (MarkedObservation d) :=
  MeasurableSpace.map (fun z : PublicCutData d ↦ z.1) (publicCutSigma d)

scoped instance markedBorel : StandardBorelSpace (MarkedInput d) := by
  let _ : StandardBorelSpace Name :=
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)).standardBorel
  unfold MarkedInput SpatialSample KestenSample OffspringField StepField
  infer_instance

scoped instance markedInhabited : Nonempty (MarkedInput d) := by
  let _ : Nonempty MarkedFamily := ⟨⟨1,0⟩⟩
  unfold MarkedInput SpatialSample KestenSample OffspringField StepField
  infer_instance

theorem obs_measurable (hd : 2 ≤ d) : Measurable (sampledObservation hd) := by
  intro S hS
  exact (measurable_cutOutcome hd ∅ ([],0) (fun _ ↦ (0,0,0,0)) measurable_const)
    (show MeasurableSet ((fun P : PublicCutData d ↦ P.1) ⁻¹' S) from hS)

def dimerAt (x : Site d) (o : MarkedObservation d) : Set Name := {a | (a,x) ∈ o.dimers}

def fixedAt (v : Site d × Site d × Bool × Bool) (o : MarkedObservation d) : Set (Name × Name) :=
  {a | (a.1,a.2,v) ∈ o.fixed}

def rootAt (o : MarkedObservation d) : Set (Name × Bool) := {(o.rootName,o.rootMarked)}

theorem dimerAt_finite (p : CriticalOffspring) (hd : 4 < d) :
    ∀ᵐ Z ∂markedInputLaw p (by omega : 2 ≤ d), ∀ x, (dimerAt x (sampledObservation (by omega) Z)).Finite := by
  have h₂ : 2 ≤ d := by omega
  have ht : ∀ᵐ Z ∂markedInputLaw p h₂, ∀ x, {C : Colony 0 Z.1 | colonyBase 0 Z.1 C = x}.Finite :=
    (measurePreserving_fst (ν := auxLaw p h₂)).quasiMeasurePreserving.ae
      (show ∀ᵐ w ∂spatialLaw p d, ∀ x, {C : Colony 0 w | colonyBase 0 w C = x}.Finite from
        (finite_dimer_fibres p hd 0).mono fun _ h ↦ h.2)
  filter_upwards [ht] with Z h x
  apply ((h x).image (fun C ↦ Z.2.1 (colonyKey 0 Z.1 C))).subset
  rintro a ⟨C,hC⟩
  exact ⟨C,congrArg Prod.snd hC,congrArg Prod.fst hC⟩

theorem fixedAt_subset (hd : 2 ≤ d) (Z : MarkedInput d) (v : Site d × Site d × Bool × Bool) :
    fixedAt v (sampledObservation hd Z) ⊆
      dimerAt (base v.1) (sampledObservation hd Z) ×ˢ dimerAt (base v.2.1) (sampledObservation hd Z) := by
  rintro ⟨a,b⟩ ⟨u,w,_,_,_,h⟩
  have ha := congrArg Prod.fst h
  have hb := congrArg (fun t ↦ t.2.1) h
  have hx := congrArg (fun t ↦ t.2.2.1) h
  have hy := congrArg (fun t ↦ t.2.2.2.1) h
  exact ⟨⟨colonyOf 0 Z.1 u,Prod.ext ha.symm (congrArg base hx.symm)⟩,
    ⟨colonyOf 0 Z.1 w,Prod.ext hb.symm (congrArg base hy.symm)⟩⟩

/-- The conditional distribution given the whole named and marked network. -/
def posterior (p : CriticalOffspring) (hd : 2 ≤ d) (Z : MarkedInput d) : Measure (MarkedInput d) :=
  condDistrib id (sampledObservation hd) (markedInputLaw p hd) (sampledObservation hd Z)

instance posteriorProbability (p : CriticalOffspring) (hd : 2 ≤ d) (Z : MarkedInput d) :
    IsProbabilityMeasure (posterior p hd Z) := by unfold posterior; infer_instance

theorem posterior_same (p : CriticalOffspring) (hd : 4 < d) :
    let h₂ : 2 ≤ d := by omega
    ∀ᵐ Z ∂markedInputLaw p h₂, ∀ᵐ W ∂posterior p h₂ Z,
      sampledObservation h₂ W = sampledObservation h₂ Z := by
  intro h₂
  let μ := markedInputLaw p h₂
  let obs := sampledObservation h₂
  have ho : Measurable obs := obs_measurable h₂
  have hf := dimerAt_finite p hd
  have dh : ∀ᵐ Z ∂μ, ∀ x, ∀ᵐ W ∂posterior p h₂ Z, dimerAt x (obs W) = dimerAt x (obs Z) := by
    apply ae_all_iff.mpr
    intro x
    apply posterior_finite_set ho (dimerAt x) _ (hf.mono fun _ h ↦ h x)
    exact fun U hU ↦ (PublicProbe.dimer x U hU.measurableSet).measurable_holds
  have fh : ∀ᵐ Z ∂μ, ∀ v, ∀ᵐ W ∂posterior p h₂ Z, fixedAt v (obs W) = fixedAt v (obs Z) := by
    apply ae_all_iff.mpr
    rintro ⟨x,y,l,r⟩
    refine posterior_finite_set ho (fixedAt (x,y,l,r)) ?_ ?_
    · intro U hU
      have he : {o : MarkedObservation d | ∃ a ∈ fixedAt (x,y,l,r) o, a ∈ U} =
          {o | ∃ a b, (a,b,x,y,l,r) ∈ o.fixed ∧ (a,b) ∈ U} := by
        ext
        simp only [fixedAt,Set.mem_ofPred_eq,Prod.exists]
      rw [he]
      exact (PublicProbe.fixed x y l r U hU.measurableSet).measurable_holds
    · exact hf.mono fun Z h ↦ ((h (base x)).prod (h (base y))).subset (fixedAt_subset h₂ Z _)
  have rh : ∀ᵐ Z ∂μ, ∀ᵐ W ∂posterior p h₂ Z, rootAt (obs W) = rootAt (obs Z) := by
    refine posterior_finite_set ho rootAt ?_ (ae_of_all _ fun _ ↦ Set.finite_singleton _)
    intro U hU
    have he : {o : MarkedObservation d | ∃ x ∈ rootAt o, x ∈ U} =
        {o | (o.rootName,o.rootMarked) ∈ U} := by ext; simp [rootAt]
    rw [he]
    exact (PublicProbe.root U hU.measurableSet).measurable_holds
  filter_upwards [dh,fh,rh] with Z hd' hf' hr'
  filter_upwards [ae_all_iff.mpr hd',ae_all_iff.mpr hf',hr'] with W hD hF hR
  have dims : (obs W).dimers = (obs Z).dimers := by
    ext z
    exact Set.ext_iff.mp (hD z.2) z.1
  have fixed : (obs W).fixed = (obs Z).fixed := by
    ext z
    exact Set.ext_iff.mp (hF z.2.2) (z.1,z.2.1)
  have root : ((obs W).rootName,(obs W).rootMarked) = ((obs Z).rootName,(obs Z).rootMarked) :=
    Set.singleton_injective hR
  change obs W = obs Z
  cases hw : obs W
  cases hz : obs Z
  rw [hw,hz] at dims root fixed
  rw [MarkedObservation.mk.injEq]
  exact ⟨dims,congrArg Prod.fst root,congrArg Prod.snd root,fixed⟩

end BRW.Merged
