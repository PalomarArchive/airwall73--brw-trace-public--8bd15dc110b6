module

public import BRW.SimplifiedDimerPublicProbes

@[expose] public section

/-! The public sigma algebra reads Borel hit events on the entire published collection, even when a query ranges over unboundedly many physical sites. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ}

attribute [local instance] publicCutSigma

/-- Each of the stated public tests is measurable on the unlabelled published record. -/
theorem PublicProbe.measurable_holds (q : PublicProbe d) : MeasurableSet {P | q.holds P} :=
  MeasurableSpace.measurableSet_generateFrom ⟨q,rfl⟩

/-- Hit testing the named dimer collection against any Borel subset of the whole name-space product is public, without a spatial cutoff. -/
theorem measurable_public_dimer_hit (S : Set (Name × Site d)) (hs : MeasurableSet S) :
    MeasurableSet {P : PublicCutData d | ∃ z∈P.1.dimers, z∈S} := by
  let slice (a : Site d) := {n : Name | (n,a)∈S}
  have ms (a) : MeasurableSet (slice a) := (measurable_id.prodMk measurable_const) hs
  have eq : {P : PublicCutData d | ∃ z∈P.1.dimers, z∈S}=
      ⋃ a : Site d, {P | (PublicProbe.dimer a (slice a) (ms a)).holds P} := by
    ext P; rw [mem_iUnion]
    exact ⟨fun ⟨⟨n,a⟩,data,hit⟩ ↦ ⟨a,n,data,hit⟩,fun ⟨a,n,data,hit⟩ ↦ ⟨(n,a),data,hit⟩⟩
  rw [eq]; exact .iUnion fun a ↦ PublicProbe.measurable_holds _

/-- Hit testing displayed fixed edges against an arbitrary joint Borel set of both names, both physical endpoints and both mark bits is public. -/
theorem measurable_public_fixed_hit (S : Set (Name × Name × Site d × Site d × Bool × Bool)) (hs : MeasurableSet S) :
    MeasurableSet {P : PublicCutData d | ∃ z∈P.1.fixed, z∈S} := by
  let slice (q : Site d × Site d × Bool × Bool) := {nm : Name × Name | (nm.1,nm.2,q)∈S}
  have ms (q) : MeasurableSet (slice q) := (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) hs
  let test (q : Site d × Site d × Bool × Bool) := PublicProbe.fixed q.1 q.2.1 q.2.2.1 q.2.2.2 (slice q) (ms q)
  have eq : {P : PublicCutData d | ∃ z∈P.1.fixed, z∈S}=⋃ q, {P | (test q).holds P} := by
    ext P; rw [mem_iUnion]
    exact ⟨fun ⟨⟨a,b,q⟩,row,hit⟩ ↦ ⟨q,a,b,row,hit⟩,fun ⟨q,a,b,row,hit⟩ ↦ ⟨(a,b,q),row,hit⟩⟩
  rw [eq]; exact .iUnion fun q ↦ (test q).measurable_holds

/-- The generators separate actual public records, including the root-side set and the candidate edge. -/
theorem publicProbes_separate {P P' : PublicCutData d} (h : ∀ q : PublicProbe d, q.holds P ↔ q.holds P') : P=P' := by
  have dims : P.1.dimers=P'.1.dimers := by
    ext z; obtain ⟨n,a⟩ := z
    simpa [PublicProbe.holds] using h (.dimer a {n} (measurableSet_singleton n))
  have root : (P.1.rootName,P.1.rootMarked)=(P'.1.rootName,P'.1.rootMarked) := by
    exact ((h (.root {(P.1.rootName,P.1.rootMarked)} (measurableSet_singleton _))).mp rfl).symm
  have fixed : P.1.fixed=P'.1.fixed := by
    ext z; obtain ⟨a,b,x,y,l,r⟩ := z
    have probe := h (.fixed x y l r {(a,b)} (measurableSet_singleton _))
    simpa [PublicProbe.holds,Prod.mk.injEq,and_assoc] using probe
  have side : P.2.1=P'.2.1 := by
    ext a; simpa [PublicProbe.holds] using h (.side {a} (measurableSet_singleton _))
  have edge : P.2.2=P'.2.2 := ((h (.bond {P.2.2} (measurableSet_singleton _))).mp rfl).symm
  apply Prod.ext _ (Prod.ext side edge)
  cases hp : P.1; cases hq : P'.1
  rw [hp,hq] at dims root fixed
  simp only [MarkedObservation.mk.injEq]
  exact ⟨dims,congrArg Prod.fst root,congrArg Prod.snd root,fixed⟩

end BRW.Simplified.Dimer
