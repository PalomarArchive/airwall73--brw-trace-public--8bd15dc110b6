module

public import BRW.SimplifiedDimerMarkKernel

@[expose] public section

/-! A measurable listing of precisely the high-dimensional public observation
on the original Kesten sample. The address slots of the listing disappear
on decoding. Only named colonies, the root and the fixed bonds survive. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical
namespace BRW.Simplified.Dimer
open Colonies (Particle ParticleAdj)
variable {d : ℕ} [NeZero d]

/-- The tree, an independent uniform name array, and independent mark seeds. -/
abbrev MarkedInput (d : ℕ) [NeZero d] :=
  SpatialSample d × (List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)

/-- Joint sampling law used to form the marked dimer observation. -/
def markedInputLaw (p : CriticalOffspring) (hd : 2≤d) : Measure (MarkedInput d) :=
  (spatialLaw p d).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))

/-- The public name of the particle's component, shared by all particles in that colony. -/
def wordName (Z : MarkedInput d) (w : List ℕ) : Name := Z.2.1 (owner 0 Z.1.2 w)

/-- Status of the specified incidence key in the actual sample at the word's colony. -/
def wordMark (hd : 2≤d) (Z : MarkedInput d) (w : List ℕ) (q : PortKey) : Bool :=
  decide (Encodable.encode q∈sampleMarks hd Z.1 Z.2.2 (owner 0 Z.1.2 w))

/-- Naming is measurable when the colony of an address changes with the random tree. -/
theorem measurable_wordName (w : List ℕ) : Measurable (fun Z : MarkedInput d ↦ wordName Z w) := by
  exact (measurable_from_prod_countable_right (f := fun z : List ℕ × (List ℕ → Name) ↦ z.2 z.1) (fun i ↦ measurable_pi_apply i)).comp
    (((measurable_owner 0 w).comp (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd))

/-- Each formal or external mark is measurable jointly in the original tree and the two auxiliary arrays. -/
theorem measurable_wordMark (hd : 2≤d) (w : List ℕ) (q : PortKey) : Measurable (fun Z : MarkedInput d ↦ wordMark hd Z w q) := by
  have he := measurable_from_prod_countable_right (f := fun z : List ℕ × (List ℕ → Finset ℕ) ↦ z.2 z.1)
    (fun i ↦ measurable_pi_apply i)
  have hm := (measurable_sampleMarks hd).comp ((measurable_fst : Measurable (fun Z : MarkedInput d ↦ Z.1)).prodMk (measurable_snd.comp measurable_snd))
  exact (measurable_of_countable (fun s : Finset ℕ ↦ decide (Encodable.encode q∈s))).comp
    (he.comp (((measurable_owner 0 w).comp (measurable_snd.comp measurable_fst)).prodMk hm))

/-- Public data in the actual product experiment, built using the abstract incidences of the contracted tree. -/
def sampledObservation (hd : 2≤d) (Z : MarkedInput d) : MarkedObservation d :=
  markedObservation Z.1 (fun C ↦ Z.2.1 (colonyKey 0 Z.1 C))
    fun C i ↦ decide (Encodable.encode i.key∈sampleMarks hd Z.1 Z.2.2 (colonyKey 0 Z.1 C))

/-- Conditional on any fixed tree the colony names have their original independent uniform law. -/
theorem colony_names_law (ω : SpatialSample d) :
    (nameLaw (List ℕ)).map (fun f C ↦ f (colonyKey 0 ω C)) = nameLaw (Colony 0 ω) :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ (volume : Measure Name)) (colonyKey_injective 0 ω)

/-- Countable measurable lists coding all the sets in the public observation. -/
abbrev Listing (d : ℕ) := (List ℕ → Unit ⊕ (Name × Site d)) × Name × Bool ×
  ((List ℕ × List ℕ) → Unit ⊕ (Name × Name × Site d × Site d × Bool × Bool))

/-- Forget the enumeration and all latent addresses in a listing of the high-dimensional public data. -/
def decodeListing (q : Listing d) : MarkedObservation d where
  dimers := {t | ∃ w, q.1 w=.inr t}
  rootName := q.2.1
  rootMarked := q.2.2.1
  fixed := {t | ∃ k, q.2.2.2 k=.inr t}

/-- An address pair lists precisely an actual intercolony tree edge whose left or right incidence is marked. -/
def listedFixed (hd : 2≤d) (Z : MarkedInput d) (u v : List ℕ) : Prop :=
  u∈kestenTree Z.1.1 ∧ v∈kestenTree Z.1.1 ∧
  ((∃ k : ℕ, v=u++[k]) ∨ ∃ k : ℕ, u=v++[k]) ∧ owner 0 Z.1.2 u ≠ owner 0 Z.1.2 v ∧
  (wordMark hd Z u (some (u,v)) || wordMark hd Z v (some (v,u)))=true

/-- Raw measurable enumeration before forgetting the slots. Repeated occurrences of one named dimer decode to one colony. -/
def publicListing (hd : 2≤d) (Z : MarkedInput d) : Listing d :=
  (fun w ↦ if w∈kestenTree Z.1.1 then .inr (wordName Z w,base (position 0 Z.1.2 w)) else .inl (),
   wordName Z [],wordMark hd Z [] none,fun (u,v) ↦ if listedFixed hd Z u v then
    .inr (wordName Z u,wordName Z v,position 0 Z.1.2 u,position 0 Z.1.2 v,wordMark hd Z u (some (u,v)),wordMark hd Z v (some (v,u))) else .inl ())

/-- The law of the actual observation is given by a measurable listing on the common random-input space. -/
theorem measurable_publicListing (hd : 2≤d) : Measurable (publicListing hd) := by
  have hm (w : List ℕ) : MeasurableSet {Z : MarkedInput d | w∈kestenTree Z.1.1} :=
    (measurable_fst.comp measurable_fst) (measurableSet_mem_kestenTree _)
  have hp (w : List ℕ) : Measurable (fun Z : MarkedInput d ↦ position 0 Z.1.2 w) :=
    (measurable_position _ _).comp (measurable_snd.comp measurable_fst)
  have ho (w : List ℕ) : Measurable (fun Z : MarkedInput d ↦ owner 0 Z.1.2 w) :=
    (measurable_owner _ _).comp (measurable_snd.comp measurable_fst)
  have hrow (u v : List ℕ) : MeasurableSet {Z : MarkedInput d | listedFixed hd Z u v} := by
    have hor := (measurable_of_countable (fun q : Bool × Bool ↦ q.1 || q.2)).comp
      ((measurable_wordMark hd u (some (u,v))).prodMk (measurable_wordMark hd v (some (v,u))))
    exact (hm u).inter ((hm v).inter ((MeasurableSet.const _).inter ((measurableSet_eq_fun (ho u) (ho v)).compl.inter
      (hor (measurableSet_singleton true)))))
  refine Measurable.prodMk (Measurable.of_eval fun w ↦ Measurable.ite (hm w)
    (measurable_inr.comp ((measurable_wordName w).prodMk ((measurable_of_countable base).comp (hp w)))) measurable_const)
    ((measurable_wordName []).prodMk ((measurable_wordMark hd [] none).prodMk (Measurable.of_eval fun ⟨u,v⟩ ↦ ?_)))
  have flags := (measurable_wordMark hd u (some (u,v))).prodMk (measurable_wordMark hd v (some (v,u)))
  have sites := (hp u).prodMk ((hp v).prodMk flags)
  have row := (measurable_wordName (d := d) u).prodMk ((measurable_wordName v).prodMk sites)
  exact Measurable.ite (hrow u v) (measurable_inr.comp row) measurable_const

/-- The listing exposes exactly the named dimers, formal-root mark, and fixed marked bonds of the manuscript. -/
theorem decode_publicListing (hd : 2≤d) (Z : MarkedInput d) :
    decodeListing (publicListing hd Z) = sampledObservation hd Z := by
  change MarkedObservation.mk _ _ _ _ = MarkedObservation.mk _ _ _ _
  rw [MarkedObservation.mk.injEq]
  refine ⟨Set.ext fun t ↦ ?_,rfl,rfl,Set.ext fun t ↦ ?_⟩
  · change (∃ w, (if w∈kestenTree Z.1.1 then Sum.inr (wordName Z w,base (position 0 Z.1.2 w)) else Sum.inl ())=Sum.inr t) ↔ _
    constructor
    · rintro ⟨w,h⟩; split at h
      next hw => exact ⟨colonyOf 0 Z.1 ⟨w,hw⟩,Sum.inr.inj h⟩
      next => contradiction
    · rintro ⟨C,rfl⟩
      induction C using Quot.inductionOn with
      | _ u => exact ⟨u.val,by rw [ite_eq_left u.property]; rfl⟩
  · constructor
    · rintro ⟨⟨u,v⟩,h⟩
      change (if listedFixed hd Z u v then Sum.inr _ else Sum.inl ())=Sum.inr t at h
      split at h
      next hm =>
        obtain ⟨hu,hv,ha,ho,hm⟩ := hm
        exact ⟨⟨u,hu⟩,⟨v,hv⟩,ha,fun e ↦ ho (congrArg (colonyKey 0 Z.1) e),hm,(Sum.inr.inj h).symm⟩
      next => contradiction
    · rintro ⟨u,v,ha,ho,hm,rfl⟩
      refine ⟨(u.val,v.val),?_⟩
      have hx : listedFixed hd Z u.val v.val := ⟨u.property,v.property,ha,fun h ↦ ho (colonyKey_injective 0 Z.1
        (a₁ := colonyOf 0 Z.1 u) (a₂ := colonyOf 0 Z.1 v) h),hm⟩
      change (if listedFixed hd Z u.val v.val then Sum.inr _ else Sum.inl ())=_
      rw [ite_eq_left hx]
      rfl

end BRW.Simplified.Dimer
