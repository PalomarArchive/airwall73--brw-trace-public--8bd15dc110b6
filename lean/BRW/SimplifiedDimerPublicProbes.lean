module

public import BRW.SimplifiedDimerGraphPairing
public import BRW.SimplifiedDimerWindowIntegral

@[expose] public section

/-! The measurable public information of a marked cut. Hit tests keep the two physical sites and both endpoint mark bits. The generating tests forget all genealogical indices. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- An observation and one possible oriented edge of the named root-side cut, as in the exchange identity. -/
abbrev PublicCutData (d : ℕ) := MarkedObservation d × Set Name × Name × Name × Site d × Site d

/-- Generators of the public observation. Names can be tested in arbitrary Borel sets, jointly at both ends of a fixed or candidate bond. -/
inductive PublicProbe (d : ℕ) where
  /-- A named colony lies at the specified dimer, with its name in the Borel set. -/
  | dimer (a : Site d) (s : Set Name) (meas : MeasurableSet s)
  /-- The root name and the mark of its formal incidence satisfy a joint Borel test. -/
  | root (s : Set (Name × Bool)) (meas : MeasurableSet s)
  /-- A fixed bond has the specified sites and mark bits and its two names meet a joint Borel test. -/
  | fixed (x y : Site d) (l r : Bool) (s : Set (Name × Name)) (meas : MeasurableSet s)
  /-- A colony name in the root component meets the Borel test. -/
  | side (s : Set Name) (meas : MeasurableSet s)
  /-- The oriented candidate, including both colony names and physical sites, satisfies a Borel test. -/
  | bond (s : Set (Name × Name × Site d × Site d)) (meas : MeasurableSet s)

/-- Evaluate a generator on the actual published sets, independently of any enumeration. -/
def PublicProbe.holds (q : PublicProbe d) (P : PublicCutData d) : Prop := match q with
  | .dimer a s _ => ∃ n, (n,a)∈P.1.dimers ∧ n∈s
  | .root s _ => (P.1.rootName,P.1.rootMarked)∈s
  | .fixed x y l r s _ => ∃ n m, (n,m,x,y,l,r)∈P.1.fixed ∧ (n,m)∈s
  | .side s _ => ∃ n∈P.2.1, n∈s
  | .bond s _ => P.2.2∈s

/-- The public sigma algebra of the named marked observation, finite root side and physical candidate edge. It records all spatial hit events without their private enumeration. -/
@[instance_reducible] def publicCutSigma (d : ℕ) : MeasurableSpace (PublicCutData d) :=
  MeasurableSpace.generateFrom (Set.range fun q : PublicProbe d ↦ {P | q.holds P})

/-- The queried physical sites form a deterministic finite set. -/
def PublicProbe.sites (q : PublicProbe d) : Finset (Site d) := match q with
  | .dimer a _ _ => Dimer.sites a
  | .root .. => {0}
  | .fixed x y .. => {x,y}
  | .side .. | .bond .. => ∅

/-- Measurable local lookup of a named representative. -/
def readName (Y : MarkedWindowRecord d) (w : List ℕ) := Y.2.1 (windowOwner Y.1.1 w)

/-- Read a single mark using the complete addressed table in the supplied spatial window. -/
def readMark (hd : 2≤d) (Y : MarkedWindowRecord d) (x : Site d) (w : List ℕ) (q : PortKey) :=
  decide (Encodable.encode q∈windowMarks hd (base x) (windowOwner Y.1.1 w) Y.1.1 Y.2.2)

/-- Generator readout in a fixed spatial window. Genealogical words serve only as witnesses to public hits. -/
def PublicProbe.window (q : PublicProbe d) (hd : 2≤d) (Q : Finset (Site d)) (Y : MarkedWindowRecord d)
    (u : List ℕ × ℕ) (e : Name × Name × Site d × Site d) : Prop := match q with
  | .dimer a s _ => ∃ w x, windowSite Y.1.1 w=some x ∧ base x=a ∧ readName Y w∈s
  | .root s _ => (Y.2.1 [],readMark hd Y 0 [] none)∈s
  | .fixed x y l r s _ => (l || r)=true ∧ base x≠base y ∧ ∃ w v : List ℕ,
      ((∃ k, v=w++[k]) ∨ ∃ k, w=v++[k]) ∧ windowSite Y.1.1 w=some x ∧ windowSite Y.1.1 v=some y ∧
      readMark hd Y x w (some (w,v))=l ∧ readMark hd Y y v (some (v,w))=r ∧ (readName Y w,readName Y v)∈s
  | .side s _ => ∃ w x, ¬u.1++[u.2] <+: w ∧ windowSite Y.1.1 w=some x ∧ x∈Q ∧ readName Y w∈s
  | .bond s _ => e∈s

/-- A local owner name remains measurable although its word depends on the sample. -/
theorem measurable_readName (w : List ℕ) : Measurable (fun Y : MarkedWindowRecord d ↦ readName Y w) :=
  (measurable_from_prod_countable_right (f := fun q : List ℕ × (List ℕ → Name) ↦ q.2 q.1) (fun k ↦ measurable_pi_apply k)).comp
    (((measurable_windowOwner w).comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd))

/-- Each published mark bit is Borel in the local record and the one shared seed field. -/
theorem measurable_readMark (hd : 2≤d) (x : Site d) (w : List ℕ) (q : PortKey) :
    Measurable (fun Y : MarkedWindowRecord d ↦ readMark hd Y x w q) := by
  let recs (Y : MarkedWindowRecord d) := (Y.1.1,Y.2.2)
  have mr : Measurable recs := (measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have mu := (measurable_from_prod_countable_right (f := fun h : List ℕ × (Window d × ((List ℕ × Table d) → Finset ℕ)) ↦
    windowMarks hd (base x) h.1 h.2.1 h.2.2) (fun r ↦ measurable_windowMarks hd (base x) r)).comp
    (((measurable_windowOwner w).comp (measurable_fst.comp measurable_fst)).prodMk mr)
  exact (measurable_of_countable (fun a : Finset ℕ ↦ decide (Encodable.encode q∈a))).comp mu

/-- Measurability of each generator, jointly with any measurable choice of the test edge in the spatial record. -/
theorem PublicProbe.measurable_window (q : PublicProbe d) (hd : 2≤d) (Q : Finset (Site d)) (u : List ℕ × ℕ)
    (e : MarkedWindowRecord d → Name × Name × Site d × Site d) (me : Measurable e) :
    MeasurableSet {Y | q.window hd Q Y u (e Y)} := by
  have site (w : List ℕ) (x : Site d) : MeasurableSet {Y : MarkedWindowRecord d | windowSite Y.1.1 w=some x} :=
    (measurable_fst.comp measurable_fst) (measurableSet_windowSite w x)
  have bit (x : Site d) (w : List ℕ) (q : PortKey) (l : Bool) : MeasurableSet {Y : MarkedWindowRecord d | readMark hd Y x w q=l} :=
    (measurable_readMark hd x w q) (measurableSet_singleton _)
  cases q with
  | dimer a s h =>
    simp only [window,Set.ofPred_exists,Set.ofPred_and]
    exact .iUnion fun w ↦ .iUnion fun x ↦ (site w x).inter ((MeasurableSet.const _).inter ((measurable_readName w) h))
  | root s h => exact (((measurable_pi_apply []).comp (measurable_fst.comp measurable_snd)).prodMk (measurable_readMark hd 0 [] none)) h
  | fixed x y l v s h =>
    simp only [window,Set.ofPred_exists,Set.ofPred_and]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (.iUnion fun w ↦ .iUnion fun z ↦ (MeasurableSet.const _).inter
      ((site w x).inter ((site z y).inter ((bit _ _ _ _).inter ((bit _ _ _ _).inter (((measurable_readName w).prodMk (measurable_readName z)) h)))))))
  | side s h =>
    simp only [window,Set.ofPred_exists,Set.ofPred_and]
    exact .iUnion fun w ↦ .iUnion fun x ↦ (MeasurableSet.const _).inter ((site w x).inter ((MeasurableSet.const _).inter ((measurable_readName w) h)))
  | bond s h => exact me h

/-- Each public generator is Borel in the finite residual forest's entire vector of names. -/
theorem PublicProbe.measurable_inventory (q : PublicProbe d) {n : ℕ} (F : NamedForestInventory hd n) (e : F.Join) :
    MeasurableSet {v | q.holds (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) v,F.publicCut e v)} := by
  cases q with
  | dimer x s h =>
    have eq : {v | (dimer x s h).holds (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) v,F.publicCut e v)}=
        {v : Fin n → Name | ∃ i, (F.table i).1=x ∧ v i∈s} := by
      ext v; exact ⟨fun ⟨a,⟨i,m⟩,b⟩ ↦ ⟨i,congrArg Prod.snd m,(show v i=a from congrArg Prod.fst m).symm ▸ b⟩,fun ⟨i,z,b⟩ ↦ ⟨_,⟨i,Prod.ext rfl z⟩,b⟩⟩
    rw [eq]; simp only [Set.ofPred_exists,Set.ofPred_and]; exact .iUnion fun i ↦ (MeasurableSet.const _).inter ((measurable_pi_apply i) h)
  | root s h => exact ((measurable_pi_apply F.root).prodMk measurable_const) h
  | fixed x y l r s h =>
    let row (i j : Fin n) := (tablePort hd (F.table i) j)
    have eq : {v | (fixed x y l r s h).holds (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) v,F.publicCut e v)}=
        {v : Fin n → Name | ∃ i j : Fin n, (j.val∈(F.marks i).val ∨ i.val∈(F.marks j).val) ∧ (row i j).inside=x ∧ (row i j).outside=y ∧
          decide (j.val∈(F.marks i).val)=l ∧ decide (i.val∈(F.marks j).val)=r ∧ (v i,v j)∈s} := by
      ext v
      simp only [holds,rankedObservation,mem_ofPred_eq,Prod.mk.injEq]
      constructor
      · rintro ⟨a,b,⟨i,j,m,rfl,rfl,rfl,rfl,rfl,rfl⟩,h⟩; exact ⟨i,j,m,rfl,rfl,rfl,rfl,h⟩
      · rintro ⟨i,j,m,rfl,rfl,rfl,rfl,h⟩; exact ⟨_,_,⟨i,j,m,rfl,rfl,rfl,rfl,rfl,rfl⟩,h⟩
    rw [eq]; simp only [Set.ofPred_exists,Set.ofPred_and]
    exact .iUnion fun i ↦ .iUnion fun j ↦ (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (((measurable_pi_apply i).prodMk (measurable_pi_apply j)) h)))))
  | side s h =>
    have eq : {v | (side s h).holds (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) v,F.publicCut e v)}=
        {v : Fin n → Name | ∃ i∈cutIndices F.graph F.root, v i∈s} := by ext v; exact ⟨fun ⟨_,⟨i,k,rfl⟩,m⟩ ↦ ⟨i,k,m⟩,fun ⟨i,k,m⟩ ↦ ⟨_,⟨i,k,rfl⟩,m⟩⟩
    rw [eq]; simp only [Set.ofPred_exists,Set.ofPred_and]; exact .iUnion fun i ↦ (MeasurableSet.const _).inter ((measurable_pi_apply i) h)
  | bond s h => exact ((measurable_pi_apply e.1.val).prodMk ((measurable_pi_apply e.2.1.val).prodMk measurable_const)) h

end BRW.Simplified.Dimer
