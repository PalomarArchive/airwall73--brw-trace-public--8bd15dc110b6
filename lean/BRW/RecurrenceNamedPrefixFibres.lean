module

public import BRW.RecurrenceNamedTreeBalance
public import BRW.RecurrencePrefixEnumeration

@[expose] public section

/-! Address-level fibres over a named tree. Every parent of a decorated
prefix carries its actual site/rank slot. These labels distinguish different
assignments of exterior children even when their directions agree. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical ENNReal
namespace BRW.Recurrence.NamedCut
open Colonies
variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)

abbrev Reading (C : NamedCut) (d : ℕ) :=
  (c : DecoratedPrefix d) × (c.tree.parents → C.inside)

abbrev owner {z : MarkedSample d} (H : SampleNames p z) (u : Particle z.1.1) :=
  H.colonySlot (colonyOf 0 z.1 (marking p z) u)

private theorem reads {z : MarkedSample d} (H : SampleNames p z) (u : Particle z.1.1) (a : ℕ) :
    endQuery p z u.val (PublicData.slot d a) ↔ owner H u = a :=
  (endQuery_iff p z u _).trans (H.fits_iff _ _)

/-- The named side of a fitting chart contains exactly the particles outside
the exit subtree. This includes all particles of a colony at either endpoint. -/
theorem owner_mem_iff {z : MarkedSample d} (H : SampleNames p z) {Q : Finset ℕ} {C : NamedCut}
    (hc : C.Fits (observe z W) (bond p z) Q) {n : ℕ}
    (hn : owner H (spineParticle z.1.1 n) = C.near)
    (hf : owner H (spineParticle z.1.1 (n+1)) = C.far) (u : Particle z.1.1) :
    owner H u ∈ C.inside ↔ ¬spine z.1.1 (n+1) <+: u.val := by
  obtain ⟨hr,_,_,hin,hout,_,cross⟩ := hc
  have hC : spineColony z.1 (marking p z) n ≠ spineColony z.1 (marking p z) (n+1) := by
    intro eq
    exact hout ((hn.symm.trans ((congrArg H.colonySlot eq).trans hf)) ▸ hin)
  let P (v : Particle z.1.1) := spine z.1.1 (n+1) <+: v.val
  have far_of_eq {v : Particle z.1.1} (h : owner H v = C.far) : P v := by
    change belowColony hC (colonyOf 0 z.1 (marking p z) v)
    rw [H.colonySlot_injective (h.trans hf.symm)]
    exact List.prefix_refl _
  have near_of_eq {v : Particle z.1.1} (h : owner H v = C.near) : ¬P v := by
    change ¬belowColony hC (colonyOf 0 z.1 (marking p z) v)
    rw [H.colonySlot_injective (h.trans hn.symm)]
    exact fun hp ↦ by simpa [spineParticle] using hp.length_le
  have mixed {a b : Particle z.1.1} (ha : owner H a ∈ C.inside) (hb : owner H b ∉ C.inside)
      (hab : ParticleAdj a b) : ¬P a ∧ P b := by
    obtain ⟨eq₁,eq₂⟩ := cross _ ha _ hb ⟨fun eq ↦ hb (eq ▸ ha),a.val,b.val,a.property,b.property,
      hab,(reads H a _).mpr rfl,(reads H b _).mpr rfl⟩
    exact ⟨near_of_eq eq₁,far_of_eq eq₂⟩
  obtain ⟨w,hw⟩ := u
  induction w using List.reverseRecOn with
  | nil =>
    rw [H.rootSlot_eq W] at hr
    exact ⟨fun _ hp ↦ by simpa using hp.length_le,fun _ ↦ hr⟩
  | append_singleton w j ih =>
    let a : Particle z.1.1 := ⟨w,Descriptive.Tree.mem_of_append hw⟩
    let b : Particle z.1.1 := ⟨w++[j],hw⟩
    have prev : owner H a ∈ C.inside ↔ ¬P a := ih a.property
    have had : ParticleAdj a b := Or.inl ⟨j,rfl⟩
    change owner H b ∈ C.inside ↔ ¬P b
    by_cases eq : b.val = spine z.1.1 (n+1)
    · have eqb : b = spineParticle z.1.1 (n+1) := Subtype.ext eq
      rw [eqb]
      exact ⟨fun h ↦ (hout (hf ▸ h)).elim,fun h ↦ (h (List.prefix_refl _)).elim⟩
    have same : P a ↔ P b := by
      refine ⟨fun h ↦ h.trans (List.prefix_append ..),fun h ↦ ?_⟩
      have hl : (spine z.1.1 (n+1)).length ≤ w.length := by
        by_contra! bad
        apply eq
        apply Eq.symm
        apply h.eq_of_length_le
        change (w++[j]).length ≤ (spine z.1.1 (n+1)).length
        simp only [List.length_append,List.length_singleton]
        omega
      change _ <+: w
      change _ <+: w++[j] at h
      rw [List.prefix_iff_eq_take] at h ⊢
      simpa only [List.take_append_of_le_length hl] using h
    have agree : owner H a ∈ C.inside ↔ owner H b ∈ C.inside := by
      constructor
      · intro ha
        by_contra hb
        obtain ⟨h₁,h₂⟩ := mixed ha hb had
        exact h₁ (same.mpr h₂)
      · intro hb
        by_contra ha
        obtain ⟨h₁,h₂⟩ := mixed hb ha had.symm
        exact h₁ (same.mp h₂)
    exact agree.symm.trans (prev.trans same.not)

/-- A reading asks for a single physical plane pattern, the named outgoing
bond, and the site/rank owner of every particle in the finite prefix. -/
def readingEvent (C : NamedCut) (r : Reading C d) : Set (MarkedSample d) :=
  {z | z ∈ r.1.event ∧ endQuery p z r.1.tree.exitWord.dropLast (PublicData.slot d C.near) ∧
    endQuery p z r.1.tree.exitWord (PublicData.slot d C.far) ∧
    ∀ i, endQuery p z i.val (PublicData.slot d (r.2 i).val)}

theorem reading_meas (C : NamedCut) (r : Reading C d) :
    MeasurableSet (readingEvent (p := p) C r) := by
  refine r.1.measurableSet_event.inter ((measurable_endQuery p (measurableSet_representsAddress p) _ _).inter
    ((measurable_endQuery p (measurableSet_representsAddress p) _ _).inter ?_))
  change MeasurableSet {z : MarkedSample d | ∀ i, endQuery p z i.val (PublicData.slot d (r.2 i).val)}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurable_endQuery p (measurableSet_representsAddress p) _ _

private theorem exit_words {z : MarkedSample d} {c : DecoratedPrefix d} {n : ℕ}
    (h : z ∈ c.event) (hn : c.tree.exitWord.length = n+1) :
    c.tree.exitWord.dropLast = spine z.1.1 n ∧ c.tree.exitWord = spine z.1.1 (n+1) := by
  have he := ((c.mem_event z).mp h).1.1
  rw [hn] at he
  exact ⟨by rw [← he]; simp [spine],he.symm⟩

omit [NeZero d] in
private theorem depth_exists (c : DecoratedPrefix d) : ∃ n, c.tree.exitWord.length = n+1 := by
  have h := List.length_pos_iff.mpr c.tree.exit_nonempty
  exact ⟨_,Nat.sub_add_cancel (show 1 ≤ c.tree.exitWord.length by omega) |>.symm⟩

theorem unique_reading_ae (hd : 4 < d) :
    ∀ᵐ z ∂markedLaw p d, ∀ B C, z ∈ selected W B C →
      ∃! r : Reading C d, z ∈ readingEvent (p := p) C r := by
  have hp : MeasurePreserving Prod.fst (markedLaw p d) (spatialLaw p d) := measurePreserving_fst
  filter_upwards [sampleNames_ae p hd,hp.quasiMeasurePreserving.ae (finite_colonies_ae (0 : Site d) p hd),
    DecoratedPrefix.existsUnique_ae (d := d) p] with z H hf enum B C hc
  obtain ⟨n,⟨ha,hb⟩,unique⟩ := existsUnique_exit W H (slots B) C hc.1 (hf _)
  obtain ⟨c,⟨hlen,hmem⟩,one⟩ := enum n
  obtain ⟨hn,hf'⟩ := exit_words hmem hlen
  have inside (i : c.tree.parents) := (c.tree.rootSide_exact ((c.mem_event z).mp hmem).1 i.val).mp i.property
  let addr (i : c.tree.parents) : Particle z.1.1 := ⟨i.val,(inside i).1⟩
  let record (i : c.tree.parents) : C.inside :=
    ⟨owner H (addr i),(owner_mem_iff W H hc.1 ha hb _).mpr (hf' ▸ (inside i).2)⟩
  refine ⟨⟨c,record⟩,⟨hmem,?_,?_,fun i ↦ (reads H (addr i) _).mpr rfl⟩,?_⟩
  · rw [hn]; exact (reads H (spineParticle z.1.1 n) _).mpr ha
  · rw [hf']; exact (reads H (spineParticle z.1.1 (n+1)) _).mpr hb
  · rintro ⟨t,g⟩ ⟨ht,h₁,h₂,hg⟩
    obtain ⟨m,hm⟩ := depth_exists t
    obtain ⟨hnear,hfar⟩ := exit_words ht hm
    change endQuery p z t.tree.exitWord.dropLast _ at h₁
    change endQuery p z t.tree.exitWord _ at h₂
    rw [hnear] at h₁
    rw [hfar] at h₂
    obtain rfl := unique m ⟨(reads H (spineParticle z.1.1 m) _).mp h₁,
      (reads H (spineParticle z.1.1 (m+1)) _).mp h₂⟩
    obtain rfl := one t ⟨hm,ht⟩
    exact congrArg (Sigma.mk _) (funext fun i ↦ Subtype.ext ((reads H (addr i) _).mp (hg i)).symm)

/-- Finite internal tree computed solely from the plane addresses and their
owners. Every bond is oriented by increasing site/rank slot. -/
def readingTree (C : NamedCut) (r : Reading C d) : Finset ℕ :=
  ((C.inside ×ˢ C.inside).image (fun ab ↦ Nat.pair ab.1 ab.2)).filter fun j ↦
    (Nat.unpair j).1 < (Nat.unpair j).2 ∧ ∃ u v : r.1.tree.parents,
      addressAdj u.val v.val ∧ (r.2 u).val = (Nat.unpair j).1 ∧ (r.2 v).val = (Nat.unpair j).2

theorem readingTree_eq {z : MarkedSample d} (H : SampleNames p z) {B C} (hc : z ∈ selected W B C)
    {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r) :
    readingTree C r = internal (p := p) C z := by
  obtain ⟨ht,hnear,hfar,labels⟩ := hr
  obtain ⟨n,hlen⟩ := depth_exists r.1
  obtain ⟨hn,hf⟩ := exit_words ht hlen
  rw [hn] at hnear
  rw [hf] at hfar
  have side := owner_mem_iff W H hc.1 ((reads H (spineParticle z.1.1 n) _).mp hnear)
    ((reads H (spineParticle z.1.1 (n+1)) _).mp hfar)
  have actual := r.1.tree.rootSide_exact ((r.1.mem_event z).mp ht).1
  ext j
  obtain ⟨a,b,rfl⟩ : ∃ a b, Nat.pair a b = j := ⟨_,_,Nat.pair_unpair j⟩
  simp only [readingTree,internal,Finset.mem_filter,Nat.unpair_pair]
  apply and_congr_right
  intro hpair
  apply and_congr_right
  intro hab
  constructor
  · rintro ⟨u,v,h,hu,hv⟩
    exact ⟨hab.ne,_,_,((actual _).mp u.property).1,((actual _).mp v.property).1,
      h,hu ▸ labels u,hv ▸ labels v⟩
  · rintro ⟨_,w,v,hw,hv,had,h₁,h₂⟩
    have en (u : Particle z.1.1) (a : ℕ) (ha : a ∈ C.inside)
        (hq : endQuery p z u.val (PublicData.slot d a)) : u.val ∈ r.1.tree.parents := by
      apply (actual _).mpr
      exact ⟨u.property,hf ▸ (side u).mp (((reads H u _).mp hq).symm ▸ ha)⟩
    -- Both slots occur in the named cut.
    have hm : a ∈ C.inside ∧ b ∈ C.inside := by
      simpa [Finset.mem_image,Nat.pair_eq_pair] using hpair
    let i := (⟨w,en ⟨w,hw⟩ a hm.1 h₁⟩ : r.1.tree.parents)
    let l := (⟨v,en ⟨v,hv⟩ b hm.2 h₂⟩ : r.1.tree.parents)
    exact ⟨i,l,had,((reads H ⟨w,hw⟩ _).mp (labels i)).symm.trans ((reads H ⟨w,hw⟩ _).mp h₁),
      ((reads H ⟨v,hv⟩ _).mp (labels l)).symm.trans ((reads H ⟨v,hv⟩ _).mp h₂)⟩

/-- A one-tree fibre has an exact countable expansion with coefficient one
for each compatible named reading. The summands still integrate over actual
colour seeds, names and continuation. -/
theorem treeCell_mass (hd : 4 < d) (A B : Finset ℕ) (s : Set (PublicData d)) (hs : MeasurableSet s)
    (C : NamedCut) (T : Finset ℕ) :
    markedLaw p d (treeCell W A B s C T) =
      ∑' r : {r : Reading C d // readingTree C r = T},
        markedLaw p d (gate W A B s ∩ selected W B C ∩ readingEvent (p := p) C r.val) := by
  let E (r : {r : Reading C d // readingTree C r = T}) :=
    gate W A B s ∩ selected W B C ∩ readingEvent (p := p) C r.val
  have hu := unique_reading_ae W hd
  have eq : treeCell W A B s C T =ᵐ[markedLaw p d] ⋃ r, E r := by
    filter_upwards [hu,sampleNames_ae p hd] with z u H
    apply propext
    constructor
    · rintro ⟨⟨h,hc⟩,ht⟩
      obtain ⟨r,hr,_⟩ := u B C hc
      exact Set.mem_iUnion.mpr ⟨⟨r,(readingTree_eq W H hc hr).trans ht⟩,⟨h,hc⟩,hr⟩
    · intro hx
      obtain ⟨r,⟨h,hc⟩,hr⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨h,hc⟩,(readingTree_eq W H hc hr).symm.trans r.property⟩
  rw [measure_congr eq]
  apply measure_iUnion₀
  · intro i j hne
    apply Filter.EventuallyEqSet.measure_eq (t := ∅) _ |>.trans (measure_empty)
    filter_upwards [hu] with z u
    apply propext
    refine ⟨?_,False.elim⟩
    rintro ⟨hi,hj⟩
    exact hne (Subtype.ext ((u B C hi.1.2).unique hi.2 hj.2))
  · intro r
    exact (((gate_meas W A B hs).inter (measurable_selected W B C)).inter
      (reading_meas C r.val)).nullMeasurableSet

/-- Remaining identity expressed entirely as sums over concrete compatible
readings of two specified trees of the same finite named cut. -/
def readingMass (A B : Finset ℕ) (s : Set (PublicData d)) (C : NamedCut) (T : Finset ℕ) : ℝ≥0∞ :=
  ∑' r : {r : Reading C d // readingTree C r = T},
    markedLaw p d (gate W A B s ∩ selected W B C ∩ readingEvent (p := p) C r.val)

def LocalReadingBalance : Prop :=
  ∀ (A B : Finset ℕ) (e f : ℕ), e ∈ B → f ∈ B → e < f →
    ∀ s : Set (PublicData d), PublicCylinder s → ∀ (C : NamedCut) (F : Finset ℕ), Disjoint F B →
      readingMass W A B s C (insert e F) = readingMass W A B s C (insert f F)

theorem fixedBoundaryBalance_of_localReadingBalance (hd : 6 ≤ d) (h : LocalReadingBalance W) :
    FixedBoundaryBalance W := by
  apply fixedBoundaryBalance_of_namedTreeComparison W hd
  intro A B e f he hf hef s hs C F hF
  rw [treeCell_mass W (by omega) A B s hs.measurable,treeCell_mass W (by omega) A B s hs.measurable]
  exact h A B e f he hf hef s hs C F hF

end BRW.Recurrence.NamedCut

#print axioms BRW.Recurrence.NamedCut.owner_mem_iff
#print axioms BRW.Recurrence.NamedCut.unique_reading_ae
#print axioms BRW.Recurrence.NamedCut.readingTree_eq
#print axioms BRW.Recurrence.NamedCut.treeCell_mass
#print axioms BRW.Recurrence.NamedCut.fixedBoundaryBalance_of_localReadingBalance
