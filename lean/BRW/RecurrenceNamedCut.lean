module

public import BRW.RecurrencePhysicalFreeLabels
public import BRW.RecurrenceSpineCuts
public import BRW.RecurrenceKestenEnds

@[expose] public section

/-! Localize an ordered pair using the *original* site/rank slots. A chart
is a finite set of occupied slots with a single oriented outgoing bond.
The public root and all occupied test slots must lie inside. The order
used to choose between charts depends only on their named data. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical
namespace BRW.Recurrence
open Colonies
variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)

structure NamedCut where
  inside : Finset ℕ
  near : ℕ
  far : ℕ
  deriving DecidableEq, Countable

namespace NamedCut

/-- This test sees original colony bonds even within a fixed component. -/
def bond (p : CriticalOffspring) (z : MarkedSample d) (a b : ℕ) : Prop :=
  a ≠ b ∧ ∃ w v : List ℕ, w ∈ kestenTree z.1.1 ∧ v ∈ kestenTree z.1.1 ∧
    addressAdj w v ∧ endQuery p z w (PublicData.slot d a) ∧ endQuery p z v (PublicData.slot d b)

theorem measurable_bond (a b : ℕ) :
    MeasurableSet {z : MarkedSample d | bond p z a b} := by
  unfold bond
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun v ↦
    (measurableSet_actualAddress w).inter ((measurableSet_actualAddress v).inter
    ((MeasurableSet.const _).inter ((measurable_endQuery p (measurableSet_representsAddress p) w _).inter
      (measurable_endQuery p (measurableSet_representsAddress p) v _)))))

def endpoints (e f : ℕ) : Finset ℕ :=
  {(Nat.unpair e).1, (Nat.unpair e).2, (Nat.unpair f).1, (Nat.unpair f).2}

theorem endpoints_comm (e f : ℕ) : endpoints e f = endpoints f e := by
  ext; simp only [endpoints, Finset.mem_insert, Finset.mem_singleton]; tauto

def Fits (C : NamedCut) (q : PublicData d) (G : ℕ → ℕ → Prop) (Q : Finset ℕ) : Prop :=
  PublicData.rootSlot q ∈ C.inside ∧
  (∀ a ∈ Q, PublicData.present q a → a ∈ C.inside) ∧
  (∀ a ∈ C.inside, PublicData.present q a) ∧
  C.near ∈ C.inside ∧ C.far ∉ C.inside ∧ G C.near C.far ∧
  ∀ a ∈ C.inside, ∀ b ∉ C.inside, G a b → a = C.near ∧ b = C.far

omit [NeZero d] in
/-- The comparison applies in particular to insertion/deletion of either
internal edge of the ordered pair; it does not compare particle depths. -/
theorem fits_congr {q : PublicData d} {G G' : ℕ → ℕ → Prop} {Q : Finset ℕ}
    (h : ∀ a b, (a ∉ Q ∨ b ∉ Q) → (G a b ↔ G' a b))
    (active : ∀ a ∈ Q, PublicData.present q a) (C : NamedCut) :
    C.Fits q G Q ↔ C.Fits q G' Q := by
  have forward (R S : ℕ → ℕ → Prop) (same : ∀ a b, (a ∉ Q ∨ b ∉ Q) → (R a b ↔ S a b))
      (hc : C.Fits q R Q) : C.Fits q S Q := by
    obtain ⟨hr,hQ,hD,hn,hf,hg,hu⟩ := hc
    have out (b) (hb : b ∉ C.inside) : b ∉ Q := fun hq ↦ hb (hQ b hq (active b hq))
    exact ⟨hr,hQ,hD,hn,hf,(same _ _ (.inr (out _ hf))).mp hg,
      fun a ha b hb hab ↦ hu a ha b hb ((same _ _ (.inr (out _ hb))).mpr hab)⟩
  exact ⟨forward G G' h, forward G' G fun a b hh ↦ (h a b hh).symm⟩

/-- Prefer the smallest enclosing root side. The injection only breaks ties. -/
def code : NamedCut ↪ ℕ := ⟨_, Classical.choose_spec (Countable.exists_injective_nat NamedCut)⟩

def First (P : NamedCut → Prop) (C : NamedCut) : Prop :=
  P C ∧ ∀ D, P D → C.inside.card < D.inside.card ∨
    (C.inside.card = D.inside.card ∧ code C ≤ code D)

theorem existsUnique_first {P : NamedCut → Prop} (h : ∃ C, P C) : ∃! C, First P C := by
  let hsize : ∃ n, ∃ C, P C ∧ C.inside.card = n := h.elim fun C hc ↦ ⟨_,C,hc,rfl⟩
  obtain ⟨C,hC,hmin⟩ := Nat.find_spec hsize
  let hcode : ∃ n, ∃ D, P D ∧ D.inside.card = Nat.find hsize ∧ code D = n :=
    ⟨_,C,hC,hmin,rfl⟩
  obtain ⟨D,hD,hd,he⟩ := Nat.find_spec hcode
  have first : First P D := by
    refine ⟨hD, fun T hT ↦ ?_⟩
    have hb := Nat.find_min' hsize (show ∃ S, P S ∧ S.inside.card = T.inside.card from ⟨T,hT,rfl⟩)
    rcases lt_or_eq_of_le hb with hl | hh
    · exact Or.inl (hd ▸ hl)
    · exact Or.inr ⟨hd.trans hh,he ▸ Nat.find_min' hcode ⟨T,hT,hh.symm,rfl⟩⟩
  refine ⟨D,first,fun E hE ↦ code.injective ?_⟩
  have h₁ := first.2 E hE.1
  have h₂ := hE.2 D first.1
  omega

omit [NeZero d] in
theorem first_switch {q : PublicData d} {G G' : ℕ → ℕ → Prop} {e f : ℕ}
    (same : ∀ a b, (a ∉ endpoints e f ∨ b ∉ endpoints e f) → (G a b ↔ G' a b))
    (active : ∀ a ∈ endpoints e f, PublicData.present q a) (C : NamedCut) :
    First (fun D ↦ D.Fits q G (endpoints e f)) C ↔
    First (fun D ↦ D.Fits q G' (endpoints f e)) C := by
  rw [endpoints_comm f e]
  simp_rw [fits_congr same active]

variable {z : MarkedSample d} (H : SampleNames p z)
abbrev Coding.slotOf (u : Particle z.1.1) := H.colonySlot (colonyOf 0 z.1 (marking p z) u)
open Coding (slotOf)

private theorem query (u : Particle z.1.1) (a : ℕ) :
    endQuery p z u.val (PublicData.slot d a) ↔ slotOf H u = a :=
  (endQuery_iff p z u _).trans (H.fits_iff _ _)

private theorem spine_change_after
    (hf : ∀ C : MarkedColony p z, {u : Particle z.1.1 | colonyOf 0 z.1 (marking p z) u = C}.Finite)
    (N : ℕ) : ∃ n ≥ N, spineColony z.1 (marking p z) n ≠ spineColony z.1 (marking p z) (n+1) := by
  by_contra! hall
  have eq (k : ℕ) : spineColony z.1 (marking p z) (N+k) = spineColony z.1 (marking p z) N := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hall _ (Nat.le_add_right N k)).symm.trans ih
  let u (k : ℕ) := spineParticle z.1.1 (N+k)
  have inj : Function.Injective u := by
    intro i j hh
    have := congrArg (fun x : Particle z.1.1 ↦ x.val.length) hh
    simpa [u,spineParticle] using this
  have fin := (hf (spineColony z.1 (marking p z) N)).preimage inj.injOn
  exact Set.infinite_univ (α := ℕ) (fin.subset (fun k _ ↦ eq k))

/-- At a colony-changing spine bond the finite particle side is a union of
whole colonies, and the oriented crossing is unique at the address level. -/
private theorem crossing_child {g : KestenSample} {n : ℕ} {w v : List ℕ}
    (ha : addressAdj w v) (hw : ¬ spine g (n+1) <+: w) (hv : spine g (n+1) <+: v) :
    w = spine g n ∧ v = spine g (n+1) := by
  rcases ha with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · have hlen : w.length < (spine g (n+1)).length := by
      by_contra! hh
      apply hw
      rw [List.prefix_iff_eq_take] at hv ⊢
      simpa only [List.take_append_of_le_length hh] using hv
    have he := hv.eq_of_length_le (by simp only [List.length_append,List.length_singleton]; omega)
    exact ⟨(List.append_singleton_inj.mp he.symm).1,he.symm⟩
  · exact (hw (hv.trans (List.prefix_append ..))).elim

include H in
theorem exists_fits (Q : Finset ℕ)
    (hf : ∀ C : MarkedColony p z, {u : Particle z.1.1 | colonyOf 0 z.1 (marking p z) u = C}.Finite)
    (hr : ∀ n, {w : List ℕ | w ∈ kestenTree z.1.1 ∧ ¬spine z.1.1 (n+1) <+: w}.Finite) :
    ∃ C : NamedCut, C.Fits (observe z W) (bond p z) Q := by
  let ps := {u : Particle z.1.1 | slotOf H u ∈ Q}
  have finite : ps.Finite :=
    (Q.finite_toSet.preimage H.colonySlot_injective.injOn).preimage' (fun C _ ↦ hf C)
  obtain ⟨N,hN⟩ := (finite.image (fun u ↦ u.val.length)).toFinset.exists_nat_subset_range
  obtain ⟨n,hn,changeC⟩ := spine_change_after hf N
  let a := spineParticle z.1.1 n
  let b := spineParticle z.1.1 (n+1)
  let P := (hr n).toFinset
  let D := P.attach.image (fun w ↦ slotOf H ⟨w.val, ((hr n).mem_toFinset.mp w.property).1⟩)
  have mem (u : Particle z.1.1) : slotOf H u ∈ D ↔ ¬spine z.1.1 (n+1) <+: u.val := by
    constructor
    · intro h
      obtain ⟨w,_,he⟩ := Finset.mem_image.mp h
      have eqC := H.colonySlot_injective he
      change colonyOf 0 z.1 (marking p z) _ = colonyOf 0 z.1 (marking p z) u at eqC
      change ¬belowColony changeC (colonyOf 0 z.1 (marking p z) u)
      rw [← eqC]
      exact ((hr n).mem_toFinset.mp w.property).2
    · intro h
      exact Finset.mem_image.mpr ⟨⟨u.val,(hr n).mem_toFinset.mpr ⟨u.property,h⟩⟩,Finset.mem_attach ..,rfl⟩
  refine ⟨⟨D,slotOf H a,slotOf H b⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [H.rootSlot_eq W]
    exact (mem _).mpr (fun h ↦ by simpa [Colonies.root] using h.length_le)
  · intro t ht hp
    obtain ⟨C,rfl⟩ := (H.present_iff W t).mp hp
    obtain ⟨u,_,hu⟩ := exists_core_in_colony 0 z.1 (marking p z) C
    rw [← hu] at ht ⊢
    apply (mem u).mpr
    intro below
    have hs := Finset.mem_range.mp (hN (finite.image _ |>.mem_toFinset.mpr ⟨u,ht,rfl⟩))
    change u.val.length < N at hs
    have hl := below.length_le
    simp only [length_spine] at hl
    omega
  · intro t ht
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ht
    exact (H.present_iff W _).mpr ⟨_,rfl⟩
  · exact (mem a).mpr (fun h ↦ by simpa [a,spineParticle] using h.length_le)
  · exact fun h ↦ (mem b).mp h (List.prefix_refl _)
  · exact ⟨fun h ↦ changeC (H.colonySlot_injective h),a.val,b.val,a.property,b.property,
      Or.inl ⟨_,rfl⟩,(query H a _).mpr rfl,(query H b _).mpr rfl⟩
  · rintro x hx y hy ⟨_,w,v,hw,hv,had,hx',hy'⟩
    obtain rfl := ((query H ⟨w,hw⟩ x).mp hx').symm
    obtain rfl := ((query H ⟨v,hv⟩ y).mp hy').symm
    obtain ⟨hw',hv'⟩ := crossing_child had ((mem _).mp hx) (not_not.mp (fun h ↦ hy ((mem _).mpr h)))
    exact ⟨congrArg (slotOf H) (Subtype.ext hw'),congrArg (slotOf H) (Subtype.ext hv')⟩

/-- Any fitting chart has exactly one particle spine depth at its named exit.
This gives a particle-level interpretation of the selector in either completion. -/
theorem existsUnique_exit (Q : Finset ℕ) (C : NamedCut)
    (hc : C.Fits (observe z W) (bond p z) Q)
    (hf : ∀ T : MarkedColony p z, {u : Particle z.1.1 | colonyOf 0 z.1 (marking p z) u = T}.Finite) :
    ∃! n, slotOf H (spineParticle z.1.1 n) = C.near ∧
      slotOf H (spineParticle z.1.1 (n+1)) = C.far := by
  obtain ⟨hr,_,_,hn,hout,_,cross⟩ := hc
  let v := fun n ↦ slotOf H (spineParticle z.1.1 n)
  have start : v 0 ∈ C.inside := by
    rw [H.rootSlot_eq W] at hr
    exact hr
  have inj : Function.Injective (spineParticle z.1.1) := by
    intro i j hh
    simpa [spineParticle] using congrArg (fun u : Particle z.1.1 ↦ u.val.length) hh
  have fp : {u : Particle z.1.1 | slotOf H u ∈ C.inside}.Finite :=
    (C.inside.finite_toSet.preimage H.colonySlot_injective.injOn).preimage' (fun T _ ↦ hf T)
  have fin := fp.preimage (f := spineParticle z.1.1) inj.injOn
  obtain ⟨N,hN⟩ := fin.toFinset.exists_nat_subset_range
  have ex : ∃ n, v n ∉ C.inside := ⟨N,fun h ↦ (Nat.lt_irrefl N)
    (Finset.mem_range.mp (hN (fin.mem_toFinset.mpr h)))⟩
  have h := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => exact (h (he ▸ start)).elim
  | succ n =>
    have hi : v n ∈ C.inside := not_not.mp (Nat.find_min ex (by omega : n < Nat.find ex))
    have ho : v (n+1) ∉ C.inside := he ▸ h
    have b : bond p z (v n) (v (n+1)) :=
      ⟨fun eq ↦ ho (eq ▸ hi),_,_,(spineParticle z.1.1 n).property,(spineParticle z.1.1 (n+1)).property,
      Or.inl ⟨_,rfl⟩,(query H _ _).mpr rfl,(query H _ _).mpr rfl⟩
    obtain ⟨h₁,h₂⟩ := cross _ hi _ ho b
    have changeC : spineColony z.1 (marking p z) n ≠ spineColony z.1 (marking p z) (n+1) :=
      fun eq ↦ b.1 (congrArg H.colonySlot eq)
    refine ⟨n,⟨h₁,h₂⟩,?_⟩
    rintro j ⟨hj,hj'⟩
    have eq₁ := H.colonySlot_injective (hj.trans h₁.symm)
    have eq₂ := H.colonySlot_injective (hj'.trans h₂.symm)
    have ab : ¬belowColony changeC (spineColony z.1 (marking p z) j) := by
      rw [show spineColony z.1 (marking p z) j = _ from eq₁]
      exact fun hp ↦ by simpa [spineParticle] using hp.length_le
    have bc : belowColony changeC (spineColony z.1 (marking p z) (j+1)) := by
      rw [show spineColony z.1 (marking p z) (j+1) = _ from eq₂]
      exact List.prefix_refl _
    change ¬spine z.1.1 (n+1) <+: spine z.1.1 j at ab
    change spine z.1.1 (n+1) <+: spine z.1.1 (j+1) at bc
    have hle : j ≤ n := by
      by_contra! hh
      exact ab (spine_prefix _ hh)
    have hl := bc.length_le
    simp only [length_spine] at hl
    omega

end NamedCut
end BRW.Recurrence

#print axioms BRW.Recurrence.NamedCut.existsUnique_exit
#print axioms BRW.Recurrence.NamedCut.exists_fits
#print axioms BRW.Recurrence.NamedCut.first_switch
#print axioms BRW.Recurrence.NamedCut.existsUnique_first
