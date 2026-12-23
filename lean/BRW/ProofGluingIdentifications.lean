module

public import BRW.ProofGluingReconstruction
import all BRW.ProofGluingReconstruction
import all BRW.ProofGluingFibreIdentification
import all BRW.RecurrencePlaneAssembly
import all BRW.RecurrenceAssembledReadings
import all BRW.ProofLocalReadingDensity
import all BRW.RecurrenceMeasurableObservation

@[expose] public section

/-! Plane-code recovery and exterior replay in §5.2. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical

namespace BRW.Recurrence.NamedCut
open Colonies

local macro "reconstruction%" n:ident : term => do
  let decl := `BRW.Recurrence.NamedCut ++ n.getId.eraseMacroScopes
  let hidden := Lean.mkPrivateNameCore `BRW.ProofGluingReconstruction decl
  return Lean.mkIdent (if ← Lean.Macro.hasDecl decl then decl else hidden)

local macro "gluing%" n:ident : term => do
  let decl := `BRW.Recurrence.NamedCut ++ n.getId.eraseMacroScopes
  let hidden := Lean.mkPrivateNameCore `BRW.ProofGluingFibreIdentification decl
  return Lean.mkIdent (if ← Lean.Macro.hasDecl decl then decl else hidden)

local macro "assembly%" n:ident : term => do
  let decl := `BRW.Recurrence.ColonyRoutes ++ n.getId.eraseMacroScopes
  let hidden := Lean.mkPrivateNameCore `BRW.RecurrencePlaneAssembly decl
  return Lean.mkIdent (if ← Lean.Macro.hasDecl decl then decl else hidden)

local macro "assembled%" n:ident : term => do
  let decl := `BRW.Recurrence.ColonyRoutes ++ n.getId.eraseMacroScopes
  let hidden := Lean.mkPrivateNameCore `BRW.RecurrenceAssembledReadings decl
  return Lean.mkIdent (if ← Lean.Macro.hasDecl decl then decl else hidden)

local macro "density%" n:ident : term => do
  let decl := `BRW.Recurrence.NamedCut ++ n.getId.eraseMacroScopes
  let hidden := Lean.mkPrivateNameCore `BRW.ProofLocalReadingDensity decl
  return Lean.mkIdent (if ← Lean.Macro.hasDecl decl then decl else hidden)

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} {C : NamedCut}

abbrev particleClass (p : CriticalOffspring) (z : MarkedSample d)
    (u : Particle z.1.1) := colonyOf 0 z.1 (marking p z) u

section Plane

variable {z : MarkedSample d} (W : BudWeights p d) (H : SampleNames p z)
    {B : Finset ℕ} (hc : z ∈ selected W B C)
    {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)

private abbrev rowParticle (u : r.1.tree.parents) := (density% prefixParticle) hr.1 u
private abbrev rowBase (a : C.inside) := (reconstruction% entryAddress) H W hc hr a
private abbrev localRows (a : C.inside) := (reconstruction% entryRows) H W hc hr a
private abbrev physicalRow (a : C.inside) (u : localRows W H hc hr a) :=
  (reconstruction% globalRow) H W hc hr a u

private theorem row_eq {a : C.inside} (u : localRows W H hc hr a) :
    r.2 (physicalRow W H hc hr a u) = a ∧
      (physicalRow W H hc hr a u).val = (rowBase W H hc hr a).val ++ u.val :=
  let h := (reconstruction% globalRow_spec) H W hc hr a u
  ⟨h.1, h.2.symm⟩

private theorem row_exists (u : r.1.tree.parents) :
    ∃ w : localRows W H hc hr (r.2 u), physicalRow W H hc hr (r.2 u) w = u := by
  obtain ⟨w, hw⟩ := ((reconstruction% entryAddress_spec) H W hc hr (r.2 u)).2 u rfl
  let v : localRows W H hc hr (r.2 u) :=
    ⟨w, ((reconstruction% entryRows_iff) H W hc hr _ w).mpr ⟨u, rfl, hw⟩⟩
  exact ⟨v, Subtype.ext ((row_eq W H hc hr v).2.trans hw)⟩

omit [NeZero d] in
private theorem child_in_reading (u : r.1.tree.parents) {j : ℕ}
    (hj : j < r.1.tree.degree u.val) :
    u.val ++ [j] ∈ r.1.tree.parents ∨ u.val ++ [j] = r.1.tree.exitWord := by
  by_cases he : u.val ++ [j] = r.1.tree.exitWord
  · exact Or.inr he
  · have hu := (r.1.tree.rootSide _).mp u.property
    exact Or.inl ((r.1.tree.rootSide _).mpr ⟨(child_mem_ordinaryTree ..).mpr ⟨hu.1, hj⟩,
      fun h ↦ hu.2 (((gluing% prefix_before_child) he).mpr h)⟩)

omit [NeZero d] in
private theorem has_child (u : r.1.tree.parents) {j : ℕ}
    (hj : u.val ++ [j] ∈ r.1.tree.parents ∨ u.val ++ [j] = r.1.tree.exitWord) :
    j < r.1.tree.degree u.val := by
  refine ((child_mem_ordinaryTree ..).mp ?_).2
  rcases hj with hv | he
  · exact ((r.1.tree.rootSide _).mp hv).1
  · exact he ▸ r.1.tree.legal

private def childLabel (u : r.1.tree.parents) (j : ℕ) : Option ℕ :=
  if h : u.val ++ [j] ∈ r.1.tree.parents then
    let v : r.1.tree.parents := ⟨u.val ++ [j], h⟩
    if r.2 v = r.2 u then none else some ((r.2 v).val + 1)
  else some (C.far + 1)

omit [NeZero d] in
private theorem childLabel_row {u v : r.1.tree.parents} {j : ℕ} (hv : v.val = u.val ++ [j]) :
    childLabel u j = if r.2 v = r.2 u then none else some ((r.2 v).val + 1) := by
  obtain ⟨w, hw⟩ := v
  change w = u.val ++ [j] at hv
  subst w
  exact dite_eq_left hw

omit [NeZero d] in
private theorem childLabel_exit {u : r.1.tree.parents} {j : ℕ}
    (he : u.val ++ [j] = r.1.tree.exitWord) : childLabel u j = some (C.far + 1) :=
  dite_eq_right (fun h ↦ ((r.1.tree.rootSide _).mp (he ▸ h)).2 (List.prefix_refl _))

private def readPlaneCode (a : C.inside) : PlaneColonyCode :=
  ⟨localRows W H hc hr a, fun w ↦
    let u := physicalRow W H hc hr a w
    (r.1.coin u, List.ofFn (fun j : Fin (r.1.tree.degree u.val) ↦ childLabel u j.val))⟩

private theorem readPlaneCode_degree {a : C.inside} (u : localRows W H hc hr a) :
    ((readPlaneCode W H hc hr a).2 u).2.length =
      r.1.tree.degree (physicalRow W H hc hr a u).val := List.length_ofFn

private theorem readPlaneCode_get {a : C.inside} (u : localRows W H hc hr a) (j : ℕ) :
    ((readPlaneCode W H hc hr a).2 u).2[j]? =
      if j < r.1.tree.degree (physicalRow W H hc hr a u).val then
        some (childLabel (physicalRow W H hc hr a u) j)
      else none := by
  simp only [readPlaneCode, List.getElem?_ofFn, dite_eq_ite]

private theorem readPlaneCode_slot {a : C.inside} (t : (readPlaneCode W H hc hr a).Slot) :
    (readPlaneCode W H hc hr a).slotLabel t =
      childLabel (physicalRow W H hc hr a t.1) t.2.val := by
  have hj := t.2.isLt
  have hj' : t.2.val < r.1.tree.degree (physicalRow W H hc hr a t.1).val :=
    (readPlaneCode_degree W H hc hr t.1) ▸ hj
  apply Option.some.inj
  change some (((readPlaneCode W H hc hr a).2 t.1).2[t.2.val]) = _
  rw [← List.getElem?_eq_getElem t.2.isLt]
  exact (readPlaneCode_get W H hc hr t.1 _).trans (ite_eq_left hj')

private theorem readPlaneCode_inside {a : C.inside} (u : localRows W H hc hr a) (j : ℕ) :
    u.val ++ [j] ∈ localRows W H hc hr a ↔
      ((readPlaneCode W H hc hr a).2 u).2[j]? = some none := by
  let x := physicalRow W H hc hr a u
  have hx := row_eq W H hc hr u
  rw [(reconstruction% entryRows_iff), readPlaneCode_get]
  constructor
  · rintro ⟨v, hv, he⟩
    have h : v.val = x.val ++ [j] := by rw [hx.2, List.append_assoc, he]
    rw [ite_eq_left (has_child x (Or.inl (h ▸ v.property))), childLabel_row h,
      ite_eq_left (hv.trans hx.1.symm)]
  · intro h
    split at h
    · rcases child_in_reading x (by assumption : j < r.1.tree.degree x.val) with hv | hv
      · let v : r.1.tree.parents := ⟨x.val ++ [j], hv⟩
        rw [childLabel_row (v := v) rfl] at h
        split at h
        · exact ⟨v, (by assumption : r.2 v = r.2 x).trans hx.1, by rw [← List.append_assoc, ← hx.2]⟩
        · simp at h
      · rw [childLabel_exit hv] at h
        simp at h
    · contradiction

include H hr in
private theorem exit_parent_row :
    ∃ u : r.1.tree.parents, u.val = r.1.tree.exitWord.dropLast ∧ (r.2 u).val = C.near := by
  let j := r.1.tree.exitWord.getLast r.1.tree.exit_nonempty
  have he := List.dropLast_append_getLast r.1.tree.exit_nonempty
  have hu : r.1.tree.exitWord.dropLast ∈ r.1.tree.parents := (r.1.tree.rootSide _).mpr
    ⟨Descriptive.Tree.mem_of_append (y := [j]) (he.symm ▸ r.1.tree.legal), fun h ↦ by
      have hl := h.length_le
      have he' := congrArg List.length he
      simp only [List.length_append, List.length_singleton] at he'
      omega⟩
  exact ⟨⟨_, hu⟩, rfl, ((reconstruction% readingLabel_iff) H hr ⟨_, hu⟩
    (rowParticle hr ⟨_, hu⟩) rfl).symm.trans
      ((H.fits_iff _ _).mp ((endQuery_iff p z (rowParticle hr ⟨_, hu⟩) _).mp hr.2.1))⟩

include H hr in
private theorem child_nonbud_of_different_slot {u v : r.1.tree.parents} {j : ℕ}
    (hv : v.val = u.val ++ [j]) (hne : r.2 u ≠ r.2 v) : ¬rawBud p z u.val := by
  have hcol : particleClass p z (rowParticle hr u) ≠ particleClass p z (rowParticle hr v) := fun h ↦
    hne (Subtype.ext (((reconstruction% readingLabel_iff) H hr u _ rfl).symm.trans
      ((congrArg H.colonySlot h).trans ((reconstruction% readingLabel_iff) H hr v _ rfl))))
  intro hb
  exact hcol (((reconstruction% sameColony_child_iff) hv).mpr
    (Or.inl ((rawBud_iff p z _ (rowParticle hr u).property).mp hb)))

include W H hc hr in
private theorem exit_parent_nonbud {u : r.1.tree.parents} {j : ℕ}
    (he : u.val ++ [j] = r.1.tree.exitWord) : ¬rawBud p z u.val := by
  obtain ⟨x, y, hx, hy, _, _, _, hne⟩ := (reconstruction% physicalExit) H W hc hr
  have hx' : x = rowParticle hr u := Subtype.ext (by
    change x.val = u.val
    rw [hx, ← he, List.dropLast_concat])
  have hchild : y.val = (rowParticle hr u).val ++ [j] := hy.trans he.symm
  intro hb
  apply hne
  rw [hx']
  exact (((reconstruction% sameColony_child_iff) hchild).mpr
    (Or.inl ((rawBud_iff p z _ (rowParticle hr u).property).mp hb))).symm

include H hr in
private theorem cross_step {u v : r.1.tree.parents} {j : ℕ} (hv : v.val = u.val ++ [j])
    (hne : r.2 u ≠ r.2 v) :
    namedIncidenceDirection (d := d) (r.2 u) ((r.2 v).val + 1) = z.1.2 v.val := by
  let x := rowParticle hr u
  let y := rowParticle hr v
  have hx := (reconstruction% readingLabel_iff) H hr u x rfl
  have hy := (reconstruction% readingLabel_iff) H hr v y rfl
  have hn : particleClass p z y ≠ particleClass p z x := fun he ↦
    hne (Subtype.ext (hx.symm.trans ((congrArg H.colonySlot he).symm.trans hy)))
  let i : Incidence 0 z.1 (marking p z) (particleClass p z x) :=
    .edge x y (Or.inl ⟨j, hv⟩) rfl hn
  have h := (reconstruction% physicalIncidenceDirection) H (r.2 u) hx i
  change namedIncidenceDirection (r.2 u)
    (H.colonySlot (particleClass p z y) + 1) = i.direction 0 z.1 (marking p z) at h
  rw [hy, (reconstruction% incidenceDirection_child) hv hn] at h
  exact h

include W H hc hr in
private theorem exit_step {u : r.1.tree.parents} {j : ℕ}
    (he : u.val ++ [j] = r.1.tree.exitWord) :
    namedIncidenceDirection (d := d) (r.2 u) (C.far + 1) = z.1.2 r.1.tree.exitWord := by
  obtain ⟨x, y, hx, hy, _, _, hfar, hn⟩ := (reconstruction% physicalExit) H W hc hr
  have hx' : x = rowParticle hr u := Subtype.ext (by
    change x.val = u.val
    rw [hx, ← he, List.dropLast_concat])
  have hchild : y.val = x.val ++ [j] := hy.trans (he.symm.trans
    (congrArg (fun v : Particle z.1.1 ↦ v.val ++ [j]) hx'.symm))
  let i : Incidence 0 z.1 (marking p z) (particleClass p z x) :=
    .edge x y (Or.inl ⟨j, hchild⟩) rfl hn
  have h := (reconstruction% physicalIncidenceDirection) H (r.2 u)
    ((reconstruction% readingLabel_iff) H hr u x (congrArg Subtype.val hx')) i
  change namedIncidenceDirection (r.2 u)
    (H.colonySlot (particleClass p z y) + 1) = i.direction 0 z.1 (marking p z) at h
  rw [hfar, (reconstruction% incidenceDirection_child) hchild hn, hy] at h
  exact h

include W H hc hr in
private theorem labelled_step {u : r.1.tree.parents} {j i : ℕ}
    (hj : j < r.1.tree.degree u.val) (hi : childLabel u j = some i) :
    namedIncidenceDirection (d := d) (r.2 u) i = z.1.2 (u.val ++ [j]) := by
  rcases child_in_reading u hj with hv | hv
  · let v : r.1.tree.parents := ⟨_, hv⟩
    rw [childLabel_row (v := v) rfl] at hi
    by_cases he : r.2 v = r.2 u
    · simp [he] at hi
    · rw [ite_eq_right he] at hi
      exact (Option.some.inj hi) ▸ cross_step H hr (v := v) rfl (Ne.symm he)
  · rw [childLabel_exit hv] at hi
    rw [hv, ← Option.some.inj hi]
    exact exit_step W H hc hr hv

private theorem inner_step {a : C.inside} (u : localRows W H hc hr a) {j : ℕ}
    (hj : j < r.1.tree.degree (physicalRow W H hc hr a u).val)
    (hi : childLabel (physicalRow W H hc hr a u) j = none) :
    z.1.2 ((physicalRow W H hc hr a u).val ++ [j]) = (0, decide (Even u.val.length)) := by
  let x := physicalRow W H hc hr a u
  have hu : u.val ++ [j] ∈ localRows W H hc hr a :=
    (readPlaneCode_inside W H hc hr u j).mpr (by rw [readPlaneCode_get, ite_eq_left hj, hi])
  let v : localRows W H hc hr a := ⟨_, hu⟩
  have he : (physicalRow W H hc hr a v).val = x.val ++ [j] := by
    rw [(row_eq W H hc hr v).2, (row_eq W H hc hr u).2, List.append_assoc]
  have hx := (rowParticle hr x).property
  have hy := (rowParticle hr (physicalRow W H hc hr a v)).property
  by_cases h : Even u.val.length
  · have hv : Odd v.val.length := by
      simpa only [v, List.length_append, List.length_singleton, Nat.odd_add_one] using
        Nat.not_odd_iff_even.mpr h
    have hb := ((reconstruction% entryRows_parity) H W hc hr a v).mpr hv
    have hpos := hb.2.2.2 x.val hx (Or.inr ⟨j, he⟩)
    rw [he, position_child] at hpos
    apply (reconstruction% directionVector_injective)
    rw [decide_eq_true h, dirVec_eq_unit]
    exact add_left_cancel (eq_sub_iff_add_eq.mp hpos).symm
  · have hb := ((reconstruction% entryRows_parity) H W hc hr a u).mpr
      (Nat.not_even_iff_odd.mp h)
    have hpos := hb.2.2.2 _ hy (Or.inl ⟨j, he⟩)
    change position 0 z.1.2 (physicalRow W H hc hr a v).val =
      position 0 z.1.2 x.val - unit (0 : Fin d) at hpos
    rw [he, position_child] at hpos
    apply (reconstruction% directionVector_injective)
    rw [decide_eq_false h, dirVec_eq_neg_unit]
    exact add_left_cancel (by simpa only [sub_eq_add_neg] using hpos)

omit [NeZero d] in
private theorem labelled_child {u : r.1.tree.parents} {j i : ℕ}
    (hj : j < r.1.tree.degree u.val) (hi : childLabel u j = some i) :
    (∃ v : r.1.tree.parents, v.val = u.val ++ [j] ∧ r.2 u ≠ r.2 v ∧ i = (r.2 v).val + 1) ∨
      (u.val ++ [j] = r.1.tree.exitWord ∧ i = C.far + 1) := by
  rcases child_in_reading u hj with hv | hv
  · let v : r.1.tree.parents := ⟨_, hv⟩
    rw [childLabel_row (v := v) rfl] at hi
    split at hi
    · contradiction
    · exact Or.inl ⟨v, rfl, Ne.symm (by assumption), (Option.some.inj hi).symm⟩
  · exact Or.inr ⟨hv, (Option.some.inj ((childLabel_exit hv).symm.trans hi)).symm⟩

include H hr in
private theorem readingEdge_unique {x y u v : r.1.tree.parents}
    (ha : addressAdj u.val v.val) (hne : r.2 u ≠ r.2 v)
    (hb : addressAdj x.val y.val) (hx : r.2 x = r.2 u) (hy : r.2 y = r.2 v) :
    x = u ∧ y = v := by
  have labels (s : r.1.tree.parents) :
      H.colonySlot (particleClass p z (rowParticle hr s)) = (r.2 s).val :=
    (reconstruction% readingLabel_iff) H hr s _ rfl
  have apart : particleClass p z (rowParticle hr u) ≠ particleClass p z (rowParticle hr v) :=
    fun h ↦ hne (Subtype.ext ((labels u).symm.trans ((congrArg H.colonySlot h).trans (labels v))))
  have same {s t : r.1.tree.parents} (h : r.2 s = r.2 t) :
      particleClass p z (rowParticle hr s) = particleClass p z (rowParticle hr t) :=
    H.colonySlot_injective ((labels s).trans ((congrArg Subtype.val h).trans (labels t).symm))
  have h := (reconstruction% particleEdge_unique)
    (show ParticleAdj (rowParticle hr u) (rowParticle hr v) from ha) apart
    (show ParticleAdj (rowParticle hr x) (rowParticle hr y) from hb) (same hx) (same hy)
  exact ⟨Subtype.ext (congrArg (fun s : Particle z.1.1 ↦ s.val) h.1),
    Subtype.ext (congrArg (fun s : Particle z.1.1 ↦ s.val) h.2)⟩

include H hr in
private theorem readExit_unique (hfar : C.far ∉ C.inside) (a : C.inside)
    (s t : (readPlaneCode W H hc hr a).Slot) {i : ℕ}
    (hs : (readPlaneCode W H hc hr a).slotLabel s = some i)
    (ht : (readPlaneCode W H hc hr a).slotLabel t = some i) : s = t := by
  let u := physicalRow W H hc hr a s.1
  let v := physicalRow W H hc hr a t.1
  have hu : s.2.val < r.1.tree.degree u.val := (readPlaneCode_degree W H hc hr s.1) ▸ s.2.isLt
  have hv : t.2.val < r.1.tree.degree v.val := (readPlaneCode_degree W H hc hr t.1) ▸ t.2.isLt
  rw [readPlaneCode_slot] at hs ht
  have he : u.val ++ [s.2.val] = v.val ++ [t.2.val] := by
    rcases labelled_child hu hs with ⟨x, hx, hux, hi⟩ | ⟨hx, hi⟩
    · rcases labelled_child hv ht with ⟨y, hy, _, hi'⟩ | ⟨_, hi'⟩
      · have h := readingEdge_unique H hr (Or.inl ⟨_, hx⟩) hux (Or.inl ⟨_, hy⟩)
          ((row_eq W H hc hr t.1).1.trans (row_eq W H hc hr s.1).1.symm)
          (Subtype.ext (Nat.succ.inj (hi'.symm.trans hi)))
        exact hx.symm.trans ((congrArg Subtype.val h.2).symm.trans hy)
      · exact (hfar (Nat.succ.inj (hi.symm.trans hi') ▸ (r.2 x).property)).elim
    · rcases labelled_child hv ht with ⟨y, _, _, hi'⟩ | ⟨hy, _⟩
      · exact (hfar (Nat.succ.inj (hi'.symm.trans hi) ▸ (r.2 y).property)).elim
      · exact hx.trans hy.symm
  obtain ⟨hrow, hindex⟩ := List.append_singleton_inj.mp he
  have hlocal : s.1 = t.1 := Subtype.ext (List.append_cancel_left
    ((row_eq W H hc hr s.1).2.symm.trans (hrow.trans (row_eq W H hc hr t.1).2)))
  rcases s with ⟨s, j⟩
  rcases t with ⟨t, k⟩
  change s = t at hlocal
  subst t
  exact congrArg (Sigma.mk s) (Fin.ext hindex)

section Routes

variable {T : Finset ℕ} (hT : (slotGraph C T).IsTree)
    (ht : readingTree C r = T)

private abbrev planeRoot := (reconstruction% readingRoot) r
private abbrev planeRoute (a : C.inside) := (gluing% slotRoute) hT (planeRoot (r := r)) a

include H hr ht in
private theorem readRoute_child {u v : r.1.tree.parents} {j : ℕ}
    (hv : v.val = u.val ++ [j]) (hne : r.2 u ≠ r.2 v) :
    planeRoute (r := r) hT (r.2 v) = planeRoute (r := r) hT (r.2 u) ++ [(r.2 v).val + 1] := by
  subst T
  exact physicalReading_route_child H hr hT hv hne

include W H hc hr ht in
private theorem readRoute_edge {a b : C.inside}
    (hroutes : planeRoute (r := r) hT b = planeRoute (r := r) hT a ++ [b.val + 1]) :
    ∃ (u v : r.1.tree.parents) (j : ℕ), r.2 u = a ∧ r.2 v = b ∧ v.val = u.val ++ [j] := by
  have hab := ((gluing% slotRoute_adj_iff) hT (planeRoot (r := r))).mpr (Or.inl hroutes)
  rw [← ht, readingTree_eq W H hc hr] at hab
  obtain ⟨_, x, y, hxy, hx, hy⟩ := ((gluing% slotGraph_internal_adj_iff) H).mp hab
  let u : r.1.tree.parents := ⟨x.val, ((density% inside_prefix_iff) W H hc hr x).mpr (by
    change H.colonySlot (particleClass p z x) ∈ C.inside
    rw [show H.colonySlot (particleClass p z x) = a.val from hx]
    exact a.property)⟩
  let v : r.1.tree.parents := ⟨y.val, ((density% inside_prefix_iff) W H hc hr y).mpr (by
    change H.colonySlot (particleClass p z y) ∈ C.inside
    rw [show H.colonySlot (particleClass p z y) = b.val from hy]
    exact b.property)⟩
  have hu : r.2 u = a := Subtype.ext (((reconstruction% readingLabel_iff) H hr u x rfl).symm.trans hx)
  have hv : r.2 v = b := Subtype.ext (((reconstruction% readingLabel_iff) H hr v y rfl).symm.trans hy)
  have hn : r.2 u ≠ r.2 v := fun he ↦ hab.1 (hu.symm.trans (he.trans hv))
  rcases hxy with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨u, v, j, hu, hv, hj⟩
  · have hback := readRoute_child H hr hT ht (u := v) (v := u) hj hn.symm
    rw [hu, hv, hroutes] at hback
    have hlen := congrArg List.length hback
    simp at hlen

private theorem rootBase_eq_nil : (rowBase W H hc hr (planeRoot (r := r))).val = [] := by
  have h := ((reconstruction% entryAddress_spec) H W hc hr _).2
    ⟨[], (r.1.tree.rootSide []).mpr ⟨root_mem_ordinaryTree _, by
      simpa using r.1.tree.exit_nonempty⟩⟩ rfl
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.length_le)

include ht in
private theorem read_entrance_core (a : C.inside) (u : localRows W H hc hr a)
    (hnil : u.val = []) :
    ¬ (((readPlaneCode W H hc hr a).2 u).1 = true ∧
      ((readPlaneCode W H hc hr a).2 u).2.length = (exists_bud_offspring_count p).choose ∧
      namedIncidenceDirection (d := d) a ((gluing% slotEntrance) hT (planeRoot (r := r)) a) =
        (0, false) ∧
      ∀ s ∈ ((readPlaneCode W H hc hr a).2 u).2,
        ∃ i, s = some i ∧ namedIncidenceDirection (d := d) a i = (0, false)) := by
  rintro ⟨hcoin, hdegree, hd, hchildren⟩
  by_cases ha : a = planeRoot (r := r)
  · change namedIncidenceDirection (d := d) a
      (if a = planeRoot (r := r) then 0 else _) = _ at hd
    rw [ite_eq_left ha] at hd
    simp [namedIncidenceDirection] at hd
  let v := physicalRow W H hc hr a u
  have hv := (row_eq W H hc hr u).1
  have hbase : v.val = (rowBase W H hc hr a).val := by rw [(row_eq W H hc hr u).2, hnil, List.append_nil]
  have hvn : v.val ≠ [] := fun h ↦ ha (hv.symm.trans (congrArg r.2 (Subtype.ext h)))
  let j := v.val.getLast hvn
  have he : v.val.dropLast ++ [j] = v.val := List.dropLast_append_getLast hvn
  let x : r.1.tree.parents := ⟨_, (reconstruction% prefix_prev) (he.symm ▸ v.property)⟩
  have hne : r.2 x ≠ r.2 v := by
    intro hh
    have hl := (((reconstruction% entryAddress_spec) H W hc hr a).2 x (hh.trans hv)).length_le
    rw [← hbase] at hl
    change v.val.length ≤ v.val.dropLast.length at hl
    have hs := congrArg List.length he
    simp only [List.length_append, List.length_singleton] at hs
    omega
  have hroute := readRoute_child H hr hT ht (u := x) he.symm hne
  have hparent := ((gluing% slotRoute_child) hT (planeRoot (r := r))).mp hroute
  have hent : (gluing% slotEntrance) hT (planeRoot (r := r)) a = (r.2 x).val + 1 := by
    change (if a = planeRoot (r := r) then 0 else
      ((gluing% routeParent) hT (planeRoot (r := r)) a).val + 1) = _
    rw [ite_eq_right ha, ← hv, hparent.2.1]
  have hgeo := (gluing% bond_sites_adj) H
    (show bond p z (r.2 x).val (r.2 v).val from
      ⟨fun h ↦ hne (Subtype.ext h), x.val, v.val, (rowParticle hr x).property,
        (rowParticle hr v).property, Or.inl ⟨j, he.symm⟩, hr.2.2.2 x, hr.2.2.2 v⟩)
  have hrev := (reconstruction% named_direction_reverse) (r.2 x) (r.2 v) hgeo
  rw [cross_step H hr (u := x) he.symm hne, hv] at hrev
  have hdir : dirVec (z.1.2 v.val) = unit (0 : Fin d) := by
    rw [hent] at hd
    have hflip := congrArg dirVec (hrev.symm.trans hd)
    rw [dirVec_flip, dirVec_eq_neg_unit, neg_inj] at hflip
    exact hflip
  have hcore := ((reconstruction% entryAddress_spec) H W hc hr a).1.2
  apply hcore
  apply ((density% prefixBud_iff) p hr.1 _).mpr
  rw [← hbase]
  have hactual := (r.1.mem_event z).mp hr.1
  refine ⟨hvn, (hactual.2.2 v).trans hcoin,
    (hactual.1.2 v.val v.property).trans ((readPlaneCode_degree W H hc hr u).symm.trans hdegree), ?_⟩
  intro w hw hadj
  rcases hadj with ⟨k, rfl⟩ | ⟨k, hk⟩
  · have hk' : k < r.1.tree.degree v.val :=
      (hactual.1.2 v.val v.property) ▸ ((child_mem_ordinaryTree ..).mp hw).2
    let i : Fin ((readPlaneCode W H hc hr a).2 u).2.length :=
      ⟨k, (readPlaneCode_degree W H hc hr u).symm ▸ hk'⟩
    let s := ((readPlaneCode W H hc hr a).2 u).2.get i
    obtain ⟨l, hl, hwest⟩ := hchildren s (List.get_mem _ i)
    have hs := (readPlaneCode_slot W H hc hr (a := a) ⟨u, i⟩).symm.trans hl
    have hstep := (labelled_step W H hc hr hk' hs).symm.trans (hv.symm ▸ hwest)
    rw [position_child, hstep, dirVec_eq_neg_unit, sub_eq_add_neg]
  · have hw' : w = x.val := (List.append_singleton_inj.mp (hk.symm.trans he.symm)).1
    have hstep : position 0 z.1.2 v.val = position 0 z.1.2 x.val + unit (0 : Fin d) := calc
      _ = position 0 z.1.2 (x.val ++ [j]) := congrArg (position 0 z.1.2) he.symm
      _ = _ := by rw [position_child, he, hdir]
    rw [hw', hstep, add_sub_cancel_right]

variable (hnear : C.near ∈ C.inside) (hfar : C.far ∉ C.inside)

private abbrev recoveryRoutes := (gluing% namedTreeRoutes) hT (planeRoot (r := r)) hnear hfar
private abbrev recoveryTag := (gluing% namedTreeTag) hT (planeRoot (r := r))

omit [NeZero d] in
private theorem recoveryTag_route (v : (recoveryRoutes hT (r := r) hnear hfar).vertices) :
    planeRoute (r := r) hT (recoveryTag hT (r := r) v) = v.val :=
  (gluing% route_slotAtRoute) hT _ v

include H hr ht hnear hfar in
private theorem allowed_exit (a : C.inside) (u : r.1.tree.parents) {j i : ℕ}
    (hu : r.2 u = a) (hj : j < r.1.tree.degree u.val) (hi : childLabel u j = some i) :
    i ∈ (slotInventory C T (planeRoot (r := r)) a).erase
      ((gluing% slotEntrance) hT (planeRoot (r := r)) a) := by
  apply ((gluing% slotInventory_children) hT (planeRoot (r := r)) ⟨C.near, hnear⟩ rfl hfar a i).mpr
  rcases labelled_child hj hi with ⟨v, hv, hne, rfl⟩ | ⟨hv, rfl⟩
  · exact Or.inl ⟨r.2 v, hu ▸ readRoute_child H hr hT ht hv hne⟩
  · obtain ⟨x, hx, hslot⟩ := exit_parent_row H hr
    have he : u = x := Subtype.ext (by rw [hx, ← hv, List.dropLast_concat])
    have he' : a = (⟨C.near, hnear⟩ : C.inside) := Subtype.ext
      ((congrArg Subtype.val hu.symm).trans ((congrArg (fun w ↦ (r.2 w).val) he).trans hslot))
    exact Or.inr (congrArg (fun a ↦ planeRoute (r := r) hT a ++ [C.far + 1]) he')

include W H hc hr ht hnear hfar in
private theorem has_exit (a : C.inside) {i : ℕ}
    (hi : i ∈ (slotInventory C T (planeRoot (r := r)) a).erase
      ((gluing% slotEntrance) hT (planeRoot (r := r)) a)) :
    ∃ (u : r.1.tree.parents) (j : ℕ),
      r.2 u = a ∧ j < r.1.tree.degree u.val ∧ childLabel u j = some i := by
  rcases ((gluing% slotInventory_children) hT (planeRoot (r := r)) ⟨C.near, hnear⟩ rfl hfar a i).mp hi with
    ⟨b, hb⟩ | h
  · have hl : i = b.val + 1 := ((gluing% slotRoute_child) hT (planeRoot (r := r))).mp hb |>.2.2
    subst i
    obtain ⟨u, v, j, hu, hv, he⟩ := readRoute_edge W H hc hr hT ht hb
    have hab : a ≠ b := fun hh ↦ by
      have hn := congrArg List.length hb
      simp [hh] at hn
    refine ⟨u, j, hu, has_child u (Or.inl (he ▸ v.property)), ?_⟩
    rw [childLabel_row he, hu, hv, ite_eq_right hab.symm]
  · obtain ⟨ha, rfl⟩ := List.append_singleton_inj.mp h
    have ha' := (gluing% slotRoute_injective) hT (planeRoot (r := r)) ha
    obtain ⟨u, hu, hs⟩ := exit_parent_row H hr
    let j := r.1.tree.exitWord.getLast r.1.tree.exit_nonempty
    have he : u.val ++ [j] = r.1.tree.exitWord := hu.symm ▸ List.dropLast_append_getLast r.1.tree.exit_nonempty
    exact ⟨u, j, (Subtype.ext hs).trans ha'.symm, has_child u (Or.inr he), childLabel_exit he⟩

include ht hnear hfar in
private theorem planeCode_valid (a : C.inside) :
    (readPlaneCode W H hc hr a).Valid (exists_bud_offspring_count p).choose
      (slotInventory C T (planeRoot (r := r)) a) (namedIncidenceDirection (d := d) a)
      ((gluing% slotEntrance) hT (planeRoot (r := r)) a) := by
  refine ⟨(gluing% slotEntrance_mem) hT (planeRoot (r := r)) a,
    (reconstruction% entryRows_root) H W hc hr a, ?_, readPlaneCode_inside W H hc hr,
    ?_, ?_, ?_, read_entrance_core W H hc hr hT ht a⟩
  · intro u hu
    apply (reconstruction% entryRows_prev) H W hc hr a (j := u.val.getLast hu)
    rw [List.dropLast_append_getLast hu]
    exact u.property
  · intro t i hi
    rw [readPlaneCode_slot] at hi
    exact allowed_exit H hr hT ht hnear hfar a _ (row_eq W H hc hr t.1).1
      ((readPlaneCode_degree W H hc hr t.1) ▸ t.2.isLt) hi
  · intro i hi
    obtain ⟨v, j, hv, hj, hlabel⟩ := has_exit W H hc hr hT ht hnear hfar a hi
    obtain ⟨u, hu⟩ := row_exists W H hc hr v
    have h : ∃ w : localRows W H hc hr a, physicalRow W H hc hr a w = v := hv ▸ ⟨u, hu⟩
    obtain ⟨u, hu⟩ := h
    let t : (readPlaneCode W H hc hr a).Slot :=
      ⟨u, ⟨j, (readPlaneCode_degree W H hc hr u).symm ▸ (hu.symm ▸ hj)⟩⟩
    have ht' : (readPlaneCode W H hc hr a).slotLabel t = some i :=
      (readPlaneCode_slot W H hc hr t).trans (by simpa only [t, hu] using hlabel)
    exact ⟨t, ht', fun s hs ↦ readExit_unique W H hc hr hfar a s t hs ht'⟩
  · intro u hu
    let v := physicalRow W H hc hr a u
    have hb := ((reconstruction% entryRows_parity) H W hc hr a u).mpr hu
    have h := (r.1.mem_event z).mp hr.1
    refine ⟨(h.2.2 v).symm.trans hb.2.1,
      (readPlaneCode_degree W H hc hr u).trans ((h.1.2 v.val v.property).symm.trans hb.2.2.1), ?_⟩
    intro s hs
    obtain ⟨j, hj⟩ := List.get_of_mem hs
    cases s with
    | none => rfl
    | some i =>
      have hs' := (readPlaneCode_slot W H hc hr (a := a) ⟨u, j⟩).symm.trans hj
      rcases labelled_child ((readPlaneCode_degree W H hc hr u) ▸ j.isLt) hs' with
        ⟨_, hw, hn, _⟩ | ⟨hw, _⟩
      · exact (child_nonbud_of_different_slot H hr hw hn hb).elim
      · exact (exit_parent_nonbud W H hc hr hw hb).elim

omit [NeZero d] in
private theorem code_row_of_eq {c c' : PlaneColonyCode} (h : c = c') (u : c.1) :
    c.2 u = c'.2 ⟨u.val, congrArg Sigma.fst h ▸ u.property⟩ := by
  subst c'
  rfl

local notation "Sᵣ" => recoveryRoutes (r := r) hT hnear hfar
local notation "tagᵣ" => recoveryTag (r := r) hT
local notation "dirᵣ" => (fun w ↦ namedIncidenceDirection (d := d)
  ((gluing% slotAtRoute) hT (planeRoot (r := r)) w))

private def planeChoices : (Sᵣ).Choices (k := (exists_bud_offspring_count p).choose) dirᵣ :=
  fun v ↦ ⟨readPlaneCode W H hc hr (tagᵣ v), planeCode_valid W H hc hr hT ht hnear hfar (tagᵣ v)⟩

local notation "choicesᵣ" => planeChoices W H hc hr hT ht hnear hfar
local notation "cfgᵣ" => (assembled% extend) Sᵣ dirᵣ choicesᵣ
local notation "validᵣ" => (assembled% extended_valid) Sᵣ dirᵣ choicesᵣ

private theorem recoveredCode_eq (v : (Sᵣ).vertices) :
    cfgᵣ v.val = readPlaneCode W H hc hr (tagᵣ v) := dite_eq_left v.property

private def recoveredLocal (v : (Sᵣ).vertices) (u : (cfgᵣ v.val).1) :
    localRows W H hc hr (tagᵣ v) :=
  ⟨u.val, by
    change u.val ∈ (readPlaneCode W H hc hr (tagᵣ v)).1
    rw [← recoveredCode_eq W H hc hr hT ht hnear hfar v]
    exact u.property⟩

private theorem recoveredRow_eq (v : (Sᵣ).vertices) (u : (cfgᵣ v.val).1) :
    (cfgᵣ v.val).2 u = (readPlaneCode W H hc hr (tagᵣ v)).2
      (recoveredLocal W H hc hr hT ht hnear hfar v u) :=
  code_row_of_eq (recoveredCode_eq W H hc hr hT ht hnear hfar v) u

local notation "localᵣ" => recoveredLocal W H hc hr hT ht hnear hfar

private abbrev recoveredRow (x : (Sᵣ).LocalParticle cfgᵣ) : r.1.tree.parents :=
  physicalRow W H hc hr (tagᵣ x.1) (localᵣ x.1 x.2)

local notation "rowᵣ" => recoveredRow W H hc hr hT ht hnear hfar

private theorem recoveredRow_spec (x : (Sᵣ).LocalParticle cfgᵣ) :
    r.2 (rowᵣ x) = tagᵣ x.1 ∧ (rowᵣ x).val = (rowBase W H hc hr (tagᵣ x.1)).val ++ x.2.val :=
  row_eq W H hc hr (localᵣ x.1 x.2)

private theorem recoveredRow_of_owner (v : (Sᵣ).vertices) (u : r.1.tree.parents)
    (hu : r.2 u = tagᵣ v) : ∃ w : (cfgᵣ v.val).1, rowᵣ ⟨v, w⟩ = u := by
  obtain ⟨w, hw⟩ := row_exists W H hc hr u
  have h : ∃ w : localRows W H hc hr (tagᵣ v), physicalRow W H hc hr (tagᵣ v) w = u :=
    hu ▸ ⟨w, hw⟩
  obtain ⟨w, hw⟩ := h
  let w' : (cfgᵣ v.val).1 :=
    ⟨w.val, congrArg Sigma.fst (recoveredCode_eq W H hc hr hT ht hnear hfar v).symm ▸ w.property⟩
  have hlocal : localᵣ v w' = w := Subtype.ext rfl
  refine ⟨w', ?_⟩
  change physicalRow W H hc hr (tagᵣ v) (localᵣ v w') = _
  rw [hlocal, hw]

private theorem recovered_degree (x : (Sᵣ).LocalParticle cfgᵣ) :
    ((cfgᵣ x.1.val).2 x.2).2.length = r.1.tree.degree (rowᵣ x).val := by
  rw [recoveredRow_eq W H hc hr hT ht hnear hfar x.1 x.2, readPlaneCode_degree]

private theorem recovered_get (x : (Sᵣ).LocalParticle cfgᵣ) {j : ℕ}
    (hj : j < r.1.tree.degree (rowᵣ x).val) :
    ((cfgᵣ x.1.val).2 x.2).2[j]? = some (childLabel (rowᵣ x) j) := by
  rw [recoveredRow_eq W H hc hr hT ht hnear hfar x.1 x.2, readPlaneCode_get, ite_eq_left hj]

private theorem recovered_block (v : (Sᵣ).vertices) (u : r.1.tree.parents) {j i : ℕ}
    (hu : r.2 u = tagᵣ v) (hj : j < r.1.tree.degree u.val) (hi : childLabel u j = some i) :
    (rowBase W H hc hr (tagᵣ v)).val ++ (assembly% block) cfgᵣ v.val i = u.val ++ [j] := by
  obtain ⟨w, hw⟩ := recoveredRow_of_owner W H hc hr hT ht hnear hfar v u hu
  let x : (Sᵣ).LocalParticle cfgᵣ := ⟨v, w⟩
  have hj' : j < ((cfgᵣ v.val).2 w).2.length :=
    (recovered_degree W H hc hr hT ht hnear hfar x).symm ▸ (hw.symm ▸ hj)
  let t : (cfgᵣ v.val).Slot := ⟨w, ⟨j, hj'⟩⟩
  have ht' : (cfgᵣ v.val).slotLabel t = some i := by
    apply Option.some.inj
    change some (((cfgᵣ v.val).2 w).2[j]) = _
    rw [← List.getElem?_eq_getElem hj']
    have hg := recovered_get W H hc hr hT ht hnear hfar x (hw.symm ▸ hj)
    exact hg.trans (congrArg some (hw.symm ▸ hi))
  rw [(assembly% block_at) Sᵣ dirᵣ cfgᵣ validᵣ v.property t ht', ← List.append_assoc]
  exact congrArg (· ++ [j]) ((recoveredRow_spec W H hc hr hT ht hnear hfar x).2.symm.trans
    (congrArg Subtype.val hw))

private theorem recovered_entry (v : (Sᵣ).vertices) :
    (assembly% entry) cfgᵣ v.val = (rowBase W H hc hr (tagᵣ v)).val := by
  obtain ⟨w, hw⟩ := v
  induction w using List.reverseRecOn with
  | nil =>
    let v : (Sᵣ).vertices := ⟨[], hw⟩
    have htag : tagᵣ v = planeRoot (r := r) :=
      ((gluing% slotRoute_eq_nil_iff) hT (planeRoot (r := r))).mp
        (recoveryTag_route hT hnear hfar v)
    exact ((reconstruction% assemblyEntry_nil) cfgᵣ).trans
      ((rootBase_eq_nil W H hc hr).symm.trans
        (congrArg (fun a ↦ (rowBase W H hc hr a).val) htag.symm))
  | append_singleton w i ih =>
    let v : (Sᵣ).vertices := ⟨w, (Sᵣ).parent w i hw⟩
    let v' : (Sᵣ).vertices := ⟨w ++ [i], hw⟩
    have ha := recoveryTag_route hT hnear hfar v
    have hb := recoveryTag_route hT hnear hfar v'
    have hroute : planeRoute (r := r) hT (tagᵣ v') = planeRoute (r := r) hT (tagᵣ v) ++ [i] :=
      hb.trans (congrArg (· ++ [i]) ha.symm)
    have hi := ((gluing% slotRoute_child) hT (planeRoot (r := r))).mp hroute |>.2.2
    change i = (tagᵣ v').val + 1 at hi
    obtain ⟨u, vrow, j, hu, hv, he⟩ := readRoute_edge W H hc hr hT ht (hi ▸ hroute)
    have hne : r.2 u ≠ r.2 vrow := by
      rw [hu, hv]
      intro h
      have hlen := congrArg List.length hroute
      rw [← h] at hlen
      simp at hlen
    have hlabel : childLabel u j = some i := by
      rw [childLabel_row he, ite_eq_right hne.symm, hv, hi]
    have hentry := (reconstruction% entryAddress_of_cross) H W hc hr he hne
    change (assembly% entry) cfgᵣ (w ++ [i]) = (rowBase W H hc hr (tagᵣ v')).val
    rw [(assembly% entry_child), ih v.property,
      recovered_block W H hc hr hT ht hnear hfar v u hu (has_child u (Or.inl (he ▸ vrow.property))) hlabel]
    exact he.symm.trans (congrArg Subtype.val (hv ▸ hentry)).symm

private theorem recovered_address (x : (Sᵣ).LocalParticle cfgᵣ) :
    (Sᵣ).address cfgᵣ x = (rowᵣ x).val := by
  change (assembly% entry) cfgᵣ x.1.val ++ x.2.val = _
  rw [recovered_entry, (recoveredRow_spec W H hc hr hT ht hnear hfar x).2]

private theorem recovered_exit :
    ((Sᵣ).planePrefix dirᵣ cfgᵣ validᵣ).exitWord = r.1.tree.exitWord := by
  let v : (Sᵣ).vertices := ⟨(Sᵣ).out_parent, (Sᵣ).out_mem⟩
  have htag : tagᵣ v = (⟨C.near, hnear⟩ : C.inside) :=
    (gluing% slotAtRoute_route) hT (planeRoot (r := r)) ⟨_, hnear⟩
  obtain ⟨u, hu, hs⟩ := exit_parent_row H hr
  let j := r.1.tree.exitWord.getLast r.1.tree.exit_nonempty
  have he : u.val ++ [j] = r.1.tree.exitWord := hu.symm ▸ List.dropLast_append_getLast r.1.tree.exit_nonempty
  have hlabel : childLabel u j = some (Sᵣ).out_label := childLabel_exit he
  change (assembly% entry) cfgᵣ (v.val ++ [(Sᵣ).out_label]) = _
  rw [(assembly% entry_child), recovered_entry W H hc hr hT ht hnear hfar v,
    recovered_block W H hc hr hT ht hnear hfar v u
      ((Subtype.ext hs).trans htag.symm) (has_child u (Or.inr he)) hlabel, he]

private theorem recovered_step (x : (Sᵣ).LocalParticle cfgᵣ) {j : ℕ}
    (hj : j < r.1.tree.degree (rowᵣ x).val)
    (hs : (Sᵣ).address cfgᵣ x ++ [j] ∈ ((Sᵣ).decorated dirᵣ cfgᵣ validᵣ).tree.steps) :
    ((Sᵣ).decorated dirᵣ cfgᵣ validᵣ).dir ⟨_, hs⟩ = z.1.2 ((rowᵣ x).val ++ [j]) := by
  rw [(reconstruction% assembledChildStep) Sᵣ dirᵣ cfgᵣ validᵣ hs,
    recovered_get W H hc hr hT ht hnear hfar x hj]
  cases h : childLabel (rowᵣ x) j with
  | none => exact (inner_step W H hc hr (localᵣ x.1 x.2) hj h).symm
  | some i =>
    change namedIncidenceDirection (d := d) (tagᵣ x.1) i = _
    rw [← (recoveredRow_spec W H hc hr hT ht hnear hfar x).1]
    exact labelled_step W H hc hr hj h

end Routes

omit [NeZero d] in
private theorem step_parent {t : PlaneCutPrefix} {w : List ℕ} (h : w ∈ t.steps) :
    ∃ j, w.dropLast ∈ t.parents ∧ w.dropLast ++ [j] = w ∧ j < t.degree w.dropLast := by
  have hn : w ≠ [] := by
    rcases Finset.mem_insert.mp h with he | hm
    · exact he.symm ▸ t.exit_nonempty
    · exact (Finset.mem_erase.mp hm).1
  let j := w.getLast hn
  have he : w.dropLast ++ [j] = w := List.dropLast_append_getLast hn
  have hw : w ∈ ordinaryTree t.degree := by
    rcases Finset.mem_insert.mp h with hh | hh
    · exact hh ▸ t.legal
    · exact ((t.rootSide w).mp (Finset.mem_erase.mp hh).2).1
  have hchild := (child_mem_ordinaryTree ..).mp (he.symm ▸ hw : w.dropLast ++ [j] ∈ ordinaryTree t.degree)
  refine ⟨j, (t.rootSide _).mpr ⟨hchild.1, ?_⟩, he, hchild.2⟩
  intro hp
  rcases Finset.mem_insert.mp h with hh | hh
  · have hl := hp.length_le
    have hlength := congrArg List.length he
    rw [← hh] at hl
    simp only [List.length_append, List.length_singleton] at hlength
    omega
  · exact ((t.rootSide w).mp (Finset.mem_erase.mp hh).2).2 (hp.trans ⟨[j], he⟩)

omit [NeZero d] in
private theorem reading_eq_of_fields {a b : Reading C d} (ht : a.1.tree = b.1.tree)
    (hd : ∀ i : a.1.tree.steps, a.1.dir i = b.1.dir ⟨i.val, ht ▸ i.property⟩)
    (hc : ∀ i : a.1.tree.parents, a.1.coin i = b.1.coin ⟨i.val, ht ▸ i.property⟩)
    (ho : ∀ i : a.1.tree.parents, a.2 i = b.2 ⟨i.val, ht ▸ i.property⟩) : a = b := by
  rcases a with ⟨⟨t, directions, coins⟩, owners⟩
  rcases b with ⟨⟨t', directions', coins'⟩, owners'⟩
  change t = t' at ht
  subst t'
  obtain rfl : directions = directions' := funext hd
  obtain rfl : coins = coins' := funext hc
  obtain rfl : owners = owners' := funext ho
  rfl

section Routes

variable {T : Finset ℕ} (hT : (slotGraph C T).IsTree) (ht : readingTree C r = T)
    (hnear : C.near ∈ C.inside) (hfar : C.far ∉ C.inside)

local notation "Sᵣ" => recoveryRoutes (r := r) hT hnear hfar
local notation "tagᵣ" => recoveryTag (r := r) hT
local notation "dirᵣ" => (fun w ↦ namedIncidenceDirection (d := d)
  ((gluing% slotAtRoute) hT (planeRoot (r := r)) w))
local notation "choicesᵣ" => planeChoices W H hc hr hT ht hnear hfar
local notation "cfgᵣ" => (assembled% extend) Sᵣ dirᵣ choicesᵣ
local notation "validᵣ" => (assembled% extended_valid) Sᵣ dirᵣ choicesᵣ
local notation "rowᵣ" => recoveredRow W H hc hr hT ht hnear hfar

private theorem assembly_recovers_reading : (Sᵣ).assemble dirᵣ tagᵣ choicesᵣ = r := by
  let A := (Sᵣ).allocation dirᵣ cfgᵣ validᵣ
  let c := (Sᵣ).decorated dirᵣ cfgᵣ validᵣ
  have haddress := recovered_address W H hc hr hT ht hnear hfar
  have hparents : c.tree.parents = r.1.tree.parents := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hx⟩ := A.surjective ⟨w, hw⟩
      have h : (Sᵣ).address cfgᵣ x = w := congrArg Subtype.val hx
      exact h ▸ haddress x ▸ (rowᵣ x).property
    · intro hw
      let u : r.1.tree.parents := ⟨w, hw⟩
      let v := (tagᵣ).symm (r.2 u)
      obtain ⟨s, hs⟩ := recoveredRow_of_owner W H hc hr hT ht hnear hfar v u
        ((tagᵣ).apply_symm_apply (r.2 u)).symm
      let x : (Sᵣ).LocalParticle cfgᵣ := ⟨v, s⟩
      have h : (A x).val = w := (haddress x).trans (congrArg Subtype.val hs)
      exact h ▸ (A x).property
  have hdegree (x : (Sᵣ).LocalParticle cfgᵣ) :
      c.tree.degree ((Sᵣ).address cfgᵣ x) = r.1.tree.degree (rowᵣ x).val :=
    ((Sᵣ).degree_address dirᵣ cfgᵣ validᵣ x).trans (recovered_degree W H hc hr hT ht hnear hfar x)
  have htree : c.tree = r.1.tree :=
    PlaneCutPrefix.ext_fields hparents (recovered_exit W H hc hr hT ht hnear hfar) (by
      intro w hw
      obtain ⟨x, hx⟩ := A.surjective ⟨w, hw⟩
      have h : (Sᵣ).address cfgᵣ x = w := congrArg Subtype.val hx
      simpa only [← haddress x, h] using hdegree x)
  apply reading_eq_of_fields htree
  · intro w
    obtain ⟨j, hparent, he, hj⟩ := step_parent w.property
    obtain ⟨x, hx⟩ := A.surjective ⟨w.val.dropLast, hparent⟩
    have ha : (Sᵣ).address cfgᵣ x = w.val.dropLast := congrArg Subtype.val hx
    have he' : (Sᵣ).address cfgᵣ x ++ [j] = w.val := (congrArg (· ++ [j]) ha).trans he
    let s : c.tree.steps := ⟨_, he'.symm ▸ w.property⟩
    have hdir := recovered_step W H hc hr hT ht hnear hfar x
      ((hdegree x) ▸ (ha.symm ▸ hj)) s.property
    have hs : s = w := Subtype.ext he'
    have he'' : (rowᵣ x).val ++ [j] = w.val := by rwa [← haddress x]
    exact ((congrArg c.dir hs).symm.trans
      (hdir.trans (congrArg z.1.2 he''))).trans
        (((r.1.mem_event z).mp hr.1).2.1 ⟨w.val, htree ▸ w.property⟩)
  · intro w
    obtain ⟨x, hx⟩ := A.surjective w
    have hw : rowᵣ x = (⟨w.val, htree ▸ w.property⟩ : r.1.tree.parents) :=
      Subtype.ext ((haddress x).symm.trans (congrArg Subtype.val hx))
    have hcoin := (assembly% coin_address) Sᵣ dirᵣ cfgᵣ validᵣ x
    rw [recoveredRow_eq W H hc hr hT ht hnear hfar x.1 x.2] at hcoin
    exact (congrArg c.coin hx).symm.trans (hcoin.trans (congrArg r.1.coin hw))
  · intro w
    obtain ⟨x, hx⟩ := A.surjective w
    have hw : rowᵣ x = (⟨w.val, htree ▸ w.property⟩ : r.1.tree.parents) :=
      Subtype.ext ((haddress x).symm.trans (congrArg Subtype.val hx))
    change tagᵣ (A.symm w).1 = _
    have howner := congrArg (fun y : (Sᵣ).LocalParticle cfgᵣ ↦ tagᵣ y.1)
      (A.symm_apply_eq.mpr hx.symm)
    exact howner.trans ((recoveredRow_spec W H hc hr hT ht hnear hfar x).1.symm.trans
      (congrArg r.2 hw))

end Routes

end Plane

/-- Every physical reading of either named tree is recovered by plane assembly. -/
theorem gluingPlaneRecovery_proved (W : BudWeights p d) : GluingPlaneRecovery W := by
  intro A B e f he hf hef s hs C F hF X b r ht z hz H hv
  let D := X.diagram he hf hF ((reconstruction% emptyRetainedIndex) ((reconstruction% readingRoot) r))
  let hT := D.branch_isTree b
  exact ⟨planeChoices W H hz.1.2 hz.2 hT ht D.near_inside D.far_outside,
    assembly_recovers_reading W H hz.1.2 hz.2 hT ht D.near_inside D.far_outside⟩

section AssembledGeometry

variable {k : ℕ} (S : ColonyRoutes) (dir : List ℕ → ℕ → Dir d) (cfg : List ℕ → PlaneColonyCode)
    (valid : ∀ v ∈ S.vertices, (cfg v).Valid k (S.inventory v) (dir v) (S.entrance v))
    (tag : S.vertices ≃ C.inside) {z : MarkedSample d}
    (hz : z ∈ (S.decorated dir cfg valid).event)

local notation "cᵣ" => S.decorated dir cfg valid
local notation "Aᵣ" => S.allocation dir cfg valid

private abbrev assembledNamedReading : Reading C d :=
  ⟨cᵣ, fun u ↦ tag ((Aᵣ).symm u).1⟩

private abbrev assembledParticle (x : S.LocalParticle cfg) : Particle z.1.1 :=
  (density% prefixParticle) hz (Aᵣ x)

private abbrev localRoot (v : S.vertices) : S.LocalParticle cfg :=
  ⟨v, ⟨[], (valid v.val v.property).root_mem⟩⟩

include hz in
private theorem assembled_actual_step (x : S.LocalParticle cfg) {j : ℕ}
    (hj : j < ((cfg x.1.val).2 x.2).2.length) :
    z.1.2 (S.address cfg x ++ [j]) =
      match ((cfg x.1.val).2 x.2).2[j]? with
      | some (some i) => dir x.1.val i
      | _ => (0, decide (Even x.2.val.length)) := by
  have hs := (reconstruction% assembled_step_of_child) S dir cfg valid (x := x) hj
  exact (((cᵣ).mem_event z).mp hz).2.1 ⟨_, hs⟩ |>.trans
    ((reconstruction% assembledChildStep) S dir cfg valid hs)

private abbrev localParent (v : S.vertices) (u : (cfg v.val).1) (hu : u.val ≠ []) :
    S.LocalParticle cfg :=
  ⟨v, ⟨u.val.dropLast, (valid v.val v.property).parent_mem u hu⟩⟩

private theorem localParent_address (v : S.vertices) (u : (cfg v.val).1) (hu : u.val ≠ []) :
    S.address cfg (localParent S dir cfg valid v u hu) ++ [u.val.getLast hu] =
      S.address cfg ⟨v, u⟩ := by
  change (_ ++ u.val.dropLast) ++ [u.val.getLast hu] = _ ++ u.val
  rw [List.append_assoc, List.dropLast_append_getLast hu]

include hz in
private theorem localParent_step (v : S.vertices) (u : (cfg v.val).1) (hu : u.val ≠ []) :
    z.1.2 (S.address cfg ⟨v, u⟩) = (0, decide (Even u.val.dropLast.length)) := by
  let x := localParent S dir cfg valid v u hu
  let j := u.val.getLast hu
  have hget := ((valid v.val v.property).internal_children x.2 j).mp
    ((List.dropLast_append_getLast hu).symm ▸ u.property)
  have hj := (List.getElem?_eq_some_iff.mp hget).choose
  have hstep := assembled_actual_step S dir cfg valid hz x hj
  rw [hget, localParent_address S dir cfg valid v u hu] at hstep
  exact hstep

include hz in
private theorem odd_assembled_bud (hk : k = (exists_bud_offspring_count p).choose)
    (v : S.vertices) (u : (cfg v.val).1) (hu : Odd u.val.length) :
    rawBud p z (S.address cfg ⟨v, u⟩) := by
  let x : S.LocalParticle cfg := ⟨v, u⟩
  have hn : u.val ≠ [] := fun he ↦ by simp [he] at hu
  have hb := (valid v.val v.property).bud_test u hu
  have hv := ((cᵣ).mem_event z).mp hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (assembly% entry) cfg v.val ++ u.val ≠ []
    simp [hn]
  · change z.2.1 (S.address cfg x) = true
    exact (hv.2.2 (Aᵣ x)).trans (((assembly% coin_address) S dir cfg valid x).trans hb.1)
  · change kestenDegree z.1.1 (S.address cfg x) = _
    exact (hv.1.2 _ (Aᵣ x).property).trans
      ((S.degree_address dir cfg valid x).trans (hb.2.1.trans hk))
  · intro a ha hadj
    rcases hadj with ⟨j, hchild⟩ | ⟨j, hparent⟩
    · have hl : j < ((cfg v.val).2 u).2.length := by
        have hd := (hv.1.2 _ (Aᵣ x).property).trans (S.degree_address dir cfg valid x)
        exact hd ▸ ((child_mem_ordinaryTree ..).mp (hchild ▸ ha)).2
      have hget := (List.getElem?_eq_getElem hl).trans
        (congrArg some (hb.2.2 _ (List.get_mem _ ⟨j, hl⟩)))
      have hstep := assembled_actual_step S dir cfg valid hz x hl
      rw [hget, decide_eq_false (Nat.not_even_iff_odd.mpr hu)] at hstep
      rw [hchild, position_child, hstep, dirVec_eq_neg_unit, sub_eq_add_neg]
    · let y := localParent S dir cfg valid v u hn
      have hp := localParent_address S dir cfg valid v u hn
      have hpe : a = S.address cfg y :=
        (List.append_singleton_inj.mp (hparent.symm.trans hp.symm)).1
      have heven : Even u.val.dropLast.length := by
        rw [← List.dropLast_append_getLast hn, List.length_append, List.length_singleton,
          Nat.odd_add_one] at hu
        exact Nat.not_odd_iff_even.mp hu
      have hstep := localParent_step S dir cfg valid hz v u hn
      rw [decide_eq_true heven] at hstep
      have hposition := position_child 0 z.1.2 (S.address cfg y) (u.val.getLast hn)
      rw [hp, hstep, dirVec_eq_unit] at hposition
      rw [hpe, hposition, add_sub_cancel_right]

include tag hz in
private theorem assembled_bud_iff (hk : k = (exists_bud_offspring_count p).choose)
    (hEntrance : ∀ v j, v ++ [j] ∈ S.vertices →
      dir (v ++ [j]) (S.entrance (v ++ [j])) = ((dir v j).1, !(dir v j).2))
    (v : S.vertices) (u : (cfg v.val).1) :
    rawBud p z (S.address cfg ⟨v, u⟩) ↔ Odd u.val.length := by
  refine ⟨?_, odd_assembled_bud S dir cfg valid hz hk v u⟩
  intro hb
  by_contra hn
  by_cases hnil : u.val = []
  · have hu : u = (localRoot S dir cfg valid v).2 := Subtype.ext hnil
    subst u
    exact ((reconstruction% assembledRoot_core) S dir cfg valid tag hk hEntrance v).2
      (((density% prefixBud_iff) p hz _).mpr hb)
  · let y := localParent S dir cfg valid v u hnil
    have hy : Odd y.2.val.length := by
      rw [← List.dropLast_append_getLast hnil, List.length_append, List.length_singleton,
        Nat.odd_add_one, not_not] at hn
      exact hn
    have hb' := odd_assembled_bud S dir cfg valid hz hk v y.2 hy
    let x := assembledParticle S dir cfg valid hz ⟨v, u⟩
    let x' := assembledParticle S dir cfg valid hz y
    have hAdj : ParticleAdj x' x := Or.inl ⟨_, (localParent_address S dir cfg valid v u hnil).symm⟩
    exact adjacent_not_both_buds 0 z.1 (marking p z) hAdj
      ((rawBud_iff p z _ x'.property).mp hb') ((rawBud_iff p z _ x.property).mp hb)

include dir valid in
private theorem assembly_decode (x : S.LocalParticle cfg) :
    (S.address cfg x).foldl ((assembly% advance) cfg) ([], []) = (x.1.val, x.2.val) := by
  rw [ColonyRoutes.address, List.foldl_append, (assembly% scan_entry) S dir cfg valid _ x.1.property,
    (assembly% scan_inside) S dir cfg valid x.1.property _ x.2.property]

include tag hz in
private theorem assembled_cross_cores (hk : k = (exists_bud_offspring_count p).choose)
    (hEntrance : ∀ v j, v ++ [j] ∈ S.vertices →
      dir (v ++ [j]) (S.entrance (v ++ [j])) = ((dir v j).1, !(dir v j).2))
    {x y : S.LocalParticle cfg} {j : ℕ} (he : S.address cfg y = S.address cfg x ++ [j])
    (hne : x.1 ≠ y.1) :
    ¬rawBud p z (S.address cfg x) ∧ ¬rawBud p z (S.address cfg y) := by
  have hh := congrArg (fun w : List ℕ ↦ w.foldl ((assembly% advance) cfg) ([], [])) he
  rw [assembly_decode S dir cfg valid, List.foldl_append, assembly_decode S dir cfg valid] at hh
  change (y.1.val, y.2.val) = (if h : x.2.val ∈ (cfg x.1.val).1 then
    match ((cfg x.1.val).2 ⟨x.2.val, h⟩).2[j]? with
    | some none => (x.1.val, x.2.val ++ [j])
    | some (some i) => (x.1.val ++ [i], [])
    | none => (x.1.val, x.2.val)
    else (x.1.val, x.2.val)) at hh
  rw [dite_eq_left x.2.property] at hh
  cases hget : ((cfg x.1.val).2 x.2).2[j]? with
  | none =>
    rw [hget] at hh
    exact (hne (Subtype.ext (congrArg Prod.fst hh).symm)).elim
  | some l =>
    cases l with
    | none =>
      rw [hget] at hh
      exact (hne (Subtype.ext (congrArg Prod.fst hh).symm)).elim
    | some i =>
      rw [hget] at hh
      refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      · have hodd := (assembled_bud_iff S dir cfg valid tag hz hk hEntrance x.1 x.2).mp hb
        obtain ⟨hj, hl⟩ := List.getElem?_eq_some_iff.mp hget
        have hn := ((valid x.1.val x.1.property).bud_test x.2 hodd).2.2 _
          (List.get_mem _ ⟨j, hj⟩)
        exact Option.some_ne_none i (hl.symm.trans hn)
      · have hodd := (assembled_bud_iff S dir cfg valid tag hz hk hEntrance y.1 y.2).mp hb
        have hn : y.2.val = [] := congrArg Prod.snd hh
        simp [hn] at hodd

include hz in
private theorem assembled_colony_of_localRoot (hk : k = (exists_bud_offspring_count p).choose)
    (v : S.vertices) (u : (cfg v.val).1) :
    particleClass p z (assembledParticle S dir cfg valid hz ⟨v, u⟩) =
      particleClass p z (assembledParticle S dir cfg valid hz (localRoot S dir cfg valid v)) := by
  obtain ⟨w, hw⟩ := u
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w j ih =>
    let u : (cfg v.val).1 := ⟨w ++ [j], hw⟩
    have hn : u.val ≠ [] := by simp [u]
    let x := localParent S dir cfg valid v u hn
    let y : S.LocalParticle cfg := ⟨v, u⟩
    have haddr := localParent_address S dir cfg valid v u hn
    have hcontract :
        IsBud 0 z.1 (marking p z) (assembledParticle S dir cfg valid hz x) ∨
          IsBud 0 z.1 (marking p z) (assembledParticle S dir cfg valid hz y) := by
      by_cases h : Odd w.length
      · exact Or.inl ((rawBud_iff p z _ (assembledParticle S dir cfg valid hz x).property).mp
          (odd_assembled_bud S dir cfg valid hz hk v x.2 (by simpa [x, localParent, u] using h)))
      · exact Or.inr ((rawBud_iff p z _ (assembledParticle S dir cfg valid hz y).property).mp
          (odd_assembled_bud S dir cfg valid hz hk v u (by simpa [u, Nat.odd_add_one] using h)))
    have hx : x.2.val = w := List.dropLast_concat
    have he : x = ⟨v, ⟨w, hx ▸ x.2.property⟩⟩ :=
      congrArg (Sigma.mk v) (Subtype.ext hx)
    exact (Quot.sound (show ContractedEdge 0 z.1 (marking p z)
      (assembledParticle S dir cfg valid hz y) (assembledParticle S dir cfg valid hz x) from
        ⟨Or.inr ⟨_, haddr.symm⟩, hcontract.symm⟩)).trans
      (he.symm ▸ ih (show w ∈ (cfg v.val).1 from hx ▸ x.2.property))

omit [NeZero d] in
private theorem prefix_near_address {t : PlaneCutPrefix} (u : t.parents)
    (h : addressAdj u.val t.exitWord) : u.val = t.exitWord.dropLast := by
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi, List.dropLast_concat]
  · exact (((t.rootSide u.val).mp u.property).2 ⟨[i], hi.symm⟩).elim

variable (hk : k = (exists_bud_offspring_count p).choose)
    (hEntrance : ∀ v j, v ++ [j] ∈ S.vertices →
      dir (v ++ [j]) (S.entrance (v ++ [j])) = ((dir v j).1, !(dir v j).2))
    (hfar : ¬rawBud p z (S.decorated dir cfg valid).tree.exitWord)

private def prefixOwner : MarkedColony p z → Option S.vertices := by
  let label (x : Particle z.1.1) : Option S.vertices :=
    if hx : x.val ∈ (cᵣ).tree.parents then some ((Aᵣ).symm ⟨x.val, hx⟩).1 else none
  refine Quot.lift label ?_
  intro x y h
  have separate (u v : Particle z.1.1) (hu : u.val ∈ (cᵣ).tree.parents)
      (hv : v.val ∉ (cᵣ).tree.parents) (ha : ParticleAdj u v)
      (hb : IsBud 0 z.1 (marking p z) u ∨ IsBud 0 z.1 (marking p z) v) : False := by
    have hactual := ((cᵣ).mem_event z).mp hz
    have ho := ((density% prefix_neighbour) hactual.1 ⟨u.val, hu⟩ ha).mp v.property
    have hv' := ho.resolve_left hv
    have hu' := prefix_near_address (t := (cᵣ).tree) ⟨u.val, hu⟩ (hv' ▸ ha)
    rcases hb with hb | hb
    · exact (reconstruction% assembledNear_core) S dir cfg valid tag hk hEntrance hz
        (hu' ▸ (rawBud_iff p z _ u.property).mpr hb)
    · exact hfar (hv' ▸ (rawBud_iff p z _ v.property).mpr hb)
  by_cases hx : x.val ∈ (cᵣ).tree.parents <;> by_cases hy : y.val ∈ (cᵣ).tree.parents
  · simp only [label, dite_eq_left hx, dite_eq_left hy]
    apply congrArg some
    let u := (Aᵣ).symm ⟨x.val, hx⟩
    let v := (Aᵣ).symm ⟨y.val, hy⟩
    change u.1 = v.1
    by_contra hn
    have hu : S.address cfg u = x.val := congrArg Subtype.val ((Aᵣ).apply_symm_apply ⟨_, hx⟩)
    have hv : S.address cfg v = y.val := congrArg Subtype.val ((Aᵣ).apply_symm_apply ⟨_, hy⟩)
    have hbud := h.2.imp (fun hh ↦ (rawBud_iff p z _ x.property).mpr hh)
      (fun hh ↦ (rawBud_iff p z _ y.property).mpr hh)
    have ha : addressAdj (S.address cfg u) (S.address cfg v) := by rw [hu, hv]; exact h.1
    rcases ha with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨h₁, h₂⟩ := assembled_cross_cores S dir cfg valid tag hz hk hEntrance hj hn
      rw [hu] at h₁
      rw [hv] at h₂
      exact hbud.elim h₁ h₂
    · obtain ⟨h₂, h₁⟩ := assembled_cross_cores S dir cfg valid tag hz hk hEntrance hj (Ne.symm hn)
      rw [hu] at h₁
      rw [hv] at h₂
      exact hbud.elim h₁ h₂
  · exact (separate x y hx hy h.1 h.2).elim
  · exact (separate y x hy hx h.1.symm h.2.symm).elim
  · simp only [label, dite_eq_right hx, dite_eq_right hy]

private theorem prefixOwner_particle (x : Particle z.1.1) :
    prefixOwner S dir cfg valid tag hz hk hEntrance hfar (particleClass p z x) =
      if hx : x.val ∈ (cᵣ).tree.parents then some ((Aᵣ).symm ⟨x.val, hx⟩).1 else none :=
  rfl

private abbrev assembledColony (v : S.vertices) : MarkedColony p z :=
  particleClass p z (assembledParticle S dir cfg valid hz (localRoot S dir cfg valid v))

private theorem prefixOwner_colony (v : S.vertices) :
    prefixOwner S dir cfg valid tag hz hk hEntrance hfar (assembledColony S dir cfg valid hz v) =
      some v := by
  let x := localRoot S dir cfg valid v
  have hx : S.address cfg x ∈ (cᵣ).tree.parents := (Aᵣ x).property
  rw [prefixOwner_particle]
  change (if h : S.address cfg x ∈ (cᵣ).tree.parents then
    some ((Aᵣ).symm ⟨S.address cfg x, h⟩).1 else none) = _
  rw [dite_eq_left hx]
  exact congrArg (fun y : S.LocalParticle cfg ↦ some y.1) ((Aᵣ).symm_apply_apply x)

include tag hk hEntrance hfar in
private theorem assembled_colony_injective :
    Function.Injective (assembledColony (p := p) S dir cfg valid hz) := by
  intro u v h
  have he := congrArg (prefixOwner S dir cfg valid tag hz hk hEntrance hfar) h
  rw [prefixOwner_colony, prefixOwner_colony] at he
  exact Option.some.inj he

include hk in
private theorem assembled_class_of_row (u : (cᵣ).tree.parents) :
    particleClass p z ((density% prefixParticle) hz u) =
      assembledColony S dir cfg valid hz ((Aᵣ).symm u).1 := by
  obtain ⟨⟨v, w⟩, rfl⟩ := (Aᵣ).surjective u
  rw [Equiv.symm_apply_apply]
  exact assembled_colony_of_localRoot S dir cfg valid hz hk v w

include tag hk hEntrance hfar in
private theorem assembled_class_inside (x : Particle z.1.1) (v : S.vertices) :
    particleClass p z x = assembledColony S dir cfg valid hz v ↔
      ∃ u : (cᵣ).tree.parents, u.val = x.val ∧ ((Aᵣ).symm u).1 = v := by
  constructor
  · intro h
    have he := congrArg (prefixOwner S dir cfg valid tag hz hk hEntrance hfar) h
    rw [prefixOwner_particle, prefixOwner_colony] at he
    split at he
    · exact ⟨⟨x.val, by assumption⟩, rfl, Option.some.inj he⟩
    · contradiction
  · rintro ⟨u, hu, hv⟩
    have hx : x = (density% prefixParticle) hz u := Subtype.ext hu.symm
    rw [hx, assembled_class_of_row S dir cfg valid hz hk, hv]

include tag hk hEntrance hz in
private theorem assembled_slot_position (v : S.vertices) (t : (cfg v.val).Slot)
    {i : ℕ} (ht : (cfg v.val).slotLabel t = some i) :
    position 0 z.1.2 (S.address cfg ⟨v, t.1⟩ ++ [t.2.val]) =
      position 0 z.1.2 (S.address cfg (localRoot S dir cfg valid v)) + dirVec (dir v.val i) := by
  let x : S.LocalParticle cfg := ⟨v, t.1⟩
  have hb : ¬rawBud p z (S.address cfg x) := by
    intro hb
    have h := ((valid v.val v.property).bud_test t.1
      ((assembled_bud_iff S dir cfg valid tag hz hk hEntrance v t.1).mp hb)).2.2 _
      (List.get_mem _ t.2)
    exact Option.some_ne_none i (ht.symm.trans h)
  have hx := colonySite_core 0 z.1 (marking p z)
    (fun hh ↦ hb ((rawBud_iff p z _ (assembledParticle S dir cfg valid hz x).property).mpr hh))
  have hroot := colonySite_core 0 z.1 (marking p z)
    (u := assembledParticle S dir cfg valid hz (localRoot S dir cfg valid v))
    (fun hh ↦ Nat.not_odd_zero ((assembled_bud_iff S dir cfg valid tag hz hk hEntrance v
      (localRoot S dir cfg valid v).2).mp
      ((rawBud_iff p z _ (assembledParticle S dir cfg valid hz (localRoot S dir cfg valid v)).property).mpr hh)))
  have hpos : position 0 z.1.2 (S.address cfg x) =
      position 0 z.1.2 (S.address cfg (localRoot S dir cfg valid v)) := by
    change colonySite 0 z.1 (marking p z) (particleClass p z (assembledParticle S dir cfg valid hz x)) =
      position 0 z.1.2 (S.address cfg x) at hx
    change colonySite 0 z.1 (marking p z) (assembledColony S dir cfg valid hz v) =
      position 0 z.1.2 (S.address cfg (localRoot S dir cfg valid v)) at hroot
    rw [← hx, ← hroot, assembled_colony_of_localRoot S dir cfg valid hz hk]
  have hget := (List.getElem?_eq_getElem t.2.isLt).trans (congrArg some ht)
  have hstep := assembled_actual_step S dir cfg valid hz x t.2.isLt
  rw [hget] at hstep
  rw [position_child]
  exact congrArg₂ (fun a b ↦ a + dirVec b) hpos hstep

include tag hz hk hEntrance in
private theorem assembled_sites (s : S.vertices → Site d)
    (hs₀ : s ⟨[], S.root⟩ = 0)
    (hs : ∀ v i (hj : v ++ [i] ∈ S.vertices),
      s ⟨v, S.parent v i hj⟩ + dirVec (dir v i) = s ⟨v ++ [i], hj⟩)
    (v : S.vertices) :
    position 0 z.1.2 (S.address cfg (localRoot S dir cfg valid v)) = s v := by
  obtain ⟨w, hw⟩ := v
  induction w using List.reverseRecOn with
  | nil =>
    change position 0 z.1.2 ((assembly% entry) cfg [] ++ []) = _
    rw [(reconstruction% assemblyEntry_nil), List.append_nil, position_nil]
    exact hs₀.symm
  | append_singleton w i ih =>
    let v : S.vertices := ⟨w, S.parent w i hw⟩
    obtain ⟨t, ht, _⟩ := (valid w v.property).distinct_exits i
      ((S.children w v.property i).mpr (Or.inl hw))
    have he : S.address cfg (localRoot S dir cfg valid ⟨w ++ [i], hw⟩) =
        S.address cfg ⟨v, t.1⟩ ++ [t.2.val] := by
      change (assembly% entry) cfg (w ++ [i]) ++ [] =
        ((assembly% entry) cfg w ++ t.1.val) ++ [t.2.val]
      rw [List.append_nil, (assembly% entry_child), (assembly% block_at) S dir cfg valid v.property t ht,
        List.append_assoc]
    rw [he, assembled_slot_position S dir cfg valid tag hz hk hEntrance v t ht, ih v.property]
    exact hs w i hw

include tag hz hk hEntrance in
private theorem assembled_exit_position :
    position 0 z.1.2 (cᵣ).tree.exitWord =
      position 0 z.1.2 (S.address cfg (localRoot S dir cfg valid ⟨S.out_parent, S.out_mem⟩)) +
        dirVec (dir S.out_parent S.out_label) := by
  obtain ⟨t, ht, he⟩ := (reconstruction% assembledExit_slot) S dir cfg valid
  rw [he]
  exact assembled_slot_position S dir cfg valid tag hz hk hEntrance ⟨S.out_parent, S.out_mem⟩ t ht

omit [NeZero d] in
private theorem address_eq_of_prefix_of_code_le {u v : List ℕ} (hp : u <+: v)
    (hc : Encodable.encode v ≤ Encodable.encode u) : v = u := by
  obtain ⟨w, rfl⟩ := hp
  by_cases hw : w = []
  · simp [hw]
  · exact (((reconstruction% encode_proper_prefix) u hw).not_ge hc).elim

private theorem assembled_entry_prefix (x : S.LocalParticle cfg) :
    S.address cfg (localRoot S dir cfg valid x.1) <+: S.address cfg x := by
  change (assembly% entry) cfg x.1.val ++ [] <+: (assembly% entry) cfg x.1.val ++ x.2.val
  rw [List.append_nil]
  exact List.prefix_append ..

include hk hEntrance in
private theorem assembled_core_address (V : ReadingSeedView p (assembledNamedReading S dir cfg valid tag))
    (v : S.vertices) :
    (V.core (tag v)).val = S.address cfg (localRoot S dir cfg valid v) := by
  let a := tag v
  let u := V.core a
  let x := (Aᵣ).symm u
  have hleast := ((density% existsLeastCore) p _ a (V.hasCore a)).choose_spec
  have hcore : IsReadingCore p (assembledNamedReading S dir cfg valid tag) a
      (Aᵣ (localRoot S dir cfg valid v)) :=
    (reconstruction% assembledRoot_core) S dir cfg valid tag hk hEntrance v
  have hv : x.1 = v := tag.injective hleast.1.1
  have hu : S.address cfg x = u.val := congrArg Subtype.val ((Aᵣ).apply_symm_apply u)
  refine address_eq_of_prefix_of_code_le (u := S.address cfg (localRoot S dir cfg valid v))
    (v := u.val) ?_ (hleast.2 _ hcore)
  have h := assembled_entry_prefix S dir cfg valid x
  rw [hv] at h
  exact hu ▸ h

include tag hk hEntrance hfar in
private theorem assembled_selected_address (v : S.vertices) :
    selectedAddress z.1 (marking p z) (assembledColony S dir cfg valid hz v) =
      S.address cfg (localRoot S dir cfg valid v) := by
  let K := assembledColony (p := p) S dir cfg valid hz v
  let y := selectedParticle z.1 (marking p z) K
  obtain ⟨u, hu, hv⟩ := (assembled_class_inside S dir cfg valid tag hz hk hEntrance hfar y v).mp
    (selectedParticle_colony z.1 (marking p z) K)
  let x := (Aᵣ).symm u
  let x₀ := localRoot S dir cfg valid v
  let y₀ := assembledParticle S dir cfg valid hz x₀
  have hcore : IsCore 0 z.1 (marking p z) y₀ := fun hh ↦
    Nat.not_odd_zero ((assembled_bud_iff S dir cfg valid tag hz hk hEntrance v x₀.2).mp
      ((rawBud_iff p z _ y₀.property).mpr hh))
  change y.val = y₀.val
  apply address_eq_of_prefix_of_code_le _ (selectedAddress_min z.1 (marking p z) K y₀ hcore rfl)
  have haddr : S.address cfg x = y.val := (congrArg Subtype.val ((Aᵣ).apply_symm_apply u)).trans hu
  have h := assembled_entry_prefix S dir cfg valid x
  rw [hv, haddr] at h
  exact h

end AssembledGeometry

structure NamedPrefixGeometry (p : CriticalOffspring) (r : Reading C d)
    (z : MarkedSample d) (V : ReadingSeedView p r) where
  event : z ∈ r.1.event
  colony : C.inside ↪ MarkedColony p z
  owns : ∀ u : r.1.tree.parents, particleClass p z ((density% prefixParticle) event u) = colony (r.2 u)
  inside : ∀ x : Particle z.1.1, ∀ a, particleClass p z x = colony a → x.val ∈ r.1.tree.parents
  site : ∀ a, colonySite 0 z.1 (marking p z) (colony a) = (PublicData.slot d a.val).1
  core_address : ∀ a, selectedAddress z.1 (marking p z) (colony a) = (V.core a).val
  near : ∀ u : r.1.tree.parents, u.val = r.1.tree.exitWord.dropLast → (r.2 u).val = C.near
  near_core : ¬rawBud p z r.1.tree.exitWord.dropLast
  far_core : ¬rawBud p z r.1.tree.exitWord
  far_position : position 0 z.1.2 r.1.tree.exitWord = (PublicData.slot d C.far).1

private theorem NamedPrefixGeometry.name {r : Reading C d} {z : MarkedSample d}
    {V : ReadingSeedView p r} (P : NamedPrefixGeometry p r z V) (a : C.inside) :
    colonyName p z (P.colony a) = (r.1.record z).1.2.2 (V.core a) :=
  congrArg z.2.2.2.2 (P.core_address a)

private theorem named_direction_step (a : C.inside) (b : ℕ)
    (h : (lattice d).Adj (PublicData.slot d a.val).1 (PublicData.slot d b).1) :
    (PublicData.slot d a.val).1 + dirVec (namedIncidenceDirection (d := d) a (b + 1)) =
      (PublicData.slot d b).1 := by
  obtain ⟨i, h | h⟩ := h
  · have he : (PublicData.slot d a.val).1 + dirVec (i, true) = (PublicData.slot d b).1 :=
      by simpa only [dirVec_eq_unit] using h.symm
    rw [(reconstruction% named_direction_eq) a b (i, true) he]
    exact he
  · have he : (PublicData.slot d a.val).1 + dirVec (i, false) = (PublicData.slot d b).1 :=
      by rw [dirVec_eq_neg_unit, h, add_neg_cancel_right]
    rw [(reconstruction% named_direction_eq) a b (i, false) he]
    exact he

section NamedGeometry

variable {k : ℕ} (S : ColonyRoutes) (dir : List ℕ → ℕ → Dir d) (cfg : List ℕ → PlaneColonyCode)
    (valid : ∀ v ∈ S.vertices, (cfg v).Valid k (S.inventory v) (dir v) (S.entrance v))
    (tag : S.vertices ≃ C.inside) {z : MarkedSample d}
    (hz : z ∈ (S.decorated dir cfg valid).event)
    (hk : k = (exists_bud_offspring_count p).choose)
    (hEntrance : ∀ v j, v ++ [j] ∈ S.vertices →
      dir (v ++ [j]) (S.entrance (v ++ [j])) = ((dir v j).1, !(dir v j).2))
    (hfar : ¬rawBud p z (S.decorated dir cfg valid).tree.exitWord)

private abbrev tagSite (v : S.vertices) : Site d := (PublicData.slot d (tag v).val).1

private def assembled_namedGeometry
    (hroot : tagSite (d := d) S tag ⟨[], S.root⟩ = 0)
    (hstep : ∀ v i (hv : v ++ [i] ∈ S.vertices),
      tagSite (d := d) S tag ⟨v, S.parent v i hv⟩ + dirVec (dir v i) =
        tagSite (d := d) S tag ⟨v ++ [i], hv⟩)
    (hnear : (tag ⟨S.out_parent, S.out_mem⟩).val = C.near)
    (hout : tagSite (d := d) S tag ⟨S.out_parent, S.out_mem⟩ + dirVec (dir S.out_parent S.out_label) =
      (PublicData.slot d C.far).1)
    (V : ReadingSeedView p (assembledNamedReading S dir cfg valid tag)) :
    NamedPrefixGeometry p (assembledNamedReading S dir cfg valid tag) z V := by
  let A := S.allocation dir cfg valid
  let K := assembledColony (p := p) S dir cfg valid hz
  let col : C.inside ↪ MarkedColony p z :=
    ⟨K ∘ tag.symm, (assembled_colony_injective S dir cfg valid tag hz hk hEntrance hfar).comp tag.symm.injective⟩
  have hsites := assembled_sites S dir cfg valid tag hz hk hEntrance (tagSite S tag) hroot hstep
  refine ⟨hz, col, ?_, ?_, ?_, ?_, ?_,
    (reconstruction% assembledNear_core) S dir cfg valid tag hk hEntrance hz, hfar, ?_⟩
  · intro u
    change particleClass p z ((density% prefixParticle) hz u) = K (tag.symm (tag (A.symm u).1))
    rw [Equiv.symm_apply_apply]
    exact assembled_class_of_row S dir cfg valid hz hk u
  · intro x a hx
    obtain ⟨u, hu, _⟩ := (assembled_class_inside S dir cfg valid tag hz hk hEntrance hfar x
      (tag.symm a)).mp hx
    exact hu ▸ u.property
  · intro a
    obtain ⟨v, rfl⟩ := tag.surjective a
    change colonySite 0 z.1 (marking p z) (K (tag.symm (tag v))) = _
    rw [Equiv.symm_apply_apply]
    let x := localRoot S dir cfg valid v
    let y := assembledParticle S dir cfg valid hz x
    have hcore : IsCore 0 z.1 (marking p z) y := fun h ↦
      Nat.not_odd_zero ((assembled_bud_iff S dir cfg valid tag hz hk hEntrance v x.2).mp
        ((rawBud_iff p z _ y.property).mpr h))
    exact (colonySite_core 0 z.1 (marking p z) hcore).trans (hsites v)
  · intro a
    obtain ⟨v, rfl⟩ := tag.surjective a
    change selectedAddress z.1 (marking p z) (K (tag.symm (tag v))) = (V.core (tag v)).val
    rw [Equiv.symm_apply_apply, assembled_selected_address S dir cfg valid tag hz hk hEntrance hfar,
      assembled_core_address S dir cfg valid tag hk hEntrance]
  · intro u hu
    obtain ⟨t, _, ht⟩ := (reconstruction% assembledExit_slot) S dir cfg valid
    let x : S.LocalParticle cfg := ⟨⟨S.out_parent, S.out_mem⟩, t.1⟩
    have he : u = A x := Subtype.ext (hu.trans (by rw [ht, List.dropLast_concat]; rfl))
    change (tag (A.symm u).1).val = _
    rw [he, Equiv.symm_apply_apply]
    exact hnear
  · rw [assembled_exit_position S dir cfg valid tag hz hk hEntrance, hsites]
    exact hout

end NamedGeometry

namespace PhysicalGluingSource

variable {F : Finset ℕ} {e f : ℕ} {W : BudWeights p d} {A B : Finset ℕ}
    (X : PhysicalGluingSource W A B C F e f) (he : e ∈ B) (hf : f ∈ B) (hF : Disjoint F B)

private def supported_geometry (i : (X.reconstructionDiagrams he hf hF).index)
    (q : (X.reconstructionDiagrams he hf hF).SupportedReading i)
    (z : MarkedSample d) (V : ReadingSeedView p q.val.2)
    (hz : z ∈ q.val.2.1.event) (hfar : ¬rawBud p z q.val.2.1.tree.exitWord)
    (hroot : (PublicData.slot d i.val.1.val).1 = 0) : NamedPrefixGeometry p q.val.2 z V := by
  let D := X.diagram he hf hF i
  let M := D.completion q.val.1
  let hT := D.branch_isTree q.val.1
  let o := i.val.1
  have hEntrance := (reconstruction% completion_entrance_direction) D rfl q.val.1
    ((reconstruction% PhysicalGluingSource.branch_latticeAdj) X he hf q.val.1)
  have h₀ : (PublicData.slot d (M.tag ⟨[], M.routes.root⟩).val).1 = 0 :=
    (congrArg (fun v : C.inside ↦ (PublicData.slot d v.val).1) M.root_tag).trans hroot
  have hstep (v : List ℕ) (j : ℕ) (hj : v ++ [j] ∈ M.routes.vertices) :
      (PublicData.slot d (M.tag ⟨v, M.routes.parent v j hj⟩).val).1 +
        dirVec (M.dir v j) = (PublicData.slot d (M.tag ⟨v ++ [j], hj⟩).val).1 := by
    let a := M.tag ⟨v, M.routes.parent v j hj⟩
    let b := M.tag ⟨v ++ [j], hj⟩
    have ha : (gluing% slotRoute) hT o a = v :=
      (gluing% route_slotAtRoute) hT o ⟨v, M.routes.parent v j hj⟩
    have hb : (gluing% slotRoute) hT o b = v ++ [j] :=
      (gluing% route_slotAtRoute) hT o ⟨v ++ [j], hj⟩
    have heq := hb.trans (congrArg (· ++ [j]) ha.symm)
    have hj' : j = b.val + 1 := ((gluing% slotRoute_child) hT o).mp heq |>.2.2
    have hab := ((gluing% slotRoute_adj_iff) hT o).mpr (Or.inl (hj' ▸ heq))
    have hgeo := (reconstruction% PhysicalGluingSource.branch_latticeAdj) X he hf q.val.1 a b hab
    change (PublicData.slot d a.val).1 + dirVec (namedIncidenceDirection a j) = _
    exact (congrArg (fun l ↦ (PublicData.slot d a.val).1 +
      dirVec (namedIncidenceDirection a l)) hj').trans (named_direction_step a b.val hgeo)
  let a := M.tag ⟨M.routes.out_parent, M.routes.out_mem⟩
  have hnear : a = (⟨C.near, D.near_inside⟩ : C.inside) :=
    (gluing% slotAtRoute_route) hT o _
  have hout : (PublicData.slot d a.val).1 + dirVec (M.dir M.routes.out_parent M.routes.out_label) =
      (PublicData.slot d C.far).1 := by
    have hgeo := (gluing% bond_sites_adj) X.names X.selected_cut.1.2.2.2.2.2.1
    change (PublicData.slot d a.val).1 + dirVec (namedIncidenceDirection a (C.far + 1)) = _
    rw [hnear]
    exact named_direction_step ⟨C.near, D.near_inside⟩ C.far hgeo
  let c := q.property.choose
  have hc' : M.routes.assemble M.dir M.tag c = q.val.2 := q.property.choose_spec
  revert V hz hfar
  rw [← hc']
  intro V hz hfar
  exact assembled_namedGeometry M.routes M.dir _ _ M.tag hz rfl hEntrance hfar h₀ hstep
    (congrArg Subtype.val hnear) hout V

end PhysicalGluingSource

structure ContinuationReplay (p : CriticalOffspring) (t t' : PlaneCutPrefix)
    (z z' : MarkedSample d) : Prop where
  tree : z.1.1 ∈ t.treeEvent
  tree' : z'.1.1 ∈ t'.treeEvent
  record : t.continuation z = t'.continuation z'
  direction : z.1.2 t.exitWord = z'.1.2 t'.exitWord
  exit_position : position 0 z.1.2 t.exitWord = position 0 z'.1.2 t'.exitWord
  near : ¬rawBud p z t.exitWord.dropLast
  near' : ¬rawBud p z' t'.exitWord.dropLast
  far : ¬rawBud p z t.exitWord
  far' : ¬rawBud p z' t'.exitWord

namespace ContinuationReplay

variable {t t' : PlaneCutPrefix} {z z' : MarkedSample d}
    (R : ContinuationReplay p t t' z z')

include R in
private theorem reverse : ContinuationReplay p t' t z' z :=
  ⟨R.tree', R.tree, R.record.symm, R.direction.symm, R.exit_position.symm, R.near', R.near, R.far', R.far⟩

include R in
private theorem mem (u : List ℕ) :
    t.exitWord ++ u ∈ kestenTree z.1.1 ↔ t'.exitWord ++ u ∈ kestenTree z'.1.1 := by
  rw [(reconstruction% continuation_mem) t R.tree u,
    (reconstruction% continuation_mem) t' R.tree' u, R.record]

include R in
private theorem bud (u : List ℕ) : rawBud p z (t.exitWord ++ u) ↔ rawBud p z' (t'.exitWord ++ u) :=
  continuation_rawBud_iff t t' p R.tree R.tree' R.record R.direction u

private theorem class_iff {u v : List ℕ}
    (hu : t.exitWord ++ u ∈ kestenTree z.1.1) (hv : t.exitWord ++ v ∈ kestenTree z.1.1) :
    particleClass p z ⟨t.exitWord ++ u, hu⟩ = particleClass p z ⟨t.exitWord ++ v, hv⟩ ↔
      particleClass p z' ⟨t'.exitWord ++ u, (R.mem u).mp hu⟩ =
        particleClass p z' ⟨t'.exitWord ++ v, (R.mem v).mp hv⟩ := by
  have h := continuation_sameClass_iff t t' p R.tree R.tree' R.record R.direction
    R.near R.far R.near' R.far' u v
  exact ⟨fun he ↦ by
    obtain ⟨_, _, he'⟩ := h.mp ⟨hu, hv, he⟩
    exact he', fun he ↦ by
    obtain ⟨_, _, he'⟩ := h.mpr ⟨(R.mem u).mp hu, (R.mem v).mp hv, he⟩
    exact he'⟩

include R in
private theorem suffix_position (u : List ℕ) :
    position 0 z.1.2 (t.exitWord ++ u) = position 0 z'.1.2 (t'.exitWord ++ u) := by
  rw [(reconstruction% continuation_position) t u, (reconstruction% continuation_position) t' u,
    R.exit_position, R.record]

private theorem suffix_of_same_colony (h : z.1.1 ∈ t.treeEvent)
    (hn : ¬rawBud p z t.exitWord.dropLast) (hf : ¬rawBud p z t.exitWord)
    {x y : Particle z.1.1} (he : particleClass p z x = particleClass p z y) :
    (t.exitWord <+: x.val) ↔ (t.exitWord <+: y.val) := by
  let w : Particle z.1.1 := ⟨t.exitWord.dropLast, (reconstruction% exit_parent_mem) t h⟩
  let v : Particle z.1.1 := ⟨t.exitWord, h.1 ▸ spine_mem_kestenTree _ _⟩
  let j := t.exitWord.getLast t.exit_nonempty
  have hv : v.val = w.val ++ [j] := (List.dropLast_append_getLast t.exit_nonempty).symm
  have hsep : particleClass p z w ≠ particleClass p z v := by
    intro he
    exact (((reconstruction% sameColony_child_iff) hv).mp he).elim
      (fun hh ↦ hn ((rawBud_iff p z _ w.property).mpr hh))
      (fun hh ↦ hf ((rawBud_iff p z _ v.property).mpr hh))
  exact (reconstruction% sameColony_below) hv hsep he

private theorem selected_suffix (u : List ℕ) (hu : t.exitWord ++ u ∈ kestenTree z.1.1) :
    let K := particleClass p z ⟨t.exitWord ++ u, hu⟩
    let K' := particleClass p z' ⟨t'.exitWord ++ u, (R.mem u).mp hu⟩
    ∃ w, selectedAddress z.1 (marking p z) K = t.exitWord ++ w ∧
      selectedAddress z'.1 (marking p z') K' = t'.exitWord ++ w := by
  intro K K'
  let x := selectedParticle z.1 (marking p z) K
  let x' := selectedParticle z'.1 (marking p z') K'
  have hx := selectedParticle_colony z.1 (marking p z) K
  have hx' := selectedParticle_colony z'.1 (marking p z') K'
  obtain ⟨w, hw⟩ := (suffix_of_same_colony R.tree R.near R.far hx).mpr (List.prefix_append ..)
  obtain ⟨w', hw'⟩ := (suffix_of_same_colony R.tree' R.near' R.far' hx').mpr (List.prefix_append ..)
  change t.exitWord ++ w = x.val at hw
  change t'.exitWord ++ w' = x'.val at hw'
  have hmem : t.exitWord ++ w ∈ kestenTree z.1.1 := hw.symm ▸ x.property
  have hmem' : t.exitWord ++ w' ∈ kestenTree z.1.1 := (R.mem w').mpr (hw'.symm ▸ x'.property)
  let y : Particle z.1.1 := ⟨t.exitWord ++ w', hmem'⟩
  let y' : Particle z'.1.1 := ⟨t'.exitWord ++ w, (R.mem w).mp hmem⟩
  have hyC : particleClass p z y = K := (R.class_iff hmem' hu).mpr
    ((congrArg (particleClass p z') (Subtype.ext hw')).trans hx')
  have hy'C : particleClass p z' y' = K' := (R.class_iff hmem hu).mp
    ((congrArg (particleClass p z) (Subtype.ext hw)).trans hx)
  have hy : IsCore 0 z.1 (marking p z) y := fun hb ↦
    selectedParticle_core z'.1 (marking p z') K'
      ((rawBud_iff p z' _ x'.property).mp
        (hw' ▸ (R.bud w').mp ((rawBud_iff p z _ hmem').mpr hb)))
  have hy' : IsCore 0 z'.1 (marking p z') y' := fun hb ↦
    selectedParticle_core z.1 (marking p z) K
      ((rawBud_iff p z _ x.property).mp
        (hw ▸ (R.bud w).mpr ((rawBud_iff p z' _ y'.property).mpr hb)))
  have hle := selectedAddress_min z.1 (marking p z) K y hy hyC
  have hle' := selectedAddress_min z'.1 (marking p z') K' y' hy' hy'C
  change Encodable.encode x.val ≤ Encodable.encode (t.exitWord ++ w') at hle
  change Encodable.encode x'.val ≤ Encodable.encode (t'.exitWord ++ w) at hle'
  rw [← hw] at hle
  rw [← hw'] at hle'
  have he := List.append_cancel_left (Encodable.encode_injective (le_antisymm hle
    ((continuationAddress_le_iff t'.exitWord t.exitWord w' w).mp hle')))
  exact ⟨w, hw.symm, hw'.symm.trans (congrArg (t'.exitWord ++ ·) he.symm)⟩

local macro "observation%" n:ident : term => do
  let decl := `BRW.Recurrence ++ n.getId.eraseMacroScopes
  let hidden := Lean.mkPrivateNameCore `BRW.RecurrenceMeasurableObservation decl
  return Lean.mkIdent (if ← Lean.Macro.hasDecl decl then decl else hidden)

private theorem colony_site_name (u : List ℕ) (hu : t.exitWord ++ u ∈ kestenTree z.1.1) :
    let K := particleClass p z ⟨t.exitWord ++ u, hu⟩
    let K' := particleClass p z' ⟨t'.exitWord ++ u, (R.mem u).mp hu⟩
    colonySite 0 z.1 (marking p z) K = colonySite 0 z'.1 (marking p z') K' ∧
      colonyName p z K = colonyName p z' K' := by
  intro K K'
  obtain ⟨w, hw, hw'⟩ := R.selected_suffix u hu
  constructor
  · rw [(observation% selectedSite) p z K, (observation% selectedSite) p z' K', hw, hw']
    exact R.suffix_position w
  · change z.2.2.2.2 (selectedAddress z.1 (marking p z) K) =
      z'.2.2.2.2 (selectedAddress z'.1 (marking p z') K')
    rw [hw, hw']
    exact congrArg (fun x : MarkedSample d ↦ x.2.2.2.2 w) R.record

end ContinuationReplay

section RecordedNames

variable {r r' : Reading C d} {z z' : MarkedSample d}
    {V : ReadingSeedView p r} {V' : ReadingSeedView p r'}
    (P : NamedPrefixGeometry p r z V) (P' : NamedPrefixGeometry p r' z' V')
    (R : ContinuationReplay p r.1.tree r'.1.tree z z')
    (hn : ∀ a, (r.1.record z).1.2.2 (V.core a) = (r'.1.record z').1.2.2 (V'.core a))

include P P' R hn in
private theorem names_subset (x : Site d) : namesAtSite p z x ⊆ namesAtSite p z' x := by
  rintro _ ⟨K, hx, rfl⟩
  induction K using Quot.inductionOn with
  | _ u =>
    by_cases hu : u.val ∈ r.1.tree.parents
    · let w : r.1.tree.parents := ⟨u.val, hu⟩
      have he : particleClass p z u = P.colony (r.2 w) := P.owns w
      change colonySite 0 z.1 (marking p z) (particleClass p z u) = x at hx
      rw [he, P.site] at hx
      refine ⟨P'.colony (r.2 w), (P'.site _).trans hx, ?_⟩
      change colonyName p z' (P'.colony (r.2 w)) = colonyName p z (particleClass p z u)
      rw [he, P.name, P'.name, hn]
    · have hp : r.1.tree.exitWord <+: u.val := by
        by_contra nh
        exact hu ((r.1.tree.rootSide_exact R.tree _).mpr ⟨u.property, nh⟩)
      obtain ⟨w, hw⟩ := hp
      have hmem : r.1.tree.exitWord ++ w ∈ kestenTree z.1.1 := hw.symm ▸ u.property
      have h := R.colony_site_name w hmem
      have he : (⟨r.1.tree.exitWord ++ w, hmem⟩ : Particle z.1.1) = u := Subtype.ext hw
      rw [he] at h
      exact ⟨particleClass p z' ⟨_, (R.mem w).mp hmem⟩, h.1.symm.trans hx, h.2.symm⟩

include P P' R hn in
private theorem names_replayed (x : Site d) : namesAtSite p z x = namesAtSite p z' x :=
  Set.Subset.antisymm (names_subset P P' R hn x)
    (names_subset P' P R.reverse (fun a ↦ (hn a).symm) x)

include P P' R hn in
private theorem ranked_name_replayed (x : Site d) (i : ℕ) :
    rankedName p z x i = rankedName p z' x i := by
  let rank (T : Set Name) : Unit ⊕ Name :=
    if h : T.Finite then
      if hi : i < h.toFinset.card then
        .inr (((h.toFinset.orderIsoOfFin rfl) ⟨i, hi⟩).val)
      else .inl ()
    else .inl ()
  exact congrArg rank (names_replayed P P' R hn x)

include P P' R hn in
private theorem replay_query {x : Particle z.1.1} {y : Particle z'.1.1}
    (hs : colonySite 0 z.1 (marking p z) (particleClass p z x) =
      colonySite 0 z'.1 (marking p z') (particleClass p z' y))
    (hname : colonyName p z (particleClass p z x) = colonyName p z' (particleClass p z' y))
    (a : ℕ) :
    endQuery p z x.val (PublicData.slot d a) ↔ endQuery p z' y.val (PublicData.slot d a) := by
  rw [endQuery_iff p z x _, endQuery_iff p z' y _, ← hs, ← hname, ranked_name_replayed P P' R hn]

include P P' R hn in
private theorem replay_row_query (x : r.1.tree.parents) (y : r'.1.tree.parents)
    (he : r.2 x = r'.2 y) (a : ℕ) :
    endQuery p z x.val (PublicData.slot d a) ↔ endQuery p z' y.val (PublicData.slot d a) := by
  apply replay_query P P' R hn (x := (density% prefixParticle) P.event x)
    (y := (density% prefixParticle) P'.event y)
  · rw [P.owns x, P'.owns y, P.site, P'.site, he]
  · rw [P.owns x, P'.owns y, P.name, P'.name, hn, he]

include P P' R hn in
private theorem replay_suffix_query (u : List ℕ)
    (hu : r.1.tree.exitWord ++ u ∈ kestenTree z.1.1) (a : ℕ) :
    endQuery p z (r.1.tree.exitWord ++ u) (PublicData.slot d a) ↔
      endQuery p z' (r'.1.tree.exitWord ++ u) (PublicData.slot d a) :=
  let h := R.colony_site_name u hu
  replay_query P P' R hn (x := ⟨_, hu⟩) (y := ⟨_, (R.mem u).mp hu⟩) h.1 h.2 a

include P P' R hn in
private theorem replay_readingEvent (hr : z ∈ readingEvent (p := p) C r) :
    z' ∈ readingEvent (p := p) C r' := by
  refine ⟨P'.event, ?_, ?_, ?_⟩
  · obtain ⟨_, h, _, _⟩ := step_parent (Finset.mem_insert_self _ _ : r.1.tree.exitWord ∈ r.1.tree.steps)
    obtain ⟨_, h', _, _⟩ := step_parent (Finset.mem_insert_self _ _ : r'.1.tree.exitWord ∈ r'.1.tree.steps)
    let x : r.1.tree.parents := ⟨_, h⟩
    let y : r'.1.tree.parents := ⟨_, h'⟩
    exact (replay_row_query P P' R hn x y (Subtype.ext ((P.near x rfl).trans
      (P'.near y rfl).symm)) C.near).mp hr.2.1
  · have he := replay_suffix_query P P' R hn []
      (by simpa only [List.append_nil] using R.tree.1 ▸ spine_mem_kestenTree z.1.1 r.1.tree.exitWord.length)
      C.far
    simp only [List.append_nil] at he
    exact he.mp hr.2.2.1
  · intro y
    let x := V.core (r'.2 y)
    have he : r.2 x = r'.2 y :=
      ((density% existsLeastCore) p r (r'.2 y) (V.hasCore (r'.2 y))).choose_spec.1.1
    exact (replay_row_query P P' R hn x y he (r'.2 y).val).mp (he ▸ hr.2.2.2 x)

omit [NeZero d] in
private theorem reading_bond_rows {a b : C.inside}
    (h : (slotGraph C (readingTree C r)).Adj a b) :
    ∃ x y : r.1.tree.parents, r.2 x = a ∧ r.2 y = b ∧ addressAdj x.val y.val := by
  obtain ⟨hne, h⟩ := h
  rcases le_total a.val b.val with hab | hab
  · simp only [slotBondLabel, min_eq_left hab, max_eq_right hab, readingTree,
      Finset.mem_filter, Nat.unpair_pair] at h
    obtain ⟨_, _, x, y, hadj, hx, hy⟩ := h
    exact ⟨x, y, Subtype.ext hx, Subtype.ext hy, hadj⟩
  · simp only [slotBondLabel, min_eq_right hab, max_eq_left hab, readingTree,
      Finset.mem_filter, Nat.unpair_pair] at h
    obtain ⟨_, _, x, y, hadj, hx, hy⟩ := h
    exact ⟨y, x, Subtype.ext hy, Subtype.ext hx, Or.symm hadj⟩

omit [NeZero d] in
private theorem suffix_of_outside {t : PlaneCutPrefix} {z : MarkedSample d}
    (h : z.1.1 ∈ t.treeEvent) {x : List ℕ} (hx : x ∈ kestenTree z.1.1) (hn : x ∉ t.parents) :
    t.exitWord <+: x := by
  by_contra hp
  exact hn ((t.rootSide_exact h x).mpr ⟨hx, hp⟩)

private theorem particle_query_unique {x : Particle z.1.1} {a b : ℕ}
    (ha : endQuery p z x.val (PublicData.slot d a))
    (hb : endQuery p z x.val (PublicData.slot d b)) : a = b :=
  (reconstruction% sameColony_sameSlot) ha hb
    (show particleClass p z x = particleClass p z x from rfl)

include P P' R hn in
private theorem replay_bond_forward {B : Finset ℕ}
    (ht : ∀ a b : C.inside, a.val ∉ slots B ∨ b.val ∉ slots B →
      (slotGraph C (readingTree C r)).Adj a b → (slotGraph C (readingTree C r')).Adj a b)
    (hr : z ∈ readingEvent (p := p) C r) (hr' : z' ∈ readingEvent (p := p) C r')
    {a b : ℕ} (hab : a ∉ slots B ∨ b ∉ slots B) :
    bond p z a b → bond p z' a b := by
  have mixed {i j : ℕ} (hne : i ≠ j) {x y : Particle z.1.1}
      (hx : x.val ∈ r.1.tree.parents) (hy : y.val ∉ r.1.tree.parents) (ha : ParticleAdj x y)
      (hi : endQuery p z x.val (PublicData.slot d i)) (hj : endQuery p z y.val (PublicData.slot d j)) :
      bond p z' i j := by
    let u : r.1.tree.parents := ⟨x.val, hx⟩
    have hcy := (((density% prefix_neighbour) R.tree u ha).mp y.property).resolve_left hy
    have hcx := prefix_near_address u (hcy ▸ ha)
    have hei : i = C.near := particle_query_unique (x := x)
      hi (hcx.symm ▸ hr.2.1)
    have hej : j = C.far := particle_query_unique (x := y)
      hj (hcy.symm ▸ hr.2.2.1)
    subst i j
    exact ⟨hne, _, _, (reconstruction% exit_parent_mem) r'.1.tree R.tree',
      R.tree'.1 ▸ spine_mem_kestenTree _ _, (reconstruction% exit_parent_step) r'.1.tree |>.symm,
      hr'.2.1, hr'.2.2.1⟩
  rintro ⟨hne, x, y, hx, hy, hxy, ha, hb⟩
  by_cases hp : x ∈ r.1.tree.parents <;> by_cases hq : y ∈ r.1.tree.parents
  · let u : r.1.tree.parents := ⟨x, hp⟩
    let v : r.1.tree.parents := ⟨y, hq⟩
    have hsa : (r.2 u).val = a := particle_query_unique (x := ⟨x, hx⟩) (hr.2.2.2 u) ha
    have hsb : (r.2 v).val = b := particle_query_unique (x := ⟨y, hy⟩) (hr.2.2.2 v) hb
    have hs : r.2 u ≠ r.2 v := fun he ↦ hne (hsa.symm.trans ((congrArg Subtype.val he).trans hsb))
    have ht' := ht (r.2 u) (r.2 v) (by simpa only [hsa, hsb] using hab)
      ((reconstruction% readingBond_intro) u v rfl rfl hs hxy)
    obtain ⟨u', v', hu', hv', hxy'⟩ := reading_bond_rows ht'
    exact ⟨hne, u'.val, v'.val, ((density% prefixParticle) P'.event u').property,
      ((density% prefixParticle) P'.event v').property, hxy',
      (congrArg Subtype.val hu' |>.trans hsa) ▸ hr'.2.2.2 u',
      (congrArg Subtype.val hv' |>.trans hsb) ▸ hr'.2.2.2 v'⟩
  · exact mixed hne (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hp hq hxy ha hb
  · exact (gluing% bond_symm) (mixed hne.symm (x := ⟨y, hy⟩) (y := ⟨x, hx⟩) hq hp (Or.symm hxy) hb ha)
  · obtain ⟨u, rfl⟩ := suffix_of_outside R.tree hx hp
    obtain ⟨v, rfl⟩ := suffix_of_outside R.tree hy hq
    have hxy' := (reconstruction% shifted_neighbour) r'.1.tree
      (((reconstruction% shifted_neighbour_iff) r.1.tree u v).mp hxy)
    exact ⟨hne, _, _, (R.mem u).mp hx, (R.mem v).mp hy, hxy',
      (replay_suffix_query P P' R hn u hx a).mp ha, (replay_suffix_query P P' R hn v hy b).mp hb⟩

end RecordedNames

namespace PhysicalGluingSource

variable {F : Finset ℕ} {e f : ℕ} {W : BudWeights p d} {A B : Finset ℕ}
    (X : PhysicalGluingSource W A B C F e f) (he : e ∈ B) (hf : f ∈ B) (hF : Disjoint F B)

local notation "Dᵣ" => X.reconstructionDiagrams he hf hF

private theorem supportedView_eq (i : (Dᵣ).index) (q : (Dᵣ).SupportedReading i) :
    (Dᵣ).supportedView i q = (reconstruction% readingSeedDecoder) q.val.2
      (X.supported_hasCore he hf hF i q.val.1 q.val.2 q.property) := by
  have h := X.supported_hasCore he hf hF i q.val.1 q.val.2 q.property
  exact Option.some.inj (((Dᵣ).view_eq_some i q).symm.trans (dite_eq_left h))

private theorem exterior_name (i : (Dᵣ).index) (q : (Dᵣ).SupportedReading i)
    (z : MarkedSample d) (a : C.inside) :
    ((Dᵣ).exteriorRecord i q z).1 a =
      (q.val.2.1.record z).1.2.2 (((Dᵣ).supportedView i q).core a) := by
  change (((Dᵣ).supportedView i q).decodedExterior (q.val.2.1.record z)).1 a = _
  rw [X.supportedView_eq he hf hF i q]
  rfl

private theorem root_site (i : (Dᵣ).index) (q : (Dᵣ).SupportedReading i)
    {z : MarkedSample d} (hr : z ∈ readingEvent (p := p) C q.val.2) :
    (PublicData.slot d i.val.1.val).1 = 0 := by
  have hroot : (reconstruction% readingRoot) q.val.2 = i.val.1 :=
    (reconstruction% inCompletion_root) (X.diagram he hf hF i) q.property
  let x := Colonies.root z.1.1
  have hs := ((endQuery_iff p z x _).mp (hr.2.2.2 ((density% rootAddress) q.val.2))).1
  change colonySite 0 z.1 (marking p z) (particleClass p z x) =
    (PublicData.slot d ((reconstruction% readingRoot) q.val.2).val).1 at hs
  rw [hroot] at hs
  exact hs.symm.trans ((colonySite_core 0 z.1 (marking p z) (root_isCore 0 z.1 (marking p z))).trans
    (position_nil 0 z.1.2))

private theorem switch_label_avoids {g : ℕ} (hg : g ∈ B) (a b : C.inside)
    (h : a.val ∉ slots B ∨ b.val ∉ slots B) : slotBondLabel a b ≠ g := by
  intro he
  have h₁ : (slotBondLabel a b).unpair.1 ∈ slots B :=
    Finset.mem_biUnion.mpr ⟨g, hg, by rw [he]; simp [endpoints]⟩
  have h₂ : (slotBondLabel a b).unpair.2 ∈ slots B :=
    Finset.mem_biUnion.mpr ⟨g, hg, by rw [he]; simp [endpoints]⟩
  rcases le_total a.val b.val with hab | hab
  · rw [slotBondLabel, min_eq_left hab, max_eq_right hab, Nat.unpair_pair] at h₁ h₂
    exact h.elim (fun ha ↦ ha h₁) (fun hb ↦ hb h₂)
  · rw [slotBondLabel, min_eq_right hab, max_eq_left hab, Nat.unpair_pair] at h₁ h₂
    exact h.elim (fun ha ↦ ha h₂) (fun hb ↦ hb h₁)

include he hf in
private theorem replay_adjacency (i : (Dᵣ).index) (q q' : (Dᵣ).SupportedReading i)
    (a b : C.inside) (h : a.val ∉ slots B ∨ b.val ∉ slots B) :
    (slotGraph C (readingTree C q.val.2)).Adj a b ↔ (slotGraph C (readingTree C q'.val.2)).Adj a b := by
  rw [(Dᵣ).supported_readingTree i q, (Dᵣ).supported_readingTree i q']
  have hq : (if q.val.1 then f else e) ∈ B := by cases q.val.1 <;> assumption
  have hq' : (if q'.val.1 then f else e) ∈ B := by cases q'.val.1 <;> assumption
  simp only [slotGraph, Finset.mem_insert, switch_label_avoids hq a b h,
    switch_label_avoids hq' a b h, false_or]

private theorem exterior_geometry (i : (Dᵣ).index) (q q' : (Dᵣ).SupportedReading i)
    {z z' : MarkedSample d} {s : Set (PublicData d)}
    (hz : z ∈ passingReading W A B s q.val.2) (hz' : z' ∈ (Dᵣ).compatible W i q')
    (hx : (Dᵣ).exteriorRecord i q z = (Dᵣ).exteriorRecord i q' z') :
    ∃ (_ : NamedPrefixGeometry p q.val.2 z ((Dᵣ).supportedView i q))
      (_ : NamedPrefixGeometry p q'.val.2 z' ((Dᵣ).supportedView i q'))
      (_ : ContinuationReplay p q.val.2.1.tree q'.val.2.1.tree z z'),
      ∀ a, (q.val.2.1.record z).1.2.2 (((Dᵣ).supportedView i q).core a) =
        (q'.val.2.1.record z').1.2.2 (((Dᵣ).supportedView i q').core a) := by
  have hroot := X.root_site he hf hF i q hz.2.2
  let P := X.supported_geometry he hf hF i q z ((Dᵣ).supportedView i q) hz.2.2.1
    ((reconstruction% passingReading_far_core) W hz) hroot
  let P' := X.supported_geometry he hf hF i q' z' ((Dᵣ).supportedView i q') hz'.1
    (X.replay_farEndpoint_core he hf hF i q q' hz hz' hx) hroot
  have ht := (X.exteriorRecord_continuation he hf hF i q z).symm.trans
    ((congrArg Prod.snd hx).trans (X.exteriorRecord_continuation he hf hF i q' z'))
  have hdir := (reconstruction% PhysicalGluingSource.supported_samples_exit_direction)
    X he hf hF i q q' hz.2.2.1 hz'.1
  refine ⟨P, P', ⟨((q.val.2.1.mem_event z).mp hz.2.2.1).1,
    ((q'.val.2.1.mem_event z').mp hz'.1).1, ht, hdir, P.far_position.trans P'.far_position.symm,
    P.near_core, P'.near_core, P.far_core, P'.far_core⟩, fun a ↦ ?_⟩
  exact (X.exterior_name he hf hF i q z a).symm.trans
    ((congrArg (fun v : NamedExterior C d ↦ v.1 a) hx).trans (X.exterior_name he hf hF i q' z' a))

/-- The continuation replay preserves the name table, the reading queries,
and every bond with at least one endpoint outside the switch slots. -/
theorem replay_names_and_bonds (i : (Dᵣ).index) (q q' : (Dᵣ).SupportedReading i)
    {z z' : MarkedSample d} {s : Set (PublicData d)}
    (hz : z ∈ passingReading W A B s q.val.2)
    (hz' : z' ∈ (Dᵣ).compatible W i q')
    (hx : (Dᵣ).exteriorRecord i q z = (Dᵣ).exteriorRecord i q' z') :
    (observe z W).1 = (observe z' W).1 ∧
      z' ∈ readingEvent (p := p) C q'.val.2 ∧
      ∀ a b, a ∉ slots B ∨ b ∉ slots B → (bond p z a b ↔ bond p z' a b) := by
  obtain ⟨P, P', R, hn⟩ := X.exterior_geometry he hf hF i q q' hz hz' hx
  have hreading := replay_readingEvent P P' R hn hz.2.2
  refine ⟨funext fun x ↦ funext (ranked_name_replayed P P' R hn x), hreading, fun a b hab ↦ ?_⟩
  exact ⟨replay_bond_forward P P' R hn
      (fun u v h ↦ (X.replay_adjacency he hf hF i q q' u v h).mp) hz.2.2 hreading hab,
    replay_bond_forward P' P R.reverse (fun u ↦ (hn u).symm)
      (fun u v h ↦ (X.replay_adjacency he hf hF i q q' u v h).mpr) hreading hz.2.2 hab⟩

end PhysicalGluingSource

section IncidenceOrder

variable {I J : Finset ℕ} (E : I ≃ J)
    (hE : ∀ a b : I, a.val < b.val ↔ (E a).val < (E b).val)

include hE in
omit [NeZero d] in
private theorem incidence_rank_eq (a : I) : I.sort.idxOf a.val = J.sort.idxOf (E a).val := by
  have hc : I.card = J.card := by simpa using Fintype.card_congr E
  let O : I ≃o J := OrderIso.ofRelIsoLT ⟨E, fun {x y} ↦ (hE x y).symm⟩
  let F := I.orderIsoOfFin rfl
  let G := J.orderIsoOfFin hc.symm
  have he : F.trans O = G := Subsingleton.elim _ _
  have h : F.symm a = G.symm (E a) := by
    apply G.injective
    rw [OrderIso.apply_symm_apply]
    have ht := congrArg (fun f : Fin I.card ≃o J ↦ f (F.symm a)) he
    change O (F (F.symm a)) = G (F.symm a) at ht
    rw [OrderIso.apply_symm_apply] at ht
    exact ht.symm
  simpa only [F, G, Finset.orderIsoOfFin_symm_apply] using congrArg Fin.val h

variable {z z' : MarkedSample d} {K : MarkedColony p z} {K' : MarkedColony p z'}

private theorem canonical_ranks_eq [Finite (Incidence 0 z.1 (marking p z) K)]
    [Finite (Incidence 0 z'.1 (marking p z') K')]
    (E : Incidence 0 z.1 (marking p z) K ≃ Incidence 0 z'.1 (marking p z') K')
    (horder : ∀ x y, Encodable.encode (incidenceKey z.1 (marking p z) x) <
      Encodable.encode (incidenceKey z.1 (marking p z) y) ↔
      Encodable.encode (incidenceKey z'.1 (marking p z') (E x)) <
        Encodable.encode (incidenceKey z'.1 (marking p z') (E y)))
    (x : Incidence 0 z.1 (marking p z) K) :
    ((canonicalLabels z.1 (marking p z) K).incidence.symm x).val =
      ((canonicalLabels z'.1 (marking p z') K').incidence.symm (E x)).val := by
  let k := keyEquiv z.1 (marking p z) K
  let k' := keyEquiv z'.1 (marking p z') K'
  let F := (k.symm.trans E).trans k'
  have hf (y) : F (k y) = k' (E y) := by simp [F]
  have hf' (a b) : a.val < b.val ↔ (F a).val < (F b).val := by
    obtain ⟨a, rfl⟩ := k.surjective a
    obtain ⟨b, rfl⟩ := k.surjective b
    rw [hf, hf]
    exact horder a b
  have h := incidence_rank_eq F hf' (k x)
  rw [hf] at h
  rw [(reconstruction% canonical_rank), (reconstruction% canonical_rank)]
  exact h

private abbrev colourSeeds (p : CriticalOffspring) (z : MarkedSample d) (K : MarkedColony p z) :
    Name × Name :=
  let w := selectedAddress z.1 (marking p z) K
  (z.2.2.1 w, z.2.2.2.1 w)

private theorem fixedAt_transport (W : BudWeights p d)
    (E : Incidence 0 z.1 (marking p z) K ≃ Incidence 0 z'.1 (marking p z') K')
    (horder : ∀ x y, Encodable.encode (incidenceKey z.1 (marking p z) x) <
      Encodable.encode (incidenceKey z.1 (marking p z) y) ↔
      Encodable.encode (incidenceKey z'.1 (marking p z') (E x)) <
        Encodable.encode (incidenceKey z'.1 (marking p z') (E y)))
    (hdir : ∀ i, i.direction 0 z.1 (marking p z) = (E i).direction 0 z'.1 (marking p z'))
    (hseeds : colourSeeds p z K = colourSeeds p z' K') (x : Incidence 0 z.1 (marking p z) K) :
    x ∈ fixedAt W z K ↔ E x ∈ fixedAt W z' K' := by
  by_cases hfin : Finite (Incidence 0 z.1 (marking p z) K)
  · let _ : Finite (Incidence 0 z.1 (marking p z) K) := hfin
    let _ : Finite (Incidence 0 z'.1 (marking p z') K') := Finite.of_injective E.symm E.symm.injective
    let L := canonicalLabels z.1 (marking p z) K
    let L' := canonicalLabels z'.1 (marking p z') K'
    have hlabels : L.labels = L'.labels := by
      change Finset.range (incidenceCodes z.1 (marking p z) K).card =
        Finset.range (incidenceCodes z'.1 (marking p z') K').card
      rw [incidenceCodes_card, incidenceCodes_card, Nat.card_congr E]
    have hrank (y) : (L.incidence.symm y).val = (L'.incidence.symm (E y)).val :=
      canonical_ranks_eq E horder y
    have hδ (i) (hi : i ∈ L'.labels) : L.direction i = L'.direction i := by
      have hi' : i ∈ L.labels := hlabels.symm ▸ hi
      let y := L.incidence ⟨i, hi'⟩
      have hh : E y = L'.incidence ⟨i, hi⟩ := by
        apply L'.incidence.symm.injective
        apply Subtype.ext
        rw [Equiv.symm_apply_apply, ← hrank y]
        exact congrArg Subtype.val (L.incidence.symm_apply_apply ⟨i, hi'⟩)
      simpa only [LabelledIncidences.direction, dite_eq_left hi, dite_eq_left hi', ← hh] using hdir y
    have hdraw := (density% ReadingSeedView.sampler_congr) W hlabels hδ (colourSeeds p z K)
    rw [hseeds] at hdraw
    unfold fixedAt
    rw [dite_eq_left hfin, dite_eq_left (inferInstance : Finite (Incidence 0 z'.1 (marking p z') K'))]
    change (L.incidence.symm x).val ∈
        (atomSampler (W.fixedSubsetLaw L.labels L.direction).toMeasure _ (colourSeeds p z K)).val ↔
      (L'.incidence.symm (E x)).val ∈
        (atomSampler (W.fixedSubsetLaw L'.labels L'.direction).toMeasure _ (colourSeeds p z' K')).val
    rw [hseeds, hdraw, hrank]
  · have hn : ¬Finite (Incidence 0 z'.1 (marking p z') K') :=
      fun h ↦ hfin (Finite.of_injective E E.injective)
    unfold fixedAt
    rw [dite_eq_right hfin, dite_eq_right hn]
    exact iff_of_false (fun h ↦ h) (fun h ↦ h)

end IncidenceOrder

private abbrev AddressPair := List ℕ × List ℕ

private def continuationEnds (t : PlaneCutPrefix) : Option AddressPair → AddressPair
  | none => (t.exitWord, t.exitWord.dropLast)
  | some (u, v) => (t.exitWord ++ u, t.exitWord ++ v)

omit [NeZero d] in
private theorem continuationEnds_injective (t : PlaneCutPrefix) : Function.Injective (continuationEnds t) := by
  have h (v : List ℕ) : t.exitWord.dropLast ≠ t.exitWord ++ v := by
    intro he
    have hn := congrArg List.length (List.dropLast_append_getLast t.exit_nonempty)
    simp only [List.length_append, List.length_singleton] at hn
    have hn' := congrArg List.length he
    simp only [List.length_append] at hn'
    omega
  intro a b he
  rcases a with _ | ⟨a, a'⟩ <;> rcases b with _ | ⟨b, b'⟩
  · rfl
  · exact (h b' (congrArg Prod.snd he)).elim
  · exact (h a' (congrArg Prod.snd he.symm)).elim
  · exact congrArg some (Prod.ext (List.append_cancel_left (congrArg Prod.fst he))
      (List.append_cancel_left (congrArg Prod.snd he)))

private theorem continuation_key_order (t t' : PlaneCutPrefix) (a b : Option AddressPair) :
    Encodable.encode (some (continuationEnds t a)) < Encodable.encode (some (continuationEnds t b)) ↔
      Encodable.encode (some (continuationEnds t' a)) < Encodable.encode (some (continuationEnds t' b)) := by
  rcases a with _ | ⟨a, a'⟩ <;> rcases b with _ | ⟨b, b'⟩
  · simp
  · exact iff_of_true (continuationEntrance_lt _ t.exit_nonempty b b')
      (continuationEntrance_lt _ t'.exit_nonempty b b')
  · exact iff_of_false (continuationEntrance_lt _ t.exit_nonempty a a').not_gt
      (continuationEntrance_lt _ t'.exit_nonempty a a').not_gt
  · exact continuationIncidence_lt_iff t.exitWord t'.exitWord a a' b b'

private theorem incidence_key_exists {z : MarkedSample d} {K : MarkedColony p z} {w v : List ℕ} :
    (∃ i : Incidence 0 z.1 (marking p z) K, incidenceKey z.1 (marking p z) i = some (w, v)) ↔
      ∃ (hw : w ∈ kestenTree z.1.1) (hv : v ∈ kestenTree z.1.1),
        addressAdj w v ∧ particleClass p z ⟨w, hw⟩ = K ∧ particleClass p z ⟨v, hv⟩ ≠ K := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | formalRoot => contradiction
    | edge x y hxy hx hy =>
      obtain rfl : x.val = w := congrArg Prod.fst (Option.some.inj hi)
      obtain rfl : y.val = v := congrArg Prod.snd (Option.some.inj hi)
      exact ⟨x.property, y.property, hxy, hx, hy⟩
  · rintro ⟨hw, hv, hxy, hx, hy⟩
    exact ⟨.edge ⟨w, hw⟩ ⟨v, hv⟩ hxy hx hy, rfl⟩

private theorem incidence_direction_position {z : MarkedSample d} {K : MarkedColony p z}
    (i : Incidence 0 z.1 (marking p z) K) {w v : List ℕ}
    (h : incidenceKey z.1 (marking p z) i = some (w, v)) :
    position 0 z.1.2 w + dirVec (i.direction 0 z.1 (marking p z)) = position 0 z.1.2 v := by
  cases i with
  | formalRoot => contradiction
  | edge x y hxy hx hy =>
    obtain rfl : x.val = w := congrArg Prod.fst (Option.some.inj h)
    obtain rfl : y.val = v := congrArg Prod.snd (Option.some.inj h)
    subst K
    have h₁ := colonySite_core 0 z.1 (marking p z)
      ((Incidence.edge x y hxy rfl hy).carrier_isCore 0 z.1 (marking p z))
    have h₂ := colonySite_core 0 z.1 (marking p z)
      ((Incidence.edge y x hxy.symm rfl hy.symm).carrier_isCore 0 z.1 (marking p z))
    exact (congrArg (· + dirVec ((Incidence.edge x y hxy rfl hy).direction 0 z.1 (marking p z))) h₁.symm).trans
      (((reconstruction% particleEdge_direction) hxy hy).trans h₂)

namespace ContinuationReplay

variable {t t' : PlaneCutPrefix} {z z' : MarkedSample d}
    (R : ContinuationReplay p t t' z z')
    (u : List ℕ) (hu : t.exitWord ++ u ∈ kestenTree z.1.1)

set_option quotPrecheck false in
local notation "K₀" => (particleClass p z ⟨t.exitWord ++ u, hu⟩)
set_option quotPrecheck false in
local notation "K₁" => (particleClass p z' ⟨t'.exitWord ++ u, (R.mem u).mp hu⟩)
set_option quotPrecheck false in
local notation "I₀" => (Incidence 0 z.1 (marking p z) K₀)
set_option quotPrecheck false in
local notation "I₁" => (Incidence 0 z'.1 (marking p z') K₁)

include R in
private theorem continuation_keys (i : I₀) :
    ∃ k, incidenceKey z.1 (marking p z) i = some (continuationEnds t k) := by
  cases i with
  | formalRoot h =>
    have hh := (suffix_of_same_colony R.tree R.near R.far h).mpr (List.prefix_append ..)
    have hl : t.exitWord.length ≤ 0 := hh.length_le
    exact (t.exit_nonempty (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl))).elim
  | edge x y hxy hx hy =>
    obtain ⟨w, hw⟩ := (suffix_of_same_colony R.tree R.near R.far hx).mpr (List.prefix_append ..)
    have ha : addressAdj (t.exitWord ++ w) y.val := hw.symm ▸ hxy
    rcases (reconstruction% continuation_neighbour) t ha with ⟨v, hv, _⟩ | ⟨hw', hv⟩
    · exact ⟨some (w, v), congrArg some (Prod.ext hw.symm hv)⟩
    · exact ⟨none, congrArg some (Prod.ext (hw.symm.trans (by rw [hw', List.append_nil]; rfl)) hv)⟩

private theorem transport_key (k : Option AddressPair)
    (h : ∃ i : I₀, incidenceKey z.1 (marking p z) i = some (continuationEnds t k)) :
    ∃ i : I₁, incidenceKey z'.1 (marking p z') i = some (continuationEnds t' k) := by
  rcases k with _ | ⟨a, b⟩
  · change ∃ i : I₁, incidenceKey z'.1 (marking p z') i = some (t'.exitWord, t'.exitWord.dropLast)
    obtain ⟨h₁, _, _, hc, _⟩ := (incidence_key_exists (w := t.exitWord) (v := t.exitWord.dropLast)).mp h
    have ha : t.exitWord ++ [] ∈ kestenTree z.1.1 := by simpa only [List.append_nil] using h₁
    have hh := (R.class_iff ha hu).mp (by simpa only [List.append_nil] using hc)
    let x : Particle z'.1.1 := ⟨t'.exitWord, by simpa only [List.append_nil] using (R.mem []).mp ha⟩
    let y : Particle z'.1.1 := ⟨t'.exitWord.dropLast, (reconstruction% exit_parent_mem) t' R.tree'⟩
    have he : particleClass p z' x = K₁ := by simpa only [List.append_nil] using hh
    have hsep : particleClass p z' y ≠ K₁ := by
      intro he'
      have hxy : x.val = y.val ++ [t'.exitWord.getLast t'.exit_nonempty] :=
        (List.dropLast_append_getLast t'.exit_nonempty).symm
      exact (((reconstruction% sameColony_child_iff) hxy).mp (he'.trans he.symm)).elim
        (fun hy ↦ R.near' ((rawBud_iff p z' _ y.property).mpr hy))
        (fun hx ↦ R.far' ((rawBud_iff p z' _ x.property).mpr hx))
    exact ⟨.edge x y ((reconstruction% exit_parent_step) t') he hsep, rfl⟩
  · change ∃ i : I₁, incidenceKey z'.1 (marking p z') i = some (t'.exitWord ++ a, t'.exitWord ++ b)
    obtain ⟨ha, hb, hxy, hxa, hyb⟩ :=
      (incidence_key_exists (w := t.exitWord ++ a) (v := t.exitWord ++ b)).mp h
    exact incidence_key_exists.mpr ⟨(R.mem a).mp ha, (R.mem b).mp hb,
      (reconstruction% shifted_neighbour) t' (((reconstruction% shifted_neighbour_iff) t a b).mp hxy),
      (R.class_iff ha hu).mp hxa, fun hh ↦ hyb ((R.class_iff hb hu).mpr hh)⟩

private theorem transport_key_iff (k : Option AddressPair) :
    (∃ i : I₀, incidenceKey z.1 (marking p z) i = some (continuationEnds t k)) ↔
      ∃ i : I₁, incidenceKey z'.1 (marking p z') i = some (continuationEnds t' k) :=
  ⟨R.transport_key u hu k, R.reverse.transport_key u ((R.mem u).mp hu) k⟩

private def incidenceEquiv : I₀ ≃ I₁ := by
  let f (i : I₀) := (R.transport_key u hu (R.continuation_keys u hu i).choose
    ⟨i, (R.continuation_keys u hu i).choose_spec⟩).choose
  have hf (i : I₀) := (R.transport_key u hu (R.continuation_keys u hu i).choose
    ⟨i, (R.continuation_keys u hu i).choose_spec⟩).choose_spec
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    apply incidenceKey_injective z.1 (marking p z)
    have he := ((hf i).symm.trans ((congrArg (incidenceKey z'.1 (marking p z')) hij).trans (hf j)))
    rw [(R.continuation_keys u hu i).choose_spec, (R.continuation_keys u hu j).choose_spec,
      continuationEnds_injective t' (Option.some.inj he)]
  · intro j
    obtain ⟨k, hk⟩ := R.reverse.continuation_keys u ((R.mem u).mp hu) j
    obtain ⟨i, hi⟩ := (R.transport_key_iff u hu k).mpr ⟨j, hk⟩
    have he := continuationEnds_injective t
      (Option.some.inj ((R.continuation_keys u hu i).choose_spec.symm.trans hi))
    exact ⟨i, incidenceKey_injective z'.1 (marking p z')
      ((hf i).trans ((congrArg (fun k ↦ some (continuationEnds t' k)) he).trans hk.symm))⟩

private theorem incidenceEquiv_key (i : I₀) :
    let k := (R.continuation_keys u hu i).choose
    incidenceKey z'.1 (marking p z') (R.incidenceEquiv u hu i) = some (continuationEnds t' k) :=
  (R.transport_key u hu (R.continuation_keys u hu i).choose
    ⟨i, (R.continuation_keys u hu i).choose_spec⟩).choose_spec

private theorem incidenceEquiv_at_key (i : I₀) (k : Option AddressPair)
    (h : incidenceKey z.1 (marking p z) i = some (continuationEnds t k)) :
    incidenceKey z'.1 (marking p z') (R.incidenceEquiv u hu i) = some (continuationEnds t' k) :=
  (R.incidenceEquiv_key u hu i).trans (congrArg (fun k ↦ some (continuationEnds t' k))
    (continuationEnds_injective t (Option.some.inj ((R.continuation_keys u hu i).choose_spec.symm.trans h))))

include R in
private theorem near_position :
    position 0 z.1.2 t.exitWord.dropLast = position 0 z'.1.2 t'.exitWord.dropLast := by
  have ht (s : PlaneCutPrefix) (δ : StepField d) :
      position 0 δ s.exitWord = position 0 δ s.exitWord.dropLast + dirVec (δ s.exitWord) := by
    have h := position_child 0 δ s.exitWord.dropLast (s.exitWord.getLast s.exit_nonempty)
    rwa [List.dropLast_append_getLast s.exit_nonempty] at h
  apply add_right_cancel (b := dirVec (z.1.2 t.exitWord))
  rw [← ht, R.direction, ← ht]
  exact R.exit_position

private theorem fixedAt_incidenceEquiv (W : BudWeights p d) (i : I₀) :
    i ∈ fixedAt W z K₀ ↔ R.incidenceEquiv u hu i ∈ fixedAt W z' K₁ := by
  apply fixedAt_transport W (R.incidenceEquiv u hu) _ _ _ i
  · intro x y
    rw [(R.continuation_keys u hu x).choose_spec, (R.continuation_keys u hu y).choose_spec,
      R.incidenceEquiv_key u hu x, R.incidenceEquiv_key u hu y]
    exact continuation_key_order t t' _ _
  · intro x
    obtain ⟨k, hk⟩ := R.continuation_keys u hu x
    have h₁ := incidence_direction_position x hk
    have h₂ := incidence_direction_position (R.incidenceEquiv u hu x) (R.incidenceEquiv_at_key u hu x k hk)
    apply (reconstruction% directionVector_injective)
    apply add_left_cancel (a := position 0 z'.1.2 (continuationEnds t' k).1)
    cases k with
    | none =>
      change position 0 z.1.2 t.exitWord + _ = position 0 z.1.2 t.exitWord.dropLast at h₁
      rw [R.exit_position, R.near_position] at h₁
      exact h₁.trans h₂.symm
    | some k =>
      obtain ⟨a, b⟩ := k
      change position 0 z.1.2 (t.exitWord ++ a) + _ = position 0 z.1.2 (t.exitWord ++ b) at h₁
      rw [R.suffix_position a, R.suffix_position b] at h₁
      exact h₁.trans h₂.symm
  · obtain ⟨w, hw, hw'⟩ := R.selected_suffix u hu
    unfold colourSeeds
    rw [hw, hw']
    exact congrArg (fun a : MarkedSample d ↦ (a.2.2.1 w, a.2.2.2.1 w)) R.record

end ContinuationReplay

section InteriorIncidences

variable {r : Reading C d} {z : MarkedSample d} {V : ReadingSeedView p r}
    (P : NamedPrefixGeometry p r z V)

def readingEndpoint (r : Reading C d) (w : List ℕ) : ℕ :=
  if hw : w ∈ r.1.tree.parents then (r.2 ⟨w, hw⟩).val else C.far

omit [NeZero d] in
private theorem readingEndpoint_row (u : r.1.tree.parents) :
    readingEndpoint r u.val = (r.2 u).val := dite_eq_left u.property

omit [NeZero d] in
private theorem readingEndpoint_exit : readingEndpoint r r.1.tree.exitWord = C.far :=
  dite_eq_right (fun h ↦ ((r.1.tree.rootSide _).mp h).2 (List.prefix_refl _))

private theorem NamedPrefixGeometry.root_colony :
    particleClass p z (Colonies.root z.1.1) = P.colony ((reconstruction% readingRoot) r) :=
  P.owns ((density% rootAddress) r)

private theorem NamedPrefixGeometry.row_of_class (x : Particle z.1.1) {a : C.inside}
    (h : particleClass p z x = P.colony a) :
    ∃ u : r.1.tree.parents, u.val = x.val ∧ r.2 u = a := by
  let u : r.1.tree.parents := ⟨x.val, P.inside x a h⟩
  exact ⟨u, rfl, P.colony.injective ((P.owns u).symm.trans h)⟩

include P in
private theorem NamedPrefixGeometry.exit_mem : r.1.tree.exitWord ∈ kestenTree z.1.1 :=
  ((r.1.mem_event z).mp P.event).1.1 ▸ spine_mem_kestenTree _ _

private theorem NamedPrefixGeometry.exit_site :
    colonySite 0 z.1 (marking p z) (particleClass p z ⟨r.1.tree.exitWord, P.exit_mem⟩) =
      (PublicData.slot d C.far).1 :=
  (colonySite_core 0 z.1 (marking p z) (fun h ↦ P.far_core
    ((rawBud_iff p z _ P.exit_mem).mpr h))).trans P.far_position

def prefixIncidenceLabel (a : C.inside) (i : Incidence 0 z.1 (marking p z) (P.colony a)) : ℕ :=
  match incidenceKey z.1 (marking p z) i with
  | none => 0
  | some (_, w) => readingEndpoint r w + 1

private theorem prefixIncidence_spec (hfar : C.far ∉ C.inside) (a : C.inside)
    (i : Incidence 0 z.1 (marking p z) (P.colony a)) :
    prefixIncidenceLabel P a i ∈ (reconstruction% readingInventory) r a ∧
      (reconstruction% candidateIncidenceKey) r a (prefixIncidenceLabel P a i) =
        incidenceKey z.1 (marking p z) i ∧
      namedIncidenceDirection a (prefixIncidenceLabel P a i) = i.direction 0 z.1 (marking p z) := by
  cases i with
  | formalRoot h =>
    have ha : a = (reconstruction% readingRoot) r := P.colony.injective (h.symm.trans P.root_colony)
    refine ⟨((gluing% mem_slotInventory).mpr (Or.inr (Or.inl ⟨ha, rfl⟩))), ?_, rfl⟩
    change (if (0 : ℕ) = 0 then none else _) = none
    rw [ite_eq_left rfl]
  | edge x y hxy hx hy =>
    obtain ⟨u, hu, ha⟩ := P.row_of_class x hx
    have h₀ : colonySite 0 z.1 (marking p z) (particleClass p z x) =
        (PublicData.slot d a.val).1 := (congrArg (colonySite 0 z.1 (marking p z)) hx).trans (P.site a)
    let i : Incidence 0 z.1 (marking p z) (P.colony a) := .edge x y hxy hx hy
    have hpos : (PublicData.slot d a.val).1 + dirVec (i.direction 0 z.1 (marking p z)) =
        colonySite 0 z.1 (marking p z) (particleClass p z y) :=
      (congrArg (· + dirVec (i.direction 0 z.1 (marking p z))) h₀.symm).trans
        ((reconstruction% particleEdge_direction) hxy (fun he ↦ hy (he.trans hx)))
    have hm := ((density% prefix_neighbour) ((r.1.mem_event z).mp P.event).1 u
      (hu.symm ▸ hxy)).mp y.property
    change readingEndpoint r y.val + 1 ∈ (reconstruction% readingInventory) r a ∧
      (reconstruction% candidateIncidenceKey) r a (readingEndpoint r y.val + 1) = some (x.val, y.val) ∧
      namedIncidenceDirection a (readingEndpoint r y.val + 1) = i.direction 0 z.1 (marking p z)
    rcases hm with h | h
    · let v : r.1.tree.parents := ⟨y.val, h⟩
      have hv : particleClass p z y = P.colony (r.2 v) := P.owns v
      have hvne : r.2 v ≠ a := fun he ↦ hy (hv.trans (congrArg P.colony he))
      have hl : readingEndpoint r y.val + 1 = (r.2 v).val + 1 :=
        congrArg (· + 1) (readingEndpoint_row v)
      rw [hl]
      refine ⟨((gluing% mem_slotInventory).mpr
        (Or.inl ⟨r.2 v, (reconstruction% readingBond_intro) u v ha rfl hvne.symm (hu.symm ▸ hxy), rfl⟩)),
        ?_, (reconstruction% named_direction_eq) a (r.2 v).val _
          (hpos.trans ((congrArg (colonySite 0 z.1 (marking p z)) hv).trans (P.site (r.2 v))))⟩
      change (if (r.2 v).val + 1 = 0 then none else
        if (r.2 v).val + 1 = C.far + 1 then some (r.1.tree.exitWord.dropLast, r.1.tree.exitWord)
        else if h : ∃ x' y' : r.1.tree.parents, r.2 x' = a ∧ (r.2 y').val + 1 = (r.2 v).val + 1 ∧
          addressAdj x'.val y'.val then some (h.choose.val, h.choose_spec.choose.val) else none) = _
      have hfar' : (r.2 v).val + 1 ≠ C.far + 1 :=
        fun he ↦ hfar (Nat.succ.inj he ▸ (r.2 v).property)
      let hPair : ∃ x' y' : r.1.tree.parents, r.2 x' = a ∧ (r.2 y').val + 1 = (r.2 v).val + 1 ∧
          addressAdj x'.val y'.val := ⟨u, v, ha, rfl, hu.symm ▸ hxy⟩
      rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hfar', dite_eq_left hPair]
      let x' := (density% prefixParticle) P.event hPair.choose
      let y' := (density% prefixParticle) P.event hPair.choose_spec.choose
      have hs := hPair.choose_spec.choose_spec
      have hxc : particleClass p z x' = particleClass p z x :=
        (P.owns _).trans ((congrArg P.colony hs.1).trans hx.symm)
      have hyc : particleClass p z y' = particleClass p z y :=
        (P.owns _).trans ((congrArg P.colony (Subtype.ext (Nat.succ.inj hs.2.1))).trans hv.symm)
      obtain ⟨hx', hy'⟩ := (reconstruction% particleEdge_unique) hxy (fun he ↦ hy (he.symm.trans hx))
        (show ParticleAdj x' y' from hs.2.2) hxc hyc
      exact congrArg some (Prod.ext (congrArg (fun w : Particle z.1.1 ↦ w.val) hx')
        (congrArg (fun w : Particle z.1.1 ↦ w.val) hy'))
    · have hl : readingEndpoint r y.val + 1 = C.far + 1 := by rw [h, readingEndpoint_exit]
      have hnear : u.val = r.1.tree.exitWord.dropLast := prefix_near_address u (h ▸ (hu.symm ▸ hxy))
      have hya : y = ⟨r.1.tree.exitWord, P.exit_mem⟩ := Subtype.ext h
      rw [hl]
      refine ⟨((gluing% mem_slotInventory).mpr
        (Or.inr (Or.inr ⟨(congrArg Subtype.val ha).symm.trans (P.near u hnear), rfl⟩))),
        ?_, (reconstruction% named_direction_eq) a C.far _
          (hpos.trans ((congrArg (fun w ↦ colonySite 0 z.1 (marking p z) (particleClass p z w)) hya).trans
            P.exit_site))⟩
      change (if C.far + 1 = 0 then none else if C.far + 1 = C.far + 1
        then some (r.1.tree.exitWord.dropLast, r.1.tree.exitWord) else _) = _
      rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left rfl, h, ← hnear, hu]

private theorem prefixIncidence_surjective (a : C.inside) {j : ℕ}
    (hj : j ∈ (reconstruction% readingInventory) r a) :
    ∃ i : Incidence 0 z.1 (marking p z) (P.colony a), prefixIncidenceLabel P a i = j := by
  rcases (gluing% mem_slotInventory).mp hj with ⟨b, hb, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := reading_bond_rows hb
    let x' := (density% prefixParticle) P.event x
    let y' := (density% prefixParticle) P.event y
    have hx' : particleClass p z x' = P.colony a := hx ▸ P.owns x
    have hy' : particleClass p z y' ≠ P.colony a := fun he ↦
      hb.1 ((P.colony.injective ((P.owns y).symm.trans he)).symm.trans hy)
    refine ⟨.edge x' y' hxy hx' hy', ?_⟩
    change readingEndpoint r y.val + 1 = b.val + 1
    rw [readingEndpoint_row, hy]
  · exact ⟨.formalRoot (ha.symm ▸ P.root_colony), rfl⟩
  · obtain ⟨i, h, he, _⟩ := step_parent (Finset.mem_insert_self _ _ : r.1.tree.exitWord ∈ r.1.tree.steps)
    let x : r.1.tree.parents := ⟨_, h⟩
    let x' := (density% prefixParticle) P.event x
    let y : Particle z.1.1 := ⟨r.1.tree.exitWord, P.exit_mem⟩
    have hx : r.2 x = a := Subtype.ext ((P.near x rfl).trans ha.symm)
    have hy : particleClass p z y ≠ P.colony a := fun he ↦
      ((r.1.tree.rootSide _).mp (P.inside y a he)).2 (List.prefix_refl _)
    exact ⟨.edge x' y (Or.inl ⟨i, he.symm⟩) (hx ▸ P.owns x) hy,
      congrArg (· + 1) (readingEndpoint_exit (r := r))⟩

private def prefixIncidenceEquiv (hfar : C.far ∉ C.inside) (a : C.inside) :
    Incidence 0 z.1 (marking p z) (P.colony a) ≃ (reconstruction% readingInventory) r a :=
  Equiv.ofBijective (fun i ↦ ⟨prefixIncidenceLabel P a i, (prefixIncidence_spec P hfar a i).1⟩)
    ⟨fun i j he ↦ incidenceKey_injective z.1 (marking p z)
      ((prefixIncidence_spec P hfar a i).2.1.symm.trans
        ((congrArg ((reconstruction% candidateIncidenceKey) r a) (congrArg Subtype.val he)).trans
          (prefixIncidence_spec P hfar a j).2.1)),
      fun j ↦ (prefixIncidence_surjective P a j.property).elim (fun i hi ↦ ⟨i, Subtype.ext hi⟩)⟩

private theorem decoded_prefix_fixed (W : BudWeights p d) {hCore : ∀ a, ∃ u, IsReadingCore p r a u}
    (P : NamedPrefixGeometry p r z ((reconstruction% readingSeedDecoder) r hCore))
    (hfar : C.far ∉ C.inside) (a : C.inside)
    (i : Incidence 0 z.1 (marking p z) (P.colony a)) :
    let V := (reconstruction% readingSeedDecoder) r hCore
    prefixIncidenceLabel P a i ∈ V.readColour W a
      ((r.1.record z).1.1 (V.core a), (r.1.record z).1.2.1 (V.core a)) ↔
        i ∈ fixedAt W z (P.colony a) := by
  let V := (reconstruction% readingSeedDecoder) r hCore
  let E := prefixIncidenceEquiv P hfar a
  let I := (reconstruction% readingInventory) r a
  let K := P.colony a
  let code := fun j ↦ Encodable.encode ((reconstruction% candidateIncidenceKey) r a j)
  let _ : Finite (Incidence 0 z.1 (marking p z) K) := Finite.of_injective E E.injective
  let L := canonicalLabels z.1 (marking p z) K
  have hkey (j) : code (E j).val = Encodable.encode (incidenceKey z.1 (marking p z) j) :=
    congrArg Encodable.encode (prefixIncidence_spec P hfar a j).2.1
  have hInj : Set.InjOn code I := by
    intro j hj k hk h
    obtain ⟨x, hx⟩ := E.surjective ⟨j, hj⟩
    obtain ⟨y, hy⟩ := E.surjective ⟨k, hk⟩
    have hxy : code (E x).val = code (E y).val := by simpa only [hx, hy] using h
    obtain rfl := incidenceKey_injective z.1 (marking p z)
      (Encodable.encode_injective ((hkey x).symm.trans (hxy.trans (hkey y))))
    exact congrArg Subtype.val (hx.symm.trans hy)
  have hcodes : I.image code = incidenceCodes z.1 (marking p z) K := by
    ext j
    rw [Finset.mem_image, incidenceCodes_spec]
    constructor
    · rintro ⟨l, hl, he⟩
      obtain ⟨x, hx⟩ := E.surjective ⟨l, hl⟩
      exact ⟨x, (hkey x).symm.trans ((congrArg (code ∘ Subtype.val) hx).trans he)⟩
    · rintro ⟨x, hx⟩
      exact ⟨_, (E x).property, (hkey x).trans hx⟩
  have hcanon (x : Incidence 0 z.1 (marking p z) K) :
      V.canonical a (E x).val = (L.incidence.symm x).val := by
    change ((reconstruction% canonicalOrder) r a).extendSubtype (E x).val = _
    rw [Equiv.extendSubtype_apply_of_mem _ _ (E x).property]
    change ((reconstruction% canonicalOrder) r a (E x)).val = _
    have h : (reconstruction% canonicalOrder) r a = (reconstruction% orderLabels) I code hInj :=
      dite_eq_left hInj
    rw [h, (reconstruction% orderLabels_rank), hcodes, hkey, (reconstruction% canonical_rank)]
  have hlabels : (V.inventory a).map (V.canonical a).toEmbedding = L.labels := by
    rw [V.canonical_labels]
    change Finset.range I.card = Finset.range (incidenceCodes z.1 (marking p z) K).card
    rw [← hcodes, Finset.card_image_of_injOn hInj]
  have hdir (j : ℕ) (hj : j ∈ L.labels) :
      V.direction a ((V.canonical a).symm j) = L.direction j := by
    let y := L.incidence ⟨j, hj⟩
    have he : (V.canonical a).symm j = (E y).val := by
      apply (V.canonical a).injective
      rw [Equiv.apply_symm_apply, hcanon]
      exact (congrArg Subtype.val (L.incidence.symm_apply_apply ⟨j, hj⟩)).symm
    rw [he]
    change namedIncidenceDirection a (prefixIncidenceLabel P a y) = L.direction j
    rw [LabelledIncidences.direction, dite_eq_left hj]
    exact (prefixIncidence_spec P hfar a y).2.2
  have hseed : ((r.1.record z).1.1 (V.core a), (r.1.record z).1.2.1 (V.core a)) =
      colourSeeds p z K := by
    change (z.2.2.1 (V.core a).val, z.2.2.2.1 (V.core a).val) =
      (z.2.2.1 (selectedAddress z.1 (marking p z) K), z.2.2.2.1 (selectedAddress z.1 (marking p z) K))
    rw [P.core_address a]
  have hs := (density% ReadingSeedView.sampler_congr) W hlabels hdir (colourSeeds p z K)
  change (E i).val ∈ V.readColour W a
    ((r.1.record z).1.1 (V.core a), (r.1.record z).1.2.1 (V.core a)) ↔ _
  rw [hseed, ReadingSeedView.readColour]
  change (E i).val ∈
    (atomSampler (W.fixedSubsetLaw ((V.inventory a).map (V.canonical a).toEmbedding)
      (fun j ↦ V.direction a ((V.canonical a).symm j))).toMeasure _ (colourSeeds p z K)).val.map
      (V.canonical a).symm.toEmbedding ↔ _
  rw [hs, Finset.mem_map_equiv, Equiv.symm_symm, hcanon]
  unfold fixedAt
  rw [dite_eq_left (inferInstance : Finite (Incidence 0 z.1 (marking p z) K))]
  rfl

end InteriorIncidences

private abbrev castIncidence {z : MarkedSample d} {K K' : MarkedColony p z}
    (h : K = K') (i : Incidence 0 z.1 (marking p z) K) : Incidence 0 z.1 (marking p z) K' := h ▸ i

private theorem castIncidence_key {z : MarkedSample d} {K K' : MarkedColony p z}
    (h : K = K') (i : Incidence 0 z.1 (marking p z) K) :
    incidenceKey z.1 (marking p z) (castIncidence h i) = incidenceKey z.1 (marking p z) i := by
  subst K'
  rfl

private theorem castIncidence_fixed {z : MarkedSample d} {K K' : MarkedColony p z}
    (W : BudWeights p d) (h : K = K') (i : Incidence 0 z.1 (marking p z) K) :
    castIncidence h i ∈ fixedAt W z K' ↔ i ∈ fixedAt W z K := by
  subst K'
  rfl

private theorem marked_bond_of_key {z : MarkedSample d} {K : MarkedColony p z}
    (W : BudWeights p d) (i : Incidence 0 z.1 (marking p z) K) (hi : i ∈ fixedAt W z K)
    {w v : List ℕ} (h : incidenceKey z.1 (marking p z) i = some (w, v)) :
    ∃ e : ColonyTreeBond z.1 (marking p z), e.near.val = w ∧ e.far.val = v ∧
      particleClass p z e.near = K ∧ e.nearIncidence ∈ fixedAt W z _ := by
  cases i with
  | formalRoot => contradiction
  | edge x y hxy hx hy =>
    subst K
    exact ⟨⟨x, y, hxy, fun he ↦ hy he.symm⟩, congrArg Prod.fst (Option.some.inj h),
      congrArg Prod.snd (Option.some.inj h), rfl, hi⟩

section FixedMarks

variable {r r' : Reading C d} {z z' : MarkedSample d}
    {V : ReadingSeedView p r} {V' : ReadingSeedView p r'}
    (P : NamedPrefixGeometry p r z V) (P' : NamedPrefixGeometry p r' z' V')
    (R : ContinuationReplay p r.1.tree r'.1.tree z z')
    (hn : ∀ a, (r.1.record z).1.2.2 (V.core a) = (r'.1.record z').1.2.2 (V'.core a))

include P P' R hn in
private theorem replay_near_query (a : ℕ) :
    endQuery p z r.1.tree.exitWord.dropLast (PublicData.slot d a) ↔
      endQuery p z' r'.1.tree.exitWord.dropLast (PublicData.slot d a) := by
  obtain ⟨_, h, _, _⟩ := step_parent (Finset.mem_insert_self _ _ : r.1.tree.exitWord ∈ r.1.tree.steps)
  obtain ⟨_, h', _, _⟩ := step_parent (Finset.mem_insert_self _ _ : r'.1.tree.exitWord ∈ r'.1.tree.steps)
  let x : r.1.tree.parents := ⟨_, h⟩
  let y : r'.1.tree.parents := ⟨_, h'⟩
  exact replay_row_query P P' R hn x y (Subtype.ext ((P.near x rfl).trans (P'.near y rfl).symm)) a

include P P' R hn in
private theorem replay_neighbour_query (hfar : C.far ∉ C.inside)
    (x : r.1.tree.parents) (x' : r'.1.tree.parents)
    {y : Particle z.1.1} {y' : Particle z'.1.1} (hy : addressAdj x.val y.val)
    (hy' : addressAdj x'.val y'.val) (he : readingEndpoint r y.val = readingEndpoint r' y'.val)
    (a : ℕ) : endQuery p z y.val (PublicData.slot d a) ↔ endQuery p z' y'.val (PublicData.slot d a) := by
  rcases ((density% prefix_neighbour) R.tree x hy).mp y.property with h | h <;>
    rcases ((density% prefix_neighbour) R.tree' x' hy').mp y'.property with h' | h'
  · let u : r.1.tree.parents := ⟨y.val, h⟩
    let v : r'.1.tree.parents := ⟨y'.val, h'⟩
    have he' : (r.2 u).val = (r'.2 v).val :=
      (readingEndpoint_row u).symm.trans (he.trans (readingEndpoint_row v))
    exact replay_row_query P P' R hn u v (Subtype.ext he') a
  · let u : r.1.tree.parents := ⟨y.val, h⟩
    have he' : (r.2 u).val = C.far := (readingEndpoint_row u).symm.trans
      (he.trans ((congrArg (readingEndpoint r') h').trans (readingEndpoint_exit (r := r'))))
    exact (hfar (he' ▸ (r.2 u).property)).elim
  · let v : r'.1.tree.parents := ⟨y'.val, h'⟩
    have he' : (r'.2 v).val = C.far := (readingEndpoint_row v).symm.trans
      (he.symm.trans ((congrArg (readingEndpoint r) h).trans (readingEndpoint_exit (r := r))))
    exact (hfar (he' ▸ (r'.2 v).property)).elim
  · rw [h, h']
    simpa only [List.append_nil] using replay_suffix_query P P' R hn []
      (by simpa only [List.append_nil] using P.exit_mem) a

variable (W : BudWeights p d) (J : C.inside → Finset ℕ)
    (hP : ∀ a (i : Incidence 0 z.1 (marking p z) (P.colony a)),
      i ∈ fixedAt W z (P.colony a) ↔ prefixIncidenceLabel P a i ∈ J a)
    (hP' : ∀ a (i : Incidence 0 z'.1 (marking p z') (P'.colony a)),
      i ∈ fixedAt W z' (P'.colony a) ↔ prefixIncidenceLabel P' a i ∈ J a)
    (hJ' : ∀ a, J a ⊆ (reconstruction% readingInventory) r' a)

include P P' R hn hP hP' hJ' in
private theorem fixed_bond_replayed (hfar : C.far ∉ C.inside)
    (e : ColonyTreeBond z.1 (marking p z)) {a b : ℕ}
    (ha : endQuery p z e.near.val (PublicData.slot d a))
    (hb : endQuery p z e.far.val (PublicData.slot d b))
    (hfix : e.nearIncidence ∈ fixedAt W z _) :
    ∃ e' : ColonyTreeBond z'.1 (marking p z'),
      endQuery p z' e'.near.val (PublicData.slot d a) ∧ endQuery p z' e'.far.val (PublicData.slot d b) ∧
        e'.nearIncidence ∈ fixedAt W z' _ := by
  by_cases h : e.near.val ∈ r.1.tree.parents
  · let x : r.1.tree.parents := ⟨e.near.val, h⟩
    let v := r.2 x
    let i := castIncidence (P.owns x) e.nearIncidence
    have hi : incidenceKey z.1 (marking p z) i = some (e.near.val, e.far.val) :=
      castIncidence_key (P.owns x) e.nearIncidence
    have hji : prefixIncidenceLabel P v i = readingEndpoint r e.far.val + 1 := by
      rw [prefixIncidenceLabel, hi]
    have hf : prefixIncidenceLabel P v i ∈ J v :=
      (hP v i).mp ((castIncidence_fixed W (P.owns x) e.nearIncidence).mpr hfix)
    obtain ⟨i', hi'⟩ := prefixIncidence_surjective P' v (hJ' v hf)
    have hf' := (hP' v i').mpr (hi'.symm ▸ hf)
    have hkey : ∃ w v', incidenceKey z'.1 (marking p z') i' = some (w, v') := by
      cases i' with
      | formalRoot h => exact (Nat.succ_ne_zero _ (hi'.trans hji).symm).elim
      | edge x y => exact ⟨x.val, y.val, rfl⟩
    obtain ⟨w, w', hw⟩ := hkey
    obtain ⟨e', hx', hy', hK', hfixed⟩ := marked_bond_of_key W i' hf' hw
    obtain ⟨x', hx'', hlabel⟩ := P'.row_of_class e'.near hK'
    have hfar_label : readingEndpoint r e.far.val = readingEndpoint r' e'.far.val := by
      rw [prefixIncidenceLabel, hw] at hi'
      exact Nat.succ.inj (hji.symm.trans (hi'.symm.trans
        (congrArg (fun s ↦ readingEndpoint r' s + 1) hy'.symm)))
    exact ⟨e', hx'' ▸ (replay_row_query P P' R hn x x' hlabel.symm a).mp ha,
      (replay_neighbour_query P P' R hn hfar x x' (show addressAdj x.val e.far.val from e.adjacent)
        (hx''.symm ▸ e'.adjacent) hfar_label b).mp hb, hfixed⟩
  · obtain ⟨u, hu⟩ := suffix_of_outside R.tree e.near.property h
    have hmem : r.1.tree.exitWord ++ u ∈ kestenTree z.1.1 := hu.symm ▸ e.near.property
    have hK : particleClass p z e.near = particleClass p z ⟨r.1.tree.exitWord ++ u, hmem⟩ :=
      congrArg (particleClass p z) (Subtype.ext hu.symm)
    let i := castIncidence hK e.nearIncidence
    have hi : incidenceKey z.1 (marking p z) i = some (e.near.val, e.far.val) :=
      castIncidence_key hK e.nearIncidence
    let i' := R.incidenceEquiv u hmem i
    have hf' : i' ∈ fixedAt W z' _ := (R.fixedAt_incidenceEquiv u hmem W i).mp
      ((castIncidence_fixed W hK e.nearIncidence).mpr hfix)
    obtain ⟨k, hk⟩ := R.continuation_keys u hmem i
    have he := Option.some.inj (hi.symm.trans hk)
    obtain ⟨e', hx', hy', _, hfixed⟩ := marked_bond_of_key W i' hf' (R.incidenceEquiv_at_key u hmem i k hk)
    cases k with
    | none =>
      have ha' := replay_suffix_query P P' R hn [] (by simpa only [List.append_nil] using P.exit_mem) a
      simp only [List.append_nil] at ha'
      have hx : e.near.val = r.1.tree.exitWord := congrArg Prod.fst he
      have hy : e.far.val = r.1.tree.exitWord.dropLast := congrArg Prod.snd he
      have hx' : e'.near.val = r'.1.tree.exitWord := hx'
      have hy' : e'.far.val = r'.1.tree.exitWord.dropLast := hy'
      exact ⟨e', hx'.symm ▸ ha'.mp (hx ▸ ha),
        hy'.symm ▸ (replay_near_query P P' R hn b).mp (hy ▸ hb), hfixed⟩
    | some k =>
      obtain ⟨l, m⟩ := k
      have hx : e.near.val = r.1.tree.exitWord ++ l := congrArg Prod.fst he
      have hy : e.far.val = r.1.tree.exitWord ++ m := congrArg Prod.snd he
      exact ⟨e', hx'.symm ▸ (replay_suffix_query P P' R hn l (hx ▸ e.near.property) a).mp (hx ▸ ha),
        hy'.symm ▸ (replay_suffix_query P P' R hn m (hy ▸ e.far.property) b).mp (hy ▸ hb), hfixed⟩

private theorem fixed_query_iff (a b : ℕ) :
    (observe z W).2.1 (PublicData.slot d a) (PublicData.slot d b) = true ↔
      ∃ e : ColonyTreeBond z.1 (marking p z), endQuery p z e.near.val (PublicData.slot d a) ∧
        endQuery p z e.far.val (PublicData.slot d b) ∧ e.nearIncidence ∈ fixedAt W z _ := by
  simp only [observe, decide_eq_true_eq, endQuery_iff]

include hP in
private theorem root_fixed_iff :
    (Incidence.formalRoot rfl :
      Incidence 0 z.1 (marking p z) (particleClass p z (Colonies.root z.1.1))) ∈ fixedAt W z _ ↔
      0 ∈ J ((reconstruction% readingRoot) r) := by
  let i : Incidence 0 z.1 (marking p z) (particleClass p z (Colonies.root z.1.1)) := .formalRoot rfl
  let j := castIncidence P.root_colony i
  have hj : prefixIncidenceLabel P ((reconstruction% readingRoot) r) j = 0 := by
    rw [prefixIncidenceLabel, castIncidence_key]
    rfl
  rw [← hj, ← hP]
  exact (castIncidence_fixed W P.root_colony i).symm

end FixedMarks

namespace PhysicalGluingSource

variable {F : Finset ℕ} {e f : ℕ} {W : BudWeights p d} {A B : Finset ℕ}
    (X : PhysicalGluingSource W A B C F e f) (he : e ∈ B) (hf : f ∈ B) (hF : Disjoint F B)

local notation "Dᵣ" => X.reconstructionDiagrams he hf hF

private theorem compatible_colours (i : (Dᵣ).index) (q : (Dᵣ).SupportedReading i)
    {z : MarkedSample d} (hz : z ∈ (Dᵣ).compatible W i q) (a : C.inside) :
    let V := (Dᵣ).supportedView i q
    V.readColour W a ((q.val.2.1.record z).1.1 (V.core a), (q.val.2.1.record z).1.2.1 (V.core a)) =
      i.val.2 a :=
  hz.2.1.2 a (Set.mem_univ a)

private theorem compatible_marks (i : (Dᵣ).index) (q : (Dᵣ).SupportedReading i)
    {z : MarkedSample d} (hz : z ∈ (Dᵣ).compatible W i q)
    (P : NamedPrefixGeometry p q.val.2 z ((Dᵣ).supportedView i q)) :
    (∀ a (j : Incidence 0 z.1 (marking p z) (P.colony a)), j ∈ fixedAt W z (P.colony a) ↔
      prefixIncidenceLabel P a j ∈ i.val.2 a) ∧
    ∀ a, i.val.2 a ⊆ (reconstruction% readingInventory) q.val.2 a := by
  let D := X.diagram he hf hF i
  have hcol := X.compatible_colours he hf hF i q hz
  have hv := X.supportedView_eq he hf hF i q
  revert P
  rw [hv] at hcol ⊢
  intro P
  refine ⟨?_, ?_⟩
  · intro a j
    have h := decoded_prefix_fixed W P D.far_outside a j
    dsimp only at h
    rw [hcol a] at h
    exact h.symm
  · intro a j hj
    let V := (reconstruction% readingSeedDecoder) q.val.2
      (X.supported_hasCore he hf hF i q.val.1 q.val.2 q.property)
    exact (reconstruction% readColour_subset) V W a
      ((q.val.2.1.record z).1.1 (V.core a), (q.val.2.1.record z).1.2.1 (V.core a))
      ((hcol a).symm ▸ hj)

private theorem replay_observation (i : (Dᵣ).index) (q q' : (Dᵣ).SupportedReading i)
    {z z' : MarkedSample d} {s : Set (PublicData d)}
    (hc : z ∈ (Dᵣ).compatible W i q) (hc' : z' ∈ (Dᵣ).compatible W i q')
    (hz : z ∈ passingReading W A B s q.val.2)
    (hx : (Dᵣ).exteriorRecord i q z = (Dᵣ).exteriorRecord i q' z') :
    observe z W = observe z' W := by
  obtain ⟨P, P', R, hn⟩ := X.exterior_geometry he hf hF i q q' hz hc' hx
  obtain ⟨hP, hJ⟩ := X.compatible_marks he hf hF i q hc P
  obtain ⟨hP', hJ'⟩ := X.compatible_marks he hf hF i q' hc' P'
  have hfar := (X.diagram he hf hF i).far_outside
  have hroot : (reconstruction% readingRoot) q.val.2 = (reconstruction% readingRoot) q'.val.2 :=
    ((reconstruction% inCompletion_root) (X.diagram he hf hF i) q.property).trans
      ((reconstruction% inCompletion_root) (X.diagram he hf hF i) q'.property).symm
  have hname : (observe z W).2.2.1 = (observe z' W).2.2.1 := by
    change colonyName p z (particleClass p z (Colonies.root z.1.1)) =
      colonyName p z' (particleClass p z' (Colonies.root z'.1.1))
    rw [P.root_colony, P'.root_colony, P.name, P'.name, hn, hroot]
  have hrootFixed : (observe z W).2.2.2 = (observe z' W).2.2.2 := by
    change decide ((Incidence.formalRoot rfl :
        Incidence 0 z.1 (marking p z) (particleClass p z (Colonies.root z.1.1))) ∈ fixedAt W z _) =
      decide ((Incidence.formalRoot rfl :
        Incidence 0 z'.1 (marking p z') (particleClass p z' (Colonies.root z'.1.1))) ∈ fixedAt W z' _)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [root_fixed_iff P W i.val.2 hP, root_fixed_iff P' W i.val.2 hP', hroot]
  have hfixed : (observe z W).2.1 = (observe z' W).2.1 := by
    funext a b
    obtain ⟨a, rfl⟩ := (PublicData.slot d).surjective a
    obtain ⟨b, rfl⟩ := (PublicData.slot d).surjective b
    apply Bool.eq_iff_iff.mpr
    rw [fixed_query_iff W, fixed_query_iff W]
    exact ⟨fun ⟨j, ha, hb, hj⟩ ↦ fixed_bond_replayed P P' R hn W i.val.2 hP hP' hJ' hfar j ha hb hj,
      fun ⟨j, ha, hb, hj⟩ ↦
        fixed_bond_replayed P' P R.reverse (fun a ↦ (hn a).symm) W i.val.2 hP' hP hJ hfar j ha hb hj⟩
  exact Prod.ext (funext fun x ↦ funext (ranked_name_replayed P P' R hn x))
    (Prod.ext hfixed (Prod.ext hname hrootFixed))

end PhysicalGluingSource

/-- The common inside names, retained marks, and continuation determine the
public record and all the exterior queries on both completions. -/
theorem gluingExteriorReplay_proved (W : BudWeights p d) : GluingExteriorReplay W := by
  intro A B e f he hf hef s hs C F hF X i q q' z z' hc hc' hz hx
  obtain ⟨_, hr, hb⟩ := X.replay_names_and_bonds he hf hF i q q' hz hc' hx
  exact ⟨X.replay_observation he hf hF i q q' hc hc' hz hx, hb, hr.2⟩

end BRW.Recurrence.NamedCut

#print axioms BRW.Recurrence.NamedCut.gluingPlaneRecovery_proved
#print axioms BRW.Recurrence.NamedCut.gluingExteriorReplay_proved
