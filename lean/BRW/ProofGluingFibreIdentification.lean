module

public import BRW.ProofLocalReadingDensity

@[expose] public section

/-! Record reconstruction for the marked cut in Proposition 5.6. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical ENNReal

namespace BRW.Recurrence

namespace DecoratedPrefix

variable {d : ℕ} [NeZero d] (c : DecoratedPrefix d)

def initialFamily (i : ℕ) (hi : i < c.tree.exitWord.length) : MarkedFamily :=
  ⟨c.tree.degree (c.tree.exitWord.take i), ⟨c.tree.exitWord[i], c.tree.legal ⟨i, hi⟩⟩⟩

def splice {α : Type*} (inside outside : List ℕ → α) (w : List ℕ) : α :=
  if c.tree.exitWord <+: w then outside (w.drop c.tree.exitWord.length) else inside w

def fill {α : Type*} (a : α) (inside : c.tree.parents → α) (w : List ℕ) : α :=
  if h : w ∈ c.tree.parents then inside ⟨w, h⟩ else a

/-- Reinsert a recorded prefix and keep the continuation in its original plane order.
Fields at unused addresses are filled by constants. -/
def restoreRecord (x : c.Seeds × MarkedSample d) : MarkedSample d :=
  let t := c.tree
  ( ( ( (fun i ↦ if hi : i < t.exitWord.length then c.initialFamily i hi
          else x.2.1.1.1 (i - t.exitWord.length)),
        c.splice t.degree x.2.1.1.2),
      fun w ↦ if h : w ∈ t.steps then c.dir ⟨w, h⟩
        else if w = [] then x.2.1.2 [] else c.splice (fun _ ↦ (0, true)) x.2.1.2 w),
    ( c.splice (c.fill false c.coin) x.2.2.1,
      ( c.splice (c.fill 0 x.1.1) x.2.2.2.1,
        (c.splice (c.fill 0 x.1.2.1) x.2.2.2.2.1, c.splice (c.fill 0 x.1.2.2) x.2.2.2.2.2))))

omit [NeZero d] in
private theorem measurable_splice {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]
    {f g : X → List ℕ → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x w ↦ c.splice (f x) (g x) w) := by
  apply Measurable.of_eval
  intro w
  by_cases hw : c.tree.exitWord <+: w
  · simpa only [splice, ite_eq_left hw, Function.comp_def] using
      (measurable_pi_apply (w.drop c.tree.exitWord.length)).comp hg
  · simpa only [splice, ite_eq_right hw, Function.comp_def] using (measurable_pi_apply w).comp hf

omit [NeZero d] in
private theorem measurable_fill {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]
    (a : α) {f : X → c.tree.parents → α} (hf : Measurable f) :
    Measurable (fun x w ↦ c.fill a (f x) w) := by
  apply Measurable.of_eval
  intro w
  by_cases hw : w ∈ c.tree.parents
  · simpa only [fill, dite_eq_left hw, Function.comp_def] using
      (measurable_pi_apply ⟨w, hw⟩).comp hf
  · simp only [fill, dite_eq_right hw]
    exact measurable_const

theorem restoreRecord_measurable : Measurable c.restoreRecord := by
  have tailFamily : Measurable (fun x : c.Seeds × MarkedSample d ↦ x.2.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have tailStep : Measurable (fun x : c.Seeds × MarkedSample d ↦ x.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  unfold restoreRecord
  refine Measurable.prodMk (Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_) ?_
  · apply Measurable.of_eval
    intro i
    by_cases hi : i < c.tree.exitWord.length
    · simp only [dite_eq_left hi]
      exact measurable_const
    · simpa only [dite_eq_right hi, Function.comp_def] using
        (measurable_pi_apply (i - c.tree.exitWord.length)).comp tailFamily
  · exact c.measurable_splice measurable_const (by fun_prop)
  · apply Measurable.of_eval
    intro w
    by_cases hw : w ∈ c.tree.steps
    · simp only [dite_eq_left hw]
      exact measurable_const
    · by_cases he : w = []
      · simpa only [dite_eq_right hw, ite_eq_left he, Function.comp_def] using
          (measurable_pi_apply ([] : List ℕ)).comp tailStep
      · simpa only [dite_eq_right hw, ite_eq_right he, Function.comp_def] using
          (measurable_pi_apply w).comp (c.measurable_splice (measurable_const (a := fun _ ↦ (0, true))) tailStep)
  · refine (c.measurable_splice measurable_const (by fun_prop)).prodMk
      ((c.measurable_splice (c.measurable_fill _ (by fun_prop)) (by fun_prop)).prodMk
        ((c.measurable_splice (c.measurable_fill _ (by fun_prop)) (by fun_prop)).prodMk
          (c.measurable_splice (c.measurable_fill _ (by fun_prop)) (by fun_prop))))

private theorem restore_spine (x : c.Seeds × MarkedSample d) {i : ℕ}
    (hi : i ≤ c.tree.exitWord.length) :
    spine (c.restoreRecord x).1.1 i = c.tree.exitWord.take i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < c.tree.exitWord.length := hi
    rw [spine, ih hi'.le]
    change c.tree.exitWord.take i ++ [(if h : i < c.tree.exitWord.length then c.initialFamily i h
      else x.2.1.1.1 (i - c.tree.exitWord.length)).2.val] = _
    rw [dite_eq_left hi']
    exact List.take_concat_get' _ _ hi'

omit [NeZero d] in
private theorem parent_not_below (u : c.tree.parents) : ¬c.tree.exitWord <+: u.val :=
  ((c.tree.rootSide u.val).mp u.property).2

/-- Restoring the record realizes all the specified prefix coordinates. -/
theorem restoreRecord_mem_event (x : c.Seeds × MarkedSample d) : c.restoreRecord x ∈ c.event := by
  let g := (c.restoreRecord x).1.1
  have exit_eq : spine g c.tree.exitWord.length = c.tree.exitWord := by
    simpa using c.restore_spine x le_rfl
  apply (c.mem_event _).mpr
  refine ⟨⟨exit_eq, ?_⟩, ?_, ?_⟩
  · intro u hu
    by_cases he : u = spine g u.length
    · have hl : u.length < c.tree.exitWord.length := by
        by_contra! hle
        apply c.parent_not_below ⟨u, hu⟩
        change c.tree.exitWord <+: u
        rw [← exit_eq, he]
        exact spine_prefix g hle
      have ht : c.tree.exitWord.take u.length = u := (c.restore_spine x hl.le).symm.trans he.symm
      change kestenDegree g u = _
      rw [kestenDegree, ite_eq_left he]
      change (if h : u.length < c.tree.exitWord.length then c.initialFamily u.length h
        else x.2.1.1.1 (u.length - c.tree.exitWord.length)).1 = _
      rw [dite_eq_left hl]
      exact congrArg c.tree.degree ht
    · change kestenDegree g u = _
      rw [kestenDegree, ite_eq_right he]
      exact ite_eq_right (c.parent_not_below ⟨u, hu⟩)
  · intro i
    exact dite_eq_left i.property
  · intro i
    change c.splice (c.fill false c.coin) x.2.2.1 i.val = _
    simp only [splice, ite_eq_right (c.parent_not_below i), fill, dite_eq_left i.property]

omit [NeZero d] in
private theorem splice_append {α : Type*} (inside outside : List ℕ → α) (w : List ℕ) :
    c.splice inside outside (c.tree.exitWord ++ w) = outside w := by
  simp only [splice, ite_eq_left (List.prefix_append ..), List.drop_left]

omit [NeZero d] in
private theorem splice_fill_parent {α : Type*} (a : α) (inside : c.tree.parents → α)
    (outside : List ℕ → α) (u : c.tree.parents) :
    c.splice (c.fill a inside) outside u.val = inside u := by
  simp only [splice, ite_eq_right (c.parent_not_below u), fill, dite_eq_left u.property]

/-- Every record has a measurable representative on its decorated prefix. -/
theorem record_restoreRecord (x : c.Seeds × MarkedSample d) : c.record (c.restoreRecord x) = x := by
  apply Prod.ext
  · exact Prod.ext (funext fun i ↦ c.splice_fill_parent _ _ _ i)
      (Prod.ext (funext fun i ↦ c.splice_fill_parent _ _ _ i)
        (funext fun i ↦ c.splice_fill_parent _ _ _ i))
  · have family : (c.record (c.restoreRecord x)).2.1.1.1 = x.2.1.1.1 := by
      funext i
      change (if h : c.tree.exitWord.length + i < c.tree.exitWord.length then c.initialFamily _ h
        else x.2.1.1.1 (c.tree.exitWord.length + i - c.tree.exitWord.length)) = _
      simp
    have step : (c.record (c.restoreRecord x)).2.1.2 = x.2.1.2 := by
      funext w
      change (c.restoreRecord x).1.2 (if w = [] then [] else c.tree.exitWord ++ w) = _
      by_cases hw : w = []
      · subst w
        have hn : [] ∉ c.tree.steps := by simp [PlaneCutPrefix.steps, Ne.symm c.tree.exit_nonempty]
        simp only [ite_true, restoreRecord, dite_eq_right hn]
      · have hnonempty : c.tree.exitWord ++ w ≠ [] := by
          simp [List.append_eq_nil_iff, c.tree.exit_nonempty]
        have hne : c.tree.exitWord ++ w ≠ c.tree.exitWord := by
          simp [hw]
        have hp : c.tree.exitWord ++ w ∉ c.tree.parents := fun h ↦
          c.parent_not_below ⟨_, h⟩ (List.prefix_append ..)
        have hn : c.tree.exitWord ++ w ∉ c.tree.steps := by
          simp [PlaneCutPrefix.steps, hne, hp]
        simpa only [ite_eq_right hw, restoreRecord, dite_eq_right hn, ite_eq_right hnonempty] using
          c.splice_append (fun _ ↦ (0, true)) x.2.1.2 w
    exact Prod.ext (Prod.ext (Prod.ext family (funext fun w ↦ c.splice_append _ _ w)) step)
      (Prod.ext (funext fun w ↦ c.splice_append _ _ w) (Prod.ext (funext fun w ↦ c.splice_append _ _ w)
        (Prod.ext (funext fun w ↦ c.splice_append _ _ w) (funext fun w ↦ c.splice_append _ _ w))))

end DecoratedPrefix

namespace NamedCut
open Colonies

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} {C : NamedCut}
  {F : Finset ℕ} {e f : ℕ}

namespace ReadingSeedView

variable {r : Reading C d} (V : ReadingSeedView p r)

/-- The coordinates shared by the exterior tests, including the interior names. -/
def decodedExterior (x : r.1.Seeds × MarkedSample d) : NamedExterior C d :=
  V.normalize (fun a ↦ x.1.2.2 (V.core a), x.2)

theorem measurable_decodedExterior : Measurable V.decodedExterior := by
  apply V.normalize_law.measurable.comp
  refine (Measurable.of_eval fun a ↦ ?_).prodMk measurable_snd
  exact (measurable_pi_apply (V.core a)).comp
    (measurable_snd.comp (measurable_snd.comp measurable_fst))

theorem mem_test_iff (W : BudWeights p d) {o : C.inside} {J : C.inside → Finset ℕ}
    {E : Set (NamedExterior C d)} {x : r.1.Seeds × MarkedSample d} :
    x ∈ V.test W o J E ↔ x ∈ V.test W o J Set.univ ∧ V.decodedExterior x ∈ E := by
  change (_ ∧ V.decodedExterior x ∈ E) ↔ (_ ∧ True) ∧ V.decodedExterior x ∈ E
  rw [and_true]

end ReadingSeedView

abbrev completionReadings {o : C.inside} {J : C.inside → Finset ℕ}
    {δ : C.inside → ℕ → Dir d} (p : CriticalOffspring) (M : Completion d C o J δ) :
    Set (Reading C d) :=
  Set.range (M.routes.assemble (k := (exists_bud_offspring_count p).choose) M.dir M.tag)

/-- Original undirected bond labels, in the order used by `readingTree`. -/
def slotBondLabel (a b : C.inside) : ℕ := Nat.pair (min a.val b.val) (max a.val b.val)

/-- The undirected graph on occupied slots, before contracting the fixed forest. -/
def slotGraph (C : NamedCut) (T : Finset ℕ) : SimpleGraph C.inside where
  Adj a b := a ≠ b ∧ slotBondLabel a b ∈ T
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [slotBondLabel, min_comm, max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem slotBondLabel_eq_iff {a b u v : C.inside} :
    slotBondLabel a b = slotBondLabel u v ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  constructor
  · intro he
    have h := Nat.pair_eq_pair.mp he
    rcases le_total a.val b.val with hab | hab <;> rcases le_total u.val v.val with huv | huv
    · simp only [min_eq_left hab, max_eq_right hab, min_eq_left huv, max_eq_right huv] at h
      exact Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    · simp only [min_eq_left hab, max_eq_right hab, min_eq_right huv, max_eq_left huv] at h
      exact Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    · simp only [min_eq_right hab, max_eq_left hab, min_eq_left huv, max_eq_right huv] at h
      exact Or.inr ⟨Subtype.ext h.2, Subtype.ext h.1⟩
    · simp only [min_eq_right hab, max_eq_left hab, min_eq_right huv, max_eq_left huv] at h
      exact Or.inl ⟨Subtype.ext h.2, Subtype.ext h.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp only [slotBondLabel, min_comm, max_comm]

private theorem slotGraph_insert_bond (F : Finset ℕ) (u v : C.inside) :
    slotGraph C (insert (slotBondLabel u v) F) = slotGraph C F ⊔ SimpleGraph.edge u v := by
  ext a b
  change (a ≠ b ∧ slotBondLabel a b ∈ insert (slotBondLabel u v) F) ↔
    (a ≠ b ∧ slotBondLabel a b ∈ F) ∨ (SimpleGraph.edge u v).Adj a b
  rw [Finset.mem_insert, slotBondLabel_eq_iff, SimpleGraph.edge_adj]
  tauto

/-- If the forest stays inside the two sides of a cut, replacing its single
crossing edge by another crossing edge preserves the finite tree. -/
theorem slotGraph_switch (F : Finset ℕ) (S : Set C.inside) {u v u' v' : C.inside}
    (hu : u ∈ S) (hv : v ∉ S) (hu' : u' ∈ S) (hv' : v' ∉ S)
    (hF : ∀ a b, (slotGraph C F).Adj a b → (a ∈ S ↔ b ∈ S))
    (hT : (slotGraph C (insert (slotBondLabel u v) F)).IsTree) :
    (slotGraph C (insert (slotBondLabel u' v') F)).IsTree := by
  rw [slotGraph_insert_bond] at hT ⊢
  let H := slotGraph C F
  have side {a b : C.inside} (h : H.Reachable a b) : a ∈ S ↔ b ∈ S := by
    obtain ⟨w⟩ := h
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hF a b hab).trans ih
  have splitWalk {a b : C.inside} (w : (H ⊔ SimpleGraph.edge u v).Walk a b) :
      H.Reachable u a ∨ H.Reachable v a → H.Reachable u b ∨ H.Reachable v b := by
    induction w with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro h
      apply ih
      rcases hab with hH | he
      · exact h.imp (fun p ↦ p.trans hH.reachable) (fun p ↦ p.trans hH.reachable)
      · obtain ⟨(⟨_, rfl⟩ | ⟨_, rfl⟩), _⟩ := (SimpleGraph.edge_adj ..).mp he
        · exact Or.inr SimpleGraph.Reachable.rfl
        · exact Or.inl SimpleGraph.Reachable.rfl
  have fromEnd (a : C.inside) : H.Reachable u a ∨ H.Reachable v a :=
    splitWalk (hT.connected u a).some (Or.inl SimpleGraph.Reachable.rfl)
  have left : H.Reachable u u' := (fromEnd u').resolve_right fun h ↦ hv ((side h).mpr hu')
  have right : H.Reachable v v' := (fromEnd v').resolve_left fun h ↦ hv' ((side h).mp hu)
  have bridge : (H ⊔ SimpleGraph.edge u' v').Adj u' v' :=
    Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, fun e ↦ hv' (e ▸ hu')⟩)
  have uv : (H ⊔ SimpleGraph.edge u' v').Reachable u v :=
    (left.mono le_sup_left).trans (bridge.reachable.trans (right.symm.mono le_sup_left))
  have fromLeft (a : C.inside) : (H ⊔ SimpleGraph.edge u' v').Reachable u a :=
    (fromEnd a).elim (fun h ↦ h.mono le_sup_left) (fun h ↦ uv.trans (h.mono le_sup_left))
  let _ : Nonempty C.inside := ⟨u⟩
  exact ⟨⟨fun a b ↦ (fromLeft a).symm.trans (fromLeft b)⟩,
    (hT.isAcyclic.anti le_sup_left).sup_edge_of_not_reachable (fun h ↦ hv' ((side h).mp hu'))⟩

private abbrev namedOwner {z : MarkedSample d} (H : SampleNames p z) (x : Particle z.1.1) :=
  H.colonySlot (colonyOf 0 z.1 (marking p z) x)

private theorem endQuery_iff_owner {z : MarkedSample d} (H : SampleNames p z)
    (x : Particle z.1.1) (a : ℕ) :
    endQuery p z x.val (PublicData.slot d a) ↔ namedOwner H x = a :=
  (endQuery_iff p z x _).trans (H.fits_iff _ _)

private theorem bond_symm {z : MarkedSample d} {a b : ℕ} (h : bond p z a b) : bond p z b a := by
  obtain ⟨hne, x, y, hx, hy, hadj, h₁, h₂⟩ := h
  exact ⟨hne.symm, y, x, hy, hx, Or.symm hadj, h₂, h₁⟩

theorem slotGraph_internal_adj (z : MarkedSample d) (a b : C.inside) :
    (slotGraph C (internal (p := p) C z)).Adj a b ↔ bond p z a.val b.val := by
  suffices forward : ∀ a b : C.inside, a.val < b.val →
      ((slotGraph C (internal (p := p) C z)).Adj a b ↔ bond p z a.val b.val) by
    rcases lt_trichotomy a.val b.val with h | he | h
    · exact forward a b h
    · obtain rfl : a = b := Subtype.ext he
      exact ⟨fun h ↦ (h.1 rfl).elim, fun h ↦ (h.1 rfl).elim⟩
    · exact ⟨fun hb ↦ bond_symm ((forward b a h).mp hb.symm),
        fun hb ↦ ((forward b a h).mpr (bond_symm hb)).symm⟩
  intro a b hab
  have hn : a ≠ b := fun h ↦ hab.ne (congrArg Subtype.val h)
  change (a ≠ b ∧ slotBondLabel a b ∈ internal (p := p) C z) ↔ _
  rw [slotBondLabel, min_eq_left hab.le, max_eq_right hab.le, mem_internal, Nat.unpair_pair]
  simp only [a.property, b.property, hab, true_and]
  exact ⟨And.right, fun h ↦ ⟨hn, h⟩⟩

private theorem slotGraph_internal_adj_iff {z : MarkedSample d} (H : SampleNames p z)
    {a b : C.inside} : (slotGraph C (internal (p := p) C z)).Adj a b ↔
      a ≠ b ∧ ∃ x y : Particle z.1.1, ParticleAdj x y ∧ namedOwner H x = a.val ∧ namedOwner H y = b.val := by
  rw [slotGraph_internal_adj]
  constructor
  · rintro ⟨hne, x, y, hx, hy, h, h₁, h₂⟩
    exact ⟨fun eq ↦ hne (congrArg Subtype.val eq), ⟨x, hx⟩, ⟨y, hy⟩, h,
      (endQuery_iff_owner H ⟨x, hx⟩ _).mp h₁, (endQuery_iff_owner H ⟨y, hy⟩ _).mp h₂⟩
  · rintro ⟨hne, x, y, h, hx, hy⟩
    exact ⟨fun eq ↦ hne (Subtype.ext eq), x.val, y.val, x.property, y.property, h,
      (endQuery_iff_owner H x _).mpr hx, (endQuery_iff_owner H y _).mpr hy⟩

private theorem prefix_before_child {cut w : List ℕ} {i : ℕ} (hne : w ++ [i] ≠ cut) :
    (cut <+: w) ↔ cut <+: w ++ [i] := by
  refine ⟨fun h ↦ h.trans (List.prefix_append ..), fun h ↦ ?_⟩
  have hlen : cut.length ≤ w.length := by
    by_contra! hl
    exact hne (h.eq_of_length_le (by simp; omega)).symm
  rw [List.prefix_iff_eq_take] at h ⊢
  simpa only [List.take_append_of_le_length hlen] using h

private theorem slotGraph_child_isBridge {z : MarkedSample d} (H : SampleNames p z)
    {a b : C.inside} (hab : a ≠ b) {x y : Particle z.1.1} {j : ℕ}
    (hy : y.val = x.val ++ [j]) (hxSlot : namedOwner H x = a.val) (hySlot : namedOwner H y = b.val) :
    (slotGraph C (internal (p := p) C z)).IsBridge s(a, b) := by
  let G := slotGraph C (internal (p := p) C z)
  have apart : colonyOf 0 z.1 (marking p z) x ≠ colonyOf 0 z.1 (marking p z) y := by
    intro hh
    exact hab (Subtype.ext (hxSlot.symm.trans ((congrArg H.colonySlot hh).trans hySlot)))
  have agree {u v : Particle z.1.1} (ha : ParticleAdj u v) (he : s(u, v) ≠ s(x, y)) :
      (y.val <+: u.val) ↔ y.val <+: v.val := by
    have uniqueParent {l m : Particle z.1.1} {i : ℕ} (hm : m.val = l.val ++ [i])
        (hh : m.val = y.val) : l = x ∧ m = y :=
      ⟨Subtype.ext (List.append_singleton_inj.mp (hm.symm.trans (hh.trans hy))).1, Subtype.ext hh⟩
    rcases ha with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hn : v.val ≠ y.val := fun h ↦ he ((Sym2.eq_iff).mpr (Or.inl (uniqueParent hi h)))
      rw [hi] at hn ⊢
      exact prefix_before_child hn
    · have hn : u.val ≠ y.val := by
        intro hh
        obtain ⟨h₁, h₂⟩ := uniqueParent hi hh
        exact he ((Sym2.eq_iff).mpr (Or.inr ⟨h₂, h₁⟩))
      rw [hi] at hn ⊢
      exact (prefix_before_child hn).symm
  let below : MarkedColony p z → Prop :=
    Quot.lift (fun w : Particle z.1.1 ↦ y.val <+: w.val) fun u v h ↦ propext (agree h.1 (by
      intro he
      have same : colonyOf 0 z.1 (marking p z) u = colonyOf 0 z.1 (marking p z) v := Quot.sound h
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact apart same
      · exact apart same.symm))
  let side (q : C.inside) := ∃ w : Particle z.1.1, namedOwner H w = q.val ∧
    below (colonyOf 0 z.1 (marking p z) w)
  have mem_side (w : Particle z.1.1) {q : C.inside} (h : namedOwner H w = q.val) :
      side q ↔ y.val <+: w.val := by
    refine ⟨?_, fun hm ↦ ⟨w, h, hm⟩⟩
    rintro ⟨v, hv, hb⟩
    rw [H.colonySlot_injective (hv.trans h.symm)] at hb
    exact hb
  have sameSide {u v} (h : (G.deleteEdges {s(a, b)}).Adj u v) : side u ↔ side v := by
    obtain ⟨huv, hne⟩ := h
    obtain ⟨_, l, m, hadj, hl, hm⟩ := (slotGraph_internal_adj_iff H).mp huv
    have hn : s(l, m) ≠ s(x, y) := by
      intro he
      apply hne
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      refine ⟨?_, huv.1⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (hl.symm.trans hxSlot), Subtype.ext (hm.symm.trans hySlot)⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (hl.symm.trans hySlot), Subtype.ext (hm.symm.trans hxSlot)⟩)
    exact (mem_side l hl).trans ((agree hadj hn).trans (mem_side m hm).symm)
  have walk_sameSide {u v} (w : (G.deleteEdges {s(a, b)}).Walk u v) : side u ↔ side v := by
    induction w with
    | nil => rfl
    | cons h w ih => exact (sameSide h).trans ih
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have hh := (mem_side x hxSlot).mp ((walk_sameSide w).mpr ((mem_side y hySlot).mpr (List.prefix_refl _)))
  have hl := hh.length_le
  simp [hy] at hl

/-- The named edges of a physical reading form a tree. Its connectivity
comes from the particle prefix, and a child-subtree cut witnesses that
each remaining colony bond is a bridge. -/
theorem slotGraph_readingTree_isTree (W : BudWeights p d) {z : MarkedSample d} (H : SampleNames p z)
    {B : Finset ℕ} (hc : z ∈ selected W B C) {r : Reading C d}
    (hr : z ∈ readingEvent (p := p) C r) : (slotGraph C (readingTree C r)).IsTree := by
  rw [readingTree_eq W H hc hr]
  let G := slotGraph C (internal (p := p) C z)
  have root_mem : [] ∈ r.1.tree.parents := (r.1.tree.rootSide []).mpr
    ⟨root_mem_ordinaryTree _, fun h ↦ r.1.tree.exit_nonempty (by simpa using h)⟩
  let u₀ : r.1.tree.parents := ⟨[], root_mem⟩
  let _ : Nonempty C.inside := ⟨r.2 u₀⟩
  let x (u : r.1.tree.parents) : Particle z.1.1 := ⟨u.val,
    ((r.1.tree.rootSide_exact ((r.1.mem_event z).mp hr.1).1 u.val).mp u.property).1⟩
  have hslot (u : r.1.tree.parents) : namedOwner H (x u) = (r.2 u).val :=
    (endQuery_iff_owner H (x u) _).mp (hr.2.2.2 u)
  have hreach (w : List ℕ) (hw : w ∈ r.1.tree.parents) : G.Reachable (r.2 u₀) (r.2 ⟨w, hw⟩) := by
    induction w using List.reverseRecOn with
    | nil => exact SimpleGraph.Reachable.rfl
    | append_singleton v i ih =>
      obtain ⟨hv, htail⟩ := (r.1.tree.rootSide (v ++ [i])).mp hw
      have hprev : v ∈ r.1.tree.parents := (r.1.tree.rootSide v).mpr
        ⟨Descriptive.Tree.mem_of_append hv, fun h ↦ htail (h.trans (List.prefix_append ..))⟩
      let a : r.1.tree.parents := ⟨v, hprev⟩
      let b : r.1.tree.parents := ⟨v ++ [i], hw⟩
      by_cases he : r.2 a = r.2 b
      · exact he ▸ ih hprev
      · exact (ih hprev).trans ((slotGraph_internal_adj_iff H).mpr
          ⟨he, x a, x b, Or.inl ⟨i, rfl⟩, hslot a, hslot b⟩).reachable
  have fromRoot (a : C.inside) : G.Reachable (r.2 u₀) a := by
    obtain ⟨u, hu⟩ := exists_readingCore W H hc hr a
    exact hu.1 ▸ hreach u.val u.property
  refine ⟨⟨fun a b ↦ (fromRoot a).symm.trans (fromRoot b)⟩, ?_⟩
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro a b hab
  obtain ⟨hne, x, y, (⟨j, hj⟩ | ⟨j, hj⟩), hx, hy⟩ := (slotGraph_internal_adj_iff H).mp hab
  · exact slotGraph_child_isBridge H hne hj hx hy
  · rw [Sym2.eq_swap]
    exact slotGraph_child_isBridge H hne.symm hj hy hx

def slotLabel (a : C.inside) : ℕ := a.val + 1

private theorem slotLabel_injective : Function.Injective (slotLabel (C := C)) := by
  intro a b h
  apply Subtype.ext
  exact Nat.succ.inj h

/-- Interior incidences use the neighbouring slot as their label. Zero
denotes the formal root incidence, and the outgoing incidence uses the
slot of the far endpoint. -/
def slotInventory (C : NamedCut) (T : Finset ℕ) (o a : C.inside) : Finset ℕ :=
  ((Finset.univ.filter fun b ↦ (slotGraph C T).Adj a b).image slotLabel ∪
    (if a = o then {0} else ∅)) ∪ (if a.val = C.near then {C.far + 1} else ∅)

private theorem mem_slotInventory {T : Finset ℕ} {o a : C.inside} {i : ℕ} :
    i ∈ slotInventory C T o a ↔
      (∃ b : C.inside, (slotGraph C T).Adj a b ∧ slotLabel b = i) ∨
      (a = o ∧ i = 0) ∨ (a.val = C.near ∧ i = C.far + 1) := by
  have ho : i ∈ (if a = o then {0} else ∅ : Finset ℕ) ↔ a = o ∧ i = 0 := by
    by_cases h : a = o <;> simp [h]
  have hn : i ∈ (if a.val = C.near then {C.far + 1} else ∅ : Finset ℕ) ↔
      a.val = C.near ∧ i = C.far + 1 := by
    by_cases h : a.val = C.near <;> simp [h]
  simp only [slotInventory, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, ho, hn, or_assoc]

section Routes

variable {T : Finset ℕ} (hT : (slotGraph C T).IsTree) (o : C.inside)

def rootedPath (v : C.inside) : (slotGraph C T).Walk o v :=
  (hT.existsUnique_path o v).exists.choose

private theorem rootedPath_isPath (v : C.inside) : (rootedPath hT o v).IsPath :=
  (hT.existsUnique_path o v).exists.choose_spec

def slotRoute (v : C.inside) : List ℕ :=
  (rootedPath hT o v).support.tail.map slotLabel

def routeParent (v : C.inside) : C.inside := (rootedPath hT o v).penultimate

theorem slotRoute_root : slotRoute hT o o = [] := by
  have hp : rootedPath hT o o = .nil :=
    (hT.existsUnique_path o o).unique (rootedPath_isPath hT o o) SimpleGraph.Walk.IsPath.nil
  simp [slotRoute, hp]

private theorem routeParent_adj {v : C.inside} (hv : v ≠ o) :
    (slotGraph C T).Adj (routeParent hT o v) v :=
  (rootedPath hT o v).adj_penultimate (SimpleGraph.Walk.not_nil_of_ne hv.symm)

private theorem route_append_of_path_concat {v w : C.inside} (h : (slotGraph C T).Adj v w)
    (hp : rootedPath hT o w = (rootedPath hT o v).concat h) :
    slotRoute hT o w = slotRoute hT o v ++ [slotLabel w] := by
  unfold slotRoute
  rw [hp, SimpleGraph.Walk.support_concat]
  simp only [List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _), List.map_append, List.map_singleton]

theorem slotRoute_append {v : C.inside} (hv : v ≠ o) :
    slotRoute hT o v = slotRoute hT o (routeParent hT o v) ++ [slotLabel v] := by
  have hp : rootedPath hT o (routeParent hT o v) = (rootedPath hT o v).dropLast :=
    (hT.existsUnique_path o _).unique (rootedPath_isPath hT o _) (rootedPath_isPath hT o v).dropLast
  apply route_append_of_path_concat hT o (routeParent_adj hT o hv)
  rw [hp]
  exact (SimpleGraph.Walk.concat_dropLast (p := rootedPath hT o v) (routeParent_adj hT o hv)).symm

private theorem slotRoute_eq_nil_iff {v : C.inside} : slotRoute hT o v = [] ↔ v = o := by
  refine ⟨fun h ↦ ?_, fun hv ↦ hv ▸ slotRoute_root hT o⟩
  by_contra hv
  rw [slotRoute_append hT o hv] at h
  simp at h

private theorem slotRoute_injective : Function.Injective (slotRoute hT o) := by
  intro a b h
  by_cases ha : a = o
  · exact ha.trans ((slotRoute_eq_nil_iff hT o).mp (h.symm.trans (ha ▸ slotRoute_root hT o))).symm
  by_cases hb : b = o
  · exact (ha ((slotRoute_eq_nil_iff hT o).mp (h.trans (hb ▸ slotRoute_root hT o)))).elim
  rw [slotRoute_append hT o ha, slotRoute_append hT o hb] at h
  exact slotLabel_injective (List.append_singleton_inj.mp h).2

theorem slotRoute_child {v w : C.inside} {i : ℕ} :
    slotRoute hT o w = slotRoute hT o v ++ [i] ↔
      w ≠ o ∧ routeParent hT o w = v ∧ i = slotLabel w := by
  constructor
  · intro h
    have hw : w ≠ o := by
      intro he
      rw [he, slotRoute_root] at h
      simp at h
    have hs := List.append_singleton_inj.mp ((slotRoute_append hT o hw).symm.trans h)
    exact ⟨hw, slotRoute_injective hT o hs.1, hs.2.symm⟩
  · rintro ⟨hw, hp, rfl⟩
    rw [slotRoute_append hT o hw, hp]

private theorem slotRoute_adj_iff {v w : C.inside} : (slotGraph C T).Adj v w ↔
    slotRoute hT o w = slotRoute hT o v ++ [slotLabel w] ∨
    slotRoute hT o v = slotRoute hT o w ++ [slotLabel v] := by
  constructor
  · intro h
    let a := hT.isAcyclic
    have hv := rootedPath_isPath hT o v
    have hw := rootedPath_isPath hT o w
    by_cases hmem : v ∈ (rootedPath hT o w).support
    · exact Or.inl (route_append_of_path_concat hT o h (a.path_concat hv hw h hmem))
    · exact Or.inr (route_append_of_path_concat hT o h.symm (a.path_concat hw hv h.symm
        (a.mem_support_of_ne_mem_support_of_adj_of_isPath hv hw h hmem)))
  · rintro (h | h)
    · obtain ⟨hw, hp, _⟩ := (slotRoute_child hT o).mp h
      exact hp ▸ routeParent_adj hT o hw
    · obtain ⟨hv, hp, _⟩ := (slotRoute_child hT o).mp h
      exact (hp ▸ routeParent_adj hT o hv).symm

def slotEntrance (v : C.inside) : ℕ :=
  if v = o then 0 else slotLabel (routeParent hT o v)

theorem slotEntrance_mem (v : C.inside) : slotEntrance hT o v ∈ slotInventory C T o v := by
  apply mem_slotInventory.mpr
  by_cases hv : v = o
  · exact Or.inr (Or.inl ⟨hv, ite_eq_left hv⟩)
  · exact Or.inl ⟨routeParent hT o v, (routeParent_adj hT o hv).symm, (ite_eq_right hv).symm⟩

theorem slotLabel_ne_far (hfar : C.far ∉ C.inside) (v : C.inside) :
    slotLabel v ≠ C.far + 1 :=
  fun h ↦ hfar (Nat.succ.inj h ▸ v.property)

theorem slotInventory_children (near : C.inside) (hn : near.val = C.near)
    (hfar : C.far ∉ C.inside) (v : C.inside) (i : ℕ) :
    i ∈ (slotInventory C T o v).erase (slotEntrance hT o v) ↔
      (∃ w, slotRoute hT o w = slotRoute hT o v ++ [i]) ∨
      slotRoute hT o v ++ [i] = slotRoute hT o near ++ [C.far + 1] := by
  rw [Finset.mem_erase, mem_slotInventory]
  constructor
  · rintro ⟨hne, hb | ⟨hv, hi⟩ | ⟨hv, hi⟩⟩
    · obtain ⟨w, hadj, rfl⟩ := hb
      rcases (slotRoute_adj_iff hT o).mp hadj with h | h
      · exact Or.inl ⟨w, h⟩
      · obtain ⟨hv, hp, _⟩ := (slotRoute_child hT o).mp h
        exact False.elim (hne (by simp [slotEntrance, hv, hp]))
    · exact False.elim (hne (by simp [slotEntrance, hv, hi]))
    · have hv' : v = near := Subtype.ext (hv.trans hn.symm)
      exact Or.inr (by rw [hv', hi])
  · rintro (⟨w, h⟩ | h)
    · obtain ⟨hw, hp, rfl⟩ := (slotRoute_child hT o).mp h
      refine ⟨?_, Or.inl ⟨w, hp ▸ routeParent_adj hT o hw, rfl⟩⟩
      intro he
      by_cases hv : v = o
      · simp [slotEntrance, hv, slotLabel] at he
      · have hp' := slotLabel_injective (show slotLabel w = slotLabel (routeParent hT o v) by
          simpa only [slotEntrance, ite_eq_right hv] using he)
        have hh := slotRoute_append hT o hv
        rw [← hp'] at hh
        have hl := congrArg List.length h
        have hl' := congrArg List.length hh
        simp only [List.length_append, List.length_singleton] at hl hl'
        omega
    · obtain ⟨hv, rfl⟩ := List.append_singleton_inj.mp h
      obtain rfl : v = near := slotRoute_injective hT o hv
      refine ⟨?_, Or.inr (Or.inr ⟨hn, rfl⟩)⟩
      by_cases hh : v = o
      · simp [slotEntrance, hh]
      · simpa only [slotEntrance, ite_eq_right hh] using (slotLabel_ne_far hfar (routeParent hT o v)).symm

def routeVertices : Finset (List ℕ) := Finset.univ.image (slotRoute hT o)

theorem mem_routeVertices {w : List ℕ} : w ∈ routeVertices hT o ↔ ∃ v, slotRoute hT o v = w := by
  simp only [routeVertices, Finset.mem_image, Finset.mem_univ, true_and]

def slotAtRoute (w : List ℕ) : C.inside :=
  let _ : Nonempty C.inside := ⟨o⟩
  Function.invFun (slotRoute hT o) w

theorem slotAtRoute_route (v : C.inside) : slotAtRoute hT o (slotRoute hT o v) = v :=
  let _ : Nonempty C.inside := ⟨o⟩
  Function.leftInverse_invFun (slotRoute_injective hT o) v

theorem route_slotAtRoute (w : routeVertices hT o) :
    slotRoute hT o (slotAtRoute hT o w.val) = w.val := by
  obtain ⟨v, hv⟩ := (mem_routeVertices hT o).mp w.property
  rw [← hv, slotAtRoute_route]

def namedTreeRoutes (hnear : C.near ∈ C.inside) (hfar : C.far ∉ C.inside) : ColonyRoutes where
  vertices := routeVertices hT o
  root := (mem_routeVertices hT o).mpr ⟨o, slotRoute_root hT o⟩
  parent v i hv := by
    obtain ⟨a, ha⟩ := (mem_routeVertices hT o).mp hv
    have hn : a ≠ o := by
      intro he
      rw [he, slotRoute_root] at ha
      simp at ha
    exact (mem_routeVertices hT o).mpr ⟨routeParent hT o a,
      (List.append_singleton_inj.mp ((slotRoute_append hT o hn).symm.trans ha)).1⟩
  out_parent := slotRoute hT o ⟨C.near, hnear⟩
  out_label := C.far + 1
  out_mem := (mem_routeVertices hT o).mpr ⟨_, rfl⟩
  terminal := slotRoute hT o ⟨C.near, hnear⟩ ++ [C.far + 1]
  terminal_eq := rfl
  terminal_outside := by
    rintro hw
    obtain ⟨a, ha⟩ := (mem_routeVertices hT o).mp hw
    exact slotLabel_ne_far hfar a ((slotRoute_child hT o).mp ha).2.2.symm
  inventory w := slotInventory C T o (slotAtRoute hT o w)
  entrance w := slotEntrance hT o (slotAtRoute hT o w)
  children w hw i := by
    obtain ⟨v, rfl⟩ := (mem_routeVertices hT o).mp hw
    rw [slotAtRoute_route, mem_routeVertices]
    exact slotInventory_children hT o ⟨C.near, hnear⟩ rfl hfar v i

def namedTreeTag : routeVertices hT o ≃ C.inside where
  toFun w := slotAtRoute hT o w.val
  invFun v := ⟨slotRoute hT o v, (mem_routeVertices hT o).mpr ⟨v, rfl⟩⟩
  left_inv w := Subtype.ext (route_slotAtRoute hT o w)
  right_inv := slotAtRoute_route hT o

/-- Orient a finite named tree from its named root and append the marked
outgoing incidence. Slot labels keep directions on the retained incidences
unchanged when the construction is applied to the other tree. -/
def namedTreeCompletion (hnear : C.near ∈ C.inside) (hfar : C.far ∉ C.inside)
    (J : C.inside → Finset ℕ) (δ : C.inside → ℕ → Dir d)
    (hJ : ∀ v, J v ⊆ slotInventory C T o v) : Completion d C o J δ where
  routes := namedTreeRoutes hT o hnear hfar
  tag := namedTreeTag hT o
  root_tag := by
    change slotAtRoute hT o [] = o
    rw [← slotRoute_root hT o, slotAtRoute_route]
  dir w := δ (slotAtRoute hT o w)
  entrance_mem v := slotEntrance_mem hT o _
  subset v := hJ _
  agree _ _ _ := rfl

theorem namedTreeCompletion_tree (hnear : C.near ∈ C.inside) (hfar : C.far ∉ C.inside)
    {J : C.inside → Finset ℕ} (δ : C.inside → ℕ → Dir d)
    (hJ : ∀ v, J v ⊆ slotInventory C T o v)
    (hLabels : ∀ j ∈ T, (Nat.unpair j).1 ∈ C.inside ∧ (Nat.unpair j).2 ∈ C.inside ∧
      (Nat.unpair j).1 < (Nat.unpair j).2) :
    let M := namedTreeCompletion hT o hnear hfar J δ hJ
    M.routes.diagramTree M.tag = T := by
  let M := namedTreeCompletion hT o hnear hfar J δ hJ
  have htag (v : M.routes.vertices) : slotRoute hT o (M.tag v) = v.val :=
    route_slotAtRoute hT o v
  have arc (v w : M.routes.vertices) :
      ((∃ i, w.val = v.val ++ [i]) ∨ ∃ i, v.val = w.val ++ [i]) ↔
        (slotGraph C T).Adj (M.tag v) (M.tag w) := by
    rw [slotRoute_adj_iff hT o]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · rw [← htag v, ← htag w] at hi
        have he := ((slotRoute_child hT o).mp hi).2.2
        exact Or.inl (he ▸ hi)
      · rw [← htag v, ← htag w] at hi
        have he := ((slotRoute_child hT o).mp hi).2.2
        exact Or.inr (he ▸ hi)
    · rintro (h | h)
      · exact Or.inl ⟨_, by simpa only [htag] using h⟩
      · exact Or.inr ⟨_, by simpa only [htag] using h⟩
  change M.routes.diagramTree M.tag = T
  ext j
  simp only [ColonyRoutes.diagramTree, Finset.mem_filter]
  constructor
  · rintro ⟨_, hlt, v, w, hv, hw, h⟩
    have hm := ((arc v w).mp h).2
    unfold slotBondLabel at hm
    rw [hv, hw, min_eq_left hlt.le, max_eq_right hlt.le, Nat.pair_unpair] at hm
    exact hm
  · intro hj
    obtain ⟨ha, hb, hlt⟩ := hLabels j hj
    let a : C.inside := ⟨(Nat.unpair j).1, ha⟩
    let b : C.inside := ⟨(Nat.unpair j).2, hb⟩
    have hab : (slotGraph C T).Adj a b := by
      refine ⟨fun h ↦ hlt.ne (congrArg Subtype.val h), ?_⟩
      simpa only [slotBondLabel, a, b, min_eq_left hlt.le, max_eq_right hlt.le, Nat.pair_unpair] using hj
    refine ⟨Finset.mem_image.mpr ⟨_, Finset.mem_product.mpr ⟨ha, hb⟩, Nat.pair_unpair j⟩, hlt,
      M.tag.symm a, M.tag.symm b, ?_, ?_, (arc _ _).mpr ?_⟩
    · rw [Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]
    · simpa only [Equiv.apply_symm_apply] using hab

end Routes

/-- Named data for a switch before the plane codes are assembled. A single
tree and the fact that both choices cross the same forest cut suffice. -/
structure SlotGluingData (d : ℕ) (C : NamedCut) (F : Finset ℕ) (e f : ℕ)
    (i : GluingIndex C) where
  near_inside : C.near ∈ C.inside
  far_outside : C.far ∉ C.inside
  side : Set C.inside
  forestSide : ∀ a b, (slotGraph C F).Adj a b → (a ∈ side ↔ b ∈ side)
  forestLabels : ∀ j ∈ F, (Nat.unpair j).1 ∈ C.inside ∧ (Nat.unpair j).2 ∈ C.inside ∧
    (Nat.unpair j).1 < (Nat.unpair j).2
  ends : Bool → C.inside × C.inside
  across : ∀ b, (ends b).1 ∈ side ∧ (ends b).2 ∉ side
  label : ∀ b, (bif b then f else e) = slotBondLabel (ends b).1 (ends b).2
  source : Bool
  tree : (slotGraph C (insert (bif source then f else e) F)).IsTree
  direction : C.inside → ℕ → Dir d
  retained : ∀ b a, i.2 a ⊆ slotInventory C (insert (bif b then f else e) F) i.1 a

namespace SlotGluingData

variable {i : GluingIndex C} (D : SlotGluingData d C F e f i)

include D in
omit [NeZero d] in
theorem branch_isTree (b : Bool) : (slotGraph C (insert (bif b then f else e) F)).IsTree := by
  have h := D.tree
  rw [D.label D.source] at h
  rw [D.label b]
  exact slotGraph_switch F D.side (D.across D.source).1 (D.across D.source).2
    (D.across b).1 (D.across b).2 D.forestSide h

include D in
omit [NeZero d] in
private theorem branch_labels (b : Bool) (j : ℕ) (hj : j ∈ insert (bif b then f else e) F) :
    (Nat.unpair j).1 ∈ C.inside ∧ (Nat.unpair j).2 ∈ C.inside ∧
      (Nat.unpair j).1 < (Nat.unpair j).2 := by
  rcases Finset.mem_insert.mp hj with h | h
  · rw [h, D.label b, slotBondLabel, Nat.unpair_pair]
    have hne : (D.ends b).1.val ≠ (D.ends b).2.val := fun he ↦
      (D.across b).2 (Subtype.ext he ▸ (D.across b).1)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨(D.ends b).1.property, (D.ends b).2.property, hlt⟩
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact ⟨(D.ends b).2.property, (D.ends b).1.property, hlt⟩
  · exact D.forestLabels j h

def completion (b : Bool) : Completion d C i.1 i.2 D.direction :=
  namedTreeCompletion (D.branch_isTree b) i.1 D.near_inside D.far_outside i.2 D.direction (D.retained b)

theorem completion_tree (b : Bool) : (D.completion b).routes.diagramTree (D.completion b).tag =
    insert (if b then f else e) F := by
  have h := namedTreeCompletion_tree (D.branch_isTree b) i.1 D.near_inside D.far_outside
    D.direction (D.retained b) (D.branch_labels b)
  cases b <;> simpa [completion] using h

end SlotGluingData

theorem slotInventory_mono {T T' : Finset ℕ} {o a : C.inside} (h : T ⊆ T') :
    slotInventory C T o a ⊆ slotInventory C T' o a := by
  intro i hi
  apply mem_slotInventory.mpr
  refine (mem_slotInventory.mp hi).imp ?_ id
  rintro ⟨b, hb, hlabel⟩
  exact ⟨b, ⟨hb.1, h hb.2⟩, hlabel⟩

theorem bond_sites_adj {z : MarkedSample d} (H : SampleNames p z) {a b : ℕ}
    (h : bond p z a b) : (lattice d).Adj (PublicData.slot d a).1 (PublicData.slot d b).1 := by
  obtain ⟨hne, w, v, hw, hv, hadj, ha, hb⟩ := h
  let x : Particle z.1.1 := ⟨w, hw⟩
  let y : Particle z.1.1 := ⟨v, hv⟩
  have apart : colonyOf 0 z.1 (marking p z) x ≠ colonyOf 0 z.1 (marking p z) y := by
    intro he
    exact hne (((endQuery_iff_owner H x a).mp ha).symm.trans
      ((congrArg H.colonySlot he).trans ((endQuery_iff_owner H y b).mp hb)))
  have hx := Incidence.carrier_isCore 0 z.1 (marking p z) (.edge x y hadj rfl apart.symm)
  have hy := Incidence.carrier_isCore 0 z.1 (marking p z) (.edge y x (Or.symm hadj) rfl apart)
  have eqA := (colonySite_core 0 z.1 (marking p z) hx).symm.trans ((endQuery_iff p z x _).mp ha).1
  have eqB := (colonySite_core 0 z.1 (marking p z) hy).symm.trans ((endQuery_iff p z y _).mp hb).1
  rw [← eqA, ← eqB]
  change (lattice d).Adj (position 0 z.1.2 w) (position 0 z.1.2 v)
  rcases hadj with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact position_child_adj 0 z.1.2 _ _
  · exact (position_child_adj 0 z.1.2 _ _).symm

/-- Extract the two finite completions' slot data from one viable physical
reading. The root and the retained labels are parameters, with the retained
labels drawn from the shared inventory. -/
def slotGluingData_of_reading (W : BudWeights p d) {A B : Finset ℕ} {z : MarkedSample d}
    (H : SampleNames p z) (hv : PublicData.viable (observe z W)) (hB : (gamma W).boundary z A = B)
    (he : e ∈ B) (hf : f ∈ B) (hF : Disjoint F B)
    (hc : z ∈ selected W B C) {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (b : Bool) (ht : readingTree C r = insert (bif b then f else e) F) (i : GluingIndex C)
    (δ : C.inside → ℕ → Dir d) (hJ : ∀ a, i.2 a ⊆ slotInventory C F i.1 a) :
    SlotGluingData d C F e f i := by
  let q := observe z W
  let side : Set C.inside := {a | PublicData.componentCode q a.val ∈ A}
  have hfit : C.Fits q (bond p z) (slots B) := hc.1
  obtain ⟨_, hslots, hinside, hNear, hFar, _, _⟩ := hfit
  have crossing (j : ℕ) : j ∈ B ↔
      ((PublicData.endpoints q j).1 ∈ A ∧ (PublicData.endpoints q j).2 ∉ A) ∨
      ((PublicData.endpoints q j).2 ∈ A ∧ (PublicData.endpoints q j).1 ∉ A) := by
    rw [← hB, (gamma W).mem_boundary]
    have hends : (markedGraph W).ends z j = PublicData.endpoints q j := ite_eq_left hv
    change (((markedGraph W).ends z j).1 ∈ A ∧ ((markedGraph W).ends z j).2 ∉ A) ∨
      (((markedGraph W).ends z j).2 ∈ A ∧ ((markedGraph W).ends z j).1 ∉ A) ↔ _
    rw [hends]
  have endData (j : ℕ) (hj : j ∈ B) : ∃ a b : C.inside,
      a ∈ side ∧ b ∉ side ∧ j = slotBondLabel a b := by
    have hs := (crossing j).mp hj
    have hne : (PublicData.endpoints q j).1 ≠ (PublicData.endpoints q j).2 := by
      intro heq
      rw [heq] at hs
      tauto
    obtain ⟨L⟩ := H.labelWitnessOfNonloop W j hne
    have ha : H.colonySlot L.left ∈ slots B := Finset.mem_biUnion.mpr ⟨j, hj, by simp [← L.label_eq, endpoints]⟩
    have hb : H.colonySlot L.right ∈ slots B := Finset.mem_biUnion.mpr ⟨j, hj, by simp [← L.label_eq, endpoints]⟩
    let a : C.inside := ⟨H.colonySlot L.left, hslots _ ha ((H.present_iff W _).mpr ⟨_, rfl⟩)⟩
    let b : C.inside := ⟨H.colonySlot L.right, hslots _ hb ((H.present_iff W _).mpr ⟨_, rfl⟩)⟩
    have hl : j = slotBondLabel a b := by
      simpa only [slotBondLabel, a, b, min_eq_left L.sorted.le, max_eq_right L.sorted.le] using L.label_eq.symm
    change (SampleNames.rawEnds (z := z) W j).1 ∈ A ∧ (SampleNames.rawEnds (z := z) W j).2 ∉ A ∨
      (SampleNames.rawEnds (z := z) W j).2 ∈ A ∧ (SampleNames.rawEnds (z := z) W j).1 ∉ A at hs
    rw [L.ends] at hs
    rcases hs with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · exact ⟨a, b, h₁, h₂, hl⟩
    · exact ⟨b, a, h₂, h₁, by simpa only [slotBondLabel, min_comm, max_comm] using hl⟩
  have ends (c : Bool) : ∃ a b : C.inside,
      a ∈ side ∧ b ∉ side ∧ (bif c then f else e) = slotBondLabel a b :=
    endData _ (by cases c <;> assumption)
  choose u v hu hv' hlabel using ends
  have hInternal : insert (bif b then f else e) F = internal (p := p) C z :=
    ht.symm.trans (readingTree_eq W H hc hr)
  have forestSide (a b : C.inside) (ha : (slotGraph C F).Adj a b) : a ∈ side ↔ b ∈ side := by
    have hInternalEdge : (slotGraph C (internal (p := p) C z)).Adj a b := by
      rw [← hInternal]
      exact ⟨ha.1, Finset.mem_insert_of_mem ha.2⟩
    have hd := bond_sites_adj H ((slotGraph_internal_adj z a b).mp hInternalEdge)
    have hp := hinside a.val a.property
    have hq := hinside b.val b.property
    have hnB : slotBondLabel a b ∉ B := (Finset.disjoint_left.mp hF) ha.2
    have hEq : a.val ≠ b.val := fun h ↦ ha.1 (Subtype.ext h)
    have hn := hnB ∘ (crossing _).mpr
    rcases lt_or_gt_of_ne hEq with hlt | hlt
    · simp only [slotBondLabel, min_eq_left hlt.le, max_eq_right hlt.le,
        PublicData.endpoints_pair hlt hd hp hq] at hn
      change (PublicData.componentCode q a.val ∈ A) ↔ (PublicData.componentCode q b.val ∈ A)
      tauto
    · simp only [slotBondLabel, min_eq_right hlt.le, max_eq_left hlt.le,
        PublicData.endpoints_pair hlt hd.symm hq hp] at hn
      change (PublicData.componentCode q a.val ∈ A) ↔ (PublicData.componentCode q b.val ∈ A)
      tauto
  refine ⟨hNear, hFar, side, forestSide, ?_, fun c ↦ (u c, v c), fun c ↦ ⟨hu c, hv' c⟩,
    hlabel, b, ht ▸ slotGraph_readingTree_isTree W H hc hr, δ, ?_⟩
  · intro j hj
    obtain ⟨h₁, h₂, h₃, _⟩ := (mem_internal (p := p) C z j).mp
      (hInternal ▸ Finset.mem_insert_of_mem hj)
    exact ⟨h₁, h₂, h₃⟩
  · intro c a
    exact (hJ a).trans (slotInventory_mono (Finset.subset_insert _ _))

/-- The finite diagrams and the common reading decoder, before any exterior
tests are assigned. The geometry for producing these diagrams comes from
the finite side of the cut, at paper lines 1773, 1777–1784 and 1794–1805. -/
structure PairedGluingDiagrams (p : CriticalOffspring) (d : ℕ) [NeZero d]
    (C : NamedCut) (F : Finset ℕ) (e f : ℕ) where
  index : Set (GluingIndex C)
  diagram : ∀ i : index, SlotGluingData d C F e f i.val
  view : ∀ r : Reading C d, Option (ReadingSeedView p r)
  supports_view : ∀ i b r, r ∈ completionReadings p ((diagram i).completion b) →
    ∃ V, view r = some V ∧ V.Matches ((diagram i).completion b)

namespace PairedGluingDiagrams

variable (D : PairedGluingDiagrams p d C F e f)

abbrev completion (i : D.index) (b : Bool) := (D.diagram i).completion b

/-- Plane readings in either branch of one prescribed pair of completions. -/
abbrev SupportedReading (i : D.index) :=
  {q : Bool × Reading C d // q.2 ∈ completionReadings p (D.completion i q.1)}

def supportedView (i : D.index) (q : D.SupportedReading i) : ReadingSeedView p q.val.2 :=
  (D.supports_view i q.val.1 q.val.2 q.property).choose

theorem view_eq_some (i : D.index) (q : D.SupportedReading i) :
    D.view q.val.2 = some (D.supportedView i q) :=
  (D.supports_view i q.val.1 q.val.2 q.property).choose_spec.1

theorem supported_readingTree (i : D.index) (q : D.SupportedReading i) :
    readingTree C q.val.2 = insert (if q.val.1 then f else e) F := by
  obtain ⟨code, hcode⟩ := q.property
  rw [← hcode, ColonyRoutes.assemble_tree, SlotGluingData.completion_tree]

/-- Prefix samples with the root and fixed-incidence labels of this diagram. -/
def compatible (W : BudWeights p d) (i : D.index) (q : D.SupportedReading i) :
    Set (MarkedSample d) :=
  q.val.2.1.event ∩ q.val.2.1.record ⁻¹' ((D.supportedView i q).test W i.val.1 i.val.2 Set.univ)

theorem measurable_compatible (W : BudWeights p d) (i : D.index) (q : D.SupportedReading i) :
    MeasurableSet (D.compatible W i q) :=
  q.val.2.1.measurableSet_event.inter (q.val.2.1.record_meas
    ((D.supportedView i q).test_meas W _ _ MeasurableSet.univ))

def exteriorRecord (i : D.index) (q : D.SupportedReading i) (z : MarkedSample d) :
    NamedExterior C d := (D.supportedView i q).decodedExterior (q.val.2.1.record z)

theorem measurable_exteriorRecord (i : D.index) (q : D.SupportedReading i) :
    Measurable (D.exteriorRecord i q) :=
  (D.supportedView i q).measurable_decodedExterior.comp q.val.2.1.record_meas

private def withExterior (E : D.index → Set (NamedExterior C d)) (hE : ∀ i, MeasurableSet (E i)) :
    GluingFamily p d C F e f where
  index := D.index
  datum i := ⟨(D.diagram i).direction, D.completion i, E i, hE i⟩
  tree i := (D.diagram i).completion_tree
  view := D.view
  supports_view := D.supports_view

private theorem mem_fibre (W : BudWeights p d) (E : D.index → Set (NamedExterior C d))
    (hE : ∀ i, MeasurableSet (E i)) (i : D.index) (q : D.SupportedReading i)
    {z : MarkedSample d} :
    z ∈ D.compatible W i q ∧ D.exteriorRecord i q z ∈ E i ↔
      q.val.2.1.record z ∈ (D.withExterior E hE).fibre W q.val.1 q.val.2 i ∧
        z ∈ q.val.2.1.event := by
  have hs : q.val.2 ∈ ((D.withExterior E hE).datum i).support q.val.1 := q.property
  unfold GluingFamily.fibre
  rw [ite_eq_left hs]
  dsimp only [withExterior]
  rw [D.view_eq_some i q, ReadingSeedView.mem_test_iff]
  exact ⟨fun h ↦ ⟨⟨h.1.2, h.2⟩, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1.1⟩, h.1.2⟩⟩

end PairedGluingDiagrams

/-- A viable physical reading determines the finite geometry for both branches. -/
structure PhysicalGluingSource (W : BudWeights p d) (A B : Finset ℕ) (C : NamedCut)
    (F : Finset ℕ) (e f : ℕ) where
  sample : MarkedSample d
  names : SampleNames p sample
  viable : PublicData.viable (observe sample W)
  boundary : (gamma W).boundary sample A = B
  selected_cut : sample ∈ selected W B C
  branch : Bool
  reading : Reading C d
  reads : sample ∈ readingEvent (p := p) C reading
  tree : readingTree C reading = insert (bif branch then f else e) F

/-- The index may record retained labels only on the shared forest, the
formal root incidence and the outgoing incidence. -/
def sharedGluingIndices (C : NamedCut) (F : Finset ℕ) : Set (GluingIndex C) :=
  {i | ∀ a, i.2 a ⊆ slotInventory C F i.1 a}

/-- The direction of an incidence is read from its two named slots. -/
def namedIncidenceDirection (a : C.inside) (i : ℕ) : Dir d :=
  if i = 0 then (0, true)
  else if h : ∃ g : Dir d, (PublicData.slot d a.val).1 + dirVec g = (PublicData.slot d (i - 1)).1 then
    h.choose
  else (0, true)

namespace PhysicalGluingSource

variable {W : BudWeights p d} {A B : Finset ℕ} (X : PhysicalGluingSource W A B C F e f)
  (he : e ∈ B) (hf : f ∈ B) (hF : Disjoint F B)

def diagram (i : sharedGluingIndices C F) : SlotGluingData d C F e f i.val :=
  slotGluingData_of_reading W X.names X.viable X.boundary he hf hF X.selected_cut X.reads
    X.branch X.tree i.val namedIncidenceDirection i.property

/-- One decoder per plane reading, valid on the explicitly constructed
completions. This is the finite decoding requirement at lines 1777–1784. -/
structure Decoder where
  view : ∀ r : Reading C d, Option (ReadingSeedView p r)
  supports_view : ∀ (i : sharedGluingIndices C F) b r, r ∈ completionReadings p ((X.diagram he hf hF i).completion b) →
    ∃ V, view r = some V ∧ V.Matches ((X.diagram he hf hF i).completion b)

def diagrams (V : X.Decoder he hf hF) : PairedGluingDiagrams p d C F e f where
  index := sharedGluingIndices C F
  diagram := X.diagram he hf hF
  view := V.view
  supports_view := V.supports_view

end PhysicalGluingSource

/-- The original gated and selected event on a single reading. -/
def physicalReading (W : BudWeights p d) (A B : Finset ℕ) (s : Set (PublicData d))
    (r : Reading C d) : Set (MarkedSample d) :=
  gate W A B s ∩ selected W B C ∩ readingEvent (p := p) C r

/-- Physical readings to which the public reconnection geometry applies. -/
def passingReading (W : BudWeights p d) (A B : Finset ℕ) (s : Set (PublicData d))
    (r : Reading C d) : Set (MarkedSample d) :=
  {z | PublicData.viable (observe z W)} ∩ physicalReading W A B s r

private theorem measurable_passingReading (W : BudWeights p d) (A B : Finset ℕ)
    {s : Set (PublicData d)} (hs : MeasurableSet s) (r : Reading C d) :
    MeasurableSet (passingReading W A B s r) :=
  (measurable_observe W (PublicData.measurableSet_viable)).inter
    (((gate_meas W A B hs).inter (measurable_selected W B C)).inter (reading_meas C r))

/-- Regularity of the physical readings used to construct a slot diagram. -/
def RegularGluingReadings (W : BudWeights p d) (A B : Finset ℕ) (s : Set (PublicData d))
    (C : NamedCut) (F : Finset ℕ) (e f : ℕ) : Prop :=
  ∀ b r, readingTree C r = insert (bif b then f else e) F →
    ∀ᵐ z ∂markedLaw p d, z ∈ physicalReading W A B s r →
      SampleNames p z ∧ PublicData.viable (observe z W)

/-- Paper lines 1773 and 1777–1784. A physical reading on either tree admits
the corresponding plane assembly with its decoded root and fixed labels. -/
def CoversPhysicalReadings (W : BudWeights p d) (A B : Finset ℕ) (s : Set (PublicData d))
    (D : PairedGluingDiagrams p d C F e f) : Prop :=
  ∀ b r, readingTree C r = insert (bif b then f else e) F →
    ∀ z, z ∈ physicalReading W A B s r → SampleNames p z → PublicData.viable (observe z W) →
      ∃ (i : D.index) (hr : r ∈ completionReadings p (D.completion i b)),
        z ∈ D.compatible W i ⟨(b, r), hr⟩

/-- Paper lines 1773, 1785, 1788–1791 and 1794–1805. Replay with the same
decoded exterior and fixed labels preserves the public observation and
bonds outside the switch slots. The new prefix must read the designated
near/far endpoints and the owners of its interior particles. -/
def ReconnectionExteriorAgreement (W : BudWeights p d) (A B : Finset ℕ) (s : Set (PublicData d))
    (D : PairedGluingDiagrams p d C F e f) : Prop :=
  ∀ (i : D.index) (q q' : D.SupportedReading i) (z z' : MarkedSample d),
    z ∈ D.compatible W i q → z' ∈ D.compatible W i q' → z ∈ passingReading W A B s q.val.2 →
    D.exteriorRecord i q z = D.exteriorRecord i q' z' →
      observe z W = observe z' W ∧
      (∀ a b, a ∉ slots B ∨ b ∉ slots B → (bond p z a b ↔ bond p z' a b)) ∧
      endQuery p z' q'.val.2.1.tree.exitWord.dropLast (PublicData.slot d C.near) ∧
      endQuery p z' q'.val.2.1.tree.exitWord (PublicData.slot d C.far) ∧
      ∀ u, endQuery p z' u.val (PublicData.slot d (q'.val.2.2 u).val)

private theorem gate_congr_observe (W : BudWeights p d) {z z' : MarkedSample d}
    (obs : observe z W = observe z' W) (A B : Finset ℕ) (s : Set (PublicData d)) :
    z ∈ gate W A B s ↔ z' ∈ gate W A B s := by
  have hr : (gamma W).root z = (gamma W).root z' := congrArg PublicData.completedRoot obs
  have hb (T : Finset ℕ) : (gamma W).boundary z T = (gamma W).boundary z' T := by
    ext j
    have ends := congrArg (fun q ↦ PublicData.completedEndpoints q j) obs
    have ht : (gamma W).tail z j = (gamma W).tail z' j := congrArg Prod.fst ends
    have hh : (gamma W).head z j = (gamma W).head z' j := congrArg Prod.snd ends
    simp only [(gamma W).mem_boundary, ht, hh]
  change (observe z W ∈ s ∧ supportedSide W z A ∧ (gamma W).boundary z A = B) ↔
    (observe z' W ∈ s ∧ supportedSide W z' A ∧ (gamma W).boundary z' A = B)
  simp only [obs, supportedSide, hr, hb]

private theorem passingReading_replay {W : BudWeights p d} {A B : Finset ℕ}
    {s : Set (PublicData d)} {D : PairedGluingDiagrams p d C F e f}
    (h : ReconnectionExteriorAgreement W A B s D) {i : D.index} {q q' : D.SupportedReading i}
    {z z' : MarkedSample d} (hc : z ∈ D.compatible W i q) (hc' : z' ∈ D.compatible W i q')
    (hz : z ∈ passingReading W A B s q.val.2) (he : D.exteriorRecord i q z = D.exteriorRecord i q' z') :
    z' ∈ passingReading W A B s q'.val.2 := by
  obtain ⟨obs, same, near, far, owners⟩ := h i q q' z z' hc hc' hz he
  have hgate : z ∈ gate W A B s := hz.2.1.1
  have viable : PublicData.viable (observe z' W) := by
    rw [← obs]
    exact hz.1
  exact ⟨viable, ⟨(gate_congr_observe W obs A B s).mp hgate,
    (selected_switch W obs same hz.1 hgate.2.2 C).mp hz.2.1.2⟩,
    hc'.1, near, far, owners⟩

/-- A Borel test of the common exterior follows from the pointwise replay
property. For each fixed key, separate the analytic images of passing and
failing samples across the countable collection of supported readings. -/
private theorem exterior_test {W : BudWeights p d} {A B : Finset ℕ} {s : Set (PublicData d)}
    (hs : MeasurableSet s) {D : PairedGluingDiagrams p d C F e f}
    (h : ReconnectionExteriorAgreement W A B s D) (i : D.index) :
    ∃ E : Set (NamedExterior C d), MeasurableSet E ∧
      ∀ q z, z ∈ D.compatible W i q →
        (D.exteriorRecord i q z ∈ E ↔ z ∈ passingReading W A B s q.val.2) := by
  let _ : StandardBorelSpace Name :=
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)).standardBorel
  let _ : StandardBorelSpace (MarkedSample d) := by
    unfold MarkedSample SpatialSample KestenSample OffspringField StepField MarkFields
    infer_instance
  let _ : StandardBorelSpace (NamedExterior C d) :=
    inferInstanceAs (StandardBorelSpace ((C.inside → Name) × MarkedSample d))
  let := upgradeStandardBorel (NamedExterior C d)
  let tested (U : D.SupportedReading i → Set (MarkedSample d)) : Set (NamedExterior C d) :=
    ⋃ q, D.exteriorRecord i q '' (D.compatible W i q ∩ U q)
  have analytic (U : D.SupportedReading i → Set (MarkedSample d))
      (hU : ∀ q, MeasurableSet (U q)) : AnalyticSet (tested U) :=
    AnalyticSet.iUnion fun q ↦ ((D.measurable_compatible W i q).inter (hU q)).analyticSet_image
      (D.measurable_exteriorRecord i q)
  let pass (q : D.SupportedReading i) := passingReading W A B s q.val.2
  have hpass (q : D.SupportedReading i) : MeasurableSet (pass q) :=
    measurable_passingReading W A B hs q.val.2
  have hdis : Disjoint (tested pass) (tested fun q ↦ (pass q)ᶜ) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨q, z, ⟨hc, hp⟩, he⟩ := Set.mem_iUnion.mp hx
    obtain ⟨q', z', ⟨hc', hn⟩, he'⟩ := Set.mem_iUnion.mp hx'
    exact hn (passingReading_replay h hc hc' hp (he.trans he'.symm))
  obtain ⟨E, hpos, hneg, hE⟩ := (analytic pass hpass).measurablySeparable
    (analytic (fun q ↦ (pass q)ᶜ) (fun q ↦ (hpass q).compl)) hdis
  refine ⟨E, hE, fun q z hc ↦ ⟨?_, ?_⟩⟩
  · intro hz
    by_contra hn
    exact Set.disjoint_left.mp hneg.symm hz (Set.mem_iUnion.mpr ⟨q, z, ⟨hc, hn⟩, rfl⟩)
  · intro hp
    exact hpos (Set.mem_iUnion.mpr ⟨q, z, ⟨hc, hp⟩, rfl⟩)

/-- Once the physical readings and exterior replay are established, the
same measurable exterior tests yield the required family on both trees. -/
theorem exists_gluingFamily_of_reconstruction (W : BudWeights p d)
    {A B : Finset ℕ} {s : Set (PublicData d)} (hs : MeasurableSet s)
    (D : PairedGluingDiagrams p d C F e f) (hRegular : RegularGluingReadings W A B s C F e f)
    (hCover : CoversPhysicalReadings W A B s D)
    (hReplay : ReconnectionExteriorAgreement W A B s D) :
    ∃ G : GluingFamily p d C F e f,
      ∀ (b : Bool) (r : Reading C d), readingTree C r = insert (if b then f else e) F →
        gate W A B s ∩ selected W B C ∩ readingEvent (p := p) C r =ᵐ[markedLaw p d]
          r.1.record ⁻¹' (⋃ i, G.fibre W b r i) ∩ r.1.event := by
  choose E hE htest using exterior_test hs hReplay
  let G := D.withExterior E hE
  refine ⟨G, fun b r hr ↦ ?_⟩
  have htree : readingTree C r = insert (bif b then f else e) F := by
    cases b <;> simpa using hr
  filter_upwards [hRegular b r htree] with z hz
  apply propext
  constructor
  · intro hp
    obtain ⟨H, hv⟩ := hz hp
    obtain ⟨i, hr', hc⟩ := hCover b r htree z hp H hv
    let q : D.SupportedReading i := ⟨(b, r), hr'⟩
    have hf := (D.mem_fibre W E hE i q).mp ⟨hc, (htest i q z hc).mpr ⟨hv, hp⟩⟩
    exact ⟨Set.mem_iUnion.mpr ⟨i, hf.1⟩, hf.2⟩
  · rintro ⟨hunion, hprefix⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hunion
    have hsupport : r ∈ (G.datum i).support b := by
      by_contra h
      simp [GluingFamily.fibre, h] at hi
    let q : D.SupportedReading i := ⟨(b, r), hsupport⟩
    obtain ⟨hc, he⟩ := (D.mem_fibre W E hE i q).mpr ⟨hi, hprefix⟩
    exact ((htest i q z hc).mp he).2

private def emptyGluingFamily (p : CriticalOffspring) (d : ℕ) [NeZero d]
    (C : NamedCut) (F : Finset ℕ) (e f : ℕ) : GluingFamily p d C F e f where
  index := ∅
  datum i := i.property.elim
  tree i := i.property.elim
  view _ := none
  supports_view i := i.property.elim

/-- The regularity needed by the unrestricted dimension in
`GluingFibreIdentification`. In dimension at least six it is automatic. -/
def GluingReadingRegularity (W : BudWeights p d) : Prop :=
  ∀ (A B : Finset ℕ) (e f : ℕ), e ∈ B → f ∈ B → e < f →
    ∀ s : Set (PublicData d), PublicCylinder s → ∀ (C : NamedCut) (F : Finset ℕ), Disjoint F B →
      RegularGluingReadings W A B s C F e f

theorem gluingReadingRegularity_of_six_le (W : BudWeights p d) (hd : 6 ≤ d) :
    GluingReadingRegularity W := by
  intro A B e f _ _ _ s _ C F _ b r _
  filter_upwards [sampleNames_ae p (show 4 < d by omega), viable_ae p d hd W] with z H hv
  exact fun _ ↦ ⟨H, hv⟩

/-- The remaining physical reconstruction at paper lines 1773, 1777–1785
and 1788–1805. For the explicit rooted completions, supply the finite
incidence decoder, recover a plane code on each physical reading, and
verify the replay of the public record, outside bonds and slot queries. -/
def GluingDiagramReconstruction (W : BudWeights p d) : Prop :=
  ∀ (A B : Finset ℕ) (e f : ℕ) (he : e ∈ B) (hf : f ∈ B), e < f →
    ∀ s : Set (PublicData d), PublicCylinder s → ∀ (C : NamedCut) (F : Finset ℕ) (hF : Disjoint F B),
      ∀ X : PhysicalGluingSource W A B C F e f, ∃ V : X.Decoder he hf hF,
        let D := X.diagrams he hf hF V
        CoversPhysicalReadings W A B s D ∧ ReconnectionExteriorAgreement W A B s D

theorem gluingFibreIdentification_proved (W : BudWeights p d)
    (hRegular : GluingReadingRegularity W) (h : GluingDiagramReconstruction W) :
    GluingFibreIdentification W := by
  intro A B e f he hf hef s hs C F hF
  have hreg := hRegular A B e f he hf hef s hs C F hF
  by_cases hSource : Nonempty (PhysicalGluingSource W A B C F e f)
  · obtain ⟨X⟩ := hSource
    obtain ⟨V, hCover, hReplay⟩ := h A B e f he hf hef s hs C F hF X
    exact exists_gluingFamily_of_reconstruction W hs.measurable (X.diagrams he hf hF V) hreg hCover hReplay
  · refine ⟨emptyGluingFamily p d C F e f, fun b r hr ↦ ?_⟩
    have htree : readingTree C r = insert (bif b then f else e) F := by
      cases b <;> simpa using hr
    filter_upwards [hreg b r htree] with z hz
    apply propext
    constructor
    · intro hp
      obtain ⟨H, hv⟩ := hz hp
      exact (hSource ⟨⟨z, H, hv, hp.1.1.2.2, hp.1.2, b, r, hp.2, htree⟩⟩).elim
    · rintro ⟨hunion, _⟩
      obtain ⟨i, _⟩ := Set.mem_iUnion.mp hunion
      exact i.property.elim

theorem gluingFibreIdentification_of_six_le (W : BudWeights p d) (hd : 6 ≤ d)
    (h : GluingDiagramReconstruction W) : GluingFibreIdentification W :=
  gluingFibreIdentification_proved W (gluingReadingRegularity_of_six_le W hd) h

end NamedCut
end BRW.Recurrence

#print axioms BRW.Recurrence.DecoratedPrefix.restoreRecord_measurable
#print axioms BRW.Recurrence.DecoratedPrefix.restoreRecord_mem_event
#print axioms BRW.Recurrence.DecoratedPrefix.record_restoreRecord
#print axioms BRW.Recurrence.NamedCut.slotGluingData_of_reading
#print axioms BRW.Recurrence.NamedCut.gluingFibreIdentification_proved
#print axioms BRW.Recurrence.NamedCut.gluingFibreIdentification_of_six_le
