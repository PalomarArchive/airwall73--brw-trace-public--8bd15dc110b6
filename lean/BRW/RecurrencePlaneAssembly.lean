module

public import BRW.RecurrenceColonyWeights
public import BRW.RecurrencePrefixEnumeration

@[expose] public section

/-! Substitute local plane colony codes along the unique root paths in a
finite named tree. A route is the list of incidence labels on such a path.
Slots retain their plane order even if several bonds have the same direction. -/

noncomputable section
open LatticeProb
open scoped Classical ENNReal
namespace BRW.Recurrence
open Colonies

structure ColonyRoutes where
  vertices : Finset (List ℕ)
  root : [] ∈ vertices
  parent : ∀ v i, v ++ [i] ∈ vertices → v ∈ vertices
  terminal : List ℕ
  out_parent : List ℕ
  out_label : ℕ
  out_mem : out_parent ∈ vertices
  terminal_eq : terminal = out_parent ++ [out_label]
  terminal_outside : terminal ∉ vertices
  inventory : List ℕ → Finset ℕ
  entrance : List ℕ → ℕ
  children : ∀ v ∈ vertices, ∀ i, i ∈ (inventory v).erase (entrance v) ↔
    v ++ [i] ∈ vertices ∨ v ++ [i] = terminal

namespace ColonyRoutes
variable {d k : ℕ} [NeZero d] (S : ColonyRoutes)
    (dir : List ℕ → ℕ → Dir d) (cfg : List ℕ → PlaneColonyCode)
    (valid : ∀ v ∈ S.vertices, (cfg v).Valid k (S.inventory v) (dir v) (S.entrance v))

/-- One address block per named child. Only admissible labels are used. -/
def block (v : List ℕ) (i : ℕ) : List ℕ :=
  if h : ∃ t : (cfg v).Slot, (cfg v).slotLabel t = some i then
    h.choose.1.val ++ [h.choose.2.val] else []

def entry (v : List ℕ) : List ℕ :=
  List.reverseRecOn (motive := fun _ ↦ List ℕ) v [] fun p i w ↦ w ++ block cfg p i

private theorem entry_child (v : List ℕ) (i : ℕ) :
    entry cfg (v ++ [i]) = entry cfg v ++ block cfg v i := by
  simp only [entry,List.reverseRecOn_concat]

include valid

private theorem block_at {v : List ℕ} (hv : v ∈ S.vertices) (t : (cfg v).Slot) {i : ℕ}
    (ht : (cfg v).slotLabel t = some i) : block cfg v i = t.1.val ++ [t.2.val] := by
  have h := valid v hv
  have uniq := h.distinct_exits i (h.allowed_exits t i ht)
  let ex : ∃ s : (cfg v).Slot, (cfg v).slotLabel s = some i := ⟨t,ht⟩
  rw [block,dite_eq_left ex]
  exact congrArg (fun s : (cfg v).Slot ↦ s.1.val ++ [s.2.val]) (uniq.unique ex.choose_spec ht)

/-- A deterministic decoder. On legal slots one advances inside the local
plane tree or crosses the indicated named incidence and resets to its root. -/
private def advance (x : List ℕ × List ℕ) (j : ℕ) : List ℕ × List ℕ :=
  if h : x.2 ∈ (cfg x.1).1 then
    match ((cfg x.1).2 ⟨x.2,h⟩).2[j]? with
    | some none => (x.1,x.2 ++ [j])
    | some (some i) => (x.1 ++ [i],[])
    | none => x
  else x

private theorem scan_inside {v : List ℕ} (hv : v ∈ S.vertices) (w : List ℕ)
    (hw : w ∈ (cfg v).1) : w.foldl (advance cfg) (v,[]) = (v,w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w j ih =>
    have hp := (valid v hv).parent_mem ⟨_,hw⟩ (by simp)
    have hmem : w ∈ (cfg v).1 := by simpa using hp
    have hl := ((valid v hv).internal_children ⟨w,hmem⟩ j).mp hw
    simp [List.foldl_append,ih hmem,advance,hmem,hl]

private theorem scan_block {v : List ℕ} (hv : v ∈ S.vertices) {i : ℕ}
    (hi : i ∈ (S.inventory v).erase (S.entrance v)) :
    (block cfg v i).foldl (advance cfg) (v,[]) = (v ++ [i],[]) := by
  obtain ⟨t,ht,_⟩ := (valid v hv).distinct_exits i hi
  have hl : ((cfg v).2 t.1).2[t.2.val]? = some (some i) := by
    rw [List.getElem?_eq_getElem t.2.isLt]
    exact congrArg some ht
  rw [block_at S dir cfg valid hv t ht,List.foldl_append,scan_inside S dir cfg valid hv _ t.1.property]
  change advance cfg (v,t.1.val) t.2.val = _
  simp only [advance,dite_eq_left t.1.property,hl]

private theorem scan_entry (v : List ℕ) (hv : v ∈ S.vertices) :
    (entry cfg v).foldl (advance cfg) ([],[]) = (v,[]) := by
  induction v using List.reverseRecOn with
  | nil => simp [entry]
  | append_singleton v i ih =>
    have hp := S.parent v i hv
    rw [entry_child,List.foldl_append,ih hp,scan_block S dir cfg valid hp ((S.children v hp i).mpr (.inl hv))]

private theorem scan_terminal :
    (entry cfg S.terminal).foldl (advance cfg) ([],[]) = (S.terminal,[]) := by
  rw [S.terminal_eq,entry_child,List.foldl_append,scan_entry S dir cfg valid _ S.out_mem,
    scan_block S dir cfg valid S.out_mem ((S.children _ S.out_mem _).mpr (.inr S.terminal_eq.symm))]

abbrev LocalParticle := (v : S.vertices) × (cfg v.val).1

def address (x : LocalParticle S cfg) := entry cfg x.1.val ++ x.2.val

theorem address_injective : Function.Injective (address S cfg) := by
  have decode (x : LocalParticle S cfg) : (address S cfg x).foldl (advance cfg) ([],[]) =
      (x.1.val,x.2.val) := by
    rw [address,List.foldl_append,scan_entry S dir cfg valid _ x.1.property,
      scan_inside S dir cfg valid x.1.property _ x.2.property]
  rintro ⟨v,u⟩ ⟨w,b⟩ hh
  have he := (decode ⟨v,u⟩).symm.trans ((congrArg (fun l ↦ List.foldl (advance cfg) ([],[]) l) hh).trans
    (decode ⟨w,b⟩))
  obtain rfl : v = w := Subtype.ext (congrArg Prod.fst he)
  exact congrArg (Sigma.mk v) (Subtype.ext (congrArg Prod.snd he))

def parents : Finset (List ℕ) := Finset.univ.image (address S cfg)

def allocation : LocalParticle S cfg ≃ parents S cfg :=
  Equiv.ofBijective (fun x ↦ ⟨address S cfg x, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h ↦ address_injective S dir cfg valid (congrArg Subtype.val h), fun w ↦ by
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp w.property
      exact ⟨x,Subtype.ext hx⟩⟩

def degree (w : List ℕ) :=
  if h : w ∈ parents S cfg then
    let x := (allocation S dir cfg valid).symm ⟨w,h⟩
    ((cfg x.1.val).2 x.2).2.length
  else 0

theorem degree_address (x : LocalParticle S cfg) :
    degree S dir cfg valid (address S cfg x) = ((cfg x.1.val).2 x.2).2.length := by
  have h := ((allocation S dir cfg valid) x).property
  change address S cfg x ∈ parents S cfg at h
  rw [degree,dite_eq_left h]
  change ((cfg _).2 (((allocation S dir cfg valid).symm ((allocation S dir cfg valid) x)).2)).2.length = _
  rw [Equiv.symm_apply_apply]

theorem terminal_out : entry cfg S.terminal ∉ parents S cfg := by
  intro hw
  obtain ⟨x,_,he⟩ := Finset.mem_image.mp hw
  have h := congrArg (fun l ↦ List.foldl (advance cfg) ([],[]) l) he
  simp only [address,List.foldl_append,scan_entry S dir cfg valid _ x.1.property,
    scan_inside S dir cfg valid x.1.property _ x.2.property,scan_terminal S dir cfg valid] at h
  have heq : x.1.val = S.terminal := congrArg Prod.fst h
  exact S.terminal_outside (heq ▸ x.1.property)

theorem root_parent : [] ∈ parents S cfg := by
  let x : LocalParticle S cfg := ⟨⟨[],S.root⟩,⟨[],(valid [] S.root).root_mem⟩⟩
  exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,by simp [address,x,entry]⟩

/-- The successor relation on the glued addresses includes precisely the
legal child slots. The terminal has no prescribed offspring. -/
private theorem child {w : List ℕ} (hw : w ∈ parents S cfg) (j : ℕ) :
    j < degree S dir cfg valid w →
    w ++ [j] ∈ parents S cfg ∨ w ++ [j] = entry cfg S.terminal := by
  obtain ⟨⟨⟨v,hv⟩,u⟩,_,rfl⟩ := Finset.mem_image.mp hw
  let x : LocalParticle S cfg := ⟨⟨v,hv⟩,u⟩
  rw [degree_address S dir cfg valid]
  intro hj
  let t : (cfg v).Slot := ⟨u,⟨j,hj⟩⟩
  cases he : (cfg v).slotLabel t with
  | none =>
    have hget : ((cfg v).2 u).2[j]? = some none := by
      rw [List.getElem?_eq_getElem hj]; exact congrArg some he
    have hm := ((valid v hv).internal_children u j).mpr hget
    exact Or.inl (Finset.mem_image.mpr ⟨⟨⟨v,hv⟩,⟨_,hm⟩⟩,Finset.mem_univ _,List.append_assoc .. |>.symm⟩)
  | some i =>
    have hi := (valid v hv).allowed_exits t i he
    have eq : address S cfg x ++ [j] = entry cfg (v ++ [i]) := by
      rw [entry_child,block_at S dir cfg valid hv t he]
      exact List.append_assoc ..
    rcases (S.children v hv i).mp hi with hm | hm
    · exact Or.inl (Finset.mem_image.mpr ⟨⟨⟨_,hm⟩,⟨[],(valid _ hm).root_mem⟩⟩,Finset.mem_univ _,
        (List.append_nil _).trans eq.symm⟩)
    · exact Or.inr (hm ▸ eq)

abbrev legal (w : List ℕ) := w ∈ ordinaryTree (degree S dir cfg valid)

private theorem legal_inside {v : List ℕ} (hv : v ∈ S.vertices)
    (hstart : legal S dir cfg valid (entry cfg v)) (w : List ℕ) (hw : w ∈ (cfg v).1) :
    legal S dir cfg valid (entry cfg v ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using hstart
  | append_singleton w j ih =>
    have hp : w ∈ (cfg v).1 := by
      simpa using (valid v hv).parent_mem ⟨_,hw⟩ (by simp)
    rw [← List.append_assoc]
    apply (child_mem_ordinaryTree ..).mpr
    refine ⟨ih hp,?_⟩
    let x : LocalParticle S cfg := ⟨⟨v,hv⟩,⟨w,hp⟩⟩
    change j < degree S dir cfg valid (address S cfg x)
    rw [degree_address]
    exact (List.getElem?_eq_some_iff.mp (((valid v hv).internal_children ⟨w,hp⟩ j).mp hw)).choose

theorem legal_next {v : List ℕ} (hv : v ∈ S.vertices)
    (hstart : legal S dir cfg valid (entry cfg v)) (i : ℕ) (hi : i ∈ (S.inventory v).erase (S.entrance v)) :
    legal S dir cfg valid (entry cfg (v ++ [i])) := by
  obtain ⟨t,ht,_⟩ := (valid v hv).distinct_exits i hi
  rw [entry_child,block_at S dir cfg valid hv t ht,← List.append_assoc]
  apply (child_mem_ordinaryTree ..).mpr
  refine ⟨legal_inside S dir cfg valid hv hstart _ t.1.property,?_⟩
  change t.2.val < degree S dir cfg valid (address S cfg ⟨⟨v,hv⟩,t.1⟩)
  rw [degree_address]
  exact t.2.isLt

theorem legal_entry (v : List ℕ) (hv : v ∈ S.vertices) :
    legal S dir cfg valid (entry cfg v) := by
  induction v using List.reverseRecOn with
  | nil => simpa only [entry,List.reverseRecOn_nil] using root_mem_ordinaryTree (degree S dir cfg valid)
  | append_singleton v j ih =>
    have hp := S.parent v j hv
    exact legal_next S dir cfg valid hp (ih hp) j ((S.children v hp j).mpr (.inl hv))

theorem legal_parent {w : List ℕ} (h : w ∈ parents S cfg) : legal S dir cfg valid w := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
  exact legal_inside S dir cfg valid x.1.property (legal_entry S dir cfg valid _ x.1.property) _ x.2.property

theorem legal_cases (w : List ℕ) (hw : legal S dir cfg valid w) :
    w ∈ parents S cfg ∨ w = entry cfg S.terminal := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl (root_parent S dir cfg valid)
  | append_singleton w j ih =>
    obtain ⟨hp,hj⟩ := (child_mem_ordinaryTree ..).mp hw
    rcases ih hp with h | h
    · exact child S dir cfg valid h j hj
    · subst w
      simp [degree,terminal_out S dir cfg valid] at hj

/-- The plane prefix obtained by gluing the local codes. In particular the
allocation and degree hypotheses in the physical prefix mass computation
hold for this construction. -/
def planePrefix : PlaneCutPrefix where
  parents := parents S cfg
  degree := degree S dir cfg valid
  zero_outside := fun w hw ↦ by simp [degree,hw]
  exitWord := entry cfg S.terminal
  exit_nonempty := fun h ↦ terminal_out S dir cfg valid (h ▸ root_parent S dir cfg valid)
  legal := by
    have h := legal_next S dir cfg valid S.out_mem (legal_entry S dir cfg valid _ S.out_mem)
      S.out_label ((S.children _ S.out_mem _).mpr (.inr S.terminal_eq.symm))
    rwa [← S.terminal_eq] at h
  rootSide := by
    intro w
    constructor
    · intro hw
      refine ⟨legal_parent S dir cfg valid hw,?_⟩
      rintro ⟨l,rfl⟩
      cases l with
      | nil => exact terminal_out S dir cfg valid (by simpa using hw)
      | cons j l =>
        have hx := legal_parent S dir cfg valid hw
        change entry cfg S.terminal ++ j :: l ∈ ordinaryTree _ at hx
        rw [← List.singleton_append,← List.append_assoc] at hx
        have hj := ((child_mem_ordinaryTree ..).mp (Descriptive.Tree.mem_of_append hx)).2
        simp [degree,terminal_out S dir cfg valid] at hj
    · rintro ⟨hl,hn⟩
      exact (legal_cases S dir cfg valid w hl).elim id (fun h ↦ (hn (h ▸ List.prefix_refl _)).elim)

def incoming (w : List ℕ) : Dir d :=
  if hn : w ≠ [] then
    if hp : w.dropLast ∈ parents S cfg then
      let x := (allocation S dir cfg valid).symm ⟨_,hp⟩
      match ((cfg x.1.val).2 x.2).2[w.getLast hn]? with
      | some (some i) => dir x.1.val i
      | _ => (0,decide (Even x.2.val.length))
    else (0,true)
  else (0,true)

def decorated : DecoratedPrefix d where
  tree := planePrefix S dir cfg valid
  dir w := incoming S dir cfg valid w.val
  coin w := let x := (allocation S dir cfg valid).symm w
            ((cfg x.1.val).2 x.2).1

private def destinations := (insert S.terminal S.vertices).erase []

omit valid in
private theorem edge_count :
    (∑ v : S.vertices, ((S.inventory v.val).erase (S.entrance v.val)).card) = S.vertices.card := by
  let E := (v : S.vertices) × ((S.inventory v.val).erase (S.entrance v.val))
  let f (e : E) : destinations S :=
    ⟨e.1.val ++ [e.2.val],Finset.mem_erase.mpr ⟨by simp,by
      rcases (S.children _ e.1.property _).mp e.2.property with h | h
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert.mpr (.inl h)⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨v,hv⟩,⟨i,hi⟩⟩ ⟨⟨w,hw⟩,⟨j,hj⟩⟩ hh
      have eq : v ++ [i] = w ++ [j] := congrArg Subtype.val hh
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
      rfl
    · rintro ⟨l,hl⟩
      obtain ⟨hne,h⟩ := Finset.mem_erase.mp hl
      let v := l.dropLast
      let i := l.getLast hne
      have he : v ++ [i] = l := List.dropLast_append_getLast hne
      have hv : v ∈ S.vertices := by
        rcases Finset.mem_insert.mp h with ht | ht
        · have hp := (List.append_singleton_inj.mp (he.trans (ht.trans S.terminal_eq))).1
          exact hp ▸ S.out_mem
        · exact S.parent _ _ (he ▸ ht)
      have hi := (S.children v hv i).mpr (by
        rw [he]; exact (Finset.mem_insert.mp h).symm)
      exact ⟨⟨⟨v,hv⟩,⟨i,hi⟩⟩,Subtype.ext he⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f hf)
  simp only [E,Fintype.card_sigma,Fintype.card_coe] at hcard
  rw [hcard,destinations,Finset.card_erase_of_mem (Finset.mem_insert_of_mem S.root),
    Finset.card_insert_of_notMem S.terminal_outside,Nat.add_sub_cancel]

omit valid in
theorem inventory_sum (ha : ∀ v : S.vertices, S.entrance v.val ∈ S.inventory v.val) :
    ∑ v : S.vertices, (S.inventory v.val).card = 2 * S.vertices.card := by
  have h (v : S.vertices) : (S.inventory v.val).card =
      ((S.inventory v.val).erase (S.entrance v.val)).card + 1 := by
    exact (Finset.card_erase_add_one (ha v)).symm
  simp_rw [h]
  rw [Finset.sum_add_distrib,edge_count S]
  simp [two_mul]

/-- The generated physical prefix has the product of the code weights,
including the outgoing step. All allocations and offspring counts in
this identity are computed from the supplied codes. -/
theorem decorated_mass (p : CriticalOffspring) :
    markedLaw p d (decorated S dir cfg valid).event =
      ∏ v : S.vertices, PlaneColonyCode.weight d p (S.inventory v.val) (cfg v.val) := by
  have count : (∑ v : S.vertices, (cfg v.val).1.card) = (parents S cfg).card := by
    simpa only [LocalParticle,Fintype.card_sigma,Fintype.card_coe] using
      Fintype.card_congr (allocation S dir cfg valid)
  have exp (v : S.vertices) : (cfg v.val).1.card + (S.inventory v.val).card - 2 + 1 =
      (cfg v.val).1.card + ((S.inventory v.val).erase (S.entrance v.val)).card := by
    have h := valid v.val v.property
    rw [Finset.card_erase_of_mem h.entrance_mem]
    have hi := Finset.card_pos.mpr ⟨_,h.entrance_mem⟩
    have hc := Finset.card_pos.mpr ⟨_,h.root_mem⟩
    omega
  have steps : (∑ v : S.vertices, ((cfg v.val).1.card + (S.inventory v.val).card - 2)) =
      (parents S cfg).card := by
    have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset S.vertices)) rfl (fun v _ ↦ exp v)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
      nsmul_one,count,edge_count S] at hh
    exact Nat.add_right_cancel hh
  have prod : (∏ v : S.vertices, ∏ u : (cfg v.val).1, p.μ ((cfg v.val).2 u).2.length) =
      ∏ w ∈ parents S cfg, p.μ (degree S dir cfg valid w) := by
    calc
      _ = ∏ x : LocalParticle S cfg, p.μ (degree S dir cfg valid (address S cfg x)) := by
        rw [Fintype.prod_sigma]
        simp only [degree_address S dir cfg valid]
      _ = ∏ w : parents S cfg, p.μ (degree S dir cfg valid w.val) :=
        (allocation S dir cfg valid).prod_comp (fun w ↦ p.μ (degree S dir cfg valid w.val))
      _ = ∏ w ∈ parents S cfg, p.μ (degree S dir cfg valid w) :=
        Finset.prod_attach (parents S cfg) (fun w ↦ p.μ (degree S dir cfg valid w))
  rw [DecoratedPrefix.event,PlaneCutPrefix.decoratedEvent_mass]
  change (2 : ℝ≥0∞)⁻¹ ^ (parents S cfg).card * (2 * d : ℝ≥0∞)⁻¹ ^ (parents S cfg).card *
    (∏ w ∈ parents S cfg, p.μ (degree S dir cfg valid w)) = _
  simp only [PlaneColonyCode.weight,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,count,steps,prod]

abbrev RouteReading := (c : DecoratedPrefix d) × (c.tree.parents → S.vertices)

def namedReading : RouteReading (d := d) S :=
  ⟨decorated S dir cfg valid, fun w ↦ ((allocation S dir cfg valid).symm w).1⟩

/-- Recover a row of the global plane table with its owner, coin and family
size. The position of the row within a named colony is recovered below. -/
private def hasRow (r : RouteReading (d := d) S) (v : S.vertices) (w : List ℕ) (b : Bool) (n : ℕ) :=
  ∃ i : r.1.tree.parents, r.2 i = v ∧ i.val = w ∧ r.1.coin i = b ∧ r.1.tree.degree w = n

private theorem coin_address (x : LocalParticle S cfg) :
    (decorated S dir cfg valid).coin ((allocation S dir cfg valid) x) = ((cfg x.1.val).2 x.2).1 :=
  congrArg (fun y : LocalParticle S cfg ↦ ((cfg y.1.val).2 y.2).1)
    ((allocation S dir cfg valid).symm_apply_apply x)

private theorem row_iff (v : S.vertices) (w : List ℕ) (b : Bool) (n : ℕ) :
    hasRow S (namedReading S dir cfg valid) v w b n ↔
      ∃ u : (cfg v.val).1, entry cfg v.val ++ u.val = w ∧
        ((cfg v.val).2 u).1 = b ∧ ((cfg v.val).2 u).2.length = n := by
  constructor
  · rintro ⟨i,hv,rfl,hb,hn⟩
    obtain ⟨⟨v',u⟩,rfl⟩ := (allocation S dir cfg valid).surjective i
    change ((allocation S dir cfg valid).symm ((allocation S dir cfg valid) ⟨v',u⟩)).1 = v at hv
    rw [Equiv.symm_apply_apply] at hv
    subst v
    exact ⟨u,rfl,(coin_address S dir cfg valid ⟨v',u⟩).symm.trans hb,
      (degree_address S dir cfg valid ⟨v',u⟩).symm.trans hn⟩
  · rintro ⟨u,rfl,rfl,rfl⟩
    let x : LocalParticle S cfg := ⟨v,u⟩
    refine ⟨allocation S dir cfg valid x,?_,rfl,?_,degree_address S dir cfg valid x⟩
    · exact congrArg Sigma.fst ((allocation S dir cfg valid).symm_apply_apply x)
    · exact coin_address S dir cfg valid x

private theorem entry_prefix_of_eq {other : List ℕ → PlaneColonyCode}
    (ho : ∀ v ∈ S.vertices, (other v).Valid k (S.inventory v) (dir v) (S.entrance v))
    (eq : namedReading S dir cfg valid = namedReading S dir other ho) (v : S.vertices) :
    entry other v.val <+: entry cfg v.val := by
  let u : (cfg v.val).1 := ⟨[],(valid _ v.property).root_mem⟩
  have h := (row_iff S dir cfg valid v (entry cfg v.val) _ _).mpr
    ⟨u,List.append_nil _,rfl,rfl⟩
  rw [eq] at h
  obtain ⟨u',he,_,_⟩ := (row_iff S dir other ho ..).mp h
  exact ⟨_,he⟩

omit valid in
private theorem code_ext {c t : PlaneColonyCode} (hp : c.1 = t.1)
    (hl : ∀ u : c.1, c.2 u = t.2 ⟨u.val,hp ▸ u.property⟩) : c = t := by
  rcases c with ⟨P,f⟩
  rcases t with ⟨T,g⟩
  change P = T at hp
  subst T
  exact congrArg (Sigma.mk P) (funext hl)

/-- On a fixed named tree the assembled particle reading uniquely determines
all local codes. No division by a permutation or automorphism count is needed
when the reading includes the names. -/
theorem codes_eq_of_namedReading_eq {other : List ℕ → PlaneColonyCode}
    (ho : ∀ v ∈ S.vertices, (other v).Valid k (S.inventory v) (dir v) (S.entrance v))
    (eq : namedReading S dir cfg valid = namedReading S dir other ho) (v : S.vertices) :
    cfg v.val = other v.val := by
  have entries (w : S.vertices) : entry cfg w.val = entry other w.val :=
    (entry_prefix_of_eq S dir other ho valid eq.symm w).eq_of_length_le
      (entry_prefix_of_eq S dir cfg valid ho eq w).length_le
  have eout : entry cfg S.terminal = entry other S.terminal :=
    congrArg (fun r : RouteReading (d := d) S ↦ r.1.tree.exitWord) eq
  have rows (u : List ℕ) (b : Bool) (n : ℕ) :
      (∃ h : u ∈ (cfg v.val).1, ((cfg v.val).2 ⟨u,h⟩).1 = b ∧ ((cfg v.val).2 ⟨u,h⟩).2.length = n) ↔
      (∃ h : u ∈ (other v.val).1, ((other v.val).2 ⟨u,h⟩).1 = b ∧ ((other v.val).2 ⟨u,h⟩).2.length = n) := by
    have lhs := row_iff S dir cfg valid v (entry cfg v.val ++ u) b n
    rw [eq] at lhs
    have iff := lhs.symm.trans (row_iff S dir other ho v _ b n)
    simpa only [entries v,List.append_cancel_left_eq,Subtype.exists,exists_and_left,
      exists_eq_left] using iff
  have vertices : (cfg v.val).1 = (other v.val).1 := by
    ext u
    exact ⟨fun h ↦ ((rows u _ _).mp ⟨h,rfl,rfl⟩).choose,fun h ↦ ((rows u _ _).mpr ⟨h,rfl,rfl⟩).choose⟩
  have lists (u : (cfg v.val).1) :
      (cfg v.val).2 u = (other v.val).2 ⟨u.val,vertices ▸ u.property⟩ := by
    let u' : (other v.val).1 := ⟨u.val,vertices ▸ u.property⟩
    obtain ⟨_,hb,hl⟩ := (rows u.val _ _).mp ⟨u.property,rfl,rfl⟩
    apply Prod.ext hb.symm
    apply List.ext_getElem hl.symm
    intro j hj hj'
    let t : (cfg v.val).Slot := ⟨u,⟨j,hj⟩⟩
    change (cfg v.val).slotLabel t = ((other v.val).2 u').2[j]
    cases he : (cfg v.val).slotLabel t with
    | none =>
      have hm := ((valid _ v.property).internal_children u j).mpr
        ((List.getElem?_eq_getElem hj).trans (congrArg some he))
      have hm' : u.val ++ [j] ∈ (other v.val).1 := by rwa [← vertices]
      have hh := ((ho _ v.property).internal_children u' j).mp hm'
      rw [List.getElem?_eq_getElem hj'] at hh
      exact (Option.some.inj hh).symm
    | some i =>
      have hi := (valid _ v.property).allowed_exits t i he
      obtain ⟨t',ht',_⟩ := (ho _ v.property).distinct_exits i hi
      have ec : entry cfg (v.val ++ [i]) = entry other (v.val ++ [i]) := by
        rcases (S.children _ v.property i).mp hi with hm | hm
        · exact entries ⟨_,hm⟩
        · rw [hm]; exact eout
      rw [entry_child,entry_child,entries v,block_at S dir cfg valid v.property t he,
        block_at S dir other ho v.property t' ht'] at ec
      have eh := List.append_singleton_inj.mp (List.append_cancel_left ec)
      have eu : t'.1 = u' := Subtype.ext eh.1.symm
      obtain ⟨a,b⟩ := t'
      change a = u' at eu
      subst a
      have eb : b.val = j := eh.2.symm
      simpa only [PlaneColonyCode.slotLabel,List.get_eq_getElem,eb] using ht'.symm
  exact code_ext vertices lists

/-- The colony-changing *oriented* parent-child arcs read off the glued
particle table are exactly the arcs of the input rooted tree. -/
theorem namedArc_iff (v w : S.vertices) (hne : v ≠ w) :
    (∃ x y : (namedReading S dir cfg valid).1.tree.parents,
      (namedReading S dir cfg valid).2 x = v ∧ (namedReading S dir cfg valid).2 y = w ∧
        ∃ j, y.val = x.val ++ [j]) ↔ ∃ i, w.val = v.val ++ [i] := by
  let A := allocation S dir cfg valid
  have label (x : LocalParticle S cfg) : (namedReading S dir cfg valid).2 (A x) = x.1 :=
    congrArg Sigma.fst (A.symm_apply_apply x)
  have decode (x : LocalParticle S cfg) : (address S cfg x).foldl (advance cfg) ([],[]) =
      (x.1.val,x.2.val) := by
    rw [address,List.foldl_append,scan_entry S dir cfg valid _ x.1.property,
      scan_inside S dir cfg valid x.1.property _ x.2.property]
  constructor
  · rintro ⟨x,y,hv,hw,j,hj⟩
    obtain ⟨⟨v',u⟩,rfl⟩ := A.surjective x
    obtain ⟨⟨w',t⟩,rfl⟩ := A.surjective y
    rw [label] at hv hw
    subst v
    subst w
    change address S cfg ⟨w',t⟩ = address S cfg ⟨v',u⟩ ++ [j] at hj
    have h := congrArg (fun l ↦ List.foldl (advance cfg) ([],[]) l) hj
    rw [decode,List.foldl_append,decode] at h
    change (w'.val,t.val) = advance cfg (v'.val,u.val) j at h
    simp only [advance,dite_eq_left u.property] at h
    cases hs : ((cfg v'.val).2 u).2[j]? with
    | none =>
      rw [hs] at h
      exact (hne (Subtype.ext (congrArg Prod.fst h).symm)).elim
    | some a =>
      cases a with
      | none =>
        rw [hs] at h
        exact (hne (Subtype.ext (congrArg Prod.fst h).symm)).elim
      | some i =>
        rw [hs] at h
        exact ⟨i,congrArg Prod.fst h⟩
  · rintro ⟨i,he⟩
    have hmem : v.val ++ [i] ∈ S.vertices := he ▸ w.property
    obtain ⟨t,ht,_⟩ := (valid _ v.property).distinct_exits i ((S.children _ v.property i).mpr (.inl hmem))
    let x : LocalParticle S cfg := ⟨v,t.1⟩
    let y : LocalParticle S cfg := ⟨w,⟨[],(valid _ w.property).root_mem⟩⟩
    refine ⟨A x,A y,label x,label y,t.2.val,?_⟩
    change entry cfg w.val ++ [] = (entry cfg v.val ++ t.1.val) ++ [t.2.val]
    rw [List.append_nil,he,entry_child,block_at S dir cfg valid v.property t ht,List.append_assoc]

end ColonyRoutes
end BRW.Recurrence

#print axioms BRW.Recurrence.ColonyRoutes.address_injective
#print axioms BRW.Recurrence.ColonyRoutes.allocation
#print axioms BRW.Recurrence.ColonyRoutes.degree_address
#print axioms BRW.Recurrence.ColonyRoutes.planePrefix
#print axioms BRW.Recurrence.ColonyRoutes.decorated_mass
#print axioms BRW.Recurrence.ColonyRoutes.codes_eq_of_namedReading_eq
#print axioms BRW.Recurrence.ColonyRoutes.namedArc_iff
