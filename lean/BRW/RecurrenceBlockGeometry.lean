module

public import BRW.RecurrenceBlocks
public import BRW.RecurrenceSpineCuts

@[expose] public section

/-! A transverse successful block has two singleton spine colonies. Their
incidence sets have at most one entrance and one exit per child. -/

noncomputable section

namespace BRW.Recurrence

open LatticeProb Colonies
variable {d : ℕ} [NeZero d] {p : CriticalOffspring} {a : Dir d} {t : Name}
variable {b : ℕ} {z : MarkedSample d} (h : z ∈ blockEvent p a t b)

include h in
omit [NeZero d] in
private theorem family_degree (r : Bool) :
    kestenDegree z.1.1 (spine z.1.1 (blockLevel b r)) = blockK p := by
  have hs := congrArg (fun f : MarkedFamily ↦ f.1) (h.1 r)
  simpa [kestenDegree, blockFamily] using hs

include h in
omit [NeZero d] in
private theorem incoming_step (r : Bool) :
    z.1.2 (spine z.1.1 (blockLevel b r)) = a := by
  cases r with
  | false => simpa [blockAddress, blockLevel] using h.2.1 none
  | true =>
    let n := 3*b+1
    have hj : (z.1.1.1 n).2.val = (blockFamily p).2.val := by
      simpa [blockLevel, n]
        using congrArg (fun f : MarkedFamily ↦ f.2.val) (h.1 false)
    change z.1.2 (spine z.1.1 (n+1)) = a
    rw [spine, hj]
    simpa [blockAddress, blockLevel, n]
      using h.2.1 (some (false, (blockFamily p).2))

include h in
private theorem equal_first_coord (ha : dirVec a (0 : Fin d) = 0) (r : Bool)
    (v : Particle z.1.1) (he : ParticleAdj (spineParticle z.1.1 (blockLevel b r)) v) :
    position 0 z.1.2 v.val 0 = position 0 z.1.2 (spine z.1.1 (blockLevel b r)) 0 := by
  let u := spine z.1.1 (blockLevel b r)
  obtain ⟨j,hj⟩ | ⟨j,hj⟩ := he
  · change v.val = u ++ [j] at hj
    have hw : u ++ [j] ∈ kestenTree z.1.1 := hj ▸ v.property
    have hk : j < blockK p := (child_mem_ordinaryTree _ _ _).mp hw |>.2.trans_eq (family_degree h r)
    have hs : z.1.2 (u ++ [j]) = a := h.2.1 (some (r, ⟨j,hk⟩))
    rw [hj, position_child, hs, Pi.add_apply, ha, add_zero]
  · change u = v.val ++ [j] at hj
    have hs := incoming_step h r
    change z.1.2 u = a at hs
    change _ = position 0 z.1.2 u 0
    rw [hj, position_child, ← hj, hs, Pi.add_apply, ha, add_zero]

private theorem isolated_colony {g : SpatialSample d} {m : BudMarking} {u : Particle g.1}
    (hi : ∀ v, ¬ ContractedEdge 0 g m u v) (w : Particle g.1)
    (hw : colonyOf 0 g m w = colonyOf 0 g m u) : w = u := by
  let hit : Colony 0 g m → Prop := Quot.lift (fun v ↦ v = u) (by
    intro x y he
    apply propext
    constructor
    · rintro rfl
      exact (hi y he).elim
    · rintro rfl
      exact (hi x ⟨he.1.symm, he.2.symm⟩).elim)
  have hu : hit (colonyOf 0 g m u) := rfl
  exact (congrArg hit hw).mpr hu

include h in
/-- No transverse edge at this particle can be incident to a bud. -/
theorem block_singleton (ha : dirVec a (0 : Fin d) = 0) (r : Bool) (v : Particle z.1.1)
    (hv : colonyOf 0 z.1 (marking p z) v = spineColony z.1 (marking p z) (blockLevel b r)) :
    v = spineParticle z.1.1 (blockLevel b r) := by
  apply isolated_colony _ v hv
  intro w he
  have hw := equal_first_coord h ha r w he.1
  rcases he.2 with hb | hb
  · have hh := congrFun (hb.2.2.2 w he.1) (0 : Fin d)
    simp only [Pi.sub_apply, unit, Pi.single_eq_same, spineParticle] at hh
    omega
  · have hh := congrFun (hb.2.2.2 _ he.1.symm) (0 : Fin d)
    simp only [Pi.sub_apply, unit, Pi.single_eq_same, spineParticle] at hh
    omega

include h in
theorem block_spineColonies_ne (ha : dirVec a (0 : Fin d) = 0) :
    spineColony z.1 (marking p z) (3*b+1) ≠ spineColony z.1 (marking p z) (3*b+1+1) := by
  intro he
  have hp := block_singleton h ha true (spineParticle z.1.1 (3*b+1)) he
  have hh := congrArg (fun v : Particle z.1.1 ↦ v.val.length) hp
  simp [spineParticle, blockLevel] at hh

private def exteriorAddress {g : SpatialSample d} {m : BudMarking} {C : Colony 0 g m} :
    Incidence 0 g m C → List ℕ
  | .edge _ v _ _ _ => v.val
  | .formalRoot _ => []

private theorem singleton_incidence_card {g : SpatialSample d} {m : BudMarking} (u : Particle g.1)
    (hn : u.val ≠ []) (hs : ∀ v, colonyOf 0 g m v = colonyOf 0 g m u → v = u) :
    Nat.card (Incidence 0 g m (colonyOf 0 g m u)) ≤ kestenDegree g.1 u.val + 1 := by
  let k := kestenDegree g.1 u.val
  let slot : Option (Fin k) → List ℕ
    | none => u.val.dropLast
    | some i => u.val ++ [i.val]
  have hroot (hm : colonyOf 0 g m (root g.1) = colonyOf 0 g m u) : False :=
    hn (congrArg Subtype.val (hs _ hm).symm)
  have hinj : Function.Injective (exteriorAddress (C := colonyOf 0 g m u)) := by
    intro i j hij
    cases i with
    | formalRoot hC => exact (hroot hC).elim
    | edge x v he hm hn =>
      obtain rfl := hs x hm
      cases j with
      | formalRoot hC => exact (hroot hC).elim
      | edge y w he' hm' hn' =>
        obtain rfl := hs y hm'
        have : v = w := Subtype.ext hij
        subst w
        rfl
  have hpick (e : Incidence 0 g m (colonyOf 0 g m u)) : ∃ i, slot i = exteriorAddress e := by
    cases e with
    | formalRoot hC => exact (hroot hC).elim
    | edge w v he hm _ =>
      have eq := hs w hm
      subst w
      obtain ⟨j,hj⟩ | ⟨j,hj⟩ := he
      · have hw : u.val ++ [j] ∈ kestenTree g.1 := hj ▸ v.property
        exact ⟨some ⟨j, ((child_mem_ordinaryTree _ _ _).mp hw).2⟩, hj.symm⟩
      · exact ⟨none, by simp only [slot, exteriorAddress, hj, List.dropLast_concat]⟩
  have hc := Nat.card_le_card_of_injective (fun e ↦ (hpick e).choose) (by
    intro i j he
    exact hinj ((hpick i).choose_spec.symm.trans ((congrArg slot he).trans (hpick j).choose_spec)))
  simpa [Nat.card_eq_fintype_card, k] using hc

include h in
theorem block_incidence_card_le (ha : dirVec a (0 : Fin d) = 0) (r : Bool) :
    Nat.card (Incidence 0 z.1 (marking p z) (spineColony z.1 (marking p z) (blockLevel b r))) ≤
      blockK p + 1 := by
  let u := spineParticle z.1.1 (blockLevel b r)
  have hn : u.val ≠ [] := by
    intro hn
    have hh := congrArg List.length hn
    simp [u, spineParticle, blockLevel] at hh
  exact (singleton_incidence_card u hn (block_singleton h ha r)).trans_eq
    (congrArg (· + 1) (family_degree h r))

end BRW.Recurrence
