module

public import BRW.FiveShellExtension
public import BRW.KilledTraceVoltage
public import BRW.FiveUpstreamStatements

@[expose] public section

/-! Comparison between the unweighted energy on a finite set of distinct
projected spatial bonds and the energy of the killed voltage. Each bond
contributes its two orientations to the ordered network energy. -/

noncomputable section
open LatticeProb LatticeProb.Network
open scoped BigOperators Classical

namespace BRW.Five

private theorem darts_le_energyOn {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (F : Finset (V × V)) (ha : ∀ a ∈ F, G.Adj a.1 a.2) (v : V → ℝ) :
    ∃ U : Finset V, ∑ a ∈ F, (v a.1 - v a.2) ^ 2 ≤ energyOn G (unitCond G) U v := by
  classical
  refine ⟨F.image Prod.fst, ?_⟩
  rw [energyOn_eq_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := Prod.fst) (fun _ ↦ Finset.mem_image_of_mem Prod.fst) (fun p : V × V ↦ (v p.1-v p.2)^2)]
  apply Finset.sum_le_sum
  intro x _
  let t := F.filter (fun p ↦ p.1 = x)
  have hx (p : V × V) (hp : p ∈ t) : p.1 = x := (Finset.mem_filter.mp hp).2
  have hy (p : V × V) (hp : p ∈ t) : G.Adj x p.2 := (hx p hp) ▸ ha p (Finset.mem_filter.mp hp).1
  have hsub : t.image Prod.snd ⊆ G.neighborFinset x := by
    intro y hy'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy'
    exact (G.mem_neighborFinset ..).mpr (hy p hp)
  calc
    _ = ∑ p ∈ t, unitCond G x p.2 * (v x - v p.2)^2 := by
      exact Finset.sum_congr rfl fun p hp ↦ by rw [hx p hp]; simp [unitCond, hy p hp]
    _ = ∑ y ∈ t.image Prod.snd, unitCond G x y * (v x - v y)^2 :=
      (Finset.sum_image (f := fun y ↦ unitCond G x y * (v x - v y)^2)
        (fun p hp q hq h ↦ Prod.ext ((hx p hp).trans (hx q hq).symm) h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦
      mul_nonneg ((isCond_unitCond (G := G)).nonneg x y) (sq_nonneg _)

private theorem projected_trace_edge (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1))
    (M : BondDraw (kestenTree ω.1) (position 0 ω.2))
    (e : Candidate (observeDraw (position 0 ω.2) (root_mem_ordinaryTree _) f M)) :
    ∃ l r : visitedSites (0 : Site 5) ω,
      (bondEnds (project e)).1 = l.val ∧ (bondEnds (project e)).2 = r.val ∧
        (spatialTrace 0 ω).Adj l r := by
  let S := position (0 : Site 5) ω.2
  obtain ⟨p, _, hp⟩ := e.property
  let t := p.1
  let w := t.val.1
  have hw := t.property.1
  let l : visitedSites (0 : Site 5) ω := ⟨S w.dropLast, w.dropLast, hw.2.2, rfl⟩
  let r : visitedSites (0 : Site 5) ω := ⟨S w, w, hw.2.1, rfl⟩
  have ha : (spatialTrace 0 ω).Adj l r := (ambientTrace_adj_iff _ _ _).mpr
    ⟨w, hw.1, hw.2.1, hw.2.2, Or.inl ⟨rfl,rfl⟩⟩
  have hb : project e = s(l.val, r.val) := by
    change e.val.1.bond = _
    rw [← hp]
    exact namedTerminal_bond S f t
  rcases Sym2.eq_iff.mp ((bondEnds_mk _).trans hb) with hh | hh
  · exact ⟨l,r,hh.1,hh.2,ha⟩
  · exact ⟨r,l,hh.1,hh.2,ha.symm⟩

/-- The finite-bond energy comparison on an actual spatial observation.
Two candidate edges with the same projection count only once in `s`. -/
theorem observeDraw_finiteBondEnergy (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1))
    (M : BondDraw (kestenTree ω.1) (position 0 ω.2)) :
    FiniteBondEnergy (observeDraw (position 0 ω.2) (root_mem_ordinaryTree _) f M)
      (traceKilledVoltage 0 ω) (killedVoltageEnergy (spatialTrace 0 ω) (traceRoot 0 ω)) := by
  classical
  intro n s hs
  let V := visitedSites (0 : Site 5) ω
  let G := spatialTrace (0 : Site 5) ω
  let v := killedVoltage G (traceRoot 0 ω) n
  have hpair (b : s) : ∃ l r : V, (bondEnds b.val).1 = l.val ∧ (bondEnds b.val).2 = r.val ∧
      G.Adj l r := by
    obtain ⟨e, he⟩ := hs b.val b.property
    rw [← he]
    exact projected_trace_edge ω f M e
  choose l r hl hr hAdj using hpair
  let arc (p : s × Bool) : V × V := if p.2 then (r p.1, l p.1) else (l p.1, r p.1)
  let F := Finset.univ.image arc
  have underlying (p : s × Bool) : s((arc p).1.val, (arc p).2.val) = p.1.val := by
    rcases p with ⟨b, t⟩
    cases t
    · exact (by simpa only [arc, Bool.false_eq_true, ↓reduceIte, ← hl, ← hr] using bondEnds_mk b.val)
    · change s((r b).val,(l b).val) = b.val
      exact Sym2.eq_swap.trans (by rw [← hl, ← hr]; exact bondEnds_mk b.val)
  have hi : Function.Injective arc := by
    rintro ⟨b,i⟩ ⟨c,j⟩ hij
    have he : b = c := Subtype.ext ((underlying ⟨b,i⟩).symm.trans
      ((congrArg (fun p : V × V ↦ s(p.1.val,p.2.val)) hij).trans (underlying ⟨c,j⟩)))
    subst c
    cases i <;> cases j
    · rfl
    · exact ((hAdj b).ne (congrArg Prod.fst hij)).elim
    · exact ((hAdj b).ne.symm (congrArg Prod.fst hij)).elim
    · rfl
  have hgood (a : V × V) (ha : a ∈ F) : G.Adj a.1 a.2 := by
    obtain ⟨⟨b,t⟩, _, rfl⟩ := Finset.mem_image.mp ha
    cases t
    · exact hAdj b
    · exact (hAdj b).symm
  have hdouble : (∑ a ∈ F, (v a.1-v a.2)^2) =
      2 * ∑ b ∈ s, drop (traceKilledVoltage 0 ω n) b ^ 2 := by
    calc
      _ = ∑ p : s × Bool, (v (arc p).1 - v (arc p).2)^2 :=
        Finset.sum_image hi.injOn
      _ = ∑ b : s, ∑ t : Bool, (v (arc (b,t)).1-v (arc (b,t)).2)^2 := Fintype.sum_prod_type _
      _ = ∑ b : s, 2 * drop (traceKilledVoltage 0 ω n) b.val ^ 2 := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Fintype.sum_bool]
        simp only [arc, Bool.false_eq_true, ↓reduceIte, drop, hl, hr, traceKilledVoltage_coe]
        dsimp only [v, G]
        ring
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.univ_eq_attach]
        exact congrArg (2 * ·) (Finset.sum_attach s (fun b ↦ drop (traceKilledVoltage 0 ω n) b ^ 2))
  obtain ⟨U,hb⟩ := darts_le_energyOn G F hgood v
  have hE := energyOn_half_le_killedVoltageEnergy G (traceRoot 0 ω) n U
  apply le_trans _ hE
  rw [hdouble] at hb
  change _ ≤ energyOn G (unitCond G) U v / 2
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  rw [mul_comm]
  exact hb

end BRW.Five

namespace BRW.Five

/-- A finite collection of physical bonds, including those with only one
terminal. Each bond supplies two distinct darts to the ordered energy. -/
theorem energyOn_traceBonds_atRate (ω : SpatialSample 5) (η : ℝ) (hη : 0 < η)
    (F : Finset Bond) (hF : ∀ b ∈ F,
      presentBond 0 ω (bondEnds b).1 (bondEnds b).2) :
    (∑ b ∈ F, drop (traceVoltageAt 0 ω η hη) b ^ 2) ≤
      traceEnergyAt 0 ω η hη := by
  let V := visitedSites (0 : Site 5) ω
  let G := spatialTrace (0 : Site 5) ω
  let v := voltageAt G (traceRoot 0 ω) η hη
  have ends (b : F) : (bondEnds b.val).1 ∈ V ∧ (bondEnds b.val).2 ∈ V := by
    obtain ⟨_, w, _, hw, hp, hxy | hyx⟩ := hF b.val b.property
    · exact ⟨⟨w.dropLast, hp, hxy.1⟩, ⟨w, hw, hxy.2⟩⟩
    · exact ⟨⟨w, hw, hyx.2⟩, ⟨w.dropLast, hp, hyx.1⟩⟩
  let l (b : F) : V := ⟨(bondEnds b.val).1, (ends b).1⟩
  let r (b : F) : V := ⟨(bondEnds b.val).2, (ends b).2⟩
  have adj (b : F) : G.Adj (l b) (r b) := hF b.val b.property
  let arc (p : F × Bool) : V × V := if p.2 then (r p.1, l p.1) else (l p.1, r p.1)
  have underlying (p : F × Bool) : s((arc p).1.val, (arc p).2.val) = p.1.val := by
    rcases p with ⟨b, _ | _⟩
    · exact bondEnds_mk b.val
    · exact Sym2.eq_swap.trans (bondEnds_mk b.val)
  have inj : Function.Injective arc := by
    rintro ⟨b,i⟩ ⟨c,j⟩ hij
    have he : b = c := Subtype.ext ((underlying ⟨b,i⟩).symm.trans
      ((congrArg (fun p : V × V ↦ s(p.1.val,p.2.val)) hij).trans (underlying ⟨c,j⟩)))
    subst c
    cases i <;> cases j
    · rfl
    · exact ((adj b).ne (congrArg Prod.fst hij)).elim
    · exact ((adj b).ne.symm (congrArg Prod.fst hij)).elim
    · rfl
  let A := Finset.univ.image arc
  have good (a) (ha : a ∈ A) : G.Adj a.1 a.2 := by
    obtain ⟨⟨b, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp ha
    · exact adj b
    · exact (adj b).symm
  have twice : (∑ a ∈ A, (v a.1 - v a.2)^2) =
      2 * ∑ b ∈ F, drop (traceVoltageAt 0 ω η hη) b ^ 2 := by
    rw [Finset.sum_image inj.injOn, Fintype.sum_prod_type, ← Finset.sum_attach F
      (fun b ↦ drop (traceVoltageAt 0 ω η hη) b ^ 2), Finset.mul_sum, Finset.univ_eq_attach]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_bool]
    change (v (r b) - v (l b))^2 + (v (l b) - v (r b))^2 =
      2 * (traceVoltageAt 0 ω η hη (l b).val - traceVoltageAt 0 ω η hη (r b).val)^2
    rw [traceVoltageAt_coe, traceVoltageAt_coe, sub_sq_comm (v (r b)), two_mul]
  obtain ⟨U, hU⟩ := darts_le_energyOn G A good v
  rw [twice, mul_comm] at hU
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2) |>.mpr hU).trans
    (energyOn_half_le_traceEnergyAt 0 ω η hη U)

end BRW.Five
