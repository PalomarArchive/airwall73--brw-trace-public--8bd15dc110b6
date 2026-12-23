module

public import BRW.EternalAncestor

@[expose] public section

noncomputable section
open LatticeProb MeasureTheory BRW BRW.Cut
open scoped ENNReal BigOperators Classical
namespace Round05

def Q : Finset (Site 5) := latticeCube 0 1
def hit (x : Site 5) : ℝ≥0∞ := if x ∈ Q then 1 else 0

def probe : BiClass 5 → ℝ≥0∞ :=
  Quot.lift (fun s ↦ hit (s.tree.site s.first) * hit (s.tree.site s.second)) (by
    rintro s t ⟨e, h, k, hs, _⟩
    rw [← h, ← k, hs, hs])

local instance : MeasurableSpace Address := ⊤
local instance : DiscreteMeasurableSpace Address := ⟨fun _ ↦ trivial⟩

theorem probe_measurable : Measurable probe := by
  have h : Measurable (fun s : TwoPointedTree 5 ↦ (s.tree, s.first.val, s.second.val)) :=
    comap_measurable _
  have hc : Measurable (fun T : SpatialTree 5 ↦
      (T.vertices, {p : Address × Address | T.graph.Adj p.1 p.2}, T.site)) :=
    comap_measurable _
  have ev : Measurable (fun p : Address × SpatialTree 5 ↦ hit (p.2.site p.1)) :=
    measurable_from_prod_countable_right fun a ↦
      (measurable_of_countable hit).comp ((measurable_pi_apply a).comp hc.snd.snd)
  exact fun _ hu ↦ ((ev.comp (h.snd.fst.prodMk h.fst)).mul
    (ev.comp (h.snd.snd.prodMk h.fst))) hu

def L (p : CriticalOffspring) (i : ℕ) := ∑' x : Site 5, ∫⁻ ω,
  probe (at2 (eternalTree x ω) (anc x ω i (originVertex x ω)) (originVertex x ω))
  ∂spatialLaw p 5

def R (p : CriticalOffspring) (i : ℕ) := ∑' z : Site 5, ∫⁻ ω,
  ∑' u : desc z ω i (originVertex z ω),
    probe (at2 (eternalTree z ω) (originVertex z ω) u.val) ∂spatialLaw p 5

example (p : CriticalOffspring) (i : ℕ) : L p i = R p i :=
  ancestor_transport p i probe probe_measurable

-- Independent reductions of the two sides, without using the example.
lemma left_box (p : CriticalOffspring) (i : ℕ) :
    L p i = ∑ x ∈ Q, ∫⁻ ω, hit ((eternalTree x ω).site (i, [])) ∂spatialLaw p 5 := by
  unfold L
  simp only [probe, at2, anc_origin_val, origin_site]
  rw [tsum_eq_sum (s := Q) (fun x hx ↦ by simp [hit, hx])]
  exact Finset.sum_congr rfl fun x hx ↦ by simp [hit, hx]

lemma right_box (p : CriticalOffspring) (i : ℕ) :
    R p i = ∑ z ∈ Q, ∫⁻ ω, ∑' u : desc z ω i (originVertex z ω),
      hit ((eternalTree z ω).site u.val) ∂spatialLaw p 5 := by
  unfold R
  simp only [probe, at2, origin_site]
  rw [tsum_eq_sum (s := Q) (fun z hz ↦ by simp [hit, hz])]
  exact Finset.sum_congr rfl fun z hz ↦ by simp [hit, hz]

lemma size_Q : Q.card = 243 := by
  norm_num [Q, latticeCube, Pi.card_Icc, Int.card_Icc]

theorem box_zero (p : CriticalOffspring) : L p 0 = 243 ∧ R p 0 = 243 := by
  have hi (x : Site 5) (hx : x ∈ Q) : hit x = 1 := ite_eq_left hx
  have hx (x : Site 5) (ω : SpatialSample 5) :
      (eternalTree x ω).site (0, []) = x := origin_site x ω
  rw [left_box, right_box]
  have h0 (z : Site 5) (ω : SpatialSample 5) :
      (∑' u : desc z ω 0 (originVertex z ω), hit ((eternalTree z ω).site u.val)) = hit z := by
    rw [tsum_desc_zero _ _ _ (fun v ↦ hit ((eternalTree z ω).site v)), origin_site]
  simp only [hx, h0, lintegral_const, measure_univ, mul_one]
  rw [Finset.sum_congr rfl hi]
  norm_num [size_Q]

def stay (a : Dir 5) := Q.filter fun x ↦ x + dirVec a ∈ Q

lemma per_direction (a : Dir 5) : (stay a).card = 162 := by
  let lo := fun j ↦ max (-1) (-1 - dirVec a j)
  let hi := fun j ↦ min 1 (1 - dirVec a j)
  have he : stay a = Finset.Icc lo hi := by
    ext x
    simp only [stay, Q, latticeCube, Int.floor_one, Pi.zero_apply, zero_sub, zero_add,
      Finset.mem_filter, Finset.mem_Icc, Pi.le_def, Pi.add_apply, lo, hi, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h₁,h₂⟩, h₃,h₄⟩
      constructor <;> intro j <;> specialize h₁ j <;> specialize h₂ j <;>
        specialize h₃ j <;> specialize h₄ j <;> omega
    · rintro ⟨hl,hh⟩
      refine ⟨⟨fun j ↦ (hl j).1, fun j ↦ (hh j).1⟩, ?_, ?_⟩
      · intro j
        have := (hl j).2
        omega
      · intro j
        have := (hh j).2
        omega
  rw [he, Pi.card_Icc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1)]
  have h3 (j : Fin 5) (hj : j ∈ Finset.univ.erase a.1) :
      (Finset.Icc (lo j) (hi j)).card = 3 := by
    norm_num [lo, hi, Int.card_Icc, dirVec, Finset.ne_of_mem_erase hj]
  rw [Finset.prod_congr rfl h3, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
  cases h : a.2 <;> norm_num [lo, hi, Int.card_Icc, dirVec, h]

def avg (x : Site 5) := ∑ a : Dir 5, hit (x + dirVec a) * (10 : ℝ≥0∞)⁻¹

lemma total : (∑ x ∈ Q, avg x) = 162 := by
  have h (a : Dir 5) : (∑ x ∈ Q, hit (x + dirVec a)) = 162 := by
    simp only [hit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [show (Q.filter fun x ↦ x + dirVec a ∈ Q).card = 162 from per_direction a]
    norm_num
  unfold avg
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h]
  norm_num [Dir, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv]
  rw [show (1620 : ℝ≥0∞) = 162 * 10 by norm_num, div_eq_mul_inv, mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

lemma step_avg (x : Site 5) (w : List ℕ) :
    (∫⁻ δ, hit (x + dirVec (δ w)) ∂edgeStepLaw 5) = avg x := by
  have he : MeasurePreserving (fun δ : StepField 5 ↦ δ w) (edgeStepLaw 5) (stepLaw 5) :=
    measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ stepLaw 5) w
  rw [he.lintegral_comp (measurable_of_countable (fun a ↦ hit (x + dirVec a))),
    lintegral_countable', tsum_fintype]
  norm_num [stepLaw_singleton, avg]


lemma left_one (p : CriticalOffspring) : L p 1 = ∑ x ∈ Q, avg x := by
  rw [left_box]
  apply Finset.sum_congr rfl
  intro x _
  have h (ω : SpatialSample 5) :
      (eternalTree x ω).site (1, []) = x + dirVec (ω.2 [1]) := by
    simp [eternalTree, ancestorSite]
  simp_rw [h]
  have hs : MeasurePreserving Prod.snd (spatialLaw p 5) (edgeStepLaw 5) :=
    measurePreserving_snd
  have hm : Measurable (fun δ : StepField 5 ↦ hit (x + dirVec (δ [1]))) :=
    (measurable_of_countable (fun a ↦ hit (x + dirVec a))).comp (measurable_pi_apply _)
  exact (hs.lintegral_comp hm).trans (step_avg x [1])

lemma children (z : Site 5) (ω : SpatialSample 5) :
    (∑' u : desc z ω 1 (originVertex z ω), hit ((eternalTree z ω).site u.val)) =
      ∑ j : Fin (ω.1.2 [0]), hit (z + dirVec (ω.2 [0,j.val])) := by
  let f (j : Fin (ω.1.2 [0])) : desc z ω 1 (originVertex z ω) :=
    ⟨⟨(0,[j.val]), (child_mem_ordinaryTree (fun u ↦ ω.1.2 (0 :: u)) [] j.val).mpr
      ⟨root_mem_ordinaryTree _, j.isLt⟩⟩, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro j k h
      have h' : [j.val] = [k.val] := congrArg (fun v ↦ v.val.val.2) h
      exact Fin.ext (by simpa using h')
    · rintro ⟨⟨⟨n,w⟩, hv⟩, hd⟩
      obtain ⟨hn, hw⟩ : n = 0 ∧ w.length = 1 := (mem_desc_origin_iff _ _ _ _).mp hd
      subst n
      obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hw
      exact ⟨⟨j, ((child_mem_ordinaryTree (fun u ↦ ω.1.2 (0 :: u)) [] j).mp hv).2⟩, rfl⟩
  rw [← (Equiv.ofBijective f hf).tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  change hit (position z (fun w ↦ ω.2 (0 :: w)) ([] ++ [j.val])) = _
  rw [position_child, position_nil]
  rfl

lemma right_one (p : CriticalOffspring) : R p 1 = ∑ z ∈ Q, avg z := by
  rw [right_box]
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [children]
  let F (q : ℕ × StepField 5) :=
    ∑ j : Fin q.1, hit (z + dirVec (q.2 [0,j.val]))
  have hm (j : ℕ) : Measurable (fun δ : StepField 5 ↦ hit (z + dirVec (δ [0,j]))) :=
    (measurable_of_countable (fun a ↦ hit (z + dirVec a))).comp (measurable_pi_apply _)
  have hF : Measurable F := measurable_from_prod_countable_right fun k ↦
    Finset.measurable_sum Finset.univ (f := fun (j : Fin k) (δ : StepField 5) ↦
      hit (z + dirVec (δ [0,j.val]))) fun j _ ↦ hm j.val
  have hd : MeasurePreserving (fun c : OffspringField ↦ c [0]) (ordinaryLaw p) p.μ.toMeasure :=
    ⟨measurable_pi_apply _, ordinaryLaw_coord p [0]⟩
  have hk : MeasurePreserving (fun ω : KestenSample ↦ ω.2 [0]) (kestenLaw p) p.μ.toMeasure :=
    hd.comp measurePreserving_snd
  have h := hk.prod (MeasurePreserving.id (edgeStepLaw 5))
  refine (h.lintegral_comp hF).trans ?_
  rw [lintegral_prod _ hF.aemeasurable, lintegral_countable']
  have hc (k : ℕ) : (∫⁻ δ, F (k,δ) ∂edgeStepLaw 5) = k * avg z := by
    refine (lintegral_finsetSum (μ := edgeStepLaw 5) (f := fun (j : Fin k) (δ : StepField 5) ↦
      hit (z + dirVec (δ [0,j.val]))) Finset.univ (fun j _ ↦ hm j.val)).trans ?_
    simp [step_avg, nsmul_eq_mul]
  simp_rw [hc, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    mul_right_comm (b := avg z)]
  rw [ENNReal.tsum_mul_right, p.critical, one_mul]

theorem box_one (p : CriticalOffspring) : L p 1 = 162 ∧ R p 1 = 162 :=
  ⟨(left_one p).trans total, (right_one p).trans total⟩

#check box_zero
#check per_direction
#check left_one
#check right_one
#check box_one

end Round05

end

-- A second, executable count on the translated integer cube. Each side
-- runs over its own starting point and uses the opposite displacement.
def rawCount (sgn : ℤ) : ℕ :=
  ∑ x : Fin 5 → Fin 3, ∑ a : Fin 5 × Bool,
    if ∀ j : Fin 5, |((x j).val : ℤ) - 1 +
        sgn * (if j = a.1 then if a.2 then 1 else -1 else 0)| ≤ 1 then 1 else 0

#eval ("i=0", Fintype.card (Fin 5 → Fin 3), (∑ _x : Fin 5 → Fin 3, (1 : ℕ)))
#eval ("i=1", rawCount 1, rawCount (-1), rawCount 1 / 10, rawCount (-1) / 10)

#print axioms BRW.Cut.sameTwoRootedTree_equivalence
#print axioms BRW.Cut.measurable_biClass
#print axioms BRW.Cut.measurable_at2
#print axioms BRW.Cut.swap2_at2
#print axioms BRW.Cut.swap2_involutive
#print axioms BRW.Cut.measurable_swap2
#print axioms BRW.Cut.parent_mem_eternalVertices
#print axioms BRW.Cut.anc_zero
#print axioms BRW.Cut.anc_succ
#print axioms BRW.Cut.anc_val
#print axioms BRW.Cut.anc_origin_val
#print axioms BRW.Cut.iterate_parent_eq_origin
#print axioms BRW.Cut.mem_desc_origin_iff
#print axioms BRW.Cut.ParentIso.anc_eq
#print axioms BRW.Cut.ParentIso.at2_eq
#print axioms BRW.Cut.marked_child_weight
#print axioms BRW.Cut.AncestorPath.back_vec
#print axioms BRW.Cut.AncestorPath.back_back
#print axioms BRW.Cut.AncestorPath.back_mass
#print axioms BRW.Cut.AncestorPath.measurable_rise
#print axioms BRW.Cut.AncestorPath.rise_law
#print axioms BRW.Cut.AncestorPath.word_length
#print axioms BRW.Cut.AncestorPath.top_eq
#print axioms BRW.Cut.AncestorPath.measurable_climb
#print axioms BRW.Cut.AncestorPath.measurable_upCylinder
#print axioms BRW.Cut.AncestorPath.measurable_downCylinder
#print axioms BRW.Cut.AncestorPath.upCylinder_iff
#print axioms BRW.Cut.AncestorPath.cylinder_map
#print axioms BRW.Cut.AncestorPath.cylinder_mass
#print axioms BRW.Cut.AncestorPath.cylinder_iso
#print axioms BRW.Cut.AncestorPath.turn_turn
#print axioms BRW.Cut.AncestorPath.up_steps
#print axioms BRW.Cut.AncestorPath.down_steps
#print axioms BRW.Cut.AncestorPath.down_word_mem
#print axioms BRW.Cut.AncestorPath.down_site
#print axioms BRW.Cut.AncestorPath.up_site
#print axioms BRW.Cut.AncestorPath.unique_up
#print axioms BRW.Cut.AncestorPath.downEquiv_val
#print axioms BRW.Cut.AncestorPath.up_integral
#print axioms BRW.Cut.AncestorPath.down_integral
#print axioms BRW.Cut.ancestor_cylinder
#print axioms BRW.Cut.ancestor_path_transport
#print axioms BRW.Cut.tsum_desc_zero
#print axioms BRW.Cut.ancestor_transport_oriented
#print axioms BRW.Cut.biTest_apply
#print axioms BRW.Cut.isOrientedTest_biTest
#print axioms BRW.Cut.ancestor_transport
#print axioms Round05.box_zero
#print axioms Round05.box_one
