module

public import BRW.ProofEmptyBondOccupation
public import BRW.ProofOrdinaryRadiusTail
public import BRW.OrdinaryPoint
public import LatticeProb.Walk.GreenAndPotential.GreenIdentity
public import LatticeProb.Walk.SimpleRandomWalkKernels.LazyGrad
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import all BRW.ProofEmptyBondOccupation
import all BRW.ProofOrdinaryRadiusTail
import all BRW.OrdinaryPoint

@[expose] public section

/-!
# The single-child bond deficit in dimension five

The first visit to one endpoint determines a particle without querying its offspring count
or the incoming step of its first child. The two fresh coordinates give the crossing
probability used at lines 964–966 of `critical_brw.tex`.
-/

noncomputable section

open LatticeProb MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal

namespace BRW

open BRW.Five (avoids radialWeight green5 subtree)
open BRW (Five.ordinarySpatialLaw)
open private occupationWeight_div ordinaryBondAvoidance_mem_Icc bondAverage_le_walk dist_step_le_one
  measurableSet_ordinary_address measurableSet_avoids splitField_preserving green5_nonneg green5_poisson
  walkOp_add5 walkOp_mul5 localTime_ordinary_succ steps_ignoring_root refreshRootDirection_preserving
  walkOp_sum5 from BRW.ProofEmptyBondOccupation
open BRW.Radius (childSample)
open BRW (RootBranches readBranches branchesLaw)
open private readBranches_preserving from BRW.ProofOrdinaryRadiusTail

open Cut (OrdinarySample ordinarySpatialLaw)

local instance ordinaryVisitProbability (p : CriticalOffspring) :
    IsProbabilityMeasure (ordinarySpatialLaw p) := by
  unfold ordinarySpatialLaw
  infer_instance

def visitAt (w y : Site 5) (u : List ℕ) : Set OrdinarySample :=
  {X | u ∈ ordinaryTree X.1 ∧ position w X.2 u = y}

private theorem measurableSet_visitAt (w y : Site 5) (u : List ℕ) :
    MeasurableSet (visitAt w y u) :=
  (measurable_fst (measurableSet_ordinary_address u)).inter
    (measurableSet_eq_fun ((measurable_position w u).comp measurable_snd) measurable_const)

/-- The ordinary spatial tree started at `w` has a particle at `y`. -/
def ordinaryVisits (w y : Site 5) : Set OrdinarySample :=
  ⋃ u : List ℕ, visitAt w y u

private theorem measurableSet_ordinaryVisits (w y : Site 5) :
    MeasurableSet (ordinaryVisits w y) :=
  MeasurableSet.iUnion (measurableSet_visitAt w y)

/-- The singleton lower bound of Zhu, *On the critical branching random walk I*,
Theorem 4, in the form used at line 963 of `critical_brw.tex`. -/
def ZhuVisitLowerBound (p : CriticalOffspring) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ w y : Site 5,
    c / (1 + dist w y) ^ 3 ≤ (ordinarySpatialLaw p).real (ordinaryVisits w y)

private def earlierVisit (v u : List ℕ) : Prop :=
  v.length < u.length ∨ v.length = u.length ∧ Encodable.encode v < Encodable.encode u

private def firstVisit (w y : Site 5) (u : List ℕ) : Set OrdinarySample :=
  visitAt w y u ∩ ⋂ v : {v // earlierVisit v u}, (visitAt w y v)ᶜ

private theorem mem_firstVisit {w y : Site 5} {u : List ℕ} {X : OrdinarySample} :
    X ∈ firstVisit w y u ↔ X ∈ visitAt w y u ∧
      ∀ v, earlierVisit v u → X ∉ visitAt w y v := by
  simp [firstVisit, Subtype.forall]

private theorem measurableSet_firstVisit (w y : Site 5) (u : List ℕ) :
    MeasurableSet (firstVisit w y u) :=
  (measurableSet_visitAt w y u).inter
    (.iInter fun v ↦ (measurableSet_visitAt w y v).compl)

private theorem ordinaryVisits_eq_iUnion_firstVisit (w y : Site 5) :
    ordinaryVisits w y = ⋃ u, firstVisit w y u := by
  ext X
  simp only [ordinaryVisits, Set.mem_iUnion, mem_firstVisit]
  constructor
  · intro h
    let P (n : ℕ) := ∃ u : List ℕ, X ∈ visitAt w y u ∧ u.length = n
    have hP : ∃ n, P n := by
      obtain ⟨u, hu⟩ := h
      exact ⟨u.length, u, hu, rfl⟩
    let Q (k : ℕ) := ∃ u : List ℕ, X ∈ visitAt w y u ∧ u.length = Nat.find hP ∧
      Encodable.encode u = k
    have hQ : ∃ k, Q k := by
      obtain ⟨u, hu, hn⟩ := Nat.find_spec hP
      exact ⟨Encodable.encode u, u, hu, hn, rfl⟩
    obtain ⟨u, hu, hn, hk⟩ := Nat.find_spec hQ
    refine ⟨u, hu, fun v hv hvisit ↦ ?_⟩
    rcases hv with hlen | ⟨hlen, hcode⟩
    · have hmin := Nat.find_min' hP (show P v.length from ⟨v, hvisit, rfl⟩)
      omega
    · have hmin := Nat.find_min' hQ
        (show Q (Encodable.encode v) from ⟨v, hvisit, hlen.trans hn, rfl⟩)
      omega
  · rintro ⟨u, hu, _⟩
    exact ⟨u, hu⟩

private theorem firstVisit_disjoint (w y : Site 5) :
    Pairwise (Function.onFun Disjoint (firstVisit w y)) := by
  intro u v huv
  have h : earlierVisit u v ∨ earlierVisit v u := by
    have hc : Encodable.encode u ≠ Encodable.encode v :=
      fun e ↦ huv (Encodable.encode_injective e)
    rcases lt_trichotomy u.length v.length with hl | hl | hl
    · exact Or.inl (Or.inl hl)
    · rcases lt_or_gt_of_ne hc with hcode | hcode
      · exact Or.inl (Or.inr ⟨hl, hcode⟩)
      · exact Or.inr (Or.inr ⟨hl.symm, hcode⟩)
    · exact Or.inr (Or.inl hl)
  apply Set.disjoint_left.mpr
  intro X hu hv
  rcases h with h | h
  · exact (mem_firstVisit.mp hv).2 u h (mem_firstVisit.mp hu).1
  · exact (mem_firstVisit.mp hu).2 v h (mem_firstVisit.mp hv).1

private theorem position_congr_through (w : Site 5) (δ ε : StepField 5) (v : List ℕ)
    (he : ∀ s : List ℕ, s.length ≤ v.length → δ s = ε s) :
    position w δ v = position w ε v := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v j ih =>
    rw [position_child, position_child, he _ le_rfl, ih]
    intro s hs
    exact he s (hs.trans (by simp))

private theorem firstVisit_congr (w y : Site 5) (u : List ℕ) {X Y : OrdinarySample}
    (hc : ∀ s ≠ u, X.1 s = Y.1 s)
    (he : ∀ s ≠ u ++ [0], X.2 s = Y.2 s) :
    X ∈ firstVisit w y u ↔ Y ∈ firstVisit w y u := by
  have hvisit (v : List ℕ) (hv : v.length ≤ u.length) :
      X ∈ visitAt w y v ↔ Y ∈ visitAt w y v := by
    have ht (i : Fin v.length) : X.1 (v.take i) = Y.1 (v.take i) := by
      apply hc
      intro h
      have hn := congrArg List.length h
      simp [List.length_take] at hn
      omega
    have hp := position_congr_through w X.2 Y.2 v (fun s hs ↦ he s (by
      intro h
      subst s
      simp at hs
      omega))
    change ((∀ i : Fin v.length, v[i] < X.1 (v.take i)) ∧ position w X.2 v = y) ↔
      ((∀ i : Fin v.length, v[i] < Y.1 (v.take i)) ∧ position w Y.2 v = y)
    simp only [ht, hp]
  have hlength {v : List ℕ} (h : earlierVisit v u) : v.length ≤ u.length :=
    h.elim le_of_lt (fun h ↦ h.1.le)
  simp only [mem_firstVisit, hvisit u le_rfl]
  exact and_congr_right fun _ ↦
    ⟨fun h v hv ↦ mt (hvisit v (hlength hv)).mpr (h v hv),
      fun h v hv ↦ mt (hvisit v (hlength hv)).mp (h v hv)⟩

private theorem readFresh_preserving {I A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (fun X : I → A ↦ (X i, fun j : {j // j ≠ i} ↦ X j))
      (BranchingProcess.fieldMeasure μ) (μ.prod (BranchingProcess.fieldMeasure μ)) := by
  let f : Unit ⊕ {j // j ≠ i} → I := Sum.elim (fun _ ↦ i) Subtype.val
  have hf : Function.Injective f := by
    rintro (_ | j) (_ | k) h
    · congr
    · exact (k.property h.symm).elim
    · exact (j.property h).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  exact ((measurePreserving_eval_infinitePi (fun _ : Unit ↦ μ) ()).prod
    (MeasurePreserving.id _)).comp (splitField_preserving μ f hf)

private theorem regroupProduct_preserving {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun q : (A × B) × (C × D) ↦ ((q.1.1,q.2.1),(q.1.2,q.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have hs : MeasurePreserving (fun q : B × C × D ↦ (q.2.1,q.1,q.2.2))
      (b.prod (c.prod d)) (c.prod (b.prod d)) :=
    (measurePreserving_prodAssoc c b d).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id d)).comp
        ((measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm
    MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id a).prod hs).comp (measurePreserving_prodAssoc a b (c.prod d)))

private def freshCrossing (u : List ℕ) (d : Dir 5) : Set OrdinarySample :=
  {X | 0 < X.1 u ∧ X.2 (u ++ [0]) = d}

private theorem firstVisit_fresh_mass (p : CriticalOffspring) (w b : Site 5)
    (u : List ℕ) (d : Dir 5) :
    ordinarySpatialLaw p (firstVisit w b u ∩ freshCrossing u d) =
      (p.μ.toMeasure (Set.Ioi 0) / 10) * ordinarySpatialLaw p (firstVisit w b u) := by
  let A := {v : List ℕ // v ≠ u} → ℕ
  let B := {v : List ℕ // v ≠ u ++ [0]} → Dir 5
  let ν : Measure (A × B) := (BranchingProcess.fieldMeasure p.μ.toMeasure).prod
    (BranchingProcess.fieldMeasure (stepLaw 5))
  let read (X : OrdinarySample) : (ℕ × Dir 5) × (A × B) :=
    ((X.1 u, X.2 (u ++ [0])), (fun v ↦ X.1 v, fun v ↦ X.2 v))
  have hr : MeasurePreserving read (ordinarySpatialLaw p) ((p.μ.toMeasure.prod (stepLaw 5)).prod ν) :=
    (regroupProduct_preserving _ _ _ _).comp
      ((readFresh_preserving p.μ.toMeasure u).prod (readFresh_preserving (stepLaw 5) (u ++ [0])))
  let restore (q : A × B) : OrdinarySample :=
    (fun v ↦ if h : v ≠ u then q.1 ⟨v,h⟩ else 0,
      fun v ↦ if h : v ≠ u ++ [0] then q.2 ⟨v,h⟩ else (0, true))
  have hm : Measurable restore := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro v
      by_cases h : v ≠ u
      · have hm : Measurable (fun c : A ↦ c ⟨v,h⟩) := measurable_pi_apply _
        change Measurable (fun q : A × B ↦ if hv : v ≠ u then q.1 ⟨v,hv⟩ else 0)
        simp only [dite_eq_left h]
        exact hm.comp (measurable_fst : Measurable (Prod.fst : A × B → A))
      · simp [h]
    · apply Measurable.of_eval
      intro v
      by_cases h : v ≠ u ++ [0]
      · have hm : Measurable (fun c : B ↦ c ⟨v,h⟩) := measurable_pi_apply _
        change Measurable (fun q : A × B ↦ if hv : v ≠ u ++ [0] then q.2 ⟨v,hv⟩ else (0, true))
        simp only [dite_eq_left h]
        exact hm.comp (measurable_snd : Measurable (Prod.snd : A × B → B))
      · simp [h]
  let E := restore ⁻¹' firstVisit w b u
  have hE : MeasurableSet E := hm (measurableSet_firstVisit w b u)
  have he (X : OrdinarySample) : (read X).2 ∈ E ↔ X ∈ firstVisit w b u :=
    firstVisit_congr w b u (fun v hv ↦ by simp [restore, read, hv])
      (fun v hv ↦ by simp [restore, read, hv])
  have h₁ : firstVisit w b u = read ⁻¹' (Set.univ ×ˢ E) := by
    ext X
    simpa only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and] using (he X).symm
  have h₂ : firstVisit w b u ∩ freshCrossing u d =
      read ⁻¹' ((Set.Ioi 0 ×ˢ {d}) ×ˢ E) := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, he]
    exact and_comm
  rw [h₂, hr.measure_preimage ((measurableSet_Ioi.prod (MeasurableSet.singleton d)).prod hE).nullMeasurableSet,
    h₁, hr.measure_preimage (MeasurableSet.univ.prod hE).nullMeasurableSet]
  simp only [Measure.prod_prod, measure_univ, one_mul, stepLaw_singleton]
  norm_num [div_eq_mul_inv]

private theorem direction_of_adj {b e : Site 5} (h : (lattice 5).Adj b e) :
    ∃ d : Dir 5, b + dirVec d = e := by
  obtain ⟨i, h | h⟩ := LatticeProb.Graph.Zd.adj_iff.mp h
  · exact ⟨(i,true), by simpa [dirVec_eq_unit] using h.symm⟩
  · exact ⟨(i,false), by simpa [dirVec_eq_neg_unit, sub_eq_add_neg] using h.symm⟩

private theorem nonemptyFamily_eq (p : CriticalOffspring) :
    (p.μ.toMeasure).real (Set.Ioi 0) = 1 - (p.μ 0).toReal := by
  have he : Set.Ioi (0 : ℕ) = ({0} : Set ℕ)ᶜ := by
    ext k
    simp only [Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    omega
  rw [he, measureReal_compl (MeasurableSet.singleton 0)]
  simp [Measure.real, PMF.toMeasure_apply_singleton]

private theorem nonemptyFamily_pos (p : CriticalOffspring) :
    0 < (p.μ.toMeasure).real (Set.Ioi 0) := by
  obtain ⟨k, hk, hpk⟩ := Colonies.exists_bud_offspring_count p
  have hsub : {k} ⊆ Set.Ioi (0 : ℕ) := Set.singleton_subset_iff.mpr (by
    change 0 < k
    omega)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  exact (hpk.trans_le (by
    rw [← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton k)]
    exact measure_mono hsub)).ne'

private theorem ordinaryVisit_crossing (p : CriticalOffspring) (w b e : Site 5)
    (hbe : (lattice 5).Adj b e) :
    ((1 - (p.μ 0).toReal) / 10) *
      (ordinarySpatialLaw p).real (ordinaryVisits w b) ≤
        1 - Five.ordinaryBondAvoidance p b e w := by
  obtain ⟨d, hd⟩ := direction_of_adj hbe
  let S (u : List ℕ) := firstVisit w b u ∩ freshCrossing u d
  have hS (u : List ℕ) : MeasurableSet (S u) :=
    (measurableSet_firstVisit w b u).inter
      ((measurableSet_lt measurable_const ((measurable_pi_apply u).comp measurable_fst)).inter
        (measurableSet_eq_fun ((measurable_pi_apply (u ++ [0])).comp measurable_snd) measurable_const))
  have hdis : Pairwise (Function.onFun Disjoint S) :=
    fun u v huv ↦ (firstVisit_disjoint w b huv).mono Set.inter_subset_left Set.inter_subset_left
  have hsub : (⋃ u, S u) ⊆ (avoids b e w)ᶜ := by
    intro X hX ha
    obtain ⟨u, hfirst, hfresh⟩ := Set.mem_iUnion.mp hX
    have hv := (mem_firstVisit.mp hfirst).1
    have hchild := (child_mem_ordinaryTree X.1 u 0).mpr ⟨hv.1, hfresh.1⟩
    apply ha u 0 hchild
    exact Or.inl ⟨hv.2, by rw [position_child, hfresh.2, hv.2, hd]⟩
  have hmass : (p.μ.toMeasure (Set.Ioi 0) / 10) *
      ordinarySpatialLaw p (ordinaryVisits w b) ≤ ordinarySpatialLaw p (avoids b e w)ᶜ := by
    rw [ordinaryVisits_eq_iUnion_firstVisit, measure_iUnion (firstVisit_disjoint w b)
      (measurableSet_firstVisit w b), ← ENNReal.tsum_mul_left]
    simp_rw [← firstVisit_fresh_mass p w b _ d]
    rw [← measure_iUnion hdis hS]
    exact measure_mono hsub
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat] at h
  change _ ≤ (ordinarySpatialLaw p).real (avoids b e w)ᶜ at h
  rw [measureReal_compl (measurableSet_avoids b e w)] at h
  rw [← nonemptyFamily_eq p]
  have hlaw : Five.ordinarySpatialLaw p = ordinarySpatialLaw p := rfl
  simpa [Five.ordinaryBondAvoidance, Measure.real, hlaw] using h

/-- The bond deficit of lines 959–966 follows from Zhu's singleton visiting lower bound. -/
theorem zhuVisitBondDeficit_of_visitLowerBound (p : CriticalOffspring)
    (h : ZhuVisitLowerBound p) : Five.ZhuVisitBondDeficit p := by
  obtain ⟨a, ha, hvisit⟩ := h
  let q := (1 - (p.μ 0).toReal) / 10
  have hq : 0 < q := div_pos ((nonemptyFamily_eq p) ▸ nonemptyFamily_pos p) (by norm_num)
  refine ⟨a * q / 27, by positivity, ?_⟩
  intro z b e R hR hbe hb _ y
  rw [mul_div_assoc, occupationWeight_div z hR y]
  let D := (a * q / 27) * radialWeight z R y
  change D ≤ 1 - Five.childBondAvoidance p b e y
  have hbz : dist z b ≤ R :=
    (mem_latticeCube_iff_dist_le _ _ (zero_le_one.trans hR)).mp hb
  have hneighbor (d : Dir 5) :
      D ≤ 1 - Five.ordinaryBondAvoidance p b e (y + dirVec d) := by
    let w := y + dirVec d
    have hd : dist w b ≤ 1 + (dist y z + R) :=
      (dist_triangle w y b).trans (add_le_add
        (by rw [dist_comm]; exact dist_step_le_one y d)
        ((dist_triangle y z b).trans (add_le_add (le_refl _) hbz)))
    have hden : 1 + dist w b ≤ 3 * (R + dist y z) := by linarith [dist_nonneg (x := y) (y := z)]
    calc
      D = q * (a / (3 * (R + dist y z)) ^ 3) := by
        dsimp [D, radialWeight]
        have hpos : 0 < R + dist y z := by positivity
        field_simp; ring
      _ ≤ q * (a / (1 + dist w b) ^ 3) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left ha.le (by positivity)
            (pow_le_pow_left₀ (by positivity) hden 3)) hq.le
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hvisit w b) hq.le).trans
        (ordinaryVisit_crossing p w b e hbe)
  have hwalk : walkOp (Five.ordinaryBondAvoidance p b e) y ≤ 1 - D := by
    rw [walkOp_eq_sum_dir]
    norm_num only [Nat.cast_ofNat, show (2 : ℝ) * 5 = 10 by norm_num]
    calc
      _ ≤ (∑ _d : Dir 5, (1 - D)) / 10 :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun d _ ↦ by linarith only [hneighbor d]) (by norm_num)
      _ = _ := by simp [Dir, Fintype.card_prod, nsmul_eq_mul]; ring
  have hbavg := bondAverage_le_walk b e
    (fun x ↦ (ordinaryBondAvoidance_mem_Icc p b e x).1) y
  change Five.childBondAvoidance p b e y ≤ _ at hbavg
  linarith only [hbavg.trans hwalk]

#print axioms zhuVisitBondDeficit_of_visitLowerBound

/-! ### Green function bounds for the ordinary-tree second moment -/

private theorem step_toward_zero {x : Site 5} (hx : x ≠ 0) :
    ∃ a : Dir 5, graphNorm (x + dirVec a) + 1 = graphNorm x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  refine ⟨(i, decide (x i ≤ 0)), ?_⟩
  unfold graphNorm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : (∑ j ∈ Finset.univ.erase i,
      ((x + dirVec (i, decide (x i ≤ 0))) j).natAbs) =
      ∑ j ∈ Finset.univ.erase i, (x j).natAbs := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [dirVec, Pi.add_apply, (Finset.mem_erase.mp hj).1]
  rw [hrest]
  by_cases h : x i ≤ 0 <;> simp [dirVec, Pi.add_apply, h] <;> omega

private theorem graphNorm_lipschitz_from_zero (f : Site 5 → ℝ) {K : ℝ}
    (h : ∀ x (i : Fin 5), |f x - f (x + dirVec (i, true))| ≤ K) (x : Site 5) :
    f 0 - f x ≤ K * (graphNorm x : ℝ) := by
  refine (measure (graphNorm (d := 5))).wf.induction
    (C := fun v ↦ f 0 - f v ≤ K * (graphNorm v : ℝ)) x ?_
  intro x ih
  by_cases hx : x = 0
  · simp [hx, graphNorm]
  obtain ⟨⟨i, sign⟩, hnorm⟩ := step_toward_zero hx
  let v := x + dirVec (i, sign)
  have hv := ih v (show graphNorm v < graphNorm x by dsimp [v]; omega)
  have hstep : f v - f x ≤ K := by
    cases sign
    · have hvx : v + dirVec (i, true) = x := by
        simp [v, dirVec_eq_neg_unit, dirVec_eq_unit, add_assoc]
      exact (le_abs_self _).trans (hvx ▸ h v i)
    · simpa [v, neg_sub] using (neg_le_abs _).trans (h x i)
  have hcast : (graphNorm x : ℝ) = (graphNorm v : ℝ) + 1 := by
    exact_mod_cast hnorm.symm
  rw [hcast, mul_add, mul_one]
  linarith only [hv, hstep]

private theorem lazyHeat_gradient_uniform (n : ℕ) (hn : 1 ≤ n) (w : Site 5) (i : Fin 5) :
    |Q^[n] (delta0 : Site 5 → ℝ) w - Q^[n] delta0 (w + dirVec (i,true))| ≤
      (8 * |gradConst 5|) / (n : ℝ) ^ 3 := by
  have h := iterate_delta0_gradient (d := 5) (by norm_num) hn w i
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp (-((graphNorm w : ℝ)) ^ 2 / (8 * ((n : ℝ) + 5))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc
    _ ≤ _ := h
    _ ≤ 8 * |gradConst 5| * (n : ℝ) ^ (-3 : ℝ) * 1 := by
      norm_num only [Nat.cast_ofNat, show -((5 : ℝ) + 1) / 2 = -3 by norm_num]
      apply mul_le_mul _ hexp (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) (by positivity)
    _ = _ := by
      rw [Real.rpow_neg hn0.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      simp [div_eq_mul_inv]

/-- Sum the lazy heat kernel on a diffusive time window. The on-diagonal lower
bound persists there by the uniform gradient estimate. -/
private theorem green_lower_graphNorm :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Site 5,
      c / (1 + (graphNorm x : ℝ)) ^ 3 ≤ srwGreenInf 5 x := by
  let A : ℝ := 8 * |gradConst 5|
  obtain ⟨k, hk⟩ := exists_nat_gt (1 + 486 * A)
  have hk1 : 1 ≤ k := by
    have hA : 0 ≤ A := by dsimp [A]; positivity
    exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine ⟨1 / (972 * (k : ℝ) ^ 3), by positivity, fun x ↦ ?_⟩
  let m := k * (1 + graphNorm x)
  have hm : 1 ≤ m := by dsimp [m]; exact Nat.mul_pos hk1 (by omega)
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := zero_lt_one.trans_le hmR
  have hm_eq : (m : ℝ) = (k : ℝ) * (1 + (graphNorm x : ℝ)) := by simp [m]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let W := Finset.Ico (m ^ 2) (2 * m ^ 2)
  have htime (n : ℕ) (hn : n ∈ W) :
      1 / (486 * (m : ℝ) ^ 5) ≤ Q^[n] (delta0 : Site 5 → ℝ) x := by
    obtain ⟨hnl, hnu⟩ := Finset.mem_Ico.mp hn
    have hm2 : 0 < m ^ 2 := Nat.pow_pos hm
    have hn1 : 1 ≤ n := hm2.trans_le hnl
    have hnlo : (m : ℝ) ^ 2 ≤ n := by exact_mod_cast hnl
    have hnhi : (n : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by exact_mod_cast hnu.le
    have hdiag : 1 / (243 * (m : ℝ) ^ 5) ≤ Q^[n] (delta0 : Site 5 → ℝ) 0 := by
      refine le_trans ?_ (iterate_delta0_zero_ge (d := 5) (by norm_num) n)
      rw [inv_pow, ← one_div]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      calc
        Real.sqrt (4 * (n : ℝ) + 1) ^ 5 ≤ (3 * (m : ℝ)) ^ 5 := by
          gcongr
          apply Real.sqrt_le_iff.mpr
          constructor
          · positivity
          · nlinarith only [hnhi, hmR, mul_nonneg (sub_nonneg.mpr hmR) (show 0 ≤ (m : ℝ) + 1 by positivity)]
        _ = _ := by ring
    have hgrad : Q^[n] (delta0 : Site 5 → ℝ) 0 - Q^[n] delta0 x ≤
        (A / (n : ℝ) ^ 3) * (graphNorm x : ℝ) :=
      graphNorm_lipschitz_from_zero (Q^[n] (delta0 : Site 5 → ℝ))
        (lazyHeat_gradient_uniform n hn1) x
    have herr : (A / (n : ℝ) ^ 3) * (graphNorm x : ℝ) ≤ 1 / (486 * (m : ℝ) ^ 5) := by
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn1
      have hscale : 486 * A * (graphNorm x : ℝ) ≤ (m : ℝ) := by
        rw [hm_eq]
        have hcoef : 486 * A ≤ (k : ℝ) := by linarith only [hk]
        nlinarith only [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (graphNorm x)),
          Nat.cast_nonneg (α := ℝ) k]
      calc
        _ ≤ (A / ((m : ℝ)^2)^3) * (graphNorm x : ℝ) := by gcongr
        _ = (486 * A * (graphNorm x : ℝ)) / (486 * (m : ℝ) ^ 6) := by
          field_simp [hm0.ne']
        _ ≤ (m : ℝ) / (486 * (m : ℝ) ^ 6) :=
          div_le_div_of_nonneg_right hscale (by positivity)
        _ = _ := by field_simp [hm0.ne']
    linarith only [hdiag, hgrad, herr, show 1 / (243 * (m : ℝ)^5) =
      2 * (1 / (486 * (m : ℝ)^5)) by field_simp [hm0.ne']; ring]
  have hsum : ∑ n ∈ W, Q^[n] (delta0 : Site 5 → ℝ) x ≤ 2 * srwGreenInf 5 x := by
    rw [srwGreenInf, ← tsum_iterate_delta0_eq (d := 5) (by norm_num)]
    exact (summable_iterate_delta0 (by norm_num : 3 ≤ 5) x).sum_le_tsum W
      (fun n _ ↦ iterate_delta0_nonneg n x)
  have hW : W.card = m ^ 2 := by simp [W, Nat.card_Ico, two_mul]
  have hcount : 1 / (486 * (m : ℝ) ^ 3) ≤ ∑ n ∈ W, Q^[n] (delta0 : Site 5 → ℝ) x := by
    calc
      _ = ∑ _n ∈ W, 1 / (486 * (m : ℝ) ^ 5) := by
        rw [Finset.sum_const, hW, nsmul_eq_mul]
        push_cast
        field_simp [hm0.ne']
      _ ≤ _ := Finset.sum_le_sum htime
  have htarget : 1 / (972 * (k : ℝ)^3) / (1 + (graphNorm x : ℝ))^3 =
      (1 / (486 * (m : ℝ)^3)) / 2 := by
    rw [hm_eq]
    field_simp [hk0.ne', (show 0 < 1 + (graphNorm x : ℝ) by positivity).ne']; ring
  rw [htarget]
  linarith only [hcount.trans hsum]

private theorem green_lower_dist :
    ∃ c : ℝ, 0 < c ∧ ∀ w y : Site 5, c / (1 + dist w y)^3 ≤ green5 w y := by
  obtain ⟨c, hc, h⟩ := green_lower_graphNorm
  refine ⟨c / 125, by positivity, fun w y ↦ ?_⟩
  have hcoord (i : Fin 5) : dist (w i) (y i) ≤ dist w y :=
    (dist_pi_le_iff dist_nonneg).mp le_rfl i
  have hdist : (graphNorm (w-y) : ℝ) ≤ 5 * dist w y := by
    calc
      _ = ∑ i : Fin 5, dist (w i) (y i) := by
        simp only [graphNorm, Nat.cast_sum, Int.dist_eq', Int.abs_eq_natAbs,
          Pi.sub_apply, Int.cast_natCast]
      _ ≤ ∑ _i : Fin 5, dist w y := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = c / (5 * (1 + dist w y)) ^ 3 := by
      field_simp [(show 0 < 1 + dist w y by positivity).ne']; ring
    _ ≤ c / (1 + (graphNorm (w-y) : ℝ)) ^ 3 :=
      div_le_div_of_nonneg_left hc.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith only [hdist]) _)
    _ ≤ _ := h (w-y)

/-! ### The first two moments of ordinary local time -/

private def stepAverage (f : Site 5 → ℝ≥0∞) (w : Site 5) : ℝ≥0∞ :=
  (∑ d : Dir 5, f (w + dirVec d)) / 10

private theorem stepAverage_mono {f g : Site 5 → ℝ≥0∞} (h : f ≤ g) (w : Site 5) :
    stepAverage f w ≤ stepAverage g w := by
  unfold stepAverage
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun d _ ↦ h _) 10

private theorem stepAverage_ofReal {f : Site 5 → ℝ} (h : ∀ w, 0 ≤ f w) (w : Site 5) :
    stepAverage (fun v ↦ ENNReal.ofReal (f v)) w = ENNReal.ofReal (walkOp f w) := by
  rw [walkOp_eq_sum_dir, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ h _)]
  norm_num [stepAverage]

private def depthLocalTime (n : ℕ) (w y : Site 5) (X : OrdinarySample) : ℝ≥0∞ :=
  localTime {u | u ∈ ordinaryTree X.1 ∧ u.length < n} (position w X.2) y

private theorem measurable_depthLocalTime (n : ℕ) (w y : Site 5) :
    Measurable (depthLocalTime n w y) := by
  unfold depthLocalTime localTime
  apply Measurable.tsum
  intro u
  by_cases hu : u.length < n
  · simp only [Set.mem_ofPred_eq, hu, and_true]
    exact Measurable.ite (measurableSet_visitAt w y u) measurable_const measurable_const
  · simp [hu]

private def arrivedLocalTime (n : ℕ) (w y : Site 5) (X : OrdinarySample) : ℝ≥0∞ :=
  depthLocalTime n (w + dirVec (X.2 [])) y X

private theorem measurable_arrivedLocalTime (n : ℕ) (w y : Site 5) :
    Measurable (arrivedLocalTime n w y) := by
  have hr : Measurable (fun X : OrdinarySample ↦ (X.2 [], X)) :=
    ((measurable_pi_apply []).comp (measurable_snd : Measurable (Prod.snd : OrdinarySample → StepField 5))).prodMk
      measurable_id
  exact (measurable_from_prod_countable_right (f := fun q : Dir 5 × OrdinarySample ↦
    depthLocalTime n (w + dirVec q.1) y q.2)
    (fun d ↦ measurable_depthLocalTime n (w + dirVec d) y)).comp hr

private theorem lintegral_arrivedLocalTime_pow (p : CriticalOffspring) (n r : ℕ) (w y : Site 5) :
    (∫⁻ X, arrivedLocalTime n w y X ^ r ∂ordinarySpatialLaw p) =
      stepAverage (fun v ↦ ∫⁻ X, depthLocalTime n v y X ^ r ∂ordinarySpatialLaw p) w := by
  let μ := ordinarySpatialLaw p
  let refresh (q : OrdinarySample × Dir 5) : OrdinarySample :=
    (q.1.1, Function.update q.1.2 [] q.2)
  have hr : MeasurePreserving refresh (μ.prod (stepLaw 5)) μ :=
    ((MeasurePreserving.id (ordinaryLaw p)).prod refreshRootDirection_preserving).comp
      (measurePreserving_prodAssoc _ _ _)
  have hm : Measurable (fun X ↦ arrivedLocalTime n w y X ^ r) :=
    (measurable_arrivedLocalTime n w y).pow_const r
  have hm' : Measurable (fun q ↦ arrivedLocalTime n w y (refresh q) ^ r) :=
    hm.comp hr.measurable
  rw [← hr.lintegral_comp hm, lintegral_prod_symm _ hm'.aemeasurable,
    lintegral_countable', tsum_fintype, stepAverage, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  have h (X : OrdinarySample) :
      arrivedLocalTime n w y (refresh (X,d)) = depthLocalTime n (w + dirVec d) y X := by
    simp only [arrivedLocalTime, refresh, Function.update_self, depthLocalTime]
    have he := funext (steps_ignoring_root (w + dirVec d)
      (fun u hu ↦ Function.update_of_ne hu d X.2))
    rw [he]
  simp_rw [h, stepLaw_singleton]
  norm_num [μ]

private theorem lintegral_with_children (p : CriticalOffspring)
    (F : ℕ → (ℕ → OrdinarySample) → ℝ≥0∞) (hF : ∀ k, Measurable (F k)) :
    (∫⁻ X, F (X.1 []) (childSample X) ∂ordinarySpatialLaw p) =
      ∑' k : ℕ, (∫⁻ t, F k t ∂BranchingProcess.fieldMeasure (ordinarySpatialLaw p)) * p.μ k := by
  let f (q : RootBranches) := F q.1 q.2
  have hf : Measurable f := measurable_from_prod_countable_right hF
  change (∫⁻ X, f (readBranches X) ∂ordinarySpatialLaw p) = _
  rw [(readBranches_preserving p).lintegral_comp hf, branchesLaw, lintegral_prod _ hf.aemeasurable,
    lintegral_countable']
  simp [f, PMF.toMeasure_apply_singleton]

private theorem lintegral_childSum (p : CriticalOffspring) (H : OrdinarySample → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ X, ∑ j ∈ Finset.range (X.1 []), H (childSample X j) ∂ordinarySpatialLaw p) =
      ∫⁻ X, H X ∂ordinarySpatialLaw p := by
  let F (k : ℕ) (t : ℕ → OrdinarySample) := ∑ j ∈ Finset.range k, H (t j)
  rw [lintegral_with_children p F (fun k ↦
    (Finset.range k).measurable_sum fun j _ ↦ hH.comp (measurable_pi_apply j))]
  have h (k : ℕ) : (∫⁻ t, F k t ∂BranchingProcess.fieldMeasure (ordinarySpatialLaw p)) =
      (k : ℝ≥0∞) * ∫⁻ X, H X ∂ordinarySpatialLaw p := by
    dsimp only [F]
    rw [lintegral_finsetSum (f := fun j (t : ℕ → OrdinarySample) ↦ H (t j))
      _ (fun j _ ↦ hH.comp (measurable_pi_apply j))]
    have he (j : ℕ) :
        (∫⁻ t : ℕ → OrdinarySample, H (t j) ∂BranchingProcess.fieldMeasure (ordinarySpatialLaw p)) =
          ∫⁻ X, H X ∂ordinarySpatialLaw p :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ordinarySpatialLaw p) j).lintegral_comp hH
    simp_rw [he]
    simp [nsmul_eq_mul]
  simp_rw [h, mul_right_comm (b := (∫⁻ X, H X ∂ordinarySpatialLaw p))]
  rw [ENNReal.tsum_mul_right, p.critical, one_mul]

private theorem lintegral_childSum_sq (p : CriticalOffspring) (H : OrdinarySample → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ X, (∑ j ∈ Finset.range (X.1 []), H (childSample X j)) ^ 2 ∂ordinarySpatialLaw p) =
      (∫⁻ X, H X ^ 2 ∂ordinarySpatialLaw p) + p.variance * (∫⁻ X, H X ∂ordinarySpatialLaw p) ^ 2 := by
  let μ := ordinarySpatialLaw p
  let ν := BranchingProcess.fieldMeasure (ι := ℕ) μ
  let a := ∫⁻ X, H X ∂μ
  let b := ∫⁻ X, H X ^ 2 ∂μ
  let Y (i : ℕ) (t : ℕ → OrdinarySample) := H (t i)
  have hY (i : ℕ) : Measurable (Y i) := hH.comp (measurable_pi_apply i)
  let F (k : ℕ) (t : ℕ → OrdinarySample) := (∑ j ∈ Finset.range k, Y j t) ^ 2
  rw [lintegral_with_children p F (fun k ↦
    ((Finset.range k).measurable_sum fun j _ ↦ hY j).pow_const 2)]
  have hp (i j : ℕ) : (∫⁻ t, Y i t * Y j t ∂ν) = if i = j then b else a ^ 2 := by
    have heval (k : ℕ) : MeasurePreserving (fun t : ℕ → OrdinarySample ↦ t k) ν μ :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k
    have hE (k : ℕ) : (∫⁻ t, Y k t ∂ν) = a := (heval k).lintegral_comp hH
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      simpa only [Y, b, pow_two, Pi.mul_apply] using (heval i).lintegral_comp (hH.mul hH)
    · have hind : IndepFun (Y i) (Y j) ν :=
        ((BranchingProcess.coord_iIndepFun (ι := ℕ) μ).indepFun hij).comp hH hH
      rw [ite_eq_right hij]
      simpa only [Pi.mul_apply, hE, pow_two] using
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hY i) (hY j) hind
  have h (k : ℕ) : (∫⁻ t, F k t ∂ν) = (k : ℝ≥0∞) * b +
      (k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) * a ^ 2 := by
    have hF (t : ℕ → OrdinarySample) :
        F k t = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, Y i t * Y j t := by
      dsimp only [F]
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hF]
    rw [lintegral_finsetSum (f := fun i t ↦ ∑ j ∈ Finset.range k, Y i t * Y j t)
      _ (fun i _ ↦ (Finset.range k).measurable_sum fun j _ ↦ (hY i).mul (hY j))]
    simp_rw [lintegral_finsetSum (f := fun j t ↦ Y _ t * Y j t)
      _ (fun j _ ↦ (hY _).mul (hY j)), hp]
    have hinner (i : ℕ) (hi : i ∈ Finset.range k) :
        (∑ j ∈ Finset.range k, if i = j then b else a ^ 2) =
          ((k - 1 : ℕ) : ℝ≥0∞) * a ^ 2 + b := by
      rw [← Finset.sum_erase_add _ _ hi, ite_eq_left rfl]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ ↦ a ^ 2) (fun j hj ↦
        ite_eq_right (Finset.mem_erase.mp hj).1.symm)]
      simp [Finset.card_erase_of_mem hi, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  change (∑' k : ℕ, (∫⁻ t, F k t ∂ν) * p.μ k) = b + p.variance * a ^ 2
  simp_rw [h, add_mul, mul_right_comm (b := b), mul_right_comm (b := a ^ 2)]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, p.critical, one_mul,
    p.tsum_extraChildren]

private def depthMoment (p : CriticalOffspring) (r n : ℕ) (w y : Site 5) : ℝ≥0∞ :=
  ∫⁻ X, depthLocalTime n w y X ^ r ∂ordinarySpatialLaw p

private def rootVisit (w y : Site 5) : ℝ≥0∞ := if w = y then 1 else 0

private theorem depthMoment_first (p : CriticalOffspring) (n : ℕ) (w y : Site 5) :
    depthMoment p 1 (n+1) w y =
      rootVisit w y + stepAverage (fun v ↦ depthMoment p 1 n v y) w := by
  simp only [depthMoment, pow_one, depthLocalTime, localTime_ordinary_succ]
  change (∫⁻ X, rootVisit w y + ∑ j ∈ Finset.range (X.1 []),
    arrivedLocalTime n w y (childSample X j) ∂ordinarySpatialLaw p) = _
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_childSum p _ (measurable_arrivedLocalTime n w y)]
  congr 1
  simpa only [depthMoment, depthLocalTime, pow_one] using lintegral_arrivedLocalTime_pow p n 1 w y

set_option maxHeartbeats 500000 in
private theorem depthMoment_second (p : CriticalOffspring) (n : ℕ) (w y : Site 5) :
    depthMoment p 2 (n+1) w y =
      rootVisit w y + 2 * rootVisit w y * stepAverage (fun v ↦ depthMoment p 1 n v y) w +
        (stepAverage (fun v ↦ depthMoment p 2 n v y) w +
          p.variance * (stepAverage (fun v ↦ depthMoment p 1 n v y) w) ^ 2) := by
  let H := arrivedLocalTime n w y
  let F (k : ℕ) (t : ℕ → OrdinarySample) := ∑ j ∈ Finset.range k, H (t j)
  let S := (fun q : RootBranches ↦ F q.1 q.2) ∘ readBranches
  have hH : Measurable H := measurable_arrivedLocalTime n w y
  have hS : Measurable S := by
    have hF (k : ℕ) : Measurable (F k) :=
      (Finset.range k).measurable_sum (fun j _ ↦ hH.comp (measurable_pi_apply j))
    have hf : Measurable (fun q : RootBranches ↦ F q.1 q.2) :=
      measurable_from_prod_countable_right hF
    exact hf.comp (readBranches_preserving p).measurable
  have hl (X : OrdinarySample) : depthLocalTime (n+1) w y X = rootVisit w y + S X := by
    simpa only [depthLocalTime, rootVisit, S, F, Function.comp_apply, readBranches, H,
      arrivedLocalTime, childSample, subtree] using localTime_ordinary_succ X w y n
  have hr : (rootVisit w y) ^ 2 = rootVisit w y := by unfold rootVisit; split_ifs <;> norm_num
  unfold depthMoment
  simp_rw [hl, add_sq, hr]
  rw [lintegral_add_left (f := fun X : OrdinarySample ↦ rootVisit w y + 2 * rootVisit w y * S X)
      (measurable_const.add (measurable_const.mul hS)) (fun X ↦ S X ^ 2),
    lintegral_add_left (f := fun _ : OrdinarySample ↦ rootVisit w y)
      measurable_const (fun X ↦ 2 * rootVisit w y * S X),
    lintegral_const, measure_univ, mul_one, lintegral_const_mul (f := S) _ hS]
  change rootVisit w y + 2 * rootVisit w y *
      (∫⁻ X, ∑ j ∈ Finset.range (X.1 []), H (childSample X j) ∂ordinarySpatialLaw p) +
      (∫⁻ X, (∑ j ∈ Finset.range (X.1 []), H (childSample X j)) ^ 2 ∂ordinarySpatialLaw p) = _
  rw [lintegral_childSum _ _ hH, lintegral_childSum_sq _ _ hH]
  dsimp only [H]
  rw [lintegral_arrivedLocalTime_pow p n 2 w y]
  have h₁ := lintegral_arrivedLocalTime_pow p n 1 w y
  simp only [pow_one] at h₁ ⊢
  rw [h₁]

private theorem depthMoment_zero (p : CriticalOffspring) (r : ℕ) (hr : r ≠ 0) (w y : Site 5) :
    depthMoment p r 0 w y = 0 := by
  simp [depthMoment, depthLocalTime, localTime, zero_pow hr]

private theorem depthMoment_first_eq_heat (p : CriticalOffspring) (n : ℕ) (w y : Site 5) :
    depthMoment p 1 n w y =
      ENNReal.ofReal (∑ j ∈ Finset.range n, srwHeat 5 j (w-y)) := by
  induction n generalizing w with
  | zero => simp [depthMoment_zero p 1 (by decide)]
  | succ n ih =>
    have hheat (j : ℕ) : walkOp (fun v ↦ srwHeat 5 j (v-y)) w = srwHeat 5 (j+1) (w-y) := by
      rw [walkOp_eq_sum_dir, srwHeat_succ_eq_sum_dir]
      simp only [add_sub_right_comm]
    simp_rw [depthMoment_first, ih]
    rw [stepAverage_ofReal (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ srwHeat_nonneg _ _)),
      walkOp_sum5, Finset.sum_congr rfl (fun j _ ↦ hheat j), Finset.sum_range_succ']
    have hr : ENNReal.ofReal (srwHeat 5 0 (w-y)) = rootVisit w y := by
      by_cases h : w = y <;> simp [rootVisit, srwHeat_zero, sub_eq_zero, h]
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ srwHeat_nonneg _ _)
      (srwHeat_nonneg _ _), hr, add_comm]

private theorem depthMoment_first_sup (p : CriticalOffspring) (w y : Site 5) :
    (⨆ n, depthMoment p 1 n w y) = ENNReal.ofReal (green5 w y) := by
  simp_rw [depthMoment_first_eq_heat, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ srwHeat_nonneg _ _)]
  rw [← ENNReal.tsum_eq_iSup_nat, green5, srwGreenInf,
    ENNReal.ofReal_tsum_of_nonneg (fun j ↦ srwHeat_nonneg j _) (summable_srwHeat (by norm_num) _)]

/-! ### Bounding the second moment by a Green potential -/

private theorem green_upper_dist :
    ∃ C : ℝ, 0 < C ∧ ∀ w y : Site 5, green5 w y ≤ C / (1 + dist w y)^3 := by
  obtain ⟨C, hC, h⟩ := exists_srwGreenInf_le 1
  refine ⟨C, hC, fun w y ↦ (h (w-y)).trans ?_⟩
  exact div_le_div_of_nonneg_left hC.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl 1) (dist_le_graphNorm w y)) _)

private def visitDiagram (w y : Site 5) : ℝ :=
  ∑' v, green5 w v * green5 v y ^ 2

private theorem summable_visitDiagram (w y : Site 5) :
    Summable (fun v ↦ green5 w v * green5 v y ^ 2) := by
  obtain ⟨C, hC, hg⟩ := green_upper_dist
  have hs : Summable (fun v : Site 5 ↦ green5 v y ^ 2) :=
    (summable_srwGreenInf_sq 0).comp_injective (sub_left_injective (b := y))
  refine Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (green5_nonneg w v) (sq_nonneg _)) ?_
    (hs.mul_left C)
  intro v
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (hg w v).trans
    (div_le_self hC.le (one_le_pow₀ (by linarith only [dist_nonneg (x := w) (y := v)])))

private theorem visitDiagram_nonneg (w y : Site 5) : 0 ≤ visitDiagram w y :=
  tsum_nonneg fun v ↦ mul_nonneg (green5_nonneg w v) (sq_nonneg _)

private theorem visitDiagram_poisson (w y : Site 5) :
    walkOp (fun v ↦ visitDiagram v y) w + green5 w y ^ 2 = visitDiagram w y := by
  have he : walkOp (fun x ↦ visitDiagram x y) w =
      ∑' v, walkOp (fun x ↦ green5 x v) w * green5 v y ^ 2 := by
    calc
      _ = (∑ d : Dir 5, ∑' v, green5 (w + dirVec d) v * green5 v y ^ 2) / 10 := by
        norm_num [walkOp_eq_sum_dir, visitDiagram]
      _ = ∑' v, (∑ d : Dir 5, green5 (w + dirVec d) v * green5 v y ^ 2) / 10 := by
        rw [tsum_div_const, Summable.tsum_finsetSum
          (fun d _ ↦ summable_visitDiagram (w + dirVec d) y)]
      _ = _ := by
        apply tsum_congr
        intro v
        rw [← Finset.sum_mul, walkOp_eq_sum_dir, mul_div_right_comm]
        norm_num
  rw [he]
  have hs (v : Site 5) : walkOp (fun x ↦ green5 x v) w * green5 v y ^ 2 =
      green5 w v * green5 v y ^ 2 - if w = v then green5 w y ^ 2 else 0 := by
    rw [green5_poisson, sub_mul]
    by_cases h : w = v <;> simp [h]
  simp_rw [hs]
  have hfinite : Summable (fun v : Site 5 ↦ if w = v then green5 w y ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {w}) (fun v hv ↦ ite_eq_right (by simpa [eq_comm] using hv))
  rw [(summable_visitDiagram w y).tsum_sub hfinite]
  simp [visitDiagram]

/-- One Green factor is small by the triangle inequality. The remaining two
are summable, using the square summability of the Green function. -/
private theorem visitDiagram_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ w y : Site 5, visitDiagram w y ≤ K / (1 + dist w y) ^ 3 := by
  obtain ⟨C, hC, hg⟩ := green_upper_dist
  let L := ∑' u : Site 5, srwGreenInf 5 u ^ 2
  have hL : 0 ≤ L := tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨8 * C * (2 * L + 1), by positivity, fun w y ↦ ?_⟩
  let D := 1 + dist w y
  let E := 8 * C / D ^ 3
  have hE : 0 ≤ E := by positivity
  have hpoint (v : Site 5) :
      green5 w v * green5 v y ^ 2 ≤ E * (green5 w v ^ 2 + green5 v y ^ 2) := by
    have hsmall (s t : Site 5) (h : D ≤ 2 * (1 + dist s t)) : green5 s t ≤ E := by
      refine (hg s t).trans ?_
      calc
        _ = 8 * C / (2 * (1 + dist s t)) ^ 3 := by
          field_simp [(show 0 < 1 + dist s t by positivity).ne']; ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) h _)
    by_cases h : D ≤ 2 * (1 + dist w v)
    · exact (mul_le_mul_of_nonneg_right (hsmall w v h) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hE)
    · have h' : D ≤ 2 * (1 + dist v y) := by
        dsimp [D] at h ⊢
        linarith only [lt_of_not_ge h, dist_triangle w v y]
      calc
        _ = green5 v y * (green5 w v * green5 v y) := by ring
        _ ≤ E * (green5 w v ^ 2 + green5 v y ^ 2) := by
          apply mul_le_mul (hsmall v y h') _ (mul_nonneg (green5_nonneg _ _) (green5_nonneg _ _)) hE
          nlinarith only [sq_nonneg (green5 w v - green5 v y), sq_nonneg (green5 w v),
            sq_nonneg (green5 v y)]
  have hs₁ : Summable (fun v : Site 5 ↦ green5 w v ^ 2) :=
    (summable_srwGreenInf_sq 0).comp_injective (Equiv.subLeft w).injective
  have hs₂ : Summable (fun v : Site 5 ↦ green5 v y ^ 2) :=
    (summable_srwGreenInf_sq 0).comp_injective (Equiv.subRight y).injective
  have h₁ : ∑' v, green5 w v ^ 2 = L :=
    (Equiv.subLeft w).tsum_eq (fun u ↦ srwGreenInf 5 u ^ 2)
  have h₂ : ∑' v, green5 v y ^ 2 = L :=
    (Equiv.subRight y).tsum_eq (fun u ↦ srwGreenInf 5 u ^ 2)
  calc
    _ ≤ ∑' v, E * (green5 w v ^ 2 + green5 v y ^ 2) :=
      (summable_visitDiagram w y).tsum_le_tsum hpoint ((hs₁.add hs₂).mul_left E)
    _ = E * (L + L) := by rw [tsum_mul_left, hs₁.tsum_add hs₂, h₁, h₂]
    _ ≤ _ := by
      change (8*C / D^3) * (L+L) ≤ (8*C*(2*L+1)) / D^3
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

private theorem depthMoment_second_le (p : CriticalOffspring) {C : ℝ} (hC : 0 < C)
    (hG : ∀ w y : Site 5, green5 w y ≤ C / (1 + dist w y)^3) (n : ℕ) (w y : Site 5) :
    depthMoment p 2 n w y ≤ ENNReal.ofReal
      ((1 + 2*C) * green5 w y + p.variance.toReal * visitDiagram w y) := by
  let A := 1 + 2*C
  let σ := p.variance.toReal
  let U (v : Site 5) := A * green5 v y + σ * visitDiagram v y
  have hU (v : Site 5) : 0 ≤ U v := by
    dsimp [U, A, σ]
    exact add_nonneg (mul_nonneg (by positivity) (green5_nonneg _ _))
      (mul_nonneg ENNReal.toReal_nonneg (visitDiagram_nonneg _ _))
  have hcoeff : ENNReal.ofReal σ = p.variance := ENNReal.ofReal_toReal p.variance_lt_top.ne
  have hmean (v : Site 5) (k : ℕ) :
      stepAverage (fun x ↦ depthMoment p 1 k x y) v ≤ ENNReal.ofReal (green5 v y) := by
    calc
      _ ≤ stepAverage (fun x ↦ ENNReal.ofReal (green5 x y)) v :=
        stepAverage_mono (fun x ↦ by
          rw [← depthMoment_first_sup p x y]
          exact le_iSup (fun m : ℕ ↦ depthMoment p 1 m x y) k) v
      _ ≤ _ := by
        rw [stepAverage_ofReal (fun x ↦ green5_nonneg x y), green5_poisson]
        apply ENNReal.ofReal_le_ofReal
        split_ifs <;> linarith
  have hsource (v : Site 5) :
      ENNReal.ofReal (if v = y then A else 0) +
        (stepAverage (fun x ↦ ENNReal.ofReal (U x)) v +
          p.variance * ENNReal.ofReal (green5 v y) ^ 2) = ENNReal.ofReal (U v) := by
    have havg : 0 ≤ walkOp U v := by
      rw [walkOp_eq_sum_dir]
      exact div_nonneg (Finset.sum_nonneg fun d _ ↦ hU _) (by positivity)
    have hbranch : 0 ≤ σ * green5 v y ^ 2 :=
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hroot : 0 ≤ (if v = y then A else 0) := by split_ifs <;> positivity
    rw [stepAverage_ofReal hU, ← hcoeff, ← ENNReal.ofReal_pow (green5_nonneg v y),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_add havg hbranch,
      ← ENNReal.ofReal_add hroot (add_nonneg havg hbranch)]
    congr 1
    have hU' : walkOp U v =
        A * walkOp (fun x ↦ green5 x y) v + σ * walkOp (fun x ↦ visitDiagram x y) v := by
      dsimp only [U]
      rw [walkOp_add5, walkOp_mul5, walkOp_mul5]
    rw [hU', green5_poisson]
    have hdiag := visitDiagram_poisson v y
    dsimp only [U]
    split_ifs <;> linear_combination σ * hdiag
  change depthMoment p 2 n w y ≤ ENNReal.ofReal (U w)
  induction n generalizing w with
  | zero => simp [depthMoment_zero p 2 (by decide)]
  | succ n ih =>
    rw [depthMoment_second]
    have hroot : rootVisit w y + 2 * rootVisit w y *
        stepAverage (fun v ↦ depthMoment p 1 n v y) w ≤ ENNReal.ofReal (if w = y then A else 0) := by
      by_cases hw : w = y
      · have hs : stepAverage (fun v ↦ depthMoment p 1 n v y) w ≤ ENNReal.ofReal C := by
          apply (hmean w n).trans
          apply ENNReal.ofReal_le_ofReal
          simpa [hw] using hG w y
        simp only [rootVisit, hw, ite_true, mul_one]
        rw [show ENNReal.ofReal A = 1 + 2 * ENNReal.ofReal C by
          dsimp [A]
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul (by norm_num)]
          norm_num]
        gcongr
        simpa [hw] using hs
      · simp [rootVisit, hw]
    exact (add_le_add hroot (add_le_add (stepAverage_mono ih w)
      (by gcongr; exact hmean w n))).trans_eq (hsource w)

private theorem depthMoment_cauchySchwarz (p : CriticalOffspring) (n : ℕ) (w y : Site 5) :
    depthMoment p 1 n w y ^ 2 ≤
      (ordinarySpatialLaw p) (ordinaryVisits w y) * depthMoment p 2 n w y := by
  let μ := ordinarySpatialLaw p
  let E := ordinaryVisits w y
  let f := depthLocalTime n w y
  let g := E.indicator (fun _ : OrdinarySample ↦ (1 : ℝ≥0∞))
  have hm : Measurable g := measurable_const.indicator (measurableSet_ordinaryVisits w y)
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num)]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (f := f) (g := g)
    ((measurable_depthLocalTime n w y).aemeasurable) hm.aemeasurable
  have hfg (X : OrdinarySample) : (f * g) X = f X := by
    by_cases hX : X ∈ E
    · simp [g, hX]
    · have hf : f X = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro u
        have hu : X ∉ visitAt w y u := fun h ↦ hX (Set.mem_iUnion.mpr ⟨u,h⟩)
        change ¬ (u ∈ ordinaryTree X.1 ∧ position w X.2 u = y) at hu
        have h' : ¬ ((u ∈ ordinaryTree X.1 ∧ u.length < n) ∧ position w X.2 u = y) :=
          fun hj ↦ hu ⟨hj.1.1, hj.2⟩
        simp [h']
      simp [hf]
  have hg (X : OrdinarySample) : g X ^ (2 : ℕ) = g X := by
    by_cases hX : X ∈ E <;> simp [g, hX]
  have hmass : (∫⁻ X, g X ∂μ) = μ E :=
    lintegral_indicator_one (measurableSet_ordinaryVisits w y)
  have hpow (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := ENNReal.rpow_natCast a 2
  simp only [hpow] at h
  simp_rw [hfg, hg, hmass] at h
  have hs := pow_le_pow_left' h 2
  have hsqrt (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  simp only [mul_pow, hsqrt] at hs
  simpa [depthMoment, μ, f, E, mul_comm] using hs

/-- The ordinary local-time second moment is bounded by a multiple of the
singleton Green kernel. Cauchy–Schwarz gives the visiting lower bound. -/
theorem zhuVisitLowerBound_proved (p : CriticalOffspring) : ZhuVisitLowerBound p := by
  obtain ⟨c, hc, hlower⟩ := green_lower_dist
  obtain ⟨C, hC, hupper⟩ := green_upper_dist
  obtain ⟨K, hK, hdiagram⟩ := visitDiagram_upper
  let M := (1+2*C)*C + p.variance.toReal * K
  have hM : 0 < M := by positivity
  refine ⟨c^2 / M, by positivity, fun w y ↦ ?_⟩
  let D := (1 + dist w y)^3
  have hD : 0 < D := by positivity
  let W := ordinarySpatialLaw p (ordinaryVisits w y)
  have hs (n : ℕ) : depthMoment p 1 n w y ^ 2 ≤ W * ENNReal.ofReal (M / D) := by
    apply (depthMoment_cauchySchwarz p n w y).trans
    gcongr
    refine (depthMoment_second_le p hC hupper n w y).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (1+2*C) * (C/D) + p.variance.toReal * (K/D) :=
        add_le_add (mul_le_mul_of_nonneg_left (hupper w y) (by positivity))
          (mul_le_mul_of_nonneg_left (hdiagram w y) ENNReal.toReal_nonneg)
      _ = _ := by dsimp [M]; ring
  have hle : ENNReal.ofReal (green5 w y) ^ 2 ≤ W * ENNReal.ofReal (M / D) := by
    rw [← depthMoment_first_sup p w y, ENNReal.iSup_pow]
    exact iSup_le hs
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hle
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (green5_nonneg w y),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ M/D)] at hr
  change c^2 / M / D ≤ W.toReal
  calc
    _ = (c / D)^2 / (M / D) := by field_simp [hD.ne', hM.ne']
    _ ≤ green5 w y ^ 2 / (M / D) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hlower w y) 2) (by positivity)
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hr

/-- The single-child bond deficit holds for every critical offspring law of
finite positive variance. -/
theorem zhuVisitBondDeficit_proved (p : CriticalOffspring) : Five.ZhuVisitBondDeficit p :=
  zhuVisitBondDeficit_of_visitLowerBound p (zhuVisitLowerBound_proved p)

open private green_real from BRW.OrdinaryPoint

/-- The single-child crossing estimate from the ordinary point bound of
Lemma 2.3 and the first-visit argument of §4.2. -/
theorem visitBondDeficit_reffree (p : CriticalOffspring) : Five.ZhuVisitBondDeficit p := by
  apply zhuVisitBondDeficit_of_visitLowerBound p
  obtain ⟨c, hc, hhit⟩ := Ord.point_hit (d := 5) p (by norm_num)
  obtain ⟨a, ha, hgreen⟩ := green_lower_dist
  refine ⟨c * a, by positivity, fun w y ↦ ?_⟩
  have he : ordinaryVisits w y = {t | 0 < Ord.visits w y t} := by
    ext t
    simp only [ordinaryVisits, Set.mem_iUnion, visitAt, Set.mem_ofPred_eq,
      Ord.visits, localTime_pos_iff, traceSites, Set.mem_image]
    exact Iff.rfl
  have hG : srwGreen w y = ENNReal.ofReal (green5 w y) := green_real (by norm_num) w y
  have h := (hhit w y).1
  rw [← he, hG, ← ENNReal.ofReal_mul hc.le] at h
  change c * a / (1 + dist w y)^3 ≤ (Ord.law p 5 (ordinaryVisits w y)).toReal
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (hgreen w y) hc.le).trans ?_
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hc.le (green5_nonneg w y))] using
    ENNReal.toReal_mono (measure_ne_top _ _) h

#print axioms zhuVisitLowerBound_proved
#print axioms zhuVisitBondDeficit_proved

end BRW
