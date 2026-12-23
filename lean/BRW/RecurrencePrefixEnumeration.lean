module

public import BRW.RecurrencePlanePrefixDensity
public import BRW.RecurrenceKestenEnds

@[expose] public section

/-! Count decorated plane prefixes by their outgoing particle spine edge.
Summing over words of all lengths allows surgery to change the old depth.
The restriction to colony spine edges still requires identifying an exit
as a bond between two cores. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical ENNReal

namespace BRW.Recurrence
namespace PlaneCutPrefix

@[ext] theorem ext_fields {s t : PlaneCutPrefix} (hp : s.parents = t.parents)
    (he : s.exitWord = t.exitWord) (hd : ∀ u ∈ s.parents, s.degree u = t.degree u) : s = t := by
  have hdeg : s.degree = t.degree := by
    funext u
    by_cases h : u ∈ s.parents
    · exact hd _ h
    · rw [s.zero_outside u h,t.zero_outside u (hp ▸ h)]
  cases s
  cases t
  congr

instance : Countable PlaneCutPrefix := by
  let code (t : PlaneCutPrefix) :=
    (⟨t.parents, (t.exitWord, fun i : t.parents ↦ t.degree i.val)⟩ :
      (P : Finset (List ℕ)) × (List ℕ × (P → ℕ)))
  apply Function.Injective.countable (f := code)
  intro s t h
  have hp := congrArg Sigma.fst h
  cases s with
  | mk S a ha k hk hlegal hs =>
    cases t with
    | mk T b hb l hl hlegal' ht =>
      change S = T at hp
      subst T
      have heq := sigma_mk_injective h
      exact ext_fields rfl (congrArg Prod.fst heq) fun u hu ↦ congrFun (congrArg Prod.snd heq) ⟨u,hu⟩

private theorem earlier_parent {g : KestenSample} {u : List ℕ} (hu : u ∈ kestenTree g)
    (i : Fin u.length) : u.take i ∈ kestenTree g := by
  obtain ⟨v,hv⟩ := List.take_prefix (i : ℕ) u
  exact Descriptive.Tree.mem_of_append (hv ▸ hu)

/-- Every finite physical root component admits a unique prefix code at
the prescribed depth. Unused entries of its degree field are zero. -/
theorem existsUnique_of_finite (g : KestenSample) (n : ℕ)
    (hf : {w : List ℕ | w ∈ kestenTree g ∧ ¬spine g (n+1) <+: w}.Finite) :
    ∃! t : PlaneCutPrefix, t.exitWord.length = n+1 ∧ g ∈ t.treeEvent := by
  let a := spine g (n+1)
  let P := hf.toFinset
  let k (u : List ℕ) := if u ∈ P then kestenDegree g u else 0
  have mem (u : List ℕ) : u ∈ P ↔ u ∈ kestenTree g ∧ ¬a <+: u := hf.mem_toFinset
  have le (u) : k u ≤ kestenDegree g u := by dsimp [k]; split <;> omega
  have htree {u : List ℕ} (hu : u ∈ kestenTree g) (hn : ¬a <+: u ∨ u = a) :
      u ∈ ordinaryTree k := by
    intro i
    have hp : ¬ a <+: u.take i := by
      intro h
      rcases hn with hnu | rfl
      · exact hnu (h.trans (List.take_prefix ..))
      · have hlen := h.length_le
        simp [List.length_take] at hlen
        omega
    have hi := (mem _).mpr ⟨earlier_parent hu i,hp⟩
    simpa only [k,ite_eq_left hi] using hu i
  let t : PlaneCutPrefix := {
    parents := P
    exitWord := a
    exit_nonempty := fun h ↦ by have := congrArg List.length h; simp [a] at this
    degree := k
    zero_outside := fun _ hu ↦ ite_eq_right hu
    legal := htree (spine_mem_kestenTree g _) (Or.inr rfl)
    rootSide := fun u ↦ (mem u).trans ⟨fun ⟨h,hn⟩ ↦ ⟨htree h (Or.inl hn),hn⟩,
      fun ⟨h,hn⟩ ↦ ⟨fun i ↦ (h i).trans_le (le _),hn⟩⟩ }
  have ha : t.exitWord.length = n+1 := length_spine g _
  have hg : g ∈ t.treeEvent := ⟨by rw [ha], fun u hu ↦ (ite_eq_left hu).symm⟩
  refine ⟨t,⟨ha,hg⟩,?_⟩
  rintro s ⟨hs,hg'⟩
  have he := hg'.1.symm.trans (show spine g s.exitWord.length = a by rw [hs])
  have hP : s.parents = P := by
    ext u
    rw [s.rootSide_exact hg',he,mem]
  exact ext_fields hP he (fun u hu ↦ (hg'.2 _ hu).symm.trans (hg.2 _ (show u ∈ P from hP ▸ hu)))

end PlaneCutPrefix

structure DecoratedPrefix (d : ℕ) where
  tree : PlaneCutPrefix
  dir : tree.steps → Dir d
  coin : tree.parents → Bool

namespace DecoratedPrefix
variable {d : ℕ} [NeZero d] (c : DecoratedPrefix d)

omit [NeZero d] in
instance : Countable (DecoratedPrefix d) := by
  let code (c : DecoratedPrefix d) :=
    (⟨c.tree,(c.dir,c.coin)⟩ : (t : PlaneCutPrefix) × ((t.steps → Dir d) × (t.parents → Bool)))
  apply Function.Injective.countable (f := code)
  rintro ⟨t,δ,h⟩ ⟨u,δ',h'⟩ he
  obtain rfl : t = u := congrArg Sigma.fst he
  have hpair : (δ,h) = (δ',h') :=
    @sigma_mk_injective _ (fun t : PlaneCutPrefix ↦ (t.steps → Dir d) × (t.parents → Bool)) _ _ _ he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
  rfl

def event : Set (MarkedSample d) :=
  c.tree.decoratedEvent (fun u ↦ if h : u ∈ c.tree.steps then c.dir ⟨_,h⟩ else (0,true))
    (fun u ↦ if h : u ∈ c.tree.parents then c.coin ⟨_,h⟩ else false)

theorem mem_event (z : MarkedSample d) :
    z ∈ c.event ↔ z.1.1 ∈ c.tree.treeEvent ∧
      (∀ i, z.1.2 i.val = c.dir i) ∧ ∀ i, z.2.1 i.val = c.coin i := by
  constructor
  · rintro ⟨⟨ht,hs⟩,hc,_⟩
    exact ⟨ht,fun i ↦ by simpa [i.property] using hs i.val i.property,
      fun i ↦ by simpa [i.property] using hc i.val i.property⟩
  · rintro ⟨ht,hs,hc⟩
    refine ⟨⟨ht,fun u hu ↦ ?_⟩,fun u hu ↦ ?_,trivial⟩
    · change z.1.2 u = if h : u ∈ c.tree.steps then c.dir ⟨_,h⟩ else (0,true)
      split
      · exact hs ⟨u,hu⟩
      · contradiction
    · change z.2.1 u = if h : u ∈ c.tree.parents then c.coin ⟨_,h⟩ else false
      split
      · exact hc ⟨u,hu⟩
      · contradiction

theorem measurableSet_event : MeasurableSet c.event := by
  have he := Set.ext (c.mem_event)
  change c.event = {z | _} at he
  rw [he]
  refine (measurable_fst.comp measurable_fst c.tree.measurableSet_treeEvent).inter ?_
  change MeasurableSet {z : MarkedSample d | (∀ i : c.tree.steps, z.1.2 i.val = c.dir i) ∧
    ∀ i : c.tree.parents, z.2.1 i.val = c.coin i}
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun (i : c.tree.steps) ↦ ((measurable_pi_apply i.val).comp
    (measurable_snd.comp measurable_fst)) (measurableSet_singleton _)).inter
    (MeasurableSet.iInter fun (i : c.tree.parents) ↦ ((measurable_pi_apply i.val).comp
      (measurable_fst.comp measurable_snd)) (measurableSet_singleton _))

theorem existsUnique_ae (p : CriticalOffspring) :
    ∀ᵐ z ∂markedLaw p d, ∀ n : ℕ, ∃! c : DecoratedPrefix d,
      c.tree.exitWord.length = n+1 ∧ z ∈ c.event := by
  have hf := Measure.quasiMeasurePreserving_fst (ν := markLaw) |>.ae (spatial_spine_root_sides_finite_ae p d)
  filter_upwards [hf] with z hz n
  obtain ⟨t,⟨ht,hg⟩,unique⟩ := PlaneCutPrefix.existsUnique_of_finite z.1.1 n (hz n)
  let c : DecoratedPrefix d := ⟨t, fun i ↦ z.1.2 i.val, fun i ↦ z.2.1 i.val⟩
  refine ⟨c,⟨ht,(c.mem_event z).mpr ⟨hg,fun _ ↦ rfl,fun _ ↦ rfl⟩⟩,?_⟩
  rintro ⟨t',δ,b⟩ ⟨ht',hm⟩
  obtain ⟨hg',hδ,hb⟩ := (mem_event _ z).mp hm
  have heq := unique t' ⟨ht',hg'⟩
  subst t'
  exact congrArg₂ (DecoratedPrefix.mk t) (funext fun i ↦ (hδ i).symm) (funext fun i ↦ (hb i).symm)

/-- Counting outgoing spine bonds with a test of the decorated particle
prefix and the reindexed exterior fields. The preceding uniqueness theorem
identifies the left sum with one summand at each positive depth. -/
theorem prefix_counting_integral (p : CriticalOffspring)
    (F : DecoratedPrefix d → MarkedSample d → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    (∫⁻ z, ∑' c : DecoratedPrefix d, c.event.indicator (fun w ↦ F c (c.tree.continuation w)) z
        ∂markedLaw p d) =
      ∑' c : DecoratedPrefix d,
        ((2 : ℝ≥0∞)⁻¹ ^ c.tree.parents.card * (2 * d : ℝ≥0∞)⁻¹ ^ c.tree.parents.card *
          ∏ u ∈ c.tree.parents, p.μ (c.tree.degree u)) * ∫⁻ w, F c w ∂markedLaw p d := by
  have hm (c : DecoratedPrefix d) : Measurable (c.tree.continuation (d := d)) := by
    unfold PlaneCutPrefix.continuation
    repeat' first | apply Measurable.prodMap | exact Measurable.of_eval (fun _ ↦ measurable_pi_apply _)
  have hi (c : DecoratedPrefix d) : Measurable (fun z ↦
      c.event.indicator (fun w ↦ F c (c.tree.continuation w)) z) :=
    ((hF c).comp (hm c)).indicator c.measurableSet_event
  rw [lintegral_tsum (fun c ↦ (hi c).aemeasurable)]
  apply tsum_congr
  intro c
  rw [lintegral_indicator c.measurableSet_event,← lintegral_map (hF c) (hm c),event,
    c.tree.decoratedEvent_continuation,lintegral_smul_measure,c.tree.decoratedEvent_mass,smul_eq_mul]

end DecoratedPrefix
end BRW.Recurrence

#print axioms BRW.Recurrence.DecoratedPrefix.existsUnique_ae
#print axioms BRW.Recurrence.DecoratedPrefix.prefix_counting_integral
