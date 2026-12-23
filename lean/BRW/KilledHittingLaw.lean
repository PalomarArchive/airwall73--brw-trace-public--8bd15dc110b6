module

public import BRW.KilledVoltageIdentification

@[expose] public section

/-! A path-space construction for the killed voltage in §4.1. The root
and the cemetery are both absorbing. A visit to the root can therefore be
tested at each fixed horizon, with the first-step recursion giving the mass
of that event. -/

noncomputable section
open LatticeProb MeasureTheory ProbabilityTheory Filter Finset Preorder
open scoped ENNReal Topology Classical

namespace BRW

section Homogeneous
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]

def transitionFromLast (K : Kernel A A) (n : ℕ) : Kernel (↥(Iic n) → A) A :=
  K.comap (fun s => s ⟨n, mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

private instance (K : Kernel A A) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (transitionFromLast K n) := by unfold transitionFromLast; infer_instance

def trajectory (K : Kernel A A) [IsMarkovKernel K] (a : A) : Measure (ℕ → A) :=
  Kernel.trajMeasure (X := fun _ => A) (Measure.dirac a) (transitionFromLast K)

private instance (K : Kernel A A) [IsMarkovKernel K] (a : A) :
    IsProbabilityMeasure (trajectory K a) := by unfold trajectory; infer_instance

private theorem time_marginal (K : Kernel A A) [IsMarkovKernel K] (a : A) (n : ℕ) :
    (trajectory K a).map (fun w => w n) = (K^n) a := by
  induction n with
  | zero =>
      let ev (s : ↥(Iic (0 : ℕ)) → A) := s ⟨0, mem_Iic.mpr le_rfl⟩
      have hev : Measurable ev := measurable_pi_apply _
      change (trajectory K a).map (ev ∘ frestrictLe 0) = _
      rw [← Measure.map_map hev (measurable_frestrictLe 0), trajectory, Kernel.trajMeasure,
        Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
        pow_zero]
      simp [Measure.map_dirac, hev, ev, show (1 : Kernel A A) = Kernel.id from rfl]
      rfl
  | succ n ih =>
      let μ := trajectory K a
      have hm := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => A) (μ₀ := Measure.dirac a) (κ := transitionFromLast K) (a := n)
      have hs := congrArg Measure.snd hm
      change ((μ.map (frestrictLe n)) ⊗ₘ transitionFromLast K n).snd =
        (μ.map (fun w => (frestrictLe n w, w (n+1)))).snd at hs
      rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at hs
      change (transitionFromLast K n) ∘ₘ (μ.map (frestrictLe n)) = μ.map (fun w => w (n+1)) at hs
      change μ.map (fun w => w (n+1)) = _
      rw [← hs, pow_succ']
      change (transitionFromLast K n) ∘ₘ (μ.map (frestrictLe n)) = (K ∘ₖ (K^n)) a
      rw [Kernel.comp_apply, ← ih]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
        lintegral_map ((transitionFromLast K n).measurable_coe hs) (measurable_frestrictLe n),
        lintegral_map (K.measurable_coe hs) (measurable_pi_apply _)]
      rfl

private theorem stays_absorbed (K : Kernel A A) [IsMarkovKernel K] (a z : A)
    (hz : K z = Measure.dirac z) :
    ∀ᵐ w ∂trajectory K a, ∀ j k : ℕ, j ≤ k → w j = z → w k = z := by
  have hone (n : ℕ) : ∀ᵐ w ∂trajectory K a, w n = z → w (n+1) = z := by
    let ep (s : ↥(Iic n) → A) := s ⟨n, mem_Iic.mpr le_rfl⟩
    let P (p : (↥(Iic n) → A) × A) := ep p.1 = z → p.2 = z
    have hp : MeasurableSet {p | P p} := by
      have he : Measurable (fun p : (↥(Iic n) → A) × A => ep p.1) :=
        (measurable_pi_apply _).comp measurable_fst
      exact (he (measurableSet_singleton z)).himp (measurable_snd (measurableSet_singleton z))
    have hh : ∀ᵐ p ∂((trajectory K a).map (frestrictLe n) ⊗ₘ transitionFromLast K n), P p := by
      apply (Measure.ae_compProd_iff hp).mpr
      apply Eventually.of_forall
      intro s
      by_cases hs : ep s = z
      · change ∀ᵐ u ∂K (ep s), ep s = z → u = z
        rw [hs, hz]
        simp
      · exact Eventually.of_forall fun _ h => (hs h).elim
    have hm := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => A) (μ₀ := Measure.dirac a) (κ := transitionFromLast K) (a := n)
    change (trajectory K a).map (frestrictLe n) ⊗ₘ transitionFromLast K n =
      (trajectory K a).map (fun w => (frestrictLe n w, w (n+1))) at hm
    rw [hm] at hh
    exact ae_of_ae_map (by fun_prop) hh
  filter_upwards [ae_all_iff.mpr hone] with w hw j k hjk hj
  induction k, hjk using Nat.le_induction with
  | base => exact hj
  | succ k _ ih => exact hw k ih

end Homogeneous

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite]

/-- The left summand is the cemetery. A right entry is a site of the fixed graph. -/
abbrev KilledState (V : Type*) := Unit ⊕ V

local instance : MeasurableSingletonClass (KilledState V) := by
  refine ⟨fun z => ?_⟩
  cases z with
  | inl a => simpa only [Set.image_singleton] using
      (MeasurableSet.inl_image (β := V) (measurableSet_singleton a))
  | inr b => simpa only [Set.image_singleton] using
      (MeasurableSet.inr_image (α := Unit) (measurableSet_singleton b))

def departureLaw (n : ℕ) (x : V) : Measure (KilledState V) :=
  ENNReal.ofReal ((G.degree x : ℝ) + killingRate n)⁻¹ •
    ((∑ y ∈ G.neighborFinset x, Measure.dirac (.inr y)) +
       ENNReal.ofReal (killingRate n) • Measure.dirac (.inl ()))

omit [MeasurableSingletonClass V] [Countable V] in
theorem departure_univ (n : ℕ) (x : V) : departureLaw G n x Set.univ = 1 := by
  have hη := killingRate_pos n
  have hd : 0 < (G.degree x : ℝ) + killingRate n := by positivity
  simp only [departureLaw, Measure.smul_apply, smul_eq_mul, Measure.add_apply, Measure.finsetSum_apply,
    measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _) hη.le,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne', ENNReal.ofReal_one]

def stoppedStep (o : V) (n : ℕ) : KilledState V → Measure (KilledState V)
  | .inl () => Measure.dirac (.inl ())
  | .inr x => if x = o then Measure.dirac (.inr o) else departureLaw G n x

def killedKernel (o : V) (n : ℕ) : Kernel (KilledState V) (KilledState V) :=
  Kernel.ofFunOfCountable (stoppedStep G o n)

instance (o : V) (n : ℕ) : IsMarkovKernel (killedKernel G o n) := by
  constructor
  intro a
  constructor
  change stoppedStep G o n a Set.univ = 1
  rcases a with ⟨⟩ | x
  · simp [stoppedStep]
  · by_cases hx : x = o <;> simp [stoppedStep, hx, departure_univ]

/-- Path law of the walk stopped at its first visit to the root or cemetery. -/
def killedWalkLaw (o : V) (n : ℕ) (x : V) : Measure (ℕ → KilledState V) :=
  trajectory (killedKernel G o n) (.inr x)

instance (o : V) (n : ℕ) (x : V) : IsProbabilityMeasure (killedWalkLaw G o n x) := by
  unfold killedWalkLaw
  infer_instance

private theorem powered_at_absorbing {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (K : Kernel A A) {a : A} (hz : K a = Measure.dirac a) (k : ℕ) : (K^k) a = Measure.dirac a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ]
      change ((K^k) ∘ₖ K) a = _
      ext s hs
      rw [Kernel.comp_apply' _ _ _ hs, hz, lintegral_dirac, ih]

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
private theorem hitBy_nonneg (o : V) (n k : ℕ) (x : V) :
    0 ≤ hitBeforeKillingBy G (killingRate n) o k x := by
  induction k generalizing x with
  | zero => simp only [hitBeforeKillingBy]; split <;> norm_num
  | succ k ih =>
      rw [hitBeforeKillingBy]
      split
      · norm_num
      · exact div_nonneg (Finset.sum_nonneg fun y _ => ih y)
          (add_nonneg (Nat.cast_nonneg _) (killingRate_pos n).le)

private theorem powered_root (o : V) (n k : ℕ) (x : V) :
    ((killedKernel G o n)^k) (.inr x) {Sum.inr o} =
      ENNReal.ofReal (hitBeforeKillingBy G (killingRate n) o k x) := by
  let K := killedKernel G o n
  have hcem : K (.inl ()) = Measure.dirac (.inl ()) := rfl
  have hroot : K (.inr o) = Measure.dirac (.inr o) := by simp [K, killedKernel, Kernel.ofFunOfCountable, stoppedStep]
  induction k generalizing x with
  | zero =>
      change Measure.dirac (.inr x : KilledState V) {Sum.inr o} = _
      by_cases h : x = o <;> simp [hitBeforeKillingBy, h, Measure.dirac_apply']
  | succ k ih =>
      change (K^(k+1)) (.inr x) {Sum.inr o} = _
      by_cases hxo : x = o
      · subst x
        rw [powered_at_absorbing K hroot]
        simp [hitBeforeKillingBy]
      rw [pow_succ]
      change ((K^k) ∘ₖ K) (.inr x) {Sum.inr o} = _
      rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton _)]
      have hstep : K (.inr x) = departureLaw G n x := by simp [K,killedKernel,Kernel.ofFunOfCountable,stoppedStep,hxo]
      rw [hstep, departureLaw, lintegral_smul_measure, lintegral_add_measure,
        lintegral_finsetSum_measure, lintegral_smul_measure]
      simp only [lintegral_dirac, powered_at_absorbing K hcem, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_apply, Set.mem_singleton_iff, reduceCtorEq, ite_false, smul_eq_mul, mul_zero, add_zero]
      simp_rw [show ∀ y, (K^k) (.inr y) {Sum.inr o} = ENNReal.ofReal (hitBeforeKillingBy G (killingRate n) o k y) from ih]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hitBy_nonneg G o n k y),
        ← ENNReal.ofReal_mul (by have := killingRate_pos n; positivity), hitBeforeKillingBy, ite_eq_right hxo,
        div_eq_inv_mul]

/-- The path hits the root at a finite time and avoids the cemetery up to that time. -/
def hitsBeforeGround (o : V) : Set (ℕ → KilledState V) :=
  {w | ∃ k, w k = .inr o ∧ ∀ j ≤ k, w j ≠ .inl ()}

omit [Countable V] in
theorem measurableSet_hitsBeforeGround (o : V) : MeasurableSet (hitsBeforeGround o) := by
  unfold hitsBeforeGround
  simp only [Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.iUnion fun k => (measurable_pi_apply k (measurableSet_singleton _)).inter ?_
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  change MeasurableSet ((fun w : ℕ → KilledState V => w j) ⁻¹' ({Sum.inl ()} : Set (KilledState V))ᶜ)
  exact measurable_pi_apply j (measurableSet_singleton _).compl

private theorem measure_hit_eq_limit (o : V) (n : ℕ) (x : V) :
    Tendsto (fun k => ENNReal.ofReal (hitBeforeKillingBy G (killingRate n) o k x))
      atTop (𝓝 (killedWalkLaw G o n x (hitsBeforeGround o))) := by
  let K := killedKernel G o n
  let μ := killedWalkLaw G o n x
  let E (k : ℕ) := {w : ℕ → KilledState V | w k = .inr o}
  let F (k : ℕ) := {w : ℕ → KilledState V | ∃ j ≤ k, w j = .inr o}
  have habsRoot : K (.inr o) = Measure.dirac (.inr o) := by simp [K,killedKernel,Kernel.ofFunOfCountable,stoppedStep]
  have hroot := stays_absorbed K (.inr x) (.inr o) habsRoot
  have hcem := stays_absorbed K (.inr x) (.inl ()) (show K (.inl ()) = Measure.dirac _ from rfl)
  have hmono : Monotone F := fun _ _ h _ ⟨j, hj, hval⟩ => ⟨j, hj.trans h, hval⟩
  have hF (k) : μ (F k) = ENNReal.ofReal (hitBeforeKillingBy G (killingRate n) o k x) := by
    have hFE : μ (F k) = μ (E k) := by
      apply measure_congr
      filter_upwards [hroot] with w hw
      exact propext ⟨fun ⟨j,hj,hval⟩ => hw j k hj hval, fun h => ⟨k,le_rfl,h⟩⟩
    rw [hFE, ← powered_root]
    have hm := congrArg (fun m : Measure (KilledState V) => m {Sum.inr o}) (time_marginal K (.inr x) k)
    change (trajectory K (.inr x)) ((fun w => w k) ⁻¹' {Sum.inr o}) = ((K^k) (.inr x)) {Sum.inr o}
    simpa only [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] using hm
  have hU : μ (⋃ k, F k) = μ (hitsBeforeGround o) := by
    apply measure_congr
    filter_upwards [hcem] with w hw
    rw [Set.mem_iUnion]
    apply propext
    constructor
    · rintro ⟨k,j,hj,hval⟩
      refine ⟨j, hval, fun i hi he => ?_⟩
      have ha := hw i j hi he
      simp [hval] at ha
    · rintro ⟨j,hval,_⟩
      exact ⟨j,j,le_rfl,hval⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at ht
  exact ht.congr (fun k => hF k)

/-- The fixed-trace killed voltage in the transience theorem equals the
actual hitting-before-ground probability on the stopped path measure. -/
theorem traceKilledVoltage_eq_hitting_probability {d : ℕ} (y : Site d) (ω : SpatialSample d)
    (n : ℕ) (x : visitedSites y ω) :
    ENNReal.ofReal (traceKilledVoltage y ω n x.val) =
      killedWalkLaw (spatialTrace y ω) (traceRoot y ω) n x (hitsBeforeGround (traceRoot y ω)) := by
  exact tendsto_nhds_unique
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (trace_hitBeforeKillingBy_tendsto y ω n x))
    (measure_hit_eq_limit _ _ _ _)

end BRW

namespace BRW

section AllRates
variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite]

attribute [local instance] instMeasurableSingletonClassKilledState

def departureLawAt (η : ℝ) (x : V) : Measure (KilledState V) :=
  ENNReal.ofReal ((G.degree x : ℝ) + η)⁻¹ •
    ((∑ y ∈ G.neighborFinset x, Measure.dirac (.inr y)) +
      ENNReal.ofReal η • Measure.dirac (.inl ()))

omit [MeasurableSingletonClass V] [Countable V] in
theorem departureLawAt_univ (η : ℝ) (hη : 0 < η) (x : V) :
    departureLawAt G η x Set.univ = 1 := by
  have hd : 0 < (G.degree x : ℝ) + η := by positivity
  simp only [departureLawAt, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    Measure.finsetSum_apply, measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one,
    SimpleGraph.card_neighborFinset_eq_degree]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _) hη.le,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne', ENNReal.ofReal_one]

def stoppedStepAt (o : V) (η : ℝ) : KilledState V → Measure (KilledState V)
  | .inl () => Measure.dirac (.inl ())
  | .inr x => if x = o then Measure.dirac (.inr o) else departureLawAt G η x

/-- Unit edge weights and ground weight η, stopped at either absorbing state. -/
def killedKernelAt (o : V) (η : ℝ) (_hη : 0 < η) : Kernel (KilledState V) (KilledState V) :=
  Kernel.ofFunOfCountable (stoppedStepAt G o η)

instance isMarkovKernel_killedKernelAt (o : V) (η : ℝ) (hη : 0 < η) :
    IsMarkovKernel (killedKernelAt G o η hη) := by
  refine ⟨fun a => ⟨?_⟩⟩
  change stoppedStepAt G o η a Set.univ = 1
  rcases a with ⟨⟩ | x
  · simp [stoppedStepAt]
  · by_cases hx : x = o <;> simp [stoppedStepAt, hx, departureLawAt_univ G η hη]

/-- Path law from x, for the same rate used in the variational energy. -/
def killedWalkLawAt (o : V) (η : ℝ) (hη : 0 < η) (x : V) : Measure (ℕ → KilledState V) :=
  trajectory (killedKernelAt G o η hη) (.inr x)

instance isProbabilityMeasure_killedWalkLawAt (o : V) (η : ℝ) (hη : 0 < η) (x : V) :
    IsProbabilityMeasure (killedWalkLawAt G o η hη x) := by
  unfold killedWalkLawAt
  infer_instance

@[simp] theorem killedKernelAt_killingRate (o : V) (n : ℕ) :
    killedKernelAt G o (killingRate n) (killingRate_pos n) = killedKernel G o n := rfl

@[simp] theorem killedWalkLawAt_killingRate (o : V) (n : ℕ) :
    killedWalkLawAt G o (killingRate n) (killingRate_pos n) = killedWalkLaw G o n := rfl

/-- The root is reached by the deadline, without an earlier visit to ground. -/
def hitsBeforeGroundBy (o : V) (k : ℕ) : Set (ℕ → KilledState V) :=
  {w | ∃ j ≤ k, w j = .inr o ∧ ∀ i ≤ j, w i ≠ .inl ()}

omit [Countable V] in
theorem measurableSet_hitsBeforeGroundBy (o : V) (k : ℕ) :
    MeasurableSet (hitsBeforeGroundBy o k) := by
  rw [show hitsBeforeGroundBy o k = ⋃ j, ⋃ (_ : j ≤ k),
      {w : ℕ → KilledState V | w j = .inr o ∧ ∀ i ≤ j, w i ≠ .inl ()} by
    ext w
    simp only [hitsBeforeGroundBy, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    (measurable_pi_apply j (measurableSet_singleton _)).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  change MeasurableSet ((fun w : ℕ → KilledState V => w i) ⁻¹' ({Sum.inl ()} : Set (KilledState V))ᶜ)
  exact measurable_pi_apply i (measurableSet_singleton _).compl

variable (o : V) (η : ℝ) (hη : 0 < η)

include hη in
omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem hitBeforeKillingBy_nonneg (k : ℕ) (x : V) :
    0 ≤ hitBeforeKillingBy G η o k x := by
  induction k generalizing x with
  | zero => simp only [hitBeforeKillingBy]; split <;> norm_num
  | succ k ih =>
    rw [hitBeforeKillingBy]
    split
    · norm_num
    · exact div_nonneg (Finset.sum_nonneg fun y _ => ih y)
        (add_nonneg (Nat.cast_nonneg _) hη.le)

private theorem killedKernelAt_root :
    killedKernelAt G o η hη (.inr o) = Measure.dirac (.inr o) := by
  simp [killedKernelAt, Kernel.ofFunOfCountable, stoppedStepAt]

theorem killedKernelAt_pow_root (k : ℕ) (x : V) :
    ((killedKernelAt G o η hη)^k) (.inr x) {Sum.inr o} =
      ENNReal.ofReal (hitBeforeKillingBy G η o k x) := by
  let K := killedKernelAt G o η hη
  have hcem : K (.inl ()) = Measure.dirac (.inl ()) := rfl
  induction k generalizing x with
  | zero =>
    change Measure.dirac (.inr x : KilledState V) {Sum.inr o} = _
    by_cases hx : x = o <;> simp [hitBeforeKillingBy, hx, Measure.dirac_apply']
  | succ k ih =>
    change (K^(k+1)) (.inr x) {Sum.inr o} = _
    by_cases hx : x = o
    · subst x
      rw [powered_at_absorbing K (killedKernelAt_root G o η hη)]
      simp [hitBeforeKillingBy]
    rw [pow_succ]
    change ((K^k) ∘ₖ K) (.inr x) {Sum.inr o} = _
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton _)]
    have hs : K (.inr x) = departureLawAt G η x := by
      simp [K, killedKernelAt, Kernel.ofFunOfCountable, stoppedStepAt, hx]
    rw [hs, departureLawAt, lintegral_smul_measure, lintegral_add_measure,
      lintegral_finsetSum_measure, lintegral_smul_measure]
    simp only [lintegral_dirac, powered_at_absorbing K hcem, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_apply, Set.mem_singleton_iff, reduceCtorEq, ite_false, smul_eq_mul, mul_zero, add_zero]
    simp_rw [show ∀ y, (K^k) (.inr y) {Sum.inr o} = ENNReal.ofReal (hitBeforeKillingBy G η o k y) from ih]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hitBeforeKillingBy_nonneg G o η hη k y),
      ← ENNReal.ofReal_mul (by positivity), hitBeforeKillingBy, ite_eq_right hx, div_eq_inv_mul]

/-- At each horizon the stopped marginal is exactly the probability of the
finite hitting event. Both absorption properties hold on the same paths. -/
theorem killedWalkLawAt_hitBy (x : V) (k : ℕ) :
    killedWalkLawAt G o η hη x (hitsBeforeGroundBy o k) =
      ENNReal.ofReal (hitBeforeKillingBy G η o k x) := by
  let K := killedKernelAt G o η hη
  have hr := stays_absorbed K (.inr x) (.inr o) (killedKernelAt_root G o η hη)
  have hc := stays_absorbed K (.inr x) (.inl ()) (show K (.inl ()) = Measure.dirac _ from rfl)
  have he : trajectory K (.inr x) (hitsBeforeGroundBy o k) =
      trajectory K (.inr x) {w | w k = .inr o} := by
    apply measure_congr
    filter_upwards [hr, hc] with w hw hd
    apply propext
    constructor
    · rintro ⟨j, hj, hroot, _⟩
      exact hw j k hj hroot
    · intro hk
      refine ⟨k, le_rfl, hk, fun j hj hjc => ?_⟩
      have he : (Sum.inl () : KilledState V) = .inr o := (hd j k hj hjc).symm.trans hk
      cases he
  have hm := congrArg (fun m : Measure (KilledState V) => m {Sum.inr o}) (time_marginal K (.inr x) k)
  rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] at hm
  exact he.trans (hm.trans (killedKernelAt_pow_root G o η hη k x))

theorem killedWalkLawAt_hit_tendsto (x : V) :
    Tendsto (fun k => ENNReal.ofReal (hitBeforeKillingBy G η o k x)) atTop
      (𝓝 (killedWalkLawAt G o η hη x (hitsBeforeGround o))) := by
  have hmono : Monotone (hitsBeforeGroundBy o) :=
    fun _ _ h _ ⟨j, hj, hw⟩ => ⟨j, hj.trans h, hw⟩
  have hU : (⋃ k, hitsBeforeGroundBy o k) = hitsBeforeGround o := by
    ext w
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_, j, _, hw⟩ => ⟨j, hw⟩, fun ⟨j, hw⟩ => ⟨j, j, le_rfl, hw⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := killedWalkLawAt G o η hη x) hmono
  rw [hU] at ht
  exact ht.congr (killedWalkLawAt_hitBy G o η hη x)

end AllRates

/-- The variational voltage is the probability of hitting the root before ground. -/
theorem traceVoltageAt_eq_hitting {d : ℕ} (y : Site d) (ω : SpatialSample d)
    (η : ℝ) (hη : 0 < η) (x : visitedSites y ω) :
    ENNReal.ofReal (traceVoltageAt y ω η hη x.val) =
      killedWalkLawAt (spatialTrace y ω) (traceRoot y ω) η hη x
        (hitsBeforeGround (traceRoot y ω)) := by
  exact tendsto_nhds_unique
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (trace_hitBeforeKillingBy_tendsto_atRate y ω η hη x))
    (killedWalkLawAt_hit_tendsto _ _ _ _ _)

/-- One realization of the bonds identifies all three representations at once,
for every positive rate, every vertex and every finite time. -/
theorem traceVoltageAt_representations {d : ℕ} (y : Site d) (ω : SpatialSample d)
    {B : Site d → Site d → Prop}
    (hB : ∀ u v, B u v ↔ (ambientTrace (kestenTree ω.1) (position y ω.2)).Adj u v) :
    ∀ (η : ℝ) (hη : 0 < η), observedVoltageAt y B η hη = traceVoltageAt y ω η hη ∧
      ∀ x : visitedSites y ω,
        (∀ k, ENNReal.ofReal (observedHorizonAt y B η k x.val) =
          killedWalkLawAt (spatialTrace y ω) (traceRoot y ω) η hη x
            (hitsBeforeGroundBy (traceRoot y ω) k)) ∧
        Tendsto (fun k => observedHorizonAt y B η k x.val) atTop
          (𝓝 (traceVoltageAt y ω η hη x.val)) ∧
        ENNReal.ofReal (traceVoltageAt y ω η hη x.val) =
          killedWalkLawAt (spatialTrace y ω) (traceRoot y ω) η hη x
            (hitsBeforeGround (traceRoot y ω)) := by
  intro η hη
  obtain ⟨hv, hh⟩ := traceVoltageAt_eq_hitting_limit y ω hB η hη
  refine ⟨hv, fun x => ⟨fun k => ?_, ?_, traceVoltageAt_eq_hitting y ω η hη x⟩⟩
  · rw [(hh x).1 k, killedWalkLawAt_hitBy]
  · exact (hh x).2.congr fun k => ((hh x).1 k).symm

end BRW
