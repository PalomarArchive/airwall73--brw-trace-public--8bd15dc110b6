module

public import BRW.AuditImportProbe
public import BRW.KilledHittingLaw
public import BRW.ProofFullCubeGradient
public import BRW.ProofTelescopeEstimate
import all BRW.ProofTelescopeEstimate

@[expose] public section

open LatticeProb MeasureTheory Filter BRW BRW.Five
open scoped Classical ENNReal Topology

#print axioms BRW.traceVoltageAt_eq_hitting
#print axioms BRW.Five.fullCubeGradient_allRates
#print axioms BRW.traceVoltage
#print axioms BRW.traceKilledVoltage
#print axioms BRW.Five.fullCubeGradientEstimate_proved
#print axioms BRW.traceKilledVoltage_eq_hitting_probability
#print axioms BRW.traceVoltageAt_representations
#print axioms BRW.energyOn_half_le_traceEnergyAt
#print axioms BRW.killedWalkLawAt_hitBy
#print axioms BRW.Five.traceVoltageAt_le_pow

noncomputable section
namespace Round12

def bonds (D : Observations 5) (u v : Site 5) : Prop :=
  ∃ t ∈ D.terminals, t.bond = s(u, v)

open private observedBond_iff measurableSet_observedBond_code from BRW.ProofTelescopeEstimate

/-- One event for all rates and all starting vertices, on the actual draws. -/
theorem joint (p : CriticalOffspring) :
    AlmostEveryDraw p (fun ω D => ∀ (η : ℝ) (hη : 0 < η),
      observedVoltageAt 0 (bonds D) η hη = traceVoltageAt 0 ω η hη ∧
      ∀ x : visitedSites 0 ω,
        (∀ k, ENNReal.ofReal (observedHorizonAt 0 (bonds D) η k x.val) =
          killedWalkLawAt (spatialTrace 0 ω) (traceRoot 0 ω) η hη x
            (hitsBeforeGroundBy (traceRoot 0 ω) k)) ∧
        Tendsto (fun k => observedHorizonAt 0 (bonds D) η k x.val) atTop
          (𝓝 (traceVoltageAt 0 ω η hη x.val)) ∧
        ENNReal.ofReal (traceVoltageAt 0 ω η hη x.val) =
          killedWalkLawAt (spatialTrace 0 ω) (traceRoot 0 ω) η hη x
            (hitsBeforeGround (traceRoot 0 ω))) :=
  Eventually.of_forall fun ω _ => Eventually.of_forall fun z =>
    traceVoltageAt_representations 0 ω (B := bonds (observed ω z)) (observedBond_iff ω z)

section
local instance : MeasurableSpace (NamedTerminal starDim) := Five.telescopeTerminalMeasurable

theorem measurable_code (η : ℝ) (hη : 0 < η) {x : Cut.TestCode → Site 5} (hx : Measurable x) :
    Measurable (fun c => observedVoltageAt 0 (bonds (Cut.decodeTest c).observations) η hη (x c)) :=
  measurable_observedVoltageAt 0 (B := fun c => bonds (Cut.decodeTest c).observations)
    measurableSet_observedBond_code η hη hx

end

theorem sequence (ω : SpatialSample 5) (n : ℕ) :
    traceVoltageAt 0 ω (1 / ((n : ℝ) + 1)) (killingRate_pos n) = traceVoltage 0 ω n ∧
    traceEnergyAt 0 ω (killingRate n) (killingRate_pos n) = traceEnergy ω n ∧
    killedWalkLawAt (spatialTrace 0 ω) (traceRoot 0 ω) (killingRate n) (killingRate_pos n) =
      killedWalkLaw (spatialTrace 0 ω) (traceRoot 0 ω) n :=
  ⟨traceVoltageAt_killingRate 0 ω n, traceEnergyAt_killingRate 0 ω n, killedWalkLawAt_killingRate _ _ n⟩

open BRW.Five (observedVoltage observedHorizon) in
theorem observed_sequence (D : Observations 5) (n : ℕ) :
    (∀ k x, observedHorizonAt 0 (bonds D) (killingRate n) k x = observedHorizon D n k x) ∧
    observedVoltageAt 0 (bonds D) (killingRate n) (killingRate_pos n) = observedVoltage D n := by
  have h (k : ℕ) (x : Site 5) :
      observedHorizonAt 0 (bonds D) (killingRate n) k x = observedHorizon D n k x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [observedHorizonAt, observedHorizon]
      simp_rw [ih]
      rfl
  refine ⟨h, ?_⟩
  funext x
  unfold observedVoltageAt observedVoltage
  simp_rw [h]

theorem gradient_sequence : FullCubeGradientEstimate := by
  obtain ⟨C, hC, h⟩ := fullCubeGradient_allRates
  exact ⟨C, hC, fun ω n => h ω (killingRate n) (killingRate_pos n)⟩

example (ω : SpatialSample 5) (η : ℝ) (hη : 0 < η) (x : Site 5) :
    traceVoltageAt 0 ω η hη x ≤ (10 / (10 + η)) ^ graphNorm x :=
  traceVoltageAt_le_pow ω η hη x

-- A concrete two-site trace and an independently supplied two-terminal observation.
def e : Site 5 := unit 0
def steps (w : List ℕ) : Dir 5 := if w.length % 2 = 1 then (0, true) else (0, false)
def sample : SpatialSample 5 := ((fun _ => ⟨1, 0⟩, fun _ => 0), steps)
abbrev net := spatialTrace 0 sample
abbrev root := traceRoot 0 sample

private theorem pos (w : List ℕ) : position 0 steps w = if w.length % 2 = 1 then e else 0 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    rw [position_child, ih]
    by_cases h : w.length % 2 = 1
    · have h' : (w.length + 1) % 2 ≠ 1 := by omega
      simp [steps, h, h', dirVec_eq_neg_unit, e]
    · have h' : (w.length + 1) % 2 = 1 := by omega
      simp [steps, h, h', dirVec_eq_unit, e]

theorem first_step : position 0 steps (spine sample.1 1) = e := by simp [pos]

def start : visitedSites 0 sample :=
  ⟨e, spine sample.1 1, spine_mem_kestenTree _ _, first_step⟩

private theorem start_ne : start ≠ root := fun h => unit_ne_zero (0 : Fin 5) (congrArg Subtype.val h)

private theorem terminal_bond (u v : Site 5) : bonds Round09.D u v ↔ s(0, e) = s(u, v) := by
  have hl : Round09.l.bond = s(0, e) := bondEnds_mk Round09.bond
  have hr : Round09.r.bond = s(0, e) := Sym2.eq_swap.trans hl
  constructor
  · rintro ⟨t, ht, he⟩
    change t ∈ ({Round09.l, Round09.r} : Set (NamedTerminal 5)) at ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hl.symm.trans he
    · exact hr.symm.trans he
  · exact fun he => ⟨Round09.l, Set.mem_insert _ _, hl.trans he⟩

/-- Check the whole observed bond relation against the independent spatial sample. -/
theorem reading (u v : Site 5) :
    bonds Round09.D u v ↔ (ambientTrace (kestenTree sample.1) (position 0 sample.2)).Adj u v := by
  have hadj : (ambientTrace (kestenTree sample.1) (position 0 sample.2)).Adj 0 e := by
    apply (ambientTrace_adj_iff _ _ _).mpr
    exact ⟨spine sample.1 1, by simp [spine], spine_mem_kestenTree _ _,
      root_mem_ordinaryTree _, Or.inl ⟨position_nil _ _, first_step⟩⟩
  rw [terminal_bond, Sym2.eq_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hadj
    · exact hadj.symm
  · intro h
    have hne := h.ne
    obtain ⟨w, _, _, _, hxy⟩ := h.2
    change (position 0 steps w.dropLast = u ∧ position 0 steps w = v) ∨
      (position 0 steps w.dropLast = v ∧ position 0 steps w = u) at hxy
    rw [pos, pos] at hxy
    split_ifs at hxy <;> grind

private theorem observed_neighbors : observedNeighborsAt (bonds Round09.D) e = {0} := by
  ext v
  rw [observedNeighborsAt, Finset.mem_filter, terminal_bond, Sym2.eq_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨he, _⟩ | ⟨hv, _⟩⟩
    · exact (unit_ne_zero (0 : Fin 5) he.symm).elim
    · exact hv.symm
  · rintro rfl
    refine ⟨?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [← Graph.Zd.neighborFinset_eq, SimpleGraph.mem_neighborFinset]
    exact ⟨0, Or.inr (by simp [e])⟩

private theorem neighbors : net.neighborFinset start = {root} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  change (ambientTrace (kestenTree sample.1) (position 0 sample.2)).Adj e v.val ↔ v = root
  rw [← reading, terminal_bond, Sym2.eq_iff]
  constructor
  · rintro (⟨he, _⟩ | ⟨hv, _⟩)
    · exact (unit_ne_zero (0 : Fin 5) he.symm).elim
    · exact Subtype.ext hv.symm
  · rintro rfl
    exact Or.inr ⟨rfl, rfl⟩

private theorem degree : net.degree start = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors, Finset.card_singleton]

/-- All three values and the hitting law at every positive finite horizon. -/
def agrees (η : ℝ) (hη : 0 < η) (q : ℝ) : Prop :=
  traceVoltageAt 0 sample η hη e = q ∧
  observedVoltageAt 0 (bonds Round09.D) η hη e = q ∧
  killedWalkLawAt net root η hη start (hitsBeforeGround root) = ENNReal.ofReal q ∧
  ∀ k, killedWalkLawAt net root η hη start (hitsBeforeGroundBy root (k+1)) = ENNReal.ofReal q

theorem one_bond (η : ℝ) (hη : 0 < η) : agrees η hη (1 / (1 + η)) := by
  have step (k : ℕ) : hitBeforeKillingBy net η root (k+1) start = 1 / (1 + η) := by
    have hroot : hitBeforeKillingBy net η root k root = 1 := by cases k <;> simp [hitBeforeKillingBy]
    rw [hitBeforeKillingBy, ite_eq_right start_ne, neighbors, Finset.sum_singleton, hroot,
      degree, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hv := voltageAt_harmonic net root η hη start_ne
    rw [degree, Nat.cast_one, neighbors, Finset.sum_singleton, voltageAt_root] at hv
    change traceVoltageAt 0 sample η hη start.val = _
    rw [traceVoltageAt_coe]
    exact (eq_div_iff (by positivity : (1 : ℝ) + η ≠ 0)).mpr (by rw [mul_comm]; exact hv)
  · have ho (k : ℕ) : observedHorizonAt 0 (bonds Round09.D) η (k+1) e = 1 / (1 + η) := by
      have hroot : observedHorizonAt 0 (bonds Round09.D) η k 0 = 1 := by
        cases k <;> simp [observedHorizonAt]
      rw [observedHorizonAt, ite_eq_right (show e ≠ 0 from unit_ne_zero _), observed_neighbors,
        Finset.sum_singleton, hroot, Finset.card_singleton, Nat.cast_one]
    have ht : Tendsto (fun k => observedHorizonAt 0 (bonds Round09.D) η k e)
        atTop (𝓝 (1 / (1 + η))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact (ho j).symm
    exact ht.limsup_eq
  · have hh := killedWalkLawAt_hit_tendsto net root η hη start
    apply tendsto_nhds_unique hh
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [step j]
  · intro k
    rw [killedWalkLawAt_hitBy, step k]

theorem rate_one : agrees 1 (by norm_num) (1 / 2) := by
  convert one_bond 1 (by norm_num) using 1
  norm_num

theorem rate_half : agrees (1 / 2) (by norm_num) (2 / 3) := by
  convert one_bond (1 / 2) (by norm_num) using 1
  norm_num

theorem rate_tenth : agrees (1 / 10) (by norm_num) (10 / 11) := by
  convert one_bond (1 / 10) (by norm_num) using 1
  norm_num

-- This rate lies outside the original sequence and is greater than one.
theorem rate_two : agrees 2 (by norm_num) (1 / 3) := by
  convert one_bond 2 (by norm_num) using 1
  norm_num

#check joint
#check measurable_code
#check sequence
#check observed_sequence
#check gradient_sequence
#check reading
#check one_bond
#check rate_one
#check rate_half
#check rate_tenth
#check rate_two
#print axioms Round12.joint
#print axioms Round12.measurable_code
#print axioms Round12.sequence
#print axioms Round12.observed_sequence
#print axioms Round12.gradient_sequence
#print axioms Round12.reading
#print axioms Round12.one_bond
#print axioms Round12.rate_one
#print axioms Round12.rate_half
#print axioms Round12.rate_tenth
#print axioms Round12.rate_two

end Round12
