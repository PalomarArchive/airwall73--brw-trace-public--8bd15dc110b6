module

public import BRW.AuditImportProbe
public import BRW.AuditRound11
public import BRW.KilledHittingLaw
public import BRW.ProofTelescopeEstimate

@[expose] public section

open LatticeProb MeasureTheory Filter BRW BRW.Five
open scoped Classical ENNReal Topology

#print axioms BRW.Five.telescope_at_rate
#print axioms BRW.Five.telescopeEstimate_proved
#print axioms BRW.Five.telescope_increment_at_rate
#print axioms BRW.Five.telescope_abs_at_rate
#print axioms BRW.Five.telescopeEstimate_of_at_rate
#print axioms BRW.Five.spineVoltageAt_tendsto_allRates
#print axioms BRW.Five.spineVoltageAt_uniform
#print axioms BRW.Five.spineVoltageAt_uniform_bound
#print axioms BRW.Five.abs_spineDropAt_le_pow
#print axioms BRW.Five.sum_spineDropAt
#print axioms BRW.Five.spineDropAt_domination
#print axioms BRW.Five.spineDropAt_hasSum
#print axioms BRW.Five.telescope_signedSpine_at_rate
#print axioms BRW.Five.lintegral_voltagePartAt_lt_top
#print axioms BRW.Five.integrable_conditional_voltagePartAt
#print axioms BRW.Five.conditional_voltageParts_at_rate
#print axioms BRW.Five.telescope_at_rate_with_parts
#print axioms BRW.Five.terminal_bond_iff

namespace Round13

/-- One normalized intensity. Each rate is fixed before passing to the actual draws. -/
theorem actual (p : CriticalOffspring) :
    ∃ K : CutIntensity, Cut.RepresentsCutIntensity p (observationLaw p) K ∧
      Cut.RootNormalized (observationLaw p) K ∧
      (∀ (η : ℝ) (hη : 0 < η), AlmostEveryDraw p (fun ω D ↦
        HasSum (fun e : Candidate D ↦ current K D e *
          drop (traceVoltageAt 0 ω η hη) (project e)) 1)) ∧ TelescopeEstimate p K := by
  obtain ⟨K, hDis, hNorm⟩ := exists_cutIntensity_reffree p
  exact ⟨K, hDis, hNorm, telescope_at_rate p K hDis hNorm,
    telescopeEstimate_of_at_rate p K hDis hNorm⟩

/-- The starting site and horizon are fixed as well. The site determines
a vertex only when it is visited. The equalities hold on every real draw. -/
theorem fixed_horizon (p : CriticalOffspring) (η : ℝ) (hη : 0 < η) (x : Site 5) (k : ℕ) :
    AlmostEveryDraw p (fun ω D ↦ ∀ hx : x ∈ visitedSites 0 ω,
      let P := killedWalkLawAt (spatialTrace 0 ω) (traceRoot 0 ω) η hη ⟨x, hx⟩
      ENNReal.ofReal (observedHorizonAt 0 (fun u v ↦ ∃ t ∈ D.terminals, t.bond = s(u, v))
        η k x) = P (hitsBeforeGroundBy (traceRoot 0 ω) k) ∧
      ENNReal.ofReal (traceVoltageAt 0 ω η hη x) = P (hitsBeforeGround (traceRoot 0 ω))) := by
  refine Eventually.of_forall fun ω _ ↦ Eventually.of_forall fun z hx ↦ ?_
  have hr := (traceVoltageAt_representations 0 ω
    (B := fun u v ↦ ∃ t ∈ (observed ω z).terminals, t.bond = s(u, v))
    (terminal_bond_iff ω z) η hη).2 ⟨x, hx⟩
  exact ⟨hr.1 k, hr.2.2⟩

/-- Supply the old consumer using only the newly specialized telescope. -/
theorem regression (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  obtain ⟨K, hDis, hNorm, _, _, _, _, hw⟩ := Round11.joint p
  exact transience_of_weighted p K hw (telescopeEstimate_of_at_rate p K hDis hNorm)
    (shellEstimate_proved p (visitBondDeficit_reffree p))

#check BRW.Five.telescope_at_rate
#check BRW.Five.telescope_increment_at_rate
#check BRW.Five.telescopeEstimate_of_at_rate
#check Round13.actual
#check Round13.fixed_horizon
#check Round13.regression
#print axioms Round13.actual
#print axioms Round13.fixed_horizon
#print axioms Round13.regression

/-! Independent finite path computation.
Starting with unit voltage at the free leaf, solve the equations backwards.
The ghost value at the leaf equals the leaf value, giving degree one there.
A common normalization then sets the root voltage to one.
-/

def back {R : Type} [CommRing R] (η : R) : ℕ → R × R
  | 0 => (1, 1)
  | n+1 =>
    let (a, b) := back η n
    ((2 + η) * a - b, a)

def tip {R : Type} [Field R] (η : R) (n : ℕ) : R := 1 / (back η n).1

/-- Extending this finite path strictly decreases its terminal voltage.
The same recurrence is evaluated below over exact rationals. -/
theorem tip_limit (η : ℝ) (hη : 0 < η) :
    StrictAnti (tip η) ∧ Tendsto (tip η) atTop (𝓝 0) := by
  have h (n : ℕ) : (1 + η)^n ≤ (back η n).1 ∧ (back η n).2 ≤ (back η n).1 := by
    induction n with
    | zero => simp [back]
    | succ n ih =>
      have ha : 0 < (back η n).1 := lt_of_lt_of_le (by positivity) ih.1
      simp only [back, pow_succ]
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_right ih.1 (show 0 ≤ 1 + η by positivity), ih.2],
        by nlinarith [ih.2]⟩
  have hp (n : ℕ) : 0 < (back η n).1 := lt_of_lt_of_le (by positivity) (h n).1
  constructor
  · apply strictAnti_nat_of_succ_lt
    intro n
    apply one_div_lt_one_div_of_lt (hp n)
    simp only [back]
    nlinarith [(h n).2, hp n]
  · have hr : 1 / (1 + η) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    refine squeeze_zero (fun n ↦ (one_div_pos.mpr (hp n)).le) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr)
    intro n
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (h n).1

#check Round13.tip_limit
#print axioms Round13.tip_limit

def pathVoltage (η : ℚ) (L i : ℕ) : ℚ := (back η (L - i)).1 / (back η L).1

-- Check every prefix in the same finite network, including the free boundary.
def checkPath (η : ℚ) (L : ℕ) : Bool := Id.run do
  let h := pathVoltage η L
  if h 0 != 1 || h L != tip η L || h L ≤ 0 then return false
  if L > 0 && (1 + η) * h L != h (L-1) then return false
  let mut s : ℚ := 0
  let mut t : ℚ := 0
  for i in [0:L] do
    if i > 0 && (2 + η) * h i != h (i-1) + h (i+1) then return false
    if h i ≤ h (i+1) then return false
    s := s + (h i - h (i+1))
    t := t + (h (i+1) - h i)
    if 1 - s != h (i+1) || 1 + t != h (i+1) then return false
  return true

-- Truncate to six significant digits only when printing the long path.
def display (q : ℚ) : String := Id.run do
  if q == 1 then return "1"
  let mut x := q
  for k in [0:40] do
    if x ≥ 1 then
      let s := toString (x * 100000).floor
      return s!"{s.take 1}.{s.drop 1}e-{k}"
    x := 10 * x
  return toString q

def auditPaths (η : ℚ) : IO Unit := do
  for n in [0:65] do
    unless checkPath η n do
      throw (IO.userError s!"failed path at eta={η}, length={n}")
    if n > 0 && tip η (n-1) ≤ tip η n then
      throw (IO.userError s!"failed tip at eta={η}, length={n}")
  unless tip η 64 < 1 / 100000000 do
    throw (IO.userError s!"large endpoint at eta={η}")
  let h := pathVoltage η 64
  let ns : List ℕ := [0, 1, 2, 4, 8, 16, 32, 64]
  let values := ns.map fun i ↦ display (h i)
  let g := pathVoltage η 4
  let short := (List.range 5).map g
  -- A path with a backtrack exercises both parts, on the same four bonds.
  let walk := [0, 1, 2, 1, 2, 3, 4].map g
  let drops := walk.zipWith (· - ·) walk.tail
  let pos := (drops.map fun d ↦ max d 0).sum
  let neg := (drops.map fun d ↦ max (-d) 0).sum
  unless 0 < neg && pos - neg == 1 - g 4 && neg - pos == g 4 - 1 do
    throw (IO.userError s!"failed signed test at eta={η}")
  IO.println s!"eta={η} PASS L=0..64, 2080 steps, h[0..4] on L=4: {short}"
  IO.println s!"L=64 N={ns} h[N]={values}"
  IO.println s!"0-1-2-1-2-3-4 pos={pos} neg={neg} drop={pos-neg} increment={neg-pos}"

#eval auditPaths 1
#eval auditPaths (1/2)
#eval auditPaths (1/10)

end Round13
