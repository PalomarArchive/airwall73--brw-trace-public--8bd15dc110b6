module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Free-ray exchange in §5. The vertices and individual unoriented edges of the
observed multigraph have separate natural-number labels. Parallel edges therefore
remain distinct in cut cardinalities and energies. Unused edge labels may be loops.
The application supplies the marked, sampled network. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators

namespace BRW

structure RecurrenceRayData (Ω : Type*) where
  root : Ω → ℕ
  tail : Ω → ℕ → ℕ
  head : Ω → ℕ → ℕ
  boundary : Ω → Finset ℕ → Finset ℕ
  mem_boundary : ∀ ω A e, e ∈ boundary ω A ↔
    (tail ω e ∈ A ∧ head ω e ∉ A) ∨ (head ω e ∈ A ∧ tail ω e ∉ A)
  side : Ω → ℕ → Finset ℕ
  rayEdge : Ω → ℕ → ℕ
  rayVertex : Ω → ℕ → ℕ
  ray_start : ∀ ω, rayVertex ω 0 = root ω
  ray_injective : ∀ ω, Function.Injective (rayVertex ω)
  ray_endpoints : ∀ ω n,
    (tail ω (rayEdge ω n) = rayVertex ω n ∧ head ω (rayEdge ω n) = rayVertex ω (n+1)) ∨
    (head ω (rayEdge ω n) = rayVertex ω n ∧ tail ω (rayEdge ω n) = rayVertex ω (n+1))
  ray_inside : ∀ ω n, rayVertex ω n ∈ side ω n
  ray_outside : ∀ ω n, rayVertex ω (n+1) ∉ side ω n
  root_inside : ∀ ω n, root ω ∈ side ω n

namespace RecurrenceRayData

variable {Ω : Type*} (D : RecurrenceRayData Ω)

def energy (ω : Ω) (f : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' e, ENNReal.ofReal ((f (D.tail ω e) - f (D.head ω e)) ^ 2)

/-- Dirichlet capacity of the root of the observed unit multigraph. -/
def capacity (ω : Ω) : ℝ≥0∞ :=
  ⨅ f : { f : ℕ → ℝ // (Function.support f).Finite ∧ f (D.root ω) = 1 }, D.energy ω f.1

def resistance (ω : Ω) : ℝ≥0∞ := (D.capacity ω)⁻¹

/-- Dirichlet capacity when voltages are grounded outside the first `m`
vertex labels. If the root is outside, the admissible class is empty. -/
def wiredCapacity (ω : Ω) (m : ℕ) : ℝ≥0∞ :=
  ⨅ f : { f : ℕ → ℝ // Function.support f ⊆ (Finset.range m : Set ℕ) ∧ f (D.root ω) = 1 },
    D.energy ω f.1

def wiredResistance (ω : Ω) (m : ℕ) : ℝ≥0∞ := (D.wiredCapacity ω m)⁻¹

theorem wiredResistance_mono (ω : Ω) : Monotone (D.wiredResistance ω) := by
  intro i j hij
  apply ENNReal.inv_le_inv'
  refine le_iInf fun f => ?_
  exact iInf_le (fun g : { g : ℕ → ℝ // Function.support g ⊆ (Finset.range j : Set ℕ) ∧
    g (D.root ω) = 1 } => D.energy ω g.1)
    ⟨f.1, fun x hx => Finset.range_mono hij (f.2.1 hx), f.2.2⟩

theorem resistance_eq_iSup_wiredResistance (ω : Ω) :
    D.resistance ω = ⨆ m, D.wiredResistance ω m := by
  have hcap : D.capacity ω = ⨅ m, D.wiredCapacity ω m := by
    apply le_antisymm
    · refine le_iInf fun m => le_iInf fun f => ?_
      exact iInf_le (fun g : { g : ℕ → ℝ // (Function.support g).Finite ∧ g (D.root ω) = 1 } =>
        D.energy ω g.1) ⟨f.1, (Finset.range m).finite_toSet.subset f.2.1, f.2.2⟩
    · refine le_iInf fun f => ?_
      obtain ⟨m, hm⟩ := f.2.1.toFinset.exists_nat_subset_range
      refine iInf_le_of_le m ?_
      exact iInf_le (fun g : { g : ℕ → ℝ // Function.support g ⊆ (Finset.range m : Set ℕ) ∧
        g (D.root ω) = 1 } => D.energy ω g.1)
        ⟨f.1, fun x hx => hm (f.2.1.mem_toFinset.mpr hx), f.2.2⟩
  rw [resistance, hcap, ENNReal.inv_iInf]
  rfl

def cutSize (ω : Ω) (n : ℕ) : ℕ := (D.boundary ω (D.side ω n)).card

theorem cutSize_pos (ω : Ω) (n : ℕ) : 0 < D.cutSize ω n := by
  apply Finset.card_pos.mpr
  refine ⟨D.rayEdge ω n, (D.mem_boundary ..).mpr ?_⟩
  rcases D.ray_endpoints ω n with ⟨ht, hh⟩ | ⟨hh, ht⟩
  · exact Or.inl ⟨ht ▸ D.ray_inside ω n, hh ▸ D.ray_outside ω n⟩
  · exact Or.inr ⟨hh ▸ D.ray_inside ω n, ht ▸ D.ray_outside ω n⟩

def reciprocalSum (ω : Ω) : ℝ≥0∞ := ∑' n, (D.cutSize ω n : ℝ≥0∞)⁻¹

abbrev ExchangeTest (Ω : Type*) := Finset ℕ → ℕ → Ω → ℝ≥0∞

def raySum (Φ : ExchangeTest Ω) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, Φ (D.side ω n) (D.rayEdge ω n) ω

def cutAverage (Φ : ExchangeTest Ω) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, (D.cutSize ω n : ℝ≥0∞)⁻¹ * ∑ e ∈ D.boundary ω (D.side ω n), Φ (D.side ω n) e ω

variable {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω) (mD : MeasurableSpace Ω)

/-- Proposition 5.6. The test sees only the observations, the finite root side
and the labelled edge. It has no ray-index argument. The two counted coordinates
have countable discrete range, so coordinatewise measurability in the
observations suffices. -/
def UniformExchange : Prop :=
  ∀ Φ : ExchangeTest Ω, (∀ A e, Measurable[mD] (Φ A e)) →
    ∫⁻ ω, D.raySum Φ ω ∂μ = ∫⁻ ω, D.cutAverage Φ ω ∂μ

/-- Step 1 of Lemma 5.7: localize the exchange on any event of the observed
σ-algebra, then use uniqueness of extended nonnegative conditional expectation. -/
theorem conditional_exchange [IsFiniteMeasure μ] (hm : mD ≤ mΩ)
    (h : D.UniformExchange μ mD) (Φ : ExchangeTest Ω)
    (hΦ : ∀ A e, Measurable[mD] (Φ A e)) :
    condLExp mD μ (D.raySum Φ) =ᵐ[μ] condLExp mD μ (D.cutAverage Φ) := by
  classical
  apply ae_eq_condLExp hm μ _ (measurable_condLExp ..)
  intro s hs
  rw [setLIntegral_condLExp hm μ _ hs]
  let Ψ : ExchangeTest Ω := fun A e => s.indicator (Φ A e)
  have hΨ := h Ψ (fun A e => (hΦ A e).indicator hs)
  have hleft : D.raySum Ψ = s.indicator (D.raySum Φ) := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [Ψ, raySum, hω]
  have hright : D.cutAverage Ψ = s.indicator (D.cutAverage Φ) := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [Ψ, cutAverage, hω]
  simpa only [hleft, hright, lintegral_indicator (hm s hs)] using hΨ

/-- Voltage drop from the endpoint in the finite set toward its complement.
Only values on boundary edges are used. -/
def outwardDrop (ω : Ω) (f : ℕ → ℝ) (A : Finset ℕ) (e : ℕ) : ℝ :=
  if D.tail ω e ∈ A then f (D.tail ω e) - f (D.head ω e)
  else f (D.head ω e) - f (D.tail ω e)

theorem outwardDrop_on_ray (ω : Ω) (f : ℕ → ℝ) (n : ℕ) :
    D.outwardDrop ω f (D.side ω n) (D.rayEdge ω n) =
      f (D.rayVertex ω n) - f (D.rayVertex ω (n+1)) := by
  rcases D.ray_endpoints ω n with ⟨ht, hh⟩ | ⟨hh, ht⟩
  · simp [outwardDrop, ht, hh, D.ray_inside]
  · simp [outwardDrop, ht, hh, D.ray_outside]

def outwardFlux (ω : Ω) (f : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ e ∈ D.boundary ω A, D.outwardDrop ω f A e

private def edgeFlux (ω : Ω) (f : ℕ → ℝ) (A : Finset ℕ) (e : ℕ) : ℝ :=
  let δ := f (D.tail ω e) - f (D.head ω e)
  (if D.tail ω e ∈ A then δ else 0) - (if D.head ω e ∈ A then δ else 0)

private theorem flux_eq_edgeSum (ω : Ω) (f : ℕ → ℝ) (A E : Finset ℕ)
    (hE : D.boundary ω A ⊆ E) :
    D.outwardFlux ω f A = ∑ e ∈ E, D.edgeFlux ω f A e := by
  calc
    _ = ∑ e ∈ D.boundary ω A, D.edgeFlux ω f A e := by
      apply Finset.sum_congr rfl
      intro e he
      rcases (D.mem_boundary ω A e).mp he with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · simp [outwardDrop, edgeFlux, ht, hh]
      · simp [outwardDrop, edgeFlux, ht, hh]
    _ = _ := Finset.sum_subset hE fun e _ he => by
      rw [D.mem_boundary] at he
      by_cases ht : D.tail ω e ∈ A <;> by_cases hh : D.head ω e ∈ A <;>
        simp_all [edgeFlux]

/-- Discrete divergence theorem with each parallel edge counted once. -/
theorem outwardFlux_eq_sum_singletons (ω : Ω) (f : ℕ → ℝ) (A : Finset ℕ) :
    D.outwardFlux ω f A = ∑ x ∈ A, D.outwardFlux ω f {x} := by
  let E := D.boundary ω A ∪ A.biUnion (fun x => D.boundary ω {x})
  rw [D.flux_eq_edgeSum ω f A E Finset.subset_union_left]
  calc
    _ = ∑ e ∈ E, ∑ x ∈ A, D.edgeFlux ω f {x} e := by
      apply Finset.sum_congr rfl
      intro e _
      simp [edgeFlux, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => (D.flux_eq_edgeSum ω f {x} E ?_).symm
      exact fun e he => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, he⟩)

def incidentEdges (ω : Ω) (A : Finset ℕ) : Finset ℕ :=
  A.biUnion (fun x => D.boundary ω {x})

def gradient (ω : Ω) (f : ℕ → ℝ) (e : ℕ) : ℝ :=
  f (D.tail ω e) - f (D.head ω e)

theorem energy_on (ω : Ω) (B : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ x ∉ B, f x = 0) :
    D.energy ω f = ENNReal.ofReal (∑ e ∈ D.incidentEdges ω B, (D.gradient ω f e)^2) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => sq_nonneg (D.gradient ω f e))]
  apply tsum_eq_sum
  intro e he
  by_cases hl : D.tail ω e = D.head ω e
  · simp [hl]
  have ht : D.tail ω e ∉ B := fun h => he (Finset.mem_biUnion.mpr
    ⟨_, h, (D.mem_boundary ..).mpr (Or.inl ⟨by simp, by simpa using Ne.symm hl⟩)⟩)
  have hh : D.head ω e ∉ B := fun h => he (Finset.mem_biUnion.mpr
    ⟨_, h, (D.mem_boundary ..).mpr (Or.inr ⟨by simp, by simpa using hl⟩)⟩)
  simp [hf _ ht, hf _ hh]

theorem sum_gradient_mul (ω : Ω) (B : Finset ℕ) (g v : ℕ → ℝ)
    (hg : ∀ x ∉ B, g x = 0) :
    (∑ e ∈ D.incidentEdges ω B, D.gradient ω g e * D.gradient ω v e) =
      ∑ x ∈ B, g x * D.outwardFlux ω v {x} := by
  symm
  calc
    _ = ∑ x ∈ B, ∑ e ∈ D.incidentEdges ω B, g x * D.edgeFlux ω v {x} e := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [D.flux_eq_edgeSum ω v {x} (D.incidentEdges ω B) (fun e he =>
        Finset.mem_biUnion.mpr ⟨x, hx, he⟩),
        Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases ht : D.tail ω e ∈ B <;> by_cases hh : D.head ω e ∈ B <;>
        simp [edgeFlux, gradient, mul_sub, mul_ite, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          ht, hh, hg, sub_mul] <;> ring

/-- The value at the unit source is the variational wired resistance. The
finite summation by parts above and Cauchy-Schwarz give the lower energy bound;
normalizing the Poisson voltage attains it. -/
theorem rootVoltage_eq_wiredResistance (ω : Ω) (m : ℕ) (v : ℕ → ℝ)
    (hv : ∀ x ∉ Finset.range m, v x = 0) (hn : 0 ≤ v (D.root ω))
    (hp : ∀ x ∈ Finset.range m, D.outwardFlux ω v {x} = if x = D.root ω then 1 else 0) :
    ENNReal.ofReal (v (D.root ω)) = D.wiredResistance ω m := by
  classical
  let B := Finset.range m
  let E := D.incidentEdges ω B
  let o := D.root ω
  by_cases ho : o ∈ B
  swap
  · let : IsEmpty {g : ℕ → ℝ // Function.support g ⊆ (B : Set ℕ) ∧ g o = 1} :=
      ⟨fun g => ho (g.2.1 (show g.1 o ≠ 0 by rw [g.2.2]; norm_num))⟩
    change ENNReal.ofReal (v o) = (⨅ g : {g : ℕ → ℝ // Function.support g ⊆ (B : Set ℕ) ∧
      g o = 1}, D.energy ω g.1)⁻¹
    simp [hv o ho]
  have hpair (g : ℕ → ℝ) (hg : ∀ x ∉ B, g x = 0) :
      (∑ e ∈ E, D.gradient ω g e * D.gradient ω v e) = g o := by
    rw [D.sum_gradient_mul ω B g v hg]
    calc
      _ = ∑ x ∈ B, (if x = o then g x else 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hp x hx]
        by_cases heq : x = o <;> simp [o] at heq ⊢
      _ = _ := by simp [ho]
  have hEv : (∑ e ∈ E, (D.gradient ω v e)^2) = v o := by
    simpa only [pow_two] using hpair v hv
  have hcs (g : ℕ → ℝ) (hg : ∀ x ∉ B, g x = 0) (hgo : g o = 1) :
      1 ≤ (∑ e ∈ E, (D.gradient ω g e)^2) * v o := by
    simpa only [hpair g hg, hgo, one_pow, hEv] using
      Finset.sum_mul_sq_le_sq_mul_sq E (D.gradient ω g) (D.gradient ω v)
  have hpos : 0 < v o := by
    refine lt_of_le_of_ne hn ?_
    intro hz
    let δ (x : ℕ) : ℝ := if x = o then 1 else 0
    have hbad := hcs δ (fun x hx => by
      have hxo : x ≠ o := fun hxo => hx (hxo ▸ ho)
      simp [δ, hxo]) (by simp [δ])
    norm_num [← hz] at hbad
  have hcap : D.wiredCapacity ω m = (ENNReal.ofReal (v o))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hpos]
    apply le_antisymm
    · let g (x : ℕ) := v x / v o
      have hg (x : ℕ) (hx : x ∉ B) : g x = 0 := by simp [g, hv x hx]
      have hgo : g o = 1 := div_self hpos.ne'
      have htest : Function.support g ⊆ (B : Set ℕ) :=
        fun x hx => by_contra fun h => hx (hg x h)
      refine (iInf_le (fun f : {f : ℕ → ℝ // Function.support f ⊆ (B : Set ℕ) ∧ f o = 1} =>
        D.energy ω f.1) ⟨g, htest, hgo⟩).trans ?_
      rw [D.energy_on ω B g hg]
      apply ENNReal.ofReal_le_ofReal
      have he (e : ℕ) : (D.gradient ω g e)^2 = (D.gradient ω v e)^2 / (v o)^2 := by
        simp only [gradient, g, ← sub_div, div_pow]
      simp_rw [he]
      rw [← Finset.sum_div, show (∑ e ∈ D.incidentEdges ω B, (D.gradient ω v e)^2) = v o from hEv]
      exact le_of_eq (by field_simp)
    · refine le_iInf fun g => ?_
      have hg (x : ℕ) (hx : x ∉ B) : g.1 x = 0 := by
        by_contra h
        exact hx (g.2.1 h)
      rw [D.energy_on ω B g.1 hg]
      apply ENNReal.ofReal_le_ofReal
      rw [← one_div]
      exact (div_le_iff₀ hpos).mpr (hcs g.1 hg g.2.2)
  rw [wiredResistance, hcap, inv_inv]

def weightedFlux (v : Ω → ℕ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, (D.cutSize ω n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (D.outwardFlux ω (v ω) (D.side ω n))

def positiveDrop (v : Ω → ℕ → ℝ) : ExchangeTest Ω :=
  fun A e ω => ENNReal.ofReal (D.outwardDrop ω (v ω) A e)

def negativeDrop (v : Ω → ℕ → ℝ) : ExchangeTest Ω :=
  fun A e ω => ENNReal.ofReal (-D.outwardDrop ω (v ω) A e)

/-- Finite electrical input for Lemma 5.7. On the first `m` vertex labels take
the wired voltage for a unit source at the root (zero if the root is outside).
The node equation is required only on this finite set. The potential at the
source equals the finite wired resistance. No cut
reciprocal or exchange identity occurs in these electrical requirements.
The last field records measurability on the full marked sample space. -/
structure WiredExhaustion (mΩ mD : MeasurableSpace Ω) where
  voltage : ℕ → Ω → ℕ → ℝ
  nonneg : ∀ m ω x, 0 ≤ voltage m ω x
  bounded : ∀ m ω x, voltage m ω x ≤ m
  zero_off : ∀ m ω x, x ∉ Finset.range m → voltage m ω x = 0
  poisson : ∀ m ω x, x ∈ Finset.range m →
    D.outwardFlux ω (voltage m ω) {x} = if x = D.root ω then 1 else 0
  measurable_root : ∀ m, Measurable[mD] (fun ω => voltage m ω (D.root ω))
  measurable_drop : ∀ m A e, Measurable[mD] (fun ω => D.outwardDrop ω (voltage m ω) A e)
  measurable_weightedFlux : ∀ m, Measurable[mΩ] (D.weightedFlux (voltage m))

theorem WiredExhaustion.root_wired {D : RecurrenceRayData Ω} {mΩ mD : MeasurableSpace Ω}
    (W : D.WiredExhaustion mΩ mD) (m : ℕ) (ω : Ω) :
    ENNReal.ofReal (W.voltage m ω (D.root ω)) = D.wiredResistance ω m :=
  D.rootVoltage_eq_wiredResistance ω m (W.voltage m ω) (W.zero_off m ω)
    (W.nonneg m ω _) (W.poisson m ω)

theorem WiredExhaustion.root_mono {D : RecurrenceRayData Ω} {mΩ mD : MeasurableSpace Ω}
    (W : D.WiredExhaustion mΩ mD) (ω : Ω) :
    Monotone (fun m => ENNReal.ofReal (W.voltage m ω (D.root ω))) := by
  simpa only [W.root_wired] using D.wiredResistance_mono ω

theorem WiredExhaustion.exhausts {D : RecurrenceRayData Ω} {mΩ mD : MeasurableSpace Ω}
    (W : D.WiredExhaustion mΩ mD) (ω : Ω) :
    D.resistance ω = ⨆ m, ENNReal.ofReal (W.voltage m ω (D.root ω)) := by
  simp only [W.root_wired, D.resistance_eq_iSup_wiredResistance]

namespace WiredExhaustion

variable {D : RecurrenceRayData Ω} {mΩ mD : MeasurableSpace Ω}
variable (W : D.WiredExhaustion mΩ mD)

private theorem node_le (m : ℕ) (ω : Ω) (x : ℕ) :
    D.outwardFlux ω (W.voltage m ω) {x} ≤ if x = D.root ω then 1 else 0 := by
  by_cases hx : x ∈ Finset.range m
  · exact (W.poisson m ω x hx).le
  apply le_trans _ (show (0 : ℝ) ≤ (if x = D.root ω then 1 else 0) by split <;> norm_num)
  apply Finset.sum_nonpos
  intro e he
  rcases (D.mem_boundary ..).mp he with ⟨ht, hh⟩ | ⟨hh, ht⟩
  · simp only [Finset.mem_singleton] at ht hh
    simp [outwardDrop, ht, W.zero_off _ _ _ hx, W.nonneg]
  · simp only [Finset.mem_singleton] at ht hh
    simp [outwardDrop, ht, hh, W.zero_off _ _ _ hx, W.nonneg]

theorem flux_le_one (m : ℕ) (ω : Ω) (A : Finset ℕ) (ho : D.root ω ∈ A) :
    D.outwardFlux ω (W.voltage m ω) A ≤ 1 := by
  rw [D.outwardFlux_eq_sum_singletons]
  simpa [ho] using Finset.sum_le_sum (s := A) (fun x _ => W.node_le m ω x)

theorem flux_eq_one (m : ℕ) (ω : Ω) (A : Finset ℕ) (ho : D.root ω ∈ A)
    (hA : A ⊆ Finset.range m) : D.outwardFlux ω (W.voltage m ω) A = 1 := by
  rw [D.outwardFlux_eq_sum_singletons]
  calc
    _ = ∑ x ∈ A, (if x = D.root ω then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun x hx => W.poisson m ω x (hA hx)
    _ = _ := by simp [ho]

theorem flux_nonneg (m : ℕ) (ω : Ω) (A : Finset ℕ) (ho : D.root ω ∈ A) :
    0 ≤ D.outwardFlux ω (W.voltage m ω) A := by
  let B := Finset.range m
  let E := D.boundary ω B
  let T := (A ∪ B) ∪ (E.image (D.tail ω) ∪ E.image (D.head ω))
  have hA : A ⊆ T := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hB : B ⊆ T := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have ht (e) (he : e ∈ E) : D.tail ω e ∈ T :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
  have hh (e) (he : e ∈ E) : D.head ω e ∈ T :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  have hz : D.outwardFlux ω (W.voltage m ω) T = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    rcases (D.mem_boundary ..).mp he with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hhead : D.head ω e ∉ B := fun h => hj (hB h)
      have htail : D.tail ω e ∉ B := fun h =>
        hj (hh e ((D.mem_boundary ..).mpr (Or.inl ⟨h, hhead⟩)))
      simp [outwardDrop, hi, W.zero_off m ω _ hhead, W.zero_off m ω _ htail]
    · have htail : D.tail ω e ∉ B := fun h => hj (hB h)
      have hhead : D.head ω e ∉ B := fun h =>
        hj (ht e ((D.mem_boundary ..).mpr (Or.inr ⟨h, htail⟩)))
      simp [outwardDrop, hj, W.zero_off m ω _ hhead, W.zero_off m ω _ htail]
  rw [← hz, D.outwardFlux_eq_sum_singletons, D.outwardFlux_eq_sum_singletons ω _ A]
  refine Finset.sum_le_sum_of_subset_of_nonpos hA (fun x _ hx => ?_)
  have hxo : x ≠ D.root ω := fun heq => hx (heq ▸ ho)
  simpa [hxo] using W.node_le m ω x

end WiredExhaustion

private theorem sum_positive_parts (s : Finset ℕ) (a : ℕ → ℝ) (h : 0 ≤ ∑ i ∈ s, a i) :
    (∑ i ∈ s, ENNReal.ofReal (a i)) =
      ENNReal.ofReal (∑ i ∈ s, a i) + ∑ i ∈ s, ENNReal.ofReal (-a i) := by
  have hmax (g : ℕ → ℝ) :
      (∑ i ∈ s, ENNReal.ofReal (g i)) = ENNReal.ofReal (∑ i ∈ s, max (g i) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right (g i) 0)]
    simp
  rw [hmax a, hmax (fun i => -a i), ← ENNReal.ofReal_add h
    (Finset.sum_nonneg (fun i _ => le_max_right (-a i) 0)), ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : 0 ≤ a i
    · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
    · simp [max_eq_right (le_of_not_ge hi), max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]

private theorem sum_ray_drops (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (a n - a (n+1))) = a 0 - a N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; abel

/-- The oriented differences of a wired voltage telescope on the simple ray. -/
theorem raySum_positiveDrop (W : D.WiredExhaustion mΩ mD) (m : ℕ) (ω : Ω) :
    D.raySum (D.positiveDrop (W.voltage m)) ω =
      ENNReal.ofReal (W.voltage m ω (D.root ω)) + D.raySum (D.negativeDrop (W.voltage m)) ω := by
  classical
  let a (n : ℕ) := W.voltage m ω (D.rayVertex ω n)
  let s : Set ℕ := (D.rayVertex ω) ⁻¹' (Finset.range m : Set ℕ)
  have hs : s.Finite := (Finset.range m).finite_toSet.preimage (D.ray_injective ω).injOn
  obtain ⟨N, hN⟩ := hs.toFinset.exists_nat_subset_range
  have hz (n : ℕ) (hn : N ≤ n) : a n = 0 := by
    apply W.zero_off
    intro hmem
    exact (Nat.not_lt.mpr hn) (Finset.mem_range.mp (hN (hs.mem_toFinset.mpr hmem)))
  have hv : (∑ n ∈ Finset.range N, (a n - a (n+1))) = W.voltage m ω (D.root ω) := by
    rw [sum_ray_drops, hz N le_rfl, sub_zero]
    simp [a, D.ray_start]
  simp only [raySum, positiveDrop, negativeDrop, outwardDrop_on_ray]
  change (∑' n, ENNReal.ofReal (a n - a (n+1))) = _ + ∑' n, ENNReal.ofReal (-(a n - a (n+1)))
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
    have h := Nat.le_of_not_gt (Finset.mem_range.not.mp hn)
    simp [hz n h, hz (n+1) (Nat.le_succ_of_le h)]),
    tsum_eq_sum (s := Finset.range N) (fun n hn => by
      have h := Nat.le_of_not_gt (Finset.mem_range.not.mp hn)
      simp [hz n h, hz (n+1) (Nat.le_succ_of_le h)])]
  rw [← hv]
  exact sum_positive_parts _ _ (hv ▸ W.nonneg m ω (D.root ω))

theorem cutAverage_positiveDrop (W : D.WiredExhaustion mΩ mD) (m : ℕ) (ω : Ω) :
    D.cutAverage (D.positiveDrop (W.voltage m)) ω =
      D.weightedFlux (W.voltage m) ω + D.cutAverage (D.negativeDrop (W.voltage m)) ω := by
  rw [weightedFlux, cutAverage, cutAverage, ← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [← mul_add]
  congr 1
  exact sum_positive_parts _ _ (W.flux_nonneg m ω (D.side ω n) (D.root_inside ω n))

/-- The negative part on the ray is bounded by summing the voltage over all
vertices in the wired set. This justifies subtraction without an integrability
assumption on the reciprocal series. -/
theorem raySum_negativeDrop_le (W : D.WiredExhaustion mΩ mD) (m : ℕ) (ω : Ω) :
    D.raySum (D.negativeDrop (W.voltage m)) ω ≤ (m : ℝ≥0∞) * m := by
  let f := W.voltage m ω
  calc
    _ ≤ ∑' n, ENNReal.ofReal (f (D.rayVertex ω (n+1))) := by
      apply ENNReal.tsum_le_tsum
      intro n
      simp only [negativeDrop, outwardDrop_on_ray]
      apply ENNReal.ofReal_le_ofReal
      dsimp [f]
      linarith [W.nonneg m ω (D.rayVertex ω n)]
    _ ≤ ∑' x, ENNReal.ofReal (f x) :=
      ENNReal.tsum_comp_le_tsum_of_injective ((D.ray_injective ω).comp Nat.succ_injective)
        (fun x => ENNReal.ofReal (f x))
    _ = ∑ x ∈ Finset.range m, ENNReal.ofReal (f x) := by
      exact tsum_eq_sum fun x hx => by simp [f, W.zero_off m ω x hx]
    _ ≤ ∑ _x ∈ Finset.range m, (m : ℝ≥0∞) := by
      exact Finset.sum_le_sum fun x _ => by simpa using ENNReal.ofReal_le_ofReal (W.bounded m ω x)
    _ = _ := by simp [nsmul_eq_mul]

private theorem exchange_on (hm : mD ≤ mΩ) [IsFiniteMeasure μ] (h : D.UniformExchange μ mD)
    {s : Set Ω} (hs : MeasurableSet[mD] s) (Φ : ExchangeTest Ω)
    (hΦ : ∀ A e, Measurable[mD] (Φ A e)) :
    ∫⁻ ω in s, D.raySum Φ ω ∂μ = ∫⁻ ω in s, D.cutAverage Φ ω ∂μ := by
  rw [← setLIntegral_condLExp hm μ (D.raySum Φ) hs,
    ← setLIntegral_condLExp hm μ (D.cutAverage Φ) hs]
  exact lintegral_congr_ae (ae_restrict_of_ae (D.conditional_exchange μ mD hm h Φ hΦ))

/-- Exchange tested against positive and negative finite voltage drops.
The resulting root voltage is the mean weighted outward flux, on every
observed event. -/
theorem setLIntegral_rootVoltage [IsFiniteMeasure μ] (hm : mD ≤ mΩ)
    (W : D.WiredExhaustion mΩ mD) (h : D.UniformExchange μ mD)
    {s : Set Ω} (hs : MeasurableSet[mD] s) (m : ℕ) :
    ∫⁻ ω in s, ENNReal.ofReal (W.voltage m ω (D.root ω)) ∂μ =
      ∫⁻ ω in s, D.weightedFlux (W.voltage m) ω ∂μ := by
  have hpos := D.exchange_on μ mD hm h hs (D.positiveDrop (W.voltage m))
    (fun A e => (W.measurable_drop m A e).ennreal_ofReal)
  have hneg := D.exchange_on μ mD hm h hs (D.negativeDrop (W.voltage m))
    (fun A e => (W.measurable_drop m A e).neg.ennreal_ofReal)
  have hfin : (∫⁻ ω in s, D.raySum (D.negativeDrop (W.voltage m)) ω ∂μ) ≠ ∞ :=
    ((lintegral_mono (D.raySum_negativeDrop_le mD W m)).trans_lt (by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (measure_lt_top μ s))).ne
  simp only [D.raySum_positiveDrop mD W, D.cutAverage_positiveDrop mD W] at hpos
  rw [lintegral_add_left (((W.measurable_root m).mono hm le_rfl).ennreal_ofReal),
    lintegral_add_left (W.measurable_weightedFlux m), ← hneg] at hpos
  exact (ENNReal.add_left_inj hfin).mp hpos

private theorem weightedFlux_le (W : D.WiredExhaustion mΩ mD) (m : ℕ) (ω : Ω) :
    D.weightedFlux (W.voltage m) ω ≤ D.reciprocalSum ω := by
  apply ENNReal.tsum_le_tsum
  intro n
  have h := ENNReal.ofReal_le_ofReal (W.flux_le_one m ω _ (D.root_inside ω n))
  simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ (D.cutSize ω n : ℝ≥0∞)⁻¹ from bot_le)

/-- Each finite list of root sides fits inside a wired domain. Its full
reciprocal sum is then included in the weighted flux of every larger domain. -/
private theorem reciprocalSum_le_liminf (W : D.WiredExhaustion mΩ mD) (ω : Ω) :
    D.reciprocalSum ω ≤ liminf (fun m => D.weightedFlux (W.voltage m) ω) atTop := by
  rw [reciprocalSum, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => le_liminf_of_le (by isBoundedDefault) ?_
  obtain ⟨M, hM⟩ := ((Finset.range N).biUnion (D.side ω)).exists_nat_subset_range
  filter_upwards [eventually_ge_atTop M] with m hm
  refine le_trans ?_ (ENNReal.sum_le_tsum (f := fun n =>
    (D.cutSize ω n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (D.outwardFlux ω (W.voltage m ω) (D.side ω n)))
    (Finset.range N))
  apply Finset.sum_le_sum
  intro n hn
  have hsub : D.side ω n ⊆ Finset.range m :=
    fun x hx => Finset.range_mono hm (hM (Finset.mem_biUnion.mpr ⟨n, hn, hx⟩))
  simp [W.flux_eq_one m ω _ (D.root_inside ω n) hsub]

/-- Lemma 5.7, conditionally on the finite wired electrical facts and
Proposition 5.6. The reciprocal sum may be infinite. The lower limit uses
Fatou on wired voltages; the upper bound uses their monotone exhaustion. -/
theorem resistance_formula [IsFiniteMeasure μ] (hm : mD ≤ mΩ)
    (W : D.WiredExhaustion mΩ mD) (h : D.UniformExchange μ mD) :
    D.resistance =ᵐ[μ] condLExp mD μ D.reciprocalSum := by
  let r (m : ℕ) (ω : Ω) := ENNReal.ofReal (W.voltage m ω (D.root ω))
  have hR : D.resistance = fun ω => ⨆ m, r m ω := funext W.exhausts
  have hr (m : ℕ) : Measurable[mD] (r m) := (W.measurable_root m).ennreal_ofReal
  apply ae_eq_condLExp hm μ _ (hR ▸ Measurable.iSup hr)
  intro s hs
  have hEq := D.setLIntegral_rootVoltage μ mD hm W h hs
  apply le_antisymm
  · rw [hR, lintegral_iSup (fun m => (hr m).mono hm le_rfl) (fun _ _ hnm ω => W.root_mono ω hnm)]
    exact iSup_le fun m => (hEq m).le.trans (lintegral_mono (D.weightedFlux_le mD W m))
  · calc
      _ ≤ ∫⁻ ω in s, liminf (fun m => D.weightedFlux (W.voltage m) ω) atTop ∂μ :=
        lintegral_mono (D.reciprocalSum_le_liminf mD W)
      _ ≤ liminf (fun m => ∫⁻ ω in s, D.weightedFlux (W.voltage m) ω ∂μ) atTop :=
        lintegral_liminf_le W.measurable_weightedFlux
      _ ≤ _ := by
        apply liminf_le_of_frequently_le'
        apply Filter.Eventually.frequently
        apply Filter.Eventually.of_forall
        intro m
        rw [← hEq m]
        exact lintegral_mono fun ω => (le_iSup (fun i => r i ω) m).trans_eq (W.exhausts ω).symm

theorem resistance_top_of_divergence [IsFiniteMeasure μ] (hm : mD ≤ mΩ)
    (W : D.WiredExhaustion mΩ mD) (h : D.UniformExchange μ mD)
    (hdiv : ∀ᵐ ω ∂μ, D.reciprocalSum ω = ∞) :
    ∀ᵐ ω ∂μ, D.resistance ω = ∞ := by
  have hce := condLExp_congr_ae (mΩ := mD) (X := D.reciprocalSum)
    (Y := fun _ => ∞) hdiv
  rw [condLExp_const hm μ] at hce
  exact (D.resistance_formula μ mD hm W h).trans hce

end RecurrenceRayData
end BRW
