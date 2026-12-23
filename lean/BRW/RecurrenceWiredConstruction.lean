module

public import BRW.RecurrenceExchange
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! Construction of the finite wired Poisson voltages on the observed
edge-labelled multigraph used in Lemma 5.7. -/

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators

namespace BRW.RecurrenceRayData

variable {Ω : Type*} (D : RecurrenceRayData Ω)

private def quadratic (ω : Ω) (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ e ∈ D.incidentEdges ω (Finset.range m), (D.gradient ω f e)^2

private theorem quadratic_nonneg (ω : Ω) (m : ℕ) (f : ℕ → ℝ) : 0 ≤ D.quadratic ω m f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def clip (a : ℝ) := max 0 (min 1 a)

private lemma clip_pair (a b : ℝ) : (clip a - clip b)^2 ≤ (a-b)^2 := by
  have hmin : |min 1 a - min 1 b| ≤ |a-b| := by
    simpa using abs_min_sub_min_le_max (1 : ℝ) a 1 b
  have hmax : |clip a - clip b| ≤ |min 1 a - min 1 b| := by
    simpa [clip] using abs_max_sub_max_le_max (0 : ℝ) (min 1 a) 0 (min 1 b)
  simpa using ((sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hmax.trans hmin))

/-- Minimize on a compact cube. Clipping an arbitrary competitor at zero and
one can only decrease each edge energy, so the minimum is unrestricted. -/
private theorem exists_minimum (ω : Ω) (m : ℕ) (ho : D.root ω ∈ Finset.range m) :
    ∃ f : ℕ → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∉ Finset.range m, f x = 0) ∧
      f (D.root ω) = 1 ∧ ∀ g : ℕ → ℝ, (∀ x ∉ Finset.range m, g x = 0) →
        g (D.root ω) = 1 → D.quadratic ω m f ≤ D.quadratic ω m g := by
  classical
  let X := Fin m → Set.Icc (0 : ℝ) 1
  let : Nonempty X := ⟨fun _ => ⟨0, by norm_num⟩⟩
  let extV (u : X) (x : ℕ) : ℝ :=
    if x = D.root ω then 1 else if h : x < m then (u ⟨x, h⟩).1 else 0
  have hc (x : ℕ) : Continuous fun u => extV u x := by
    by_cases hx : x = D.root ω
    · simp [extV, hx, continuous_const]
    by_cases hm : x < m
    · simp only [extV, ite_eq_right hx, dite_eq_left hm]
      exact continuous_subtype_val.comp
        (continuous_apply (A := fun _ : Fin m => Set.Icc (0 : ℝ) 1) ⟨x, hm⟩)
    · simp [extV, hx, hm, continuous_const]
  have hcont : Continuous (fun u : X => D.quadratic ω m (extV u)) :=
    continuous_finsetSum _ fun e _ =>
      ((hc (D.tail ω e)).sub (hc (D.head ω e))).pow 2
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨extV u, ?_, ?_, by simp [extV], ?_⟩
  · intro x
    by_cases hx : x = D.root ω <;> by_cases hm : x < m <;> simp [extV, hx, hm]
    exact (u _).2
  · intro x hx
    have hxo : x ≠ D.root ω := fun h => hx (h ▸ ho)
    simp [extV, hxo, Finset.mem_range.not.mp hx]
  · intro g hg hgo
    let ug : X := fun i => ⟨clip (g i), le_max_left .., max_le zero_le_one (min_le_left ..)⟩
    have hext (x : ℕ) : extV ug x = clip (g x) := by
      by_cases hx : x = D.root ω
      · simp [extV, hx, hgo, clip]
      by_cases hm : x < m
      · simp [extV, hx, hm, ug]
      · simp [extV, hx, hm, hg x (Finset.mem_range.not.mpr hm), clip]
    apply (hu (Set.mem_univ ug)).trans
    apply Finset.sum_le_sum
    intro e _
    simp only [gradient, hext]
    exact clip_pair _ _

private theorem linear_term_zero {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ 2*t*b + t^2*a) : b = 0 := by
  have hp : 0 < a+1 := by linarith
  have ht := mul_nonneg (h (-b / (a+1))) (sq_nonneg (a+1))
  have hcancel : (2*(-b/(a+1))*b+(-b/(a+1))^2*a)*(a+1)^2 = -(a+2)*b^2 := by
    field_simp [hp.ne']
    ring
  rw [hcancel] at ht
  by_contra hb
  exact (not_lt_of_ge ht) (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hb))

private theorem minimum_harmonic (ω : Ω) (m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ x ∉ Finset.range m, f x = 0) (hfo : f (D.root ω) = 1)
    (hmin : ∀ g : ℕ → ℝ, (∀ x ∉ Finset.range m, g x = 0) → g (D.root ω) = 1 →
      D.quadratic ω m f ≤ D.quadratic ω m g)
    (x : ℕ) (hx : x ∈ Finset.range m) (hxo : x ≠ D.root ω) :
    D.outwardFlux ω f {x} = 0 := by
  classical
  let δ (y : ℕ) : ℝ := if y = x then 1 else 0
  have hδ (y : ℕ) (hy : y ∉ Finset.range m) : δ y = 0 := by
    have hne : y ≠ x := fun h => hy (h ▸ hx)
    simp [δ, hne]
  have hpair := D.sum_gradient_mul ω (Finset.range m) δ f hδ
  simp [δ, ite_mul, hx] at hpair
  apply linear_term_zero (D.quadratic_nonneg ω m δ)
  intro t
  let v (y : ℕ) := f y + t * δ y
  have hv := hmin v (fun y hy => by simp [v, hf y hy, hδ y hy])
    (by simp [v, hfo, δ, Ne.symm hxo])
  have hgrad (e : ℕ) : (D.gradient ω v e)^2 =
      (D.gradient ω f e)^2 + (2*t)*(D.gradient ω δ e * D.gradient ω f e)
      + t^2*(D.gradient ω δ e)^2 := by dsimp [gradient, v]; ring
  unfold quadratic at hv ⊢
  simp_rw [hgrad] at hv
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hpair] at hv
  linarith

private theorem rayEdge_injective' (ω : Ω) : Function.Injective (D.rayEdge ω) := by
  intro n k h
  have hn := D.ray_endpoints ω n
  have hk := D.ray_endpoints ω k
  rw [h] at hn
  rcases hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hk with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact D.ray_injective ω (h₁.symm.trans h₃)
  · have := D.ray_injective ω (h₁.symm.trans h₄)
    have := D.ray_injective ω (h₂.symm.trans h₃)
    omega
  · have := D.ray_injective ω (h₁.symm.trans h₄)
    have := D.ray_injective ω (h₂.symm.trans h₃)
    omega
  · exact D.ray_injective ω (h₁.symm.trans h₃)

/-- A finite domain with at most `m` vertices is exited by the simple ray
within `m` steps. Cauchy-Schwarz on that initial path bounds its resistance
by `m`, uniformly in the degrees and edge multiplicities. -/
private theorem one_le_card_mul_energy (ω : Ω) (m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ x ∉ Finset.range m, f x = 0) (hfo : f (D.root ω) = 1) :
    1 ≤ (m : ℝ) * D.quadratic ω m f := by
  classical
  let B := Finset.range m
  let E := D.incidentEdges ω B
  obtain ⟨n, hn, hnout⟩ : ∃ n ≤ m, D.rayVertex ω n ∉ B := by
    by_contra! h
    have hcard := Finset.card_le_card_of_injOn (D.rayVertex ω)
      (s := Finset.range (m+1)) (t := B) (fun i hi => h i (by simpa using hi))
      (D.ray_injective ω).injOn
    simp [B] at hcard
  have hex : ∃ k, D.rayVertex ω k ∉ B := ⟨n, hnout⟩
  let N := Nat.find hex
  have hN : N ≤ m := (Nat.find_min' hex hnout).trans hn
  have hout : D.rayVertex ω N ∉ B := Nat.find_spec hex
  let a (i : ℕ) := f (D.rayVertex ω i) - f (D.rayVertex ω (i+1))
  have hsum (k : ℕ) : (∑ i ∈ Finset.range k, a i) = f (D.rayVertex ω 0) - f (D.rayVertex ω k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp [a]; ring
  have hsumN : (∑ i ∈ Finset.range N, a i) = 1 := by rw [hsum, D.ray_start, hfo, hf _ hout]; simp
  have hsq (i : ℕ) : a i ^ 2 = D.gradient ω f (D.rayEdge ω i) ^ 2 := by
    rcases D.ray_endpoints ω i with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [gradient, ht, hh, a]
    ring
  have hsub : (Finset.range N).image (D.rayEdge ω) ⊆ E := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    have hvi : D.rayVertex ω i ∈ B := by
      by_contra hv
      exact (Nat.find_min hex (Finset.mem_range.mp hi)) hv
    have hne : D.rayVertex ω (i+1) ≠ D.rayVertex ω i := fun h => by
      have := D.ray_injective ω h
      omega
    refine Finset.mem_biUnion.mpr ⟨_, hvi, (D.mem_boundary ..).mpr ?_⟩
    rcases D.ray_endpoints ω i with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [ht, hh, hne]
  have hpartial : (∑ i ∈ Finset.range N, (a i)^2) ≤ D.quadratic ω m f := by
    simp_rw [hsq]
    rw [← Finset.sum_image (f := fun e => D.gradient ω f e ^ 2) (D.rayEdge_injective' ω).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1 : ℝ)) a
  simp [hsumN] at hcs
  exact hcs.trans (mul_le_mul (by exact_mod_cast hN) hpartial
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

private theorem flux_div (ω : Ω) (f : ℕ → ℝ) (A : Finset ℕ) (c : ℝ) :
    D.outwardFlux ω (fun x => f x / c) A = D.outwardFlux ω f A / c := by
  unfold outwardFlux
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  unfold outwardDrop
  split <;> rw [sub_div]

/-- A nonnegative solution to the finite unit-source Dirichlet problem, with
a deterministic bound sufficient for the signed exchange cancellation. -/
theorem exists_wired_voltage (ω : Ω) (m : ℕ) :
    ∃ v : ℕ → ℝ, (∀ x, 0 ≤ v x) ∧ (∀ x, v x ≤ m) ∧
      (∀ x ∉ Finset.range m, v x = 0) ∧ (∀ x ∈ Finset.range m,
        D.outwardFlux ω v {x} = if x = D.root ω then 1 else 0) := by
  classical
  by_cases ho : D.root ω ∈ Finset.range m
  swap
  · refine ⟨fun _ => 0, fun _ => le_rfl, fun _ => Nat.cast_nonneg _, fun _ _ => rfl, ?_⟩
    intro x hx
    have hxo : x ≠ D.root ω := fun h => ho (h ▸ hx)
    simp [outwardFlux, outwardDrop, hxo]
  obtain ⟨f, hbound, hf, hfo, hmin⟩ := D.exists_minimum ω m ho
  let C := D.quadratic ω m f
  have hC : 1 ≤ (m : ℝ)*C := D.one_le_card_mul_energy ω m f hf hfo
  have hpos : 0 < C := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m) h]
  have hsource : C = D.outwardFlux ω f {D.root ω} := by
    have hpair := D.sum_gradient_mul ω (Finset.range m) f f hf
    change (∑ e ∈ D.incidentEdges ω (Finset.range m), D.gradient ω f e ^ 2) = _
    simp only [pow_two]
    rw [hpair, Finset.sum_eq_single (D.root ω)]
    · simp [hfo]
    · intro x hx hxo
      rw [D.minimum_harmonic ω m f hf hfo hmin x hx hxo, mul_zero]
    · exact fun h => (h ho).elim
  refine ⟨fun x => f x / C, fun x => div_nonneg (hbound x).1 hpos.le,
    fun x => (div_le_iff₀ hpos).mpr ((hbound x).2.trans hC),
    fun x hx => by simp [hf x hx], ?_⟩
  intro x hx
  rw [D.flux_div]
  by_cases h : x = D.root ω
  · simp [h, ← hsource, hpos.ne']
  · simp [h, D.minimum_harmonic ω m f hf hfo hmin x hx h]

/-- The graph belongs to the observations. The root sides are allowed to
depend on the additional, unrevealed tree randomness. -/
structure Observable (mΩ mD : MeasurableSpace Ω) : Prop where
  root : Measurable[mD] D.root
  tail : ∀ e, Measurable[mD] (fun ω => D.tail ω e)
  head : ∀ e, Measurable[mD] (fun ω => D.head ω e)
  side : ∀ n, Measurable[mΩ] (fun ω => D.side ω n)
  rayEdge : ∀ n, Measurable[mΩ] (fun ω => D.rayEdge ω n)

theorem measurable_lookup {ι α : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] [MeasurableSpace α] {m : MeasurableSpace Ω}
    {i : Ω → ι} {f : ι → Ω → α} (hi : Measurable[m] i) (hf : ∀ j, Measurable[m] (f j)) :
    Measurable[m] fun ω => f (i ω) ω := by
  let : MeasurableSpace Ω := m
  have h : Measurable fun p : Ω × ι => f p.2 p.1 := measurable_from_prod_countable_left hf
  exact h.comp (measurable_id.prodMk hi)

private theorem measurable_image_labels {ι α : Type*} [DecidableEq α] [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {m : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → α} (hf : ∀ j, Measurable[m] (f j)) :
    Measurable[m] fun ω => s.image (fun j => f j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.image_insert]
    exact (measurable_of_countable (fun p : α × Finset α => insert p.1 p.2)).comp
      ((hf i).prodMk ih)

theorem measurable_countable_sum {m : MeasurableSpace Ω} {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable[m] (f n)) : Measurable[m] fun ω => ∑' n, f n ω := by
  rw [show (fun ω => ∑' n, f n ω) = (fun ω => ⨆ N, ∑ n ∈ Finset.range N, f n ω) from
    funext (fun _ => ENNReal.tsum_eq_iSup_nat)]
  exact Measurable.iSup fun N => (Finset.range N).measurable_fun_sum fun n _ => hf n

namespace Observable
variable {D : RecurrenceRayData Ω} {mΩ mD : MeasurableSpace Ω}
variable (H : D.Observable mΩ mD)

include H in
theorem boundary (A : Finset ℕ) : Measurable[mD] (fun ω => D.boundary ω A) := by
  apply measurable_finset_iff.mpr
  intro e
  simp_rw [D.mem_boundary]
  exact (measurable_of_countable (fun p : ℕ × ℕ =>
    (p.1 ∈ A ∧ p.2 ∉ A) ∨ (p.2 ∈ A ∧ p.1 ∉ A))).comp ((H.tail e).prodMk (H.head e))

include H in
/-- Both random variables in Proposition 5.6 are measurable on the full
marked sample for every observed nonnegative test. -/
theorem measurable_exchange (hm : mD ≤ mΩ) (Φ : ExchangeTest Ω)
    (hΦ : ∀ A e, Measurable[mD] (Φ A e)) :
    Measurable[mΩ] (D.raySum Φ) ∧ Measurable[mΩ] (D.cutAverage Φ) := by
  constructor
  · apply measurable_countable_sum (m := mΩ)
    intro n
    exact measurable_lookup (f := fun (p : Finset ℕ × ℕ) ω => Φ p.1 p.2 ω)
      ((H.side n).prodMk (H.rayEdge n)) (fun p => (hΦ p.1 p.2).mono hm le_rfl)
  · apply measurable_countable_sum (m := mΩ)
    intro n
    apply measurable_lookup (f := fun (A : Finset ℕ) ω =>
      ((D.boundary ω A).card : ℝ≥0∞)⁻¹ * ∑ e ∈ D.boundary ω A, Φ A e ω) (H.side n)
    intro A
    apply Measurable.mono _ hm le_rfl
    apply measurable_lookup (f := fun (s : Finset ℕ) ω => (s.card : ℝ≥0∞)⁻¹ * ∑ e ∈ s, Φ A e ω)
      (H.boundary A)
    intro s
    exact measurable_const.mul (s.measurable_fun_sum fun e _ => hΦ A e)

end Observable

def otherEnd (ω : Ω) (x e : ℕ) : ℕ :=
  if D.tail ω e = x then D.head ω e else D.tail ω e

/-- Full finite Poisson data at each interior vertex. Edge labels distinguish
parallel neighbours. This finite record ranges over a countable type. -/
abbrev WiredRecord (m : ℕ) := ℕ × (Fin m → Finset (ℕ × ℕ))

def record (m : ℕ) (ω : Ω) : WiredRecord m :=
  (D.root ω, fun i => (D.boundary ω {i.val}).image (fun e => (e, D.otherEnd ω i.val e)))

theorem record_flux (m : ℕ) (ω : Ω) (v : ℕ → ℝ) (x : Fin m) :
    (∑ p ∈ (D.record m ω).2 x, (v x - v p.2)) = D.outwardFlux ω v {x.val} := by
  unfold record outwardFlux
  simp only
  rw [Finset.sum_image (fun e _ z _ h => congrArg Prod.fst h)]
  apply Finset.sum_congr rfl
  intro e he
  rcases (D.mem_boundary ..).mp he with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
    simp only [Finset.mem_singleton] at ht hh <;> simp [otherEnd, outwardDrop, ht, hh]

def SolvesRecord {m : ℕ} (R : WiredRecord m) (v : ℕ → ℝ) : Prop :=
  (∀ x, 0 ≤ v x) ∧ (∀ x, v x ≤ m) ∧ (∀ x ∉ Finset.range m, v x = 0) ∧
    ∀ x : Fin m, (∑ p ∈ R.2 x, (v x - v p.2)) = if x.val = R.1 then 1 else 0

def selectVoltage {m : ℕ} (R : WiredRecord m) : ℕ → ℝ := by
  classical
  exact if h : ∃ v, SolvesRecord R v then h.choose else fun _ => 0

theorem selectVoltage_spec (m : ℕ) (ω : Ω) :
    SolvesRecord (D.record m ω) (selectVoltage (D.record m ω)) := by
  have h : ∃ v, SolvesRecord (D.record m ω) v := by
    obtain ⟨v, hn, hb, hz, hp⟩ := D.exists_wired_voltage ω m
    exact ⟨v, hn, hb, hz, fun x => (D.record_flux m ω v x).trans (hp _ (Finset.mem_range.mpr x.isLt))⟩
  simpa only [selectVoltage, dite_eq_left h] using h.choose_spec

theorem Observable.measurable_record {D : RecurrenceRayData Ω} {mΩ mD : MeasurableSpace Ω}
    (H : D.Observable mΩ mD) (m : ℕ) : Measurable[mD] (D.record m) := by
  apply H.root.prodMk
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_lookup (f := fun (s : Finset ℕ) ω => s.image (fun e => (e, D.otherEnd ω i.val e)))
    (H.boundary {i.val})
  intro s
  apply measurable_image_labels s
  intro e
  have he : Measurable[mD] (fun ω => D.otherEnd ω i.val e) :=
    (measurable_of_countable (fun p : ℕ × ℕ => if p.1 = i.val then p.2 else p.1)).comp
      ((H.tail e).prodMk (H.head e))
  exact measurable_const.prodMk he

/-- A measurable choice of all wired voltages. Selection takes place on
countably many finite records, even when the full observation space is uncountable. -/
def wiredExhaustion_of_observable {mΩ mD : MeasurableSpace Ω} (hm : mD ≤ mΩ)
    (H : D.Observable mΩ mD) : D.WiredExhaustion mΩ mD := by
  let v (m : ℕ) (ω : Ω) := selectVoltage (D.record m ω)
  have hv (m x : ℕ) : Measurable[mD] (fun ω => v m ω x) :=
    (measurable_of_countable (fun R : WiredRecord m => selectVoltage R x)).comp (H.measurable_record m)
  have hdrop (m : ℕ) (A : Finset ℕ) (e : ℕ) :
      Measurable[mD] (fun ω => D.outwardDrop ω (v m ω) A e) := by
    have ht := measurable_lookup (H.tail e) (hv m)
    have hh := measurable_lookup (H.head e) (hv m)
    exact (ht.sub hh).piecewise ((H.tail e) A.measurableSet) (hh.sub ht)
  have hflux (m : ℕ) (A : Finset ℕ) :
      Measurable[mD] (fun ω => D.outwardFlux ω (v m ω) A) :=
    measurable_lookup (f := fun (s : Finset ℕ) ω => ∑ e ∈ s, D.outwardDrop ω (v m ω) A e)
      (H.boundary A) (fun s => s.measurable_fun_sum fun e _ => hdrop m A e)
  refine {
    voltage := v
    nonneg := fun m ω => (D.selectVoltage_spec m ω).1
    bounded := fun m ω => (D.selectVoltage_spec m ω).2.1
    zero_off := fun m ω => (D.selectVoltage_spec m ω).2.2.1
    poisson := fun m ω x hx => (D.record_flux m ω (v m ω) ⟨x, Finset.mem_range.mp hx⟩).symm.trans
      ((D.selectVoltage_spec m ω).2.2.2 _)
    measurable_root := fun m => measurable_lookup H.root (hv m)
    measurable_drop := hdrop
    measurable_weightedFlux := ?_ }
  intro m
  apply measurable_countable_sum (m := mΩ)
  intro n
  apply measurable_lookup (f := fun (A : Finset ℕ) ω =>
    ((D.boundary ω A).card : ℝ≥0∞)⁻¹ * ENNReal.ofReal (D.outwardFlux ω (v m ω) A)) (H.side n)
  intro A
  have hcount := (measurable_of_countable
    (fun s : Finset ℕ => (s.card : ℝ≥0∞)⁻¹)).comp (H.boundary A)
  exact (hcount.mul (hflux m A).ennreal_ofReal).mono hm le_rfl

/-- Lemma 5.7 for any observed locally finite labelled unit multigraph
and the supplied free-ray cut data satisfying Proposition 5.6. -/
theorem resistance_formula_of_observable {mΩ mD : MeasurableSpace Ω}
    (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ] (hm : mD ≤ mΩ)
    (H : D.Observable mΩ mD) (hExchange : D.UniformExchange μ mD) :
    D.resistance =ᵐ[μ] condLExp mD μ D.reciprocalSum :=
  D.resistance_formula μ mD hm (D.wiredExhaustion_of_observable hm H) hExchange

end BRW.RecurrenceRayData
