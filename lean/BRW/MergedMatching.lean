module

public import BRW.TreeCompletion
public import BRW.CompletionReweight

@[expose] public section

/-! Dec23 (4.2) and (4.3) on an arbitrary spatial genealogy. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Star

open Shearer in
theorem added_probability {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (t : Finset (α × β)) (e : α × β) (ht : IsMatching t)
    (hte : IsMatching (insert e t)) (he : e ∉ t) (hN : 2 ≤ Shearer.terminalCount α β) :
    conditionedLaw t {s | e ∈ s} = (4 * (Shearer.terminalCount α β : ℝ≥0∞))⁻¹ := by
  let _ := conditionedLaw_probability (insert e t) hte
  have h := measure_univ (μ := conditionedLaw (insert e t))
  rw [conditionedLaw_adjoin t e ht hte he hN,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at h
  let n := Shearer.terminalCount α β
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hN
  have h0 : 4 * (n : ℝ≥0∞) ≠ 0 := by positivity
  have htop : 4 * (n : ℝ≥0∞) ≠ ⊤ := by finiteness
  have heq := congrArg (fun x ↦ (4 * (n : ℝ≥0∞))⁻¹ * x) h
  change (4 * (n : ℝ≥0∞))⁻¹ * (4 * n * _) = _ at heq
  rwa [← mul_assoc,ENNReal.inv_mul_cancel h0 htop,one_mul,mul_one] at heq

variable {d : ℕ} (T : Set (List ℕ)) (S : List ℕ → Site d)
  (hf : ∀ b, (bondTerminals T S b).Finite)

theorem count_bound (x y : Site d) (hx : localTime T S x ≠ ∞) (hy : localTime T S y ≠ ∞)
    (hb : (bondTerminals T S s(x,y)).Finite) :
    (bondTerminalNumber T S s(x,y) : ℝ) ≤
      2 * ((localTime T S x).toReal + (localTime T S y).toReal) := by
  have h : (bondTerminalNumber T S s(x,y) : ℝ≥0∞) ≤
      2 * (localTime T S x + localTime T S y) := by
    have he : (bondTerminalNumber T S s(x,y) : ℝ≥0∞) =
        ((bondTerminals T S s(x,y)).encard : ℝ≥0∞) := by
      rw [← hb.cast_ncard_eq]
      simp [bondTerminalNumber]
    rw [he,encard_bondTerminals]
    exact terminalCount_le _ _ _ _
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_add hx hy,ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hx,hy⟩)) h

theorem projected_mass (hr : [] ∈ T) (hfin : ∀ x, localTime T S x ≠ ∞) :
    ∀ᵐ z ∂treeRandomization T S hf, ∀ x y,
      let b := s(x,y)
      let D := observeDraw S hr z.1 z.2
      let N := (D.terminalsOn b).ncard
      (∑ e ∈ observedEdgesOn S z.1 z.2 b, D.conductance e) ≤ 2 * N^2 ∧
      2 * (N : ℝ)^2 ≤ 16 * ((localTime T S x).toReal^2 + (localTime T S y).toReal^2) := by
  filter_upwards [treeRandomization_good T S hf,treeRandomization_mass_le T S hf hr]
    with z hz hm x y
  dsimp only
  have he : ((observeDraw S hr z.1 z.2).terminalsOn s(x,y)).ncard =
      bondTerminalNumber T S s(x,y) :=
    observed_terminal_count S hr z.1 hz.1 (drawPairs z.2) _
  rw [he]
  refine ⟨hm _,?_⟩
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (count_bound T S x y (hfin x) (hfin y) (hf _)) 2
  nlinarith only [h,sq_nonneg ((localTime T S x).toReal - (localTime T S y).toReal)]

theorem observed_trace {y : Site d} {δ : StepField d} (hr : [] ∈ T)
    (f : TreeNames T) (M : BondDraw T (position y δ)) (x z : Site d) :
    (ambientTrace T (position y δ)).Adj x z ↔
      ((observeDraw (position y δ) hr f M).terminalsOn s(x,z)).Nonempty := by
  rw [ambientTrace_adj_iff]
  constructor
  · rintro ⟨w,hw⟩
    let t := parentTerminal (T := T) (w := w) ⟨hw.1,hw.2.1,hw.2.2.1⟩
    refine ⟨namedTerminal (position y δ) f t,⟨t,rfl⟩,?_⟩
    rw [namedTerminal_bond]
    change s(position y δ w.dropLast,position y δ w) = s(x,z)
    exact Sym2.eq_iff.mpr hw.2.2.2
  · rintro ⟨u,⟨t,rfl⟩,ht⟩
    rw [namedTerminal_bond] at ht
    exact ⟨t.val.1,t.property.1.1,t.property.1.2.1,t.property.1.2.2,Sym2.eq_iff.mp ht⟩

end BRW.Merged.Star
