module

public import BRW.MergedNamedEdges

@[expose] public section

/-! Single-cut currents in named coordinates. Both the current on a given
edge and its flux through a set are differences of two positive masses. -/

noncomputable section
open LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer Simplified.Segment

variable {d : ℕ} [NeZero d]

def weightOf (U : Set (Directed d)) (e : Directed d) : ℝ≥0∞ :=
  if e ∈ U then 1 else 0

def realWeight (U : Set (Directed d)) (e : Directed d) : ℝ :=
  if e ∈ U then 1 else 0

def uniformMass (D : MarkedObservation d) (B : Set Name) (U : Set (Directed d)) : ℝ≥0∞ :=
  ((namedBoundary D B).ncard : ℝ≥0∞)⁻¹ *
    ∑' e : namedBoundary D B, weightOf U e.val

variable (hd : 2 ≤ d) (Z : MarkedInput d) (hl : LocFin Z.1)

theorem mass_on_crossing (hn : Function.Injective Z.2.1) (A : Finset (Colon Z.1))
    (U : Set (Directed d)) :
    uniformMass (sampledObservation hd Z) (namedSide Z A) U =
      ((crossing Z hl A).card : ℝ≥0∞)⁻¹ * ∑ e ∈ crossing Z hl A, weightOf U (outward Z A e) := by
  rw [uniformMass,namedBoundary_card hd Z hl hn,namedBoundary_eq hd Z hl hn,
    Finset.tsum_subtype' _ (weightOf U),sum_image (outward_injective Z hn A).injOn]

include hl in
theorem mass_finite (hn : Function.Injective Z.2.1) (A : Finset (Colon Z.1))
    (U : Set (Directed d)) :
    uniformMass (sampledObservation hd Z) (namedSide Z A) U ≠ ⊤ := by
  rw [mass_on_crossing hd Z hl hn]
  by_cases h : crossing Z hl A = ∅
  · simp [h]
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)))
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ by unfold weightOf; split <;> simp)

theorem mass_real (hn : Function.Injective Z.2.1) (A : Finset (Colon Z.1))
    (U : Set (Directed d)) :
    (uniformMass (sampledObservation hd Z) (namedSide Z A) U).toReal =
      ((gammaNet Z.1 hl).kappa A)⁻¹ * ∑ e ∈ crossing Z hl A, realWeight U (outward Z A e) := by
  rw [mass_on_crossing hd Z hl hn,gamma_kappa,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_sum (fun e _ ↦ by unfold weightOf; split <;> simp)]
  exact congrArg (_ * ·) (sum_congr rfl fun e _ ↦ by simp [weightOf,realWeight,apply_ite ENNReal.toReal])

def headIn (A : Set Name) : Set (Directed d) := {q | q.2.1 ∈ A}
def tailIn (A : Set Name) : Set (Directed d) := {q | q.1 ∈ A}

theorem flux_cut_eq (hn : Function.Injective Z.2.1) (A B : Finset (Colon Z.1)) :
    let G := gammaNet Z.1 hl
    let M := uniformMass (sampledObservation hd Z) (namedSide Z A)
    G.flux B (G.cutCurrent A) =
      (M (tailIn (namedSide Z B))).toReal - (M (headIn (namedSide Z B))).toReal := by
  intro G M
  let f := fun e ↦ G.cutCurrent A e * cutSign G.ends B e
  have eq : G.flux B (G.cutCurrent A) = ∑ e ∈ crossing Z hl A, f e := by
    calc
      _ = ∑ e ∈ G.edgesAt B ∪ crossing Z hl A, f e := by
        apply sum_subset (subset_union_left)
        intro e _ he
        simp [G.sign_zero he]
      _ = _ := by
        symm
        apply sum_subset subset_union_right
        intro e _ he
        have hz : cutSign G.ends A e = 0 := by
          by_contra h
          exact he (mem_filter.mpr ⟨by by_contra h'; exact h (G.sign_zero h'),h⟩)
        simp [f,Network.cutCurrent,hz]
  unfold M
  rw [eq,mass_real hd Z hl hn,mass_real hd Z hl hn,← mul_sub,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro e he
  have hc : G.c e = 1 := rfl
  have he' : G.ends e = e.val.1 := rfl
  unfold f Network.cutCurrent
  rw [hc,one_div]
  rcases (mem_crossing Z hl A e).mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    simp only [outward,ha,hb,↓reduceIte,realWeight,headIn,tailIn,Set.mem_ofPred_eq,
      positiveBond,negativeBond,namedSide_mem Z hn,cutSign,he'] <;> ring

theorem cutCurrent_eq (hn : Function.Injective Z.2.1) (A : Finset (Colon Z.1))
    (e : GammaEdge Z.1) :
    let M := uniformMass (sampledObservation hd Z) (namedSide Z A)
    (gammaNet Z.1 hl).cutCurrent A e =
      (M {positiveBond Z e}).toReal - (M {negativeBond Z e}).toReal := by
  dsimp only
  rw [mass_real hd Z hl hn,mass_real hd Z hl hn]
  have hp (f : GammaEdge Z.1) : realWeight {positiveBond Z e} (outward Z A f) =
      if f = e then (if e.val.1.1 ∈ A then (1:ℝ) else 0) else 0 := by
    by_cases h : f = e
    · subst f
      by_cases he : e.val.1.1 ∈ A <;>
        simp [realWeight,outward,he,(positive_ne_negative Z e e).symm]
    · by_cases hf : f.val.1.1 ∈ A <;>
        simp [realWeight,outward,hf,h,(positive_injective Z hn).ne h,(positive_ne_negative Z e f).symm]
  have hm (f : GammaEdge Z.1) : realWeight {negativeBond Z e} (outward Z A f) =
      if f = e then (if e.val.1.1 ∈ A then (0:ℝ) else 1) else 0 := by
    by_cases h : f = e
    · subst f
      by_cases he : e.val.1.1 ∈ A <;>
        simp [realWeight,outward,he,positive_ne_negative Z]
    · by_cases hf : f.val.1.1 ∈ A <;>
        simp [realWeight,outward,hf,h,(negative_injective Z hn).ne h,positive_ne_negative Z]
  have hc : (gammaNet Z.1 hl).c e = 1 := rfl
  have he' : (gammaNet Z.1 hl).ends e = e.val.1 := rfl
  rw [Network.cutCurrent,hc,one_div,cutSign,he']
  by_cases h : e.val.1.1 ∈ A <;> by_cases g : e.val.1.2 ∈ A <;>
    simp [hp,hm,mem_crossing,h,g]

end BRW.Merged
