module

public import BRW.SimplifiedSegmentTheorem

@[expose] public section

/-! Dec23 §§1–2 and 5. Edges have labels, so parallel edges remain separate.
One real number per label specifies the antisymmetric current in a reference
orientation. No summability of a competing current is required. -/

noncomputable section
open Finset
open scoped ENNReal Classical

namespace BRW.Merged
open Simplified.Segment

/-- Local finiteness is encoded by the exact list of incident edge labels.
Connectivity will only be needed to ensure positive total conductance at
each vertex. The identities below also apply to disconnected graphs. -/
structure Network (V E : Type*) where
  ends : E → V × V
  inc : V → Finset E
  mem_inc : ∀ v e, e ∈ inc v ↔ (ends e).1 = v ∨ (ends e).2 = v
  c : E → ℝ
  pos : ∀ e, 0 < c e

namespace Network
variable {V E : Type*} (G : Network V E)

def div (J : E → ℝ) (x : V) : ℝ := vertexDivergence G.ends G.inc J x

def UnitFlow (o : V) (J : E → ℝ) : Prop :=
  ∀ x, G.div J x = if x = o then 1 else 0

def energy (J : E → ℝ) : ℝ≥0∞ := ∑' e, ENNReal.ofReal (J e ^ 2 / G.c e)

def resistance (o : V) : ℝ≥0∞ := ⨅ J : E → ℝ, ⨅ _ : G.UnitFlow o J, G.energy J

def edgesAt (A : Finset V) := A.biUnion G.inc

theorem mem_edgesAt (A : Finset V) (e : E) :
    e ∈ G.edgesAt A ↔ (G.ends e).1 ∈ A ∨ (G.ends e).2 ∈ A := by
  simp [edgesAt, G.mem_inc, and_or_left, exists_or]

theorem sign_zero {A : Finset V} {e : E} (he : e ∉ G.edgesAt A) :
    cutSign G.ends A e = 0 := by
  rw [G.mem_edgesAt, not_or] at he
  simp [cutSign, he]

def flux (A : Finset V) (J : E → ℝ) : ℝ :=
  ∑ e ∈ G.edgesAt A, J e * cutSign G.ends A e

theorem flux_eq (A : Finset V) (J : E → ℝ) :
    G.flux A J = ∑ x ∈ A, G.div J x := by
  let W : CodeWindow V E := ⟨{A}, G.edgesAt A, G.ends, G.c, fun e _ ↦ G.pos e⟩
  exact flux_eq_sum_divergence W A A G.inc (Subset.refl A) rfl
    (fun v _ e _ h ↦ (G.mem_inc v e).mpr h) J

/-- Equation (1.1) in both directions, including the empty set. -/
theorem unitFlow_iff_flux (o : V) (J : E → ℝ) :
    G.UnitFlow o J ↔ ∀ A, G.flux A J = if o ∈ A then 1 else 0 := by
  constructor
  · intro h A
    rw [G.flux_eq]
    unfold UnitFlow at h
    simp [h]
  · intro h x
    simpa [G.flux_eq, eq_comm] using h {x}

theorem local_le_energy (J : E → ℝ) (S : Finset E) :
    ENNReal.ofReal (∑ e ∈ S, J e ^ 2 / G.c e) ≤ G.energy J := by
  rw [ENNReal.ofReal_sum_of_nonneg fun e _ ↦ div_nonneg (sq_nonneg _) (G.pos e).le]
  exact ENNReal.sum_le_tsum S

theorem energy_eq (J : E → ℝ) (S : Finset E) (h : ∀ e ∉ S, J e = 0) :
    G.energy J = ENNReal.ofReal (∑ e ∈ S, J e ^ 2 / G.c e) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun e _ ↦ div_nonneg (sq_nonneg _) (G.pos e).le]
  exact tsum_eq_sum (fun e he ↦ by simp [h e he])

/-- Total boundary conductance. Interior edges have sign zero. -/
def kappa (A : Finset V) : ℝ :=
  ∑ e ∈ G.edgesAt A, if cutSign G.ends A e = 0 then 0 else G.c e

theorem kappa_nonneg (A : Finset V) : 0 ≤ G.kappa A :=
  sum_nonneg fun e _ ↦ by split_ifs <;> first | exact le_rfl | exact (G.pos e).le

def cutCurrent (A : Finset V) (e : E) : ℝ :=
  (G.c e / G.kappa A) * cutSign G.ends A e

def combination (S : Finset (Finset V)) (a : Finset V → ℝ) (e : E) : ℝ :=
  ∑ A ∈ S, a A * G.cutCurrent A e

theorem combination_zero (S : Finset (Finset V)) (a : Finset V → ℝ) (e : E)
    (he : e ∉ S.biUnion G.edgesAt) : G.combination S a e = 0 := by
  apply sum_eq_zero
  intro A hA
  have h : e ∉ G.edgesAt A := fun hm ↦ he (mem_biUnion.mpr ⟨A,hA,hm⟩)
  simp [cutCurrent, G.sign_zero h]

/-- Equation (5.3). The support of the first current is finite, even when
the other current has infinite energy. -/
theorem pairing (S : Finset (Finset V)) (a : Finset V → ℝ) (K : E → ℝ) :
    (∑' e, G.combination S a e * K e / G.c e) =
      ∑ A ∈ S, a A / G.kappa A * G.flux A K := by
  rw [tsum_eq_sum (s := S.biUnion G.edgesAt) (fun e he ↦ by simp [G.combination_zero S a e he])]
  simp only [combination, cutCurrent, sum_mul, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  unfold flux
  rw [mul_sum]
  have hsub : G.edgesAt A ⊆ S.biUnion G.edgesAt := fun e he ↦ mem_biUnion.mpr ⟨A,hA,he⟩
  rw [← sum_subset hsub (f := fun e ↦ a A * (G.c e / G.kappa A * cutSign G.ends A e) *
    K e / G.c e) (fun e _ he ↦ by simp [G.sign_zero he])]
  apply sum_congr rfl
  intro e _
  rw [div_eq_mul_inv (G.c e), div_eq_mul_inv (a A), div_eq_mul_inv]
  have hc := (G.pos e).ne'
  field_simp

theorem energy_combination (S : Finset (Finset V)) (a : Finset V → ℝ)
    (ha : ∀ A ∈ S, 0 ≤ a A)
    (hflux : ∀ A ∈ S, G.flux A (G.combination S a) ≤ 1) :
    (∑ e ∈ S.biUnion G.edgesAt, G.combination S a e ^ 2 / G.c e) ≤
      ∑ A ∈ S, a A / G.kappa A := by
  have hp := G.pairing S a (G.combination S a)
  rw [tsum_eq_sum (s := S.biUnion G.edgesAt)
    (fun e he ↦ by simp [G.combination_zero S a e he])] at hp
  simp only [pow_two]
  rw [hp]
  exact sum_le_sum fun A hA ↦
    mul_le_of_le_one_right (div_nonneg (ha A hA) (G.kappa_nonneg A)) (hflux A hA)

/-- Lemma 5.1. There is no random tree or conditional probability assumption
on the nonnegative coefficients. In particular the upper bound on the
combination holds even if no finite-energy unit flow exists. -/
theorem segment (o : V) (S : Finset (Finset V)) (a : Finset V → ℝ)
    (ho : ∀ A ∈ S, o ∈ A) (ha : ∀ A ∈ S, 0 ≤ a A)
    (hflux : ∀ A ∈ S, G.flux A (G.combination S a) ≤ 1) :
    G.energy (G.combination S a) ≤ ENNReal.ofReal (∑ A ∈ S, a A / G.kappa A) ∧
    ∀ K, G.UnitFlow o K → ENNReal.ofReal (∑ A ∈ S, a A / G.kappa A) ≤ G.energy K := by
  have hj := G.energy_combination S a ha hflux
  refine ⟨(G.energy_eq _ _ (G.combination_zero S a)).trans_le
    (ENNReal.ofReal_le_ofReal hj), ?_⟩
  intro K hK
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (G.local_le_energy K (S.biUnion G.edgesAt))
  let J := G.combination S a
  have hp := G.pairing S a K
  rw [tsum_eq_sum (s := S.biUnion G.edgesAt)
    (fun e he ↦ by simp [G.combination_zero S a e he]),
    sum_congr rfl (fun A hA ↦ show a A / G.kappa A * G.flux A K = a A / G.kappa A by
      rw [(G.unitFlow_iff_flux _ _).mp hK, ite_eq_left (ho A hA), mul_one])] at hp
  have hs : 2 * (∑ e ∈ S.biUnion G.edgesAt, J e * K e / G.c e) ≤
      (∑ e ∈ S.biUnion G.edgesAt, J e ^ 2 / G.c e) +
      ∑ e ∈ S.biUnion G.edgesAt, K e ^ 2 / G.c e := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (J e - K e)]) (G.pos e).le
  unfold J at hs
  linarith

end Network
end BRW.Merged
