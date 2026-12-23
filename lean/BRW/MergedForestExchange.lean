module

public import BRW.MergedFiniteResistance

@[expose] public section

/-! Sections 1.3 and 2.2. Full tree mass at each path edge gives a
join probability proportional to conductance and counts each separating
forest once after reciprocal cut weighting. -/

noncomputable section
open Finset
open scoped Classical ENNReal

namespace BRW.Merged.Network
open Simplified.Segment
variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E)

def joinMass (F : Finset E) (o : V) (e : E) :=
  if G.Across F o e then G.mass (insert e F) else 0

theorem join_mass (F : Finset E) (o : V) (e : E) :
    G.joinMass F o e = (if G.Across F o e then G.c e else 0) * G.mass F := by
  by_cases he : G.Across F o e
  · simp [joinMass,he,mass,prod_insert he.notMem]
  · simp [joinMass,he]

theorem total_cross (F : Finset E) (o : V) :
    (∑ e, if G.Across F o e then G.c e else 0) = G.kappa (G.side F o) := by
  unfold kappa
  rw [sum_subset (subset_univ (G.edgesAt (G.side F o))) (f := fun e ↦
    if cutSign G.ends (G.side F o) e = 0 then 0 else G.c e)
      (fun _ _ he ↦ ite_eq_left (G.sign_zero he))]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [← G.side_sign]
  split_ifs <;> simp_all

theorem forest_exchange (F : Finset E) (o : V) (e : E) (he : G.Across F o e) :
    G.joinMass F o e / (∑ f, G.joinMass F o f) = G.c e / G.kappa (G.side F o) := by
  simp_rw [join_mass]
  rw [ite_eq_left he,← sum_mul,total_cross,mul_div_mul_right _ _ (G.mass_pos F).ne']

theorem forest_cut_pos (hc : G.Connected) (o z : V) {F : Finset E}
    (hF : F ∈ G.forests o z) : 0 < G.kappa (G.side F o) := by
  have he : ∃ e, G.Across F o e := by
    by_contra! hn
    have h (x y : V) (ha : G.Adj x y) : G.Same F o x ↔ G.Same F o y := by
      obtain ⟨e,he|he⟩ := (G.adj_iff _ _).mp ha
      · have ht : G.Same F o (G.ends e).1 ↔ G.Same F o (G.ends e).2 := not_not.mp (hn e)
        rwa [he] at ht
      · have ht : G.Same F o (G.ends e).1 ↔ G.Same F o (G.ends e).2 := not_not.mp (hn e)
        rw [he] at ht
        exact ht.symm
    apply (mem_forests.mp hF).2.1
    have hr := hc o z
    clear hF
    induction hr with
    | refl => exact Same.refl _
    | tail _ ha ih => exact (h _ _ ha).mp ih
  obtain ⟨e,he⟩ := he
  rw [← total_cross]
  exact sum_pos' (fun f _ ↦ by split <;> first | exact le_rfl | exact (G.pos f).le)
    ⟨e,mem_univ _,by rw [ite_eq_left he]; exact G.pos e⟩

def treeCost (o z : V) (T : Finset E) : ℝ :=
  ∑ e, if G.PathEdge T o z e then (G.kappa (G.side (T.erase e) o))⁻¹ else 0

theorem mean_tree_cost (hc : G.Connected) (o z : V) :
    (∑ T ∈ G.trees, G.mass T * G.treeCost o z T) / G.treeTotal = G.forestRatio o z := by
  unfold treeCost forestRatio
  congr 1
  simp_rw [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp_rw [G.rejoin_sum o z _ (fun F ↦ (G.kappa (G.side F o))⁻¹)]
  rw [sum_comm]
  apply sum_congr rfl
  intro F hF
  have he (e : E) :
      (if G.Across F o e then G.c e * G.mass F * (G.kappa (G.side F o))⁻¹ else 0) =
      (if G.Across F o e then G.c e else 0) * G.mass F * (G.kappa (G.side F o))⁻¹ := by
    split <;> simp
  simp_rw [he]
  rw [← sum_mul,← sum_mul,G.total_cross,mul_right_comm,
    mul_inv_cancel₀ (G.forest_cut_pos hc o z hF).ne',one_mul]

theorem resistance_eq_mean_cost (hc : G.Connected) (o z : V) :
    G.finiteResistance o z =
      ENNReal.ofReal ((∑ T ∈ G.trees, G.mass T * G.treeCost o z T) / G.treeTotal) := by
  rw [G.kirchhoff o z hc, G.mean_tree_cost hc o z]

end BRW.Merged.Network
