module

public import BRW.MergedAxisWalk
public import BRW.MergedTrace

@[expose] public section

/-! Concatenate the five blocks, reverse only as a whole, and
check every intermediate step against the actual trace. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Merged.Route
open Simplified Five

variable (u v : Site 5)

def lengthTo (k : ℕ) := ∑ j : Fin 5, if j.val < k then (axisBonds u v j).card else 0

theorem partial_walk (k : ℕ) (hk : k ≤ 5) : Block u (routeCorner u v k) (lengthTo u v k)
    (fun z j ↦ if j.val < k then routedCrossing u v z j else 0) := by
  induction k with
  | zero =>
    have he : routeCorner u v 0 = u := by ext; simp [routeCorner]
    simpa [lengthTo,he,show (fun (_ : Site 5) (_ : Fin 5) ↦ (0:ℝ)) = (0 : Field)
      from rfl] using stay u
  | succ k ih =>
    let i : Fin 5 := ⟨k,hk⟩
    have he : lengthTo u v (k+1) = lengthTo u v k + (axisBonds u v i).card := by
      have hh (j : Fin 5) :
          (if j.val < k+1 then (axisBonds u v j).card else 0) =
          (if j.val < k then (axisBonds u v j).card else 0) +
          (if j = i then (axisBonds u v j).card else 0) := by
        have : i.val = k := rfl
        split_ifs <;> omega
      simp only [lengthTo,hh,sum_add_distrib]
      simp
    rw [he]
    refine (ih (by omega)).append (one_axis u v i) ?_ ?_ ?_
    · intro z j hz
      split_ifs at * <;> first | assumption | contradiction | omega
    · intro z j hz
      unfold component at hz
      have : i.val = k := rfl
      split_ifs at * <;> first | assumption | contradiction | omega
    · intro z j
      unfold component
      have : i.val = k := rfl
      split_ifs <;> first | omega | simp

theorem walk : Block u v (routeLength u v) (routedCrossing u v) := by
  have he : routeCorner u v 5 = v := by
    funext j
    simp [routeCorner,j.isLt]
  simpa only [lengthTo,show ∀ i : Fin 5, i.val < 5 from fun i ↦ i.isLt,
    ite_true,he,routeLength] using partial_walk u v 5 le_rfl

theorem length_swap : routeLength u v = routeLength v u := by
  simp only [routeLength,axis_card,max_comm (u _) (v _),min_comm (u _) (v _)]

variable [shiftPower : ShiftExponent]
variable (D : Observations 5) (Z : Fin 5 → ℝ)

theorem replacement : Block (shiftedSite D Z u) (shiftedSite D Z v)
    (routeLength (shiftedSite D Z u) (shiftedSite D Z v)) (displacedStep D Z u v) := by
  by_cases h : u = (bondEnds s(u,v)).1
  · have he : displacedStep D Z u v = routedCrossing (shiftedSite D Z u) (shiftedSite D Z v) :=
      funext fun _ ↦ funext fun _ ↦ ite_eq_left h
    rw [he]
    exact walk _ _
  · have he : displacedStep D Z u v = -routedCrossing (shiftedSite D Z v) (shiftedSite D Z u) :=
      funext fun _ ↦ funext fun _ ↦ ite_eq_right h
    rw [length_swap,he]
    exact (walk _ _).reverse

theorem replacement_bound (hZ : ∀ i, Z i ∈ Set.Ico 0 1) (h : (lattice 5).Adj u v) :
    routeLength (shiftedSite D Z u) (shiftedSite D Z v) ≤ 6 := by
  rcases forward_or_reverse h with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact route_length _ hZ _ _
  · rw [length_swap]; exact route_length _ hZ _ _

theorem every_step (ω : SpatialSample 5) (X : Draw ω)
    (hZ : ∀ i, Z i ∈ Set.Ico 0 1) (h : presentBond 0 ω u v)
    {a b : Site 5} (hab : Uses (displacedStep (observed ω X) Z u v) a b) :
    presentBond 0 ω a b := by
  obtain ⟨z,i,hz,he⟩ := hab
  have hx : presentBond 0 ω z (z + unit i) :=
    Classical.byContradiction fun hn ↦ hz (displacedStep_zero_of_missing ω X hZ h hn)
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hx
  · exact hx.symm

end BRW.Merged.Route
