module

public import BRW.MergedNetwork

@[expose] public section

/-! A path need not be self-avoiding. Its signed edge counts are finite
because both ends of each labelled edge form a finite set. -/

noncomputable section
open Finset Filter
open scoped Classical

namespace BRW.Merged.Network
open Simplified.Segment
variable {V E : Type*} {G : Network V E} {o : V}

structure Path (G : Network V E) (o : V) where
  vertex : ℕ → V
  edge : ℕ → E
  forward : ℕ → Bool
  start : vertex 0 = o
  joins : ∀ n, G.ends (edge n) =
    if forward n then (vertex n, vertex (n+1)) else (vertex (n+1),vertex n)
  escapes : ∀ A : Finset V, ∀ᶠ n in atTop, vertex n ∉ A

namespace Path
variable (r : G.Path o)

def step (n : ℕ) (e : E) : ℝ :=
  if r.edge n = e then (if r.forward n then 1 else -1) else 0

def crossings (e : E) := ∑' n, r.step n e

theorem eventual_zero (e : E) : ∀ᶠ n in atTop, r.step n e = 0 := by
  filter_upwards [r.escapes {(G.ends e).1, (G.ends e).2}] with n hn
  have h : r.edge n ≠ e := by
    rintro rfl
    rw [r.joins n] at hn
    split at hn <;> simp at hn
  exact ite_eq_right h

private theorem step_flux (A : Finset V) (n : ℕ) :
    G.flux A (r.step n) =
      (if r.vertex n ∈ A then 1 else 0) - (if r.vertex (n+1) ∈ A then 1 else 0) := by
  have he : r.step n (r.edge n) * cutSign G.ends A (r.edge n) =
      (if r.vertex n ∈ A then 1 else 0) - (if r.vertex (n+1) ∈ A then 1 else 0) := by
    rw [step, ite_eq_left rfl, cutSign, r.joins n]
    cases h : r.forward n <;> simp
  rw [flux, sum_eq_single (r.edge n)]
  · exact he
  · intro e _ h
    simp [step,Ne.symm h]
  · intro h
    simp [G.sign_zero h]

theorem unit : G.UnitFlow o r.crossings := by
  apply (G.unitFlow_iff_flux _ _).mpr
  intro A
  have hall : ∀ᶠ n in atTop, ∀ e ∈ G.edgesAt A, r.step n e = 0 :=
    (eventually_all_finset _).mpr (fun e _ ↦ r.eventual_zero e)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hall.and (r.escapes A))
  have he (e : E) (he : e ∈ G.edgesAt A) :
      r.crossings e = ∑ n ∈ range N, r.step n e :=
    tsum_eq_sum fun n hn ↦ (hN n (le_of_not_gt (mt mem_range.mpr hn))).1 e he
  calc
    _ = ∑ n ∈ range N, G.flux A (r.step n) := by
      unfold flux
      rw [sum_comm (s := range N)]
      exact sum_congr rfl fun e h ↦ by rw [he e h, sum_mul]
    _ = _ := by
      simp_rw [r.step_flux]
      rw [sum_range_sub' (fun n ↦ if r.vertex n ∈ A then (1 : ℝ) else 0)]
      simp [r.start,(hN N le_rfl).2]

end Path
end BRW.Merged.Network
