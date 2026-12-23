module

public import BRW.SimplifiedTreeWindow

@[expose] public section

/-! Signed flux read directly from the variable cut-edge record of
Lemma 3.1. A target cut need only be uncrossed by the fixed steps of the
realized ray. The signs retain distinct labels for parallel edges. -/

noncomputable section
open Finset
open scoped Classical

namespace BRW.Simplified.Segment
variable {V E : Type*}

/-- The outward sign of an oriented edge across a finite vertex set. -/
def cutSign (ends : E → V × V) (A : Finset V) (e : E) : ℝ :=
  (if (ends e).1 ∈ A then 1 else 0) - (if (ends e).2 ∈ A then 1 else 0)

/-- Net signed flux across A of the retained edges in one code. -/
def codeFlux (ends : E → V × V) (c : Finset (Finset V × E)) (A : Finset V) : ℝ :=
  ∑ q ∈ c, cutSign ends q.1 q.2 * cutSign ends A q.2

/-- The flux of a localized ray code across each fixed-edge-safe cut is at most one.
Adding the intervening fixed steps telescopes to the difference of two endpoint indicators. -/
theorem rayCode_flux_le_one (ends : E → V × V) (v : ℕ → V) (edge : ℕ → E)
    (hv : Function.Injective v) (he : Function.Injective edge) (B : Finset V) (inc : V → Finset E)
    (mark : ℕ → Option (Finset V)) (score : Finset V → ℝ) (s t : ℝ) (A : Finset V)
    (joins : ∀ n, ends (edge n) = (v n,v (n+1)) ∨ ends (edge n) = (v (n+1),v n))
    (leaves : ∀ n C, mark n = some C → v n ∈ C ∧ v (n+1) ∉ C)
    (fixedStep : ∀ n, mark n = none → (v n ∈ A ↔ v (n+1) ∈ A))
    (nested : ∀ m n C D, m ≤ n → mark m = some C → mark n = some D → C ⊆ D)
    (monoScore : ∀ C D, C ⊆ D → score C ≤ score D)
    (bound : ∀ n C, mark n = some C → score C ≤ t → C ⊆ B)
    (incident : ∀ n C, mark n = some C → s < score C → score C ≤ t → ∃ w ∈ B, edge n ∈ inc w) :
    codeFlux ends (rayCode B inc mark edge score s t) A ≤ 1 := by
  let W : Window V (Finset V) E := ⟨ends,fun C ↦ C,fun _ ↦ 1,fun _ ↦ zero_lt_one⟩
  obtain ⟨hfin,hmid⟩ := retained_window W v hv mark score s t
    (fun n C h ↦ (leaves n C h).1) nested monoScore B bound
  let I := hfin.toFinset
  have hI (n) : n ∈ I ↔ n ∈ retained mark score s t := hfin.mem_toFinset
  let f (C : Finset V) (e : E) := cutSign ends C e * cutSign ends A e
  let g (n : ℕ) := if n ∈ retained mark score s t then (mark n).elim 0 (fun C ↦ f C (edge n)) else 0
  let h (n : ℕ) : ℝ := if v n ∈ A then 1 else 0
  have htest : codeFlux ends (rayCode B inc mark edge score s t) A = ∑' n, g n :=
    rayCode_test B inc mark edge he score s t (fun n C hm hs ht ↦ ⟨bound n C hm ht,incident n C hm hs ht⟩) f
  rw [htest]
  by_cases hn : I.Nonempty
  · let l := I.min' hn
    let u := I.max' hn
    have hl : l ∈ I := min'_mem _ _
    have hu : u ∈ I := max'_mem _ _
    have hlu : l ≤ u := min'_le _ _ hu
    have hz (n : ℕ) (hn : n ∉ Ico l (u+1)) : g n = 0 :=
      ite_eq_right fun h ↦ hn (mem_Ico.mpr ⟨min'_le _ _ ((hI n).mpr h),Nat.lt_succ_of_le (le_max' _ _ ((hI n).mpr h))⟩)
    have hstep (n : ℕ) (hi : n ∈ Ico l (u+1)) : g n = h n - h (n+1) := by
      by_cases hr : n ∈ retained mark score s t
      · obtain ⟨C,hm,_,_⟩ := show ∃ C, mark n = some C ∧ s < score C ∧ score C ≤ t from hr
        obtain ⟨h0,h1⟩ := leaves n C hm
        rcases joins n with he | he <;> simp [g,hr,hm,f,cutSign,h,he,h0,h1]
      · have hm : mark n = none := by
          cases he : mark n with
          | none => rfl
          | some C =>
            exact (hr (hmid l u ((hI _).mp hl) ((hI _).mp hu) n C
              (mem_Ico.mp hi).1 (Nat.lt_succ_iff.mp (mem_Ico.mp hi).2) he)).elim
        simp [g,hr,h,fixedStep n hm]
    rw [tsum_eq_sum hz,sum_congr rfl hstep,sum_Ico_eq_sum_range]
    have htel := sum_range_sub' (fun j ↦ h (l+j)) (u+1-l)
    simp only [Nat.add_zero] at htel
    simp only [Nat.add_assoc] at *
    rw [htel]
    dsimp [h]; split_ifs <;> norm_num
  · have hz (n : ℕ) : g n = 0 := ite_eq_right fun h ↦ hn ⟨n,(hI n).mpr h⟩
    simp [hz]

end BRW.Simplified.Segment
