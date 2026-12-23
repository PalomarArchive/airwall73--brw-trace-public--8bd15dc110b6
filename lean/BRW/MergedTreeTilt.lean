module

public import BRW.MergedTreeInclusion

@[expose] public section

/-! Dec23 §1.4. Increasing the conductance of one label by a factor
of 1+1/t implements conditioning in the limit t ↓ 0. The multiplied
identities are polynomial, including for impossible events. -/

noncomputable section
open Finset
open scoped Classical
namespace BRW.Merged.Network
variable {V E W D : Type*} (G : Network V E)

def tilt (e : E) (t : ℝ) (ht : 0 < t) : Network V E where
  ends := G.ends
  inc := G.inc
  mem_inc := G.mem_inc
  c f := (if f = e then 1 + t⁻¹ else 1) * G.c f
  pos f := mul_pos (by split <;> positivity) (G.pos f)

theorem tilt_connected (hc : G.Connected) (e : E) (t : ℝ) (ht : 0 < t) :
    (G.tilt e t ht).Connected := hc

theorem tilt_mass (e : E) (t : ℝ) (ht : 0 < t) (F : Finset E) :
    t * (G.tilt e t ht).mass F = t * G.mass F + if e ∈ F then G.mass F else 0 := by
  unfold mass
  simp only [tilt,prod_mul_distrib,prod_ite_eq']
  split
  · field_simp
  · ring

variable [Fintype E]

theorem tilt_forced (e : E) (t : ℝ) (ht : 0 < t) (S : Finset E) :
    t * (G.tilt e t ht).forcedMass S =
      t * G.forcedMass S + G.forcedMass (insert e S) := by
  have h : (G.tilt e t ht).trees = G.trees := rfl
  unfold forcedMass
  rw [h,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun F _ ↦ ?_
  by_cases hs : S ⊆ F
  · simp [hs,tilt_mass,insert_subset_iff]
  · simp [hs,insert_subset_iff]

theorem tilt_total (e : E) (t : ℝ) (ht : 0 < t) :
    t * (G.tilt e t ht).treeTotal =
      t * G.treeTotal + G.forcedMass {e} := by
  simpa only [forcedMass_empty,Finset.insert_empty] using G.tilt_forced e t ht ∅

theorem tilt_inclusion (hc : G.Connected) (e : E) (t : ℝ) (ht : 0 < t) (S : Finset E) :
    (G.tilt e t ht).inclusion S =
      (t * G.inclusion S + G.inclusion (insert e S)) / (t + G.inclusion {e}) := by
  have hn := (treeTotal_pos hc).ne'
  have hd : t + G.inclusion {e} =
      (t * G.treeTotal + G.forcedMass {e}) / G.treeTotal := by
    rw [add_div,mul_div_cancel_right₀ _ hn,inclusion]
  rw [hd]
  unfold inclusion
  rw [← mul_div_mul_left _ _ ht.ne',tilt_forced,tilt_total,← mul_div_assoc,
    ← add_div,div_div_div_cancel_right₀ hn]

variable {G} {H : Network W D} {v : V ↪ W} {i : E ↪ D}

omit [Fintype E] in
theorem Expansion.tilt (h : Expansion G H v i) (e : E) (t : ℝ) (ht : 0 < t) :
    Expansion (G.tilt e t ht) (H.tilt (i e) t ht) v i :=
  ⟨h.ends,fun f ↦ by simp [Network.tilt,h.cost]⟩

end BRW.Merged.Network
