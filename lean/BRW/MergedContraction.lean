module

public import BRW.MergedNetwork

@[expose] public section

/-! Transfer of a unit flow along a finite-fibre vertex map. Edges collapsed
by the map disappear. Every remaining edge has a distinct target label,
and extra edges of the target carry zero current. -/

noncomputable section
open Finset
open scoped ENNReal Classical

namespace BRW.Merged.Network
open Simplified.Segment
variable {V W E F : Type*} (G : Network V E) (H : Network W F)

theorem flux_tsum (A : Finset V) (J : E → ℝ) :
    G.flux A J = ∑' e, J e * cutSign G.ends A e :=
  (tsum_eq_sum (s := G.edgesAt A) fun _ he ↦ by simp [G.sign_zero he]).symm

/-- Noncollapsed edges are identified *by label*, not by pairs of images. -/
abbrev External (π : V → W) := {e : E // π (G.ends e).1 ≠ π (G.ends e).2}

/-- A current on the image of the chosen edge injection, extended by zero. -/
def push (π : V → W) (i : G.External π ↪ F) (J : E → ℝ) (f : F) : ℝ :=
  if h : ∃ e, i e = f then J h.choose.val else 0

theorem push_image (π : V → W) (i : G.External π ↪ F) (J : E → ℝ) (e : G.External π) :
    G.push π i J (i e) = J e.val := by
  have h : ∃ a, i a = i e := ⟨e,rfl⟩
  rw [push, dite_eq_left h, i.injective h.choose_spec]

theorem push_off (π : V → W) (i : G.External π ↪ F) (J : E → ℝ) {f : F}
    (hf : f ∉ Set.range i) : G.push π i J f = 0 := dite_eq_right hf

theorem push_energy (π : V → W) (i : G.External π ↪ F)
    (hc : ∀ e, G.c e.val = H.c (i e)) (J : E → ℝ) :
    H.energy (G.push π i J) ≤ G.energy J := by
  unfold energy
  have hs : Function.support (fun f ↦ ENNReal.ofReal (G.push π i J f ^ 2 / H.c f)) ⊆
      Set.range i := by
    intro f h
    by_contra hn
    exact h (by simp [G.push_off π i J hn])
  rw [← i.injective.tsum_eq hs]
  simp_rw [G.push_image, ← hc]
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (show Function.Injective (fun e : G.External π ↦ e.val) from Subtype.val_injective)
    (fun e ↦ ENNReal.ofReal (J e ^ 2 / G.c e))

theorem push_flux (π : V → W) (i : G.External π ↪ F)
    (hi : ∀ e, H.ends (i e) = (π (G.ends e.val).1, π (G.ends e.val).2))
    (J : E → ℝ) (A : Finset V) (B : Finset W) (hAB : ∀ v, v ∈ A ↔ π v ∈ B) :
    H.flux B (G.push π i J) = G.flux A J := by
  rw [H.flux_tsum, G.flux_tsum]
  let j : G.External π → E := Subtype.val
  have hs (e : E) (he : e ∉ Set.range j) : J e * cutSign G.ends A e = 0 := by
    have heq : π (G.ends e).1 = π (G.ends e).2 := by
      by_contra hn
      exact he ⟨⟨e,hn⟩,rfl⟩
    simp [cutSign, hAB, heq]
  have hj : Function.Injective j := Subtype.val_injective
  have hG : Function.support (fun e ↦ J e * cutSign G.ends A e) ⊆ Set.range j :=
    fun e he ↦ Classical.byContradiction fun h ↦ he (hs e h)
  have hH : Function.support (fun f ↦ G.push π i J f * cutSign H.ends B f) ⊆ Set.range i :=
    fun f hf ↦ Classical.byContradiction fun h ↦ hf (by simp [G.push_off π i J h])
  rw [← i.injective.tsum_eq hH, ← hj.tsum_eq hG]
  apply tsum_congr
  intro e
  simp [G.push_image, hi, cutSign, hAB, j]

/-- Finite fibres let us pull back *every* finite vertex cut. In particular,
internal edges of an occupied dimer cancel before the transfer. -/
theorem push_unit (π : V → W) (i : G.External π ↪ F)
    (hi : ∀ e, H.ends (i e) = (π (G.ends e.val).1, π (G.ends e.val).2))
    (hf : ∀ w, {v | π v = w}.Finite) {o : V} {J : E → ℝ} (hJ : G.UnitFlow o J) :
    H.UnitFlow (π o) (G.push π i J) := by
  apply (H.unitFlow_iff_flux ..).mpr
  intro B
  have fin : (π ⁻¹' (B : Set W)).Finite := B.finite_toSet.preimage'
    (fun w _ ↦ hf w)
  have hm (v) : v ∈ fin.toFinset ↔ π v ∈ B := fin.mem_toFinset
  rw [G.push_flux H π i hi J _ B hm, (G.unitFlow_iff_flux ..).mp hJ]
  simp only [hm]

/-- Local finiteness can be certified as set finiteness and then used
without carrying an arbitrary ordering of the incident edge labels. -/
def unitNetwork (ends : E → V × V)
    (hf : ∀ v, {e | (ends e).1 = v ∨ (ends e).2 = v}.Finite) : Network V E where
  ends := ends
  inc v := (hf v).toFinset
  mem_inc v _ := (hf v).mem_toFinset
  c _ := 1
  pos _ := zero_lt_one

end BRW.Merged.Network
