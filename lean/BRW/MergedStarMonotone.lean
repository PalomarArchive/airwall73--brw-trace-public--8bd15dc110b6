module

public import BRW.MergedStarCharge

@[expose] public section

/-! Conditional monotone convergence as the upper radius is removed.
The escaping terminal can sit at either end of the projected bond.
An inverse conductance is evaluated only on the actual cuts. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified

variable {D : Observations 5} {p : CriticalOffspring}

theorem beyond_antitone {s t : ℝ} (hst : s ≤ t) {A : Set Name} :
    beyond D A t → beyond D A s := by
  rintro (⟨v,hv,h,h'⟩ | ⟨v,hv,h,h'⟩)
  · exact Or.inl ⟨v,hv,h,hst.trans_lt h'⟩
  · exact Or.inr ⟨v,hv,h,h'.imp hst.trans_lt hst.trans_lt⟩

theorem charge_mono (s : ℝ) (u : TestInput) : Monotone (fun t ↦ charge s t u) := by
  intro t t' htt
  change charge s t u ≤ charge s t' u
  by_cases hk : kept u.observations s t u.rootSide
  · rw [charge,charge,ite_eq_left hk,ite_eq_left
      (show kept u.observations s t' u.rootSide from ⟨hk.1,mt (beyond_antitone htt) hk.2⟩)]
  · rw [charge,ite_eq_right hk]
    exact zero_le

theorem charge_le (s t : ℝ) (u : TestInput) : charge s t u ≤ strictCutInverse s u := by
  by_cases hk : kept u.observations s t u.rootSide
  · rw [charge,ite_eq_left hk,strictCutInverse,ite_eq_left (show cutBeyond s u from hk.1)]
  · rw [charge,ite_eq_right hk]
    exact zero_le

theorem Supported.exhaust {hl : Local D} {m : CutMark} (hm : Supported hl m) (s : ℝ) :
    strictCutInverse s ⟨D,m.rootSide,m.edge⟩ =
      ⨆ k : ℕ, charge s k ⟨D,m.rootSide,m.edge⟩ := by
  refine le_antisymm ?_ (iSup_le fun k ↦ charge_le _ _ _)
  obtain ⟨k,⟨A,hA⟩,he,_⟩ := hm
  change m.rootSide = (A : Set Name) at he
  refine le_iSup_of_le k ?_
  rw [he]
  change (if beyond D A s then (cutConductance D A)⁻¹ else 0) ≤
    if kept D s k A then (cutConductance D A)⁻¹ else 0
  simp only [kept,and_iff_left (from_window hA).2.2.2,le_refl]

variable (r : Regular p D)

theorem Regular.exhaust (hm : ∀ᵐ m ∂intensity p D, Supported r.loc m) (s : ℝ) :
    conditionalCutMean (intensity p) (strictCutInverse s) D =
      ⨆ k : ℕ, ENNReal.ofReal (∫ x, cost D s k x ∂posterior p D) := by
  let f (k : ℕ) (m : CutMark) := charge s k ⟨D,m.rootSide,m.edge⟩
  have hmeas (k : ℕ) : AEMeasurable (f k) (intensity p D) :=
    (measurable_fee r s k).aemeasurable.congr
      (hm.mono fun _ h ↦ fee_eq r h s (Nat.cast_nonneg k))
  refine (lintegral_congr_ae (hm.mono fun _ h ↦ h.exhaust s)).trans ?_
  rw [lintegral_iSup' hmeas (ae_of_all _ fun m _ _ h ↦
    charge_mono s ⟨D,m.rootSide,m.edge⟩ (Nat.cast_le.mpr h))]
  exact iSup_congr fun k ↦ (r.middle_charge hm s (Nat.cast_nonneg k)).symm

theorem Regular.upper (hm : ∀ᵐ m ∂intensity p D, Supported r.loc m)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    (net r.geom).energy (mean p D s t) ≤
      conditionalCutMean (intensity p) (strictCutInverse s) D := by
  refine (r.segment hs hst).1.trans ?_
  rw [r.middle_charge hm s (hs.trans hst.le)]
  apply lintegral_mono
  exact fun _ ↦ charge_le _ _ _

end BRW.Merged.Star
