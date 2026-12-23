module

public import BRW.MergedSideProbes

@[expose] public section

/-! Each side and directed bond test can be realized by public probes
throughout a posterior fibre. The cutoff is the size of the side,
so it removes no occurrence of that side. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Merged.Sides
open Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2 ≤ d} {Z W : MarkedInput d}
  {B : Set Name} {U : Set (Directed d)}

def selected (hd : 2 ≤ d) (B : Set Name) (U : Set (Directed d)) : Set (MarkedInput d) :=
  {W | ∃ n, freeRayStep hd W n ∧ rayRootNames W n = B ∧ namedRayBond W n ∈ U}

def Exact (hd : 2 ≤ d) (W : MarkedInput d) (B : Set Name) (U : Set (Directed d))
    (Q : Code) (L : OpenCode (Directed d)) :=
  ∀ n ∈ retained hd W B.ncard, ∀ e ∈ rayBoundary hd W n,
    score Q L (sampledObservation hd W, rayRootNames W n, e) =
      if rayRootNames W n = B then weightOf U e else 0

theorem realize (h : Good hd Z) (hb : B.Finite) (U : Set (Directed d)) :
    ∃ (Q : Code) (L : OpenCode (Directed d)), ∀ W, Good hd W →
      sampledObservation hd W = sampledObservation hd Z → Exact hd W B U Q L := by
  let t := B.ncard
  let V := ⋃ A ∈ (h.candidates t : Set (Finset (Colon Z.1))), namedSide Z A
  have hf : V.Finite := (h.candidates t).finite_toSet.biUnion
    (fun A _ ↦ A.finite_toSet.image _)
  obtain ⟨Q,hq⟩ := distinguish (B ∪ V) B (hb.union hf) Set.subset_union_left
  obtain ⟨L,hl⟩ := code_on_finite (h.support t) (h.support t ∩ U) (h.support_finite t)
    ((h.support_finite t).subset Set.inter_subset_left)
  refine ⟨Q,L,fun W g he n hn e hm ↦ ?_⟩
  obtain ⟨A,ha,heq⟩ := h.find_side g he hn
  have hsub : rayRootNames W n ⊆ B ∪ V :=
    fun a ha' ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨A,ha,heq.symm ▸ ha'⟩)
  have he' := h.supports g he hn hm
  have hp : e ∈ hitRegion L ↔ e ∈ U := (hl _ he').trans (and_iff_right he')
  simp only [score,hq _ hsub,bondScore,hp,weightOf]

theorem at_side (g : Good hd W) {n : ℕ} (hn : freeRayStep hd W n)
    (he : rayRootNames W n = B) : n ∈ retained hd W B.ncard := by
  refine ⟨hn,?_⟩
  rw [← he]
  exact (Set.ncard_image_of_injective _ g.names).symm.le

theorem atom {Q : Code} {L : OpenCode (Directed d)} (g : Good hd W)
    (h : Exact hd W B U Q L) :
    boundedRayMass false hd B.ncard (score Q L) W =
      (selected hd B U).indicator (1 : MarkedInput d → ℝ≥0∞) W ∧
    boundedRayMass true hd B.ncard (score Q L) W =
      (occurs hd B).indicator (fun _ ↦ uniformMass (sampledObservation hd W) B U) W := by
  have aux (n) (hn : n ∈ retained hd W B.ncard) :=
    h n hn _ (ray_bond_mem hd W g.names hn.1.1)
  have hz (n) (hn : n ∈ retained hd W B.ncard) (he : rayRootNames W n ≠ B) :
      ∀ b, rayScoreAt b hd (score Q L) W n = 0 := by
    intro b
    cases b
    · exact (aux _ hn).trans (ite_eq_right he)
    · simp only [rayScoreAt,ite_true]
      rw [ENNReal.tsum_eq_zero.mpr (fun e ↦ (h n hn _ e.property).trans
        (ite_eq_right he)),mul_zero]
  by_cases ho : W ∈ occurs hd B
  · obtain ⟨n,hf,he⟩ := ho
    have hn := at_side g hf he
    have heq (b) : boundedRayMass b hd B.ncard (score Q L) W =
        rayScoreAt b hd (score Q L) W n := by
      rw [boundedRayMass,tsum_eq_single n,ite_eq_left
        (show freeRayStep hd W n ∧ _ from hn)]
      intro m hmn
      split
      · rename_i hm
        exact hz _ hm (fun hem ↦ hmn (g.names_inj hm.1 hf (hem.trans he.symm))) b
      · rfl
    rw [heq,heq,Set.indicator_of_mem (show W ∈ occurs hd B from ⟨n,hf,he⟩)]
    constructor
    · have equiv : W ∈ selected hd B U ↔ namedRayBond W n ∈ U := by
        constructor
        · rintro ⟨m,hm,he',hu⟩
          exact (g.names_inj hm hf (he'.trans he.symm)) ▸ hu
        · exact fun hu ↦ ⟨n,hf,he,hu⟩
      exact (aux n hn).trans (by simp [he,Set.indicator_apply,equiv,weightOf])
    · have hid : ∀ A : Set Name, A = B → uniformMass (sampledObservation hd W) A U =
          uniformMass (sampledObservation hd W) B U := by rintro _ rfl; rfl
      refine Eq.trans ?_ (hid _ he)
      exact congrArg (((rayBoundary hd W n).ncard : ℝ≥0∞)⁻¹ * ·)
        (tsum_congr fun e : rayBoundary hd W n ↦ (h n hn _ e.property).trans (ite_eq_left he))
  · have hn : W ∉ selected hd B U := fun ⟨n,hf,he,_⟩ ↦ ho ⟨n,hf,he⟩
    have hzero (b) : boundedRayMass b hd B.ncard (score Q L) W = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro n
      split
      · rename_i hm
        exact hz n hm (fun he ↦ ho ⟨n,hm.1,he⟩) b
      · rfl
    rw [Set.indicator_of_notMem ho,Set.indicator_of_notMem hn]
    exact ⟨hzero _,hzero _⟩

end BRW.Merged.Sides
