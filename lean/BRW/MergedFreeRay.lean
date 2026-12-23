module

public import BRW.SimplifiedDimerRayIntegral

@[expose] public section

/-! Fixed edges cannot cross a possible free side. Inserting every skipped
step up to the last retained free edge therefore leaves its flux unchanged. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer Colonies

theorem enters_spine_branch {g : KestenSample} {n : ℕ} {u v : List ℕ}
    (ha : (∃ j, v = u++[j]) ∨ ∃ j, u = v++[j])
    (hu : ¬ spine g (n+1) <+: u) (hv : spine g (n+1) <+: v) :
    u = spine g n ∧ v = spine g (n+1) := by
  rcases ha with ⟨j,rfl⟩|⟨j,rfl⟩
  · have hlen : u.length < (spine g (n+1)).length :=
      lt_of_not_ge fun he ↦ hu (List.prefix_of_prefix_length_le hv (List.prefix_append ..) he)
    have he := hv.eq_of_length_le (by simp only [List.length_append,List.length_singleton]; omega)
    exact ⟨(List.append_singleton_inj.mp he.symm).1,he.symm⟩
  · exact (hu (hv.trans (List.prefix_append ..))).elim

variable {d : ℕ} [NeZero d] (hd : 2 ≤ d) (Z : MarkedInput d)

/-- A predicate on the observation and the side only, hence shared by
different hidden trees yielding the same public data. -/
def Uncrossed (D : MarkedObservation d) (B : Set Name) :=
  ∀ a b x y l r, (a,b,x,y,l,r) ∈ D.fixed → (a ∈ B ↔ b ∈ B)

theorem free_uncrossed (names : Function.Injective Z.2.1) {n : ℕ} (hn : freeRayStep hd Z n) :
    Uncrossed (sampledObservation hd Z) (rayRootNames Z n) := by
  have step (u v : Particle Z.1.1) (ha : ParticleAdj u v)
      (hm : (wordMark hd Z u.val (some (u.val,v.val)) ||
        wordMark hd Z v.val (some (v.val,u.val))) = true)
      (hu : wordName Z u.val ∈ rayRootNames Z n) :
      wordName Z v.val ∈ rayRootNames Z n := by
    apply (rayRootNames_iff Z n hn.1 names v.property).mpr
    intro hv
    obtain ⟨h₁,h₂⟩ := enters_spine_branch ha
      ((rayRootNames_iff Z n hn.1 names u.property).mp hu) hv
    rw [h₁,h₂,hn.2.1,hn.2.2] at hm
    contradiction
  rintro a b x y l r ⟨u,v,ha,_,hm,he⟩
  have hu : a = wordName Z u.val := congrArg Prod.fst he
  have hv : b = wordName Z v.val := congrArg (fun q ↦ q.2.1) he
  rw [hu,hv]
  exact ⟨step u v ha hm,step v u ha.symm ((Bool.or_comm ..).trans hm)⟩

theorem no_change_unretained {B : Set Name} (hB : Uncrossed (sampledObservation hd Z) B)
    {n : ℕ} (hn : ¬freeRayStep hd Z n) :
    wordName Z (spine Z.1.1 n) ∈ B ↔ wordName Z (spine Z.1.1 (n+1)) ∈ B := by
  let u : Particle Z.1.1 := ⟨spine Z.1.1 n,spine_mem_kestenTree _ _⟩
  let v : Particle Z.1.1 := ⟨spine Z.1.1 (n+1),spine_mem_kestenTree _ _⟩
  by_cases he : externalRayStep Z.1 n
  · have hc : colonyOf 0 Z.1 u ≠ colonyOf 0 Z.1 v :=
      fun h ↦ he (congrArg (colonyBase 0 Z.1) h)
    have hm : (wordMark hd Z u.val (some (u.val,v.val)) ||
        wordMark hd Z v.val (some (v.val,u.val))) = true := by
      by_contra h
      have hh := Bool.or_eq_false_iff.mp (Bool.eq_false_of_not_eq_true h)
      exact hn ⟨he,hh⟩
    exact hB _ _ _ _ _ _ ⟨u,v,Or.inl ⟨_,rfl⟩,hc,hm,rfl⟩
  · have hx : base (position 0 Z.1.2 u.val) = base (position 0 Z.1.2 v.val) := Classical.byContradiction he
    have hc : colonyOf 0 Z.1 u = colonyOf 0 Z.1 v := Quot.sound ⟨Or.inl ⟨_,rfl⟩,hx⟩
    have hh : wordName Z u.val = wordName Z v.val :=
      congrArg Z.2.1 (congrArg (colonyKey 0 Z.1) hc)
    exact iff_of_eq (congrArg (· ∈ B) hh)

def retained (t : ℕ) := {n | freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard ≤ t}

theorem selected_flux_le (t : ℕ) (hf : (retained hd Z t).Finite)
    (hs : ∀ n, (rayRootKeys Z.1 n).Finite) {B : Set Name}
    (hB : Uncrossed (sampledObservation hd Z) B) :
    (∑ n ∈ hf.toFinset, ((if (namedRayBond Z n).1 ∈ B then (1:ℝ) else 0) -
        if (namedRayBond Z n).2.1 ∈ B then (1:ℝ) else 0)) ≤ 1 := by
  let f (n : ℕ) : ℝ := if wordName Z (spine Z.1.1 n) ∈ B then 1 else 0
  let S := hf.toFinset
  change (∑ n ∈ S, (f n - f (n+1))) ≤ 1
  by_cases h : S.Nonempty
  · let m := S.max' h
    have hm : m ∈ S := max'_mem _ _
    have hle : S ⊆ range (m+1) := fun n hn ↦ mem_range.mpr (Nat.lt_succ_of_le (le_max' S n hn))
    have hz (n) (hn : n ∈ range (m+1)) (hno : n ∉ S) : f n - f (n+1) = 0 := by
      have hlt : n < m := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hn))
        (fun eq ↦ hno (eq.symm ▸ hm))
      have hn' : ¬freeRayStep hd Z n := fun hh ↦ hno (hf.mem_toFinset.mpr
        ⟨hh,(Set.ncard_le_ncard (rayRootKeys_strict Z.1 hlt hh.1).1 (hs m)).trans
          (hf.mem_toFinset.mp hm).2⟩)
      simp only [f,no_change_unretained hd Z hB hn',sub_self]
    rw [sum_subset hle hz,sum_range_sub']
    unfold f
    split_ifs <;> norm_num
  · simp [not_nonempty_iff_eq_empty.mp h]

end BRW.Merged
