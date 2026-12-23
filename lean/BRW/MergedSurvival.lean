module

public import BRW.MergedConditioning

@[expose] public section

/-! Dec23 §1.1. The survival sequence, with the root-offspring recursion
on the original countable product space. -/

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal Classical Topology

namespace BRW.Merged.Tree

variable (p : CriticalOffspring)

@[simp] theorem survival_zero : survival p 0 = 1 := by
  have h : ordinaryReachesHeight 0 = Set.univ :=
    Set.eq_univ_of_forall fun b ↦ ⟨⟨[],rfl⟩,root_mem_ordinaryTree b⟩
  rw [survival,h,probReal_univ]

theorem survival_le (n : ℕ) : survival p n ≤ 1 :=
  (measureReal_mono (μ := ordinaryLaw p) (Set.subset_univ _)).trans_eq probReal_univ

theorem height_mono : Antitone ordinaryReachesHeight := by
  rintro j n hjn b ⟨⟨w,hw⟩,hm⟩
  exact ⟨⟨w.take j,by simp [hw,hjn]⟩, Descriptive.Tree.mem_of_append
    (show w.take j ++ w.drop j ∈ ordinaryTree b by simpa using hm)⟩

theorem survival_antitone : Antitone (survival p) :=
  fun _ _ h ↦ measureReal_mono (height_mono h)

theorem survival_limit : Tendsto (survival p) atTop (𝓝 0) := by
  have hz : ordinaryLaw p (⋂ n, ordinaryReachesHeight n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (Recurrence.ordinaryTree_finite_ae p))
    intro b h hb
    obtain ⟨m,hm⟩ := (hb.image List.length).bddAbove
    obtain ⟨w,hw⟩ := Set.mem_iInter.mp h (m+1)
    have he : w.val.length ≤ m := hm ⟨w.val,hw,rfl⟩
    rw [w.property] at he
    omega
  have ht := tendsto_measure_iInter_atTop (μ := ordinaryLaw p)
    (fun n ↦ (measurable_reach n).nullMeasurableSet) height_mono ⟨0,measure_ne_top _ _⟩
  rw [hz] at ht
  exact (ENNReal.tendsto_toReal_zero_iff (fun i ↦ measure_ne_top _ _)).mpr ht

private def rootEvent (k : ℕ) := config (fun _ ↦ k) 1

private theorem mem_root {k : ℕ} {b : OffspringField} : b ∈ rootEvent k ↔ b [] = k := by
  simp [rootEvent,mem_config,parents,tips]

private theorem root_card (k : ℕ) : (tips (fun _ ↦ k) 1).card = k := by
  have hinj : Function.Injective (fun i : ℕ ↦ [i]) := by intro i l h; simpa using h
  simp [tips,card_image_of_injective _ hinj]

private theorem root_mass (k : ℕ) : ordinaryLaw p (rootEvent k) = p.μ k := by
  rw [rootEvent,config_mass]
  simp [parents,tips]

theorem survival_pos (n : ℕ) : 0 < survival p n := by
  obtain ⟨k,hk,hp⟩ := Colonies.exists_bud_offspring_count p
  induction n with
  | zero => simp
  | succ n ih =>
    have h := survive_mass p (fun _ ↦ k) 1 n
    rw [Nat.add_comm 1 n,root_card] at h
    refine lt_of_lt_of_le ?_ (measureReal_mono (μ := ordinaryLaw p)
      (Set.inter_subset_right (s := config (fun _ ↦ k) 1) (t := ordinaryReachesHeight (n+1))))
    rw [h]
    apply mul_pos
    · change 0 < (ordinaryLaw p (rootEvent k)).toReal
      rw [root_mass]
      exact ENNReal.toReal_pos hp.ne' (p.μ.apply_ne_top k)
    · exact sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr (survival_le p n))
        (by linarith) (by omega))

def died (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 - survival p n, sub_nonneg.mpr (survival_le p n), sub_le_self _ (survival_pos p n).le⟩

theorem survival_succ (n : ℕ) : survival p (n+1) = 1 - p.pgf (died p n) := by
  let E (k : ℕ) := rootEvent k \ ordinaryReachesHeight (n+1)
  have he : (ordinaryReachesHeight (n+1))ᶜ = ⋃ k, E k := by
    ext b
    exact ⟨fun hb ↦ Set.mem_iUnion.mpr ⟨b [],mem_root.mpr rfl,hb⟩,
      fun h ↦ by obtain ⟨k,_,hk⟩ := Set.mem_iUnion.mp h; exact hk⟩
  have hd : Pairwise (fun i j ↦ Disjoint (E i) (E j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun b hi hj ↦ hij ((mem_root.mp hi.1).symm.trans (mem_root.mp hj.1))
  have hm (k : ℕ) : MeasurableSet (E k) := (measurable_config (fun _ ↦ k) 1).diff (measurable_reach _)
  have hmass (k : ℕ) : ordinaryLaw p (E k) =
      p.μ k * (ordinaryLaw p (ordinaryReachesHeight n)ᶜ)^k := by
    have h := die_mass p (fun _ ↦ k) 1 n
    rw [Nat.add_comm 1 n,root_card] at h
    exact h.trans (congrArg (· * _) (root_mass p k))
  have h : 1 - survival p (n+1) = p.pgf (died p n) := by
    rw [survival, ← probReal_compl_eq_one_sub (measurable_reach _),he,Measure.real,
      measure_iUnion hd hm,ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
    refine tsum_congr fun k ↦ ?_
    rw [hmass,ENNReal.toReal_mul,ENNReal.toReal_pow,← measureReal_def,
      probReal_compl_eq_one_sub (measurable_reach n)]
    rfl
  linarith

end BRW.Merged.Tree
