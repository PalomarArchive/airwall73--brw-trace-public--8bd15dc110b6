module

public import BRW.RecurrenceSpineCuts

@[expose] public section

/-! Deleting consecutive repetitions from the projected physical spine gives
the unique rooted free ray. Thus a spine edge whose two colonies differ and
whose incidence sets are empty already has the required free-ray label. -/

noncomputable section

open scoped Classical

namespace BRW.Colonies.FreeTreeRealization

/-- Start times of successive constant stretches of a sequence of labels. -/
structure RunStarts (v : ℕ → ℕ) where
  time : ℕ → ℕ
  first : time 0 = 0
  later : ∀ k, time k < time (k+1)
  different : ∀ k, v (time k) ≠ v (time (k+1))
  constant : ∀ k ⦃t⦄, time k ≤ t → t < time (k+1) → v t = v (time k)

def RunStarts.ofFinite (v : ℕ → ℕ) (hfin : ∀ x, {n | v n = x}.Finite) : RunStarts v := by
  have h (a : ℕ) : ∃ b, a < b ∧ v b ≠ v a := by
    obtain ⟨M, hM⟩ := (hfin (v a)).toFinset.exists_nat_subset_range
    refine ⟨max (a+1) M, by omega, fun he ↦ ?_⟩
    have hb := Finset.mem_range.mp (hM ((hfin (v a)).mem_toFinset.mpr he))
    omega
  let next (a : ℕ) := Nat.find (h a)
  have hspec (a : ℕ) : a < next a ∧ v (next a) ≠ v a := Nat.find_spec (h a)
  have hmin (a b : ℕ) (hb : b < next a) : ¬ (a < b ∧ v b ≠ v a) :=
    Nat.find_min (p := fun x : ℕ ↦ a < x ∧ v x ≠ v a) (h a) hb
  let t : ℕ → ℕ := Nat.rec 0 fun _ a ↦ next a
  refine ⟨t, rfl, fun k ↦ (hspec (t k)).1,
    fun k ↦ (hspec (t k)).2.symm, ?_⟩
  intro k b hb hlo
  rcases eq_or_lt_of_le hb with rfl | hb
  · rfl
  · by_contra he
    exact hmin (t k) b hlo ⟨hb, he⟩

namespace RunStarts

variable {v : ℕ → ℕ} (r : RunStarts v)

private theorem pred_succ (k : ℕ) : r.time (k+1)-1+1 = r.time (k+1) := by
  have := r.later k
  omega

private theorem before_end (k : ℕ) : v (r.time (k+1)-1) = v (r.time k) := by
  have ht := r.later k
  exact r.constant k (by omega) (by omega)

private theorem last_changes (k : ℕ) : v (r.time (k+1)-1) ≠ v (r.time (k+1)-1+1) := by
  rw [r.pred_succ, r.before_end]
  exact r.different k

private theorem covers (n : ℕ) : ∃ k, r.time k ≤ n ∧ n < r.time (k+1) := by
  induction n with
  | zero => exact ⟨0, r.first.le, by simpa only [r.first] using r.later 0⟩
  | succ n ih =>
    obtain ⟨k, hlo, hhi⟩ := ih
    by_cases hh : n+1 < r.time (k+1)
    · exact ⟨k, hlo.trans (Nat.le_succ _), hh⟩
    · exact ⟨k+1, by omega, by have := r.later (k+1); omega⟩

private theorem index_of_change {n : ℕ} (hn : v n ≠ v (n+1)) :
    ∃ k, v n = v (r.time k) ∧ n+1 = r.time (k+1) := by
  obtain ⟨k, hlo, hhi⟩ := r.covers n
  refine ⟨k, r.constant k hlo hhi, ?_⟩
  by_contra he
  exact hn ((r.constant k hlo hhi).trans (r.constant k (by omega) (by omega)).symm)

end RunStarts

variable {Ω : Type*} {d : ℕ} [NeZero d] {D : RecurrenceRayData Ω} {z : Ω}
  {ω : SpatialSample d} {m : BudMarking} (R : FreeTreeRealization D z ω m)

/-- A component contains finitely many colonies. Each such colony contains
finitely many particles, and distinct spine times are distinct particles. -/
private theorem finite_spine_fibres (hf : ∀ C, {u : Particle ω.1 | colonyOf 0 ω m u = C}.Finite)
    (x : ℕ) : {n | R.projectedSpine n = x}.Finite := by
  have hinj : Function.Injective (spineParticle ω.1) := by
    intro a b h
    simpa [spineParticle] using congrArg (fun u : Particle ω.1 ↦ u.val.length) h
  apply (R.finite_components x).preimage' (f := spineColony ω m)
  exact fun C _ ↦ (hf C).preimage (f := spineParticle ω.1) hinj.injOn

private theorem compressed_ray (r : RunStarts R.projectedSpine) :
    (fun k ↦ R.projectedSpine (r.time k)) = D.rayVertex z := by
  apply R.unique_ray
  · rw [r.first]
    exact R.root_component
  · have ht := strictMono_nat_of_lt_succ r.later
    have hne {a b : ℕ} (hab : a < b) : R.projectedSpine (r.time a) ≠ R.projectedSpine (r.time b) := by
      have ha := r.later a
      have hb : r.time (a+1) ≤ r.time b := ht.monotone (by omega)
      have hp := r.pred_succ a
      exact R.projectedSpine_separates (r.last_changes a) (by omega) (by omega)
    intro a b he
    by_contra h
    rcases lt_or_gt_of_ne h with hl | hl
    · exact hne hl he
    · exact hne hl he.symm
  · intro k
    obtain ⟨e, he, _, hh⟩ := R.freeLabel_of_projectedSpine_change (r.last_changes k)
    exact ⟨e, Set.mem_univ _, he, by simpa only [r.pred_succ, r.before_end] using hh⟩

/-- Every change of fixed component along the physical spine survives as
an edge of the free ray, with its original edge label. -/
theorem exists_rayEdge_of_projectedSpine_change
    (hf : ∀ C, {u : Particle ω.1 | colonyOf 0 ω m u = C}.Finite) {n : ℕ}
    (hn : R.projectedSpine n ≠ R.projectedSpine (n+1)) :
    ∃ k, R.originalPair (D.rayEdge z k) = some s(spineColony ω m n, spineColony ω m (n+1)) := by
  let r := RunStarts.ofFinite R.projectedSpine (R.finite_spine_fibres hf)
  have heq := R.compressed_ray r
  obtain ⟨k, hk, hk'⟩ := r.index_of_change hn
  have ha : D.rayVertex z k = R.projectedSpine n := (congrFun heq k).symm.trans hk.symm
  have hb : D.rayVertex z (k+1) = R.projectedSpine (n+1) := by
    rw [hk']
    exact (congrFun heq (k+1)).symm
  have hr : s(D.tail z (D.rayEdge z k), D.head z (D.rayEdge z k)) =
      s(R.projectedSpine n, R.projectedSpine (n+1)) := by
    rcases D.ray_endpoints z k with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · rw [ht, hh, ha, hb]
    · rw [ht, hh, ha, hb]
      exact Sym2.eq_swap
  obtain ⟨e, he, hp, hh⟩ := R.freeLabel_of_projectedSpine_change hn
  have hlabel : D.rayEdge z k = e := by
    by_contra h
    exact R.bridges e he (.single ⟨D.rayEdge z k, h, R.ray_free k, hr.trans hh.symm⟩)
  exact ⟨k, hlabel ▸ hp⟩

/-- A successful three-step experiment has different endpoint colonies with
empty fixed subsets at both. No separate ray-index, injectivity or cut-side
identification hypothesis is needed. -/
theorem identifiesSuccesses_of_empty_fixed (S : ℕ → Set Ω)
    (hf : ∀ C, {u : Particle ω.1 | colonyOf 0 ω m u = C}.Finite)
    (hlocal : ∀ b, z ∈ S b → let n := 3*b+1
      spineColony ω m n ≠ spineColony ω m (n+1) ∧
      R.fixed (spineColony ω m n) = ∅ ∧ R.fixed (spineColony ω m (n+1)) = ∅) :
    R.IdentifiesSuccesses S := by
  intro b hb
  obtain ⟨hd, hx, hy⟩ := hlocal b hb
  exact R.exists_rayEdge_of_projectedSpine_change hf (R.projectedSpine_change_of_empty hd hx hy)

end BRW.Colonies.FreeTreeRealization
