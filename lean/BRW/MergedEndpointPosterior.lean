module

public import BRW.MergedLocalSelector
public import BRW.MergedStarBounds
import all BRW.MergedStarPosterior

@[expose] public section

/-! Derive (4.6) directly from the two ordinary trees. Countable
truncated tests suffice simultaneously for every observed finite set,
whether it can occur as a side or not. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Ports
open private mean_paper_joint from BRW.MergedStarPosterior
variable [ambientStar : StarDimension]

theorem Realized.bounded_finite {x : Sample} (h : Realized x) (A : Set Name) (ha : A.Finite) :
    ∃ k : ℕ, ¬ beyond (publicData x) A k := by
  obtain ⟨_,u,hi,_,he,_⟩ := h
  rw [he]
  let j := fun a : BRW.Star (TreeSet x.1) ↦ u.1 (.inl a)
  have hj : Function.Injective j := fun _ _ h ↦ Sum.inl.inj (hi h)
  obtain ⟨B,hB⟩ := ((ha.preimage hj.injOn).image
    (fun a ↦ dist (position 0 x.1.2 a.val) 0)).bddAbove
  obtain ⟨k,hk⟩ := exists_nat_ge (B+1)
  refine ⟨k,?_⟩
  have hb (v : BRW.Star (TreeSet x.1)) (h : u.1 (.inl v) ∈ A) :
      dist (position 0 x.1.2 v.val) 0 ≤ B := hB ⟨v,h,rfl⟩
  rintro (⟨_,⟨v,rfl⟩,hv,h⟩|⟨_,⟨e,rfl⟩,he,h⟩)
  · exact h.not_ge ((hb v hv).trans (by linarith))
  · have hs : dist (e.site (position 0 x.1.2)) 0 ≤ B := hb e.carrier he
    have hv := adj_distance (e.site_adj_toward 0 x.1.2)
    rw [dist_comm] at hv
    rcases h with h|h
    · exact h.not_ge (hs.trans (by linarith))
    · exact h.not_ge ((dist_triangle _ (e.site (position 0 x.1.2)) _).trans
        ((add_le_add hv hs).trans (by linarith)))

theorem joint_uncap {D : Observations starDim} {i : SideCode} {k : ℕ}
    (h : ¬ beyond D (side D i) k) (j : EdgeCode) (A : Set Name) (e : NamedEdge starDim) :
    cap k (jointTest i j) ⟨D,A,e⟩ = jointTest i j ⟨D,A,e⟩ := by
  by_cases ha : A = side D i
  · subst A
    exact if_neg h
  · simp [cap,jointTest,ha]

theorem endpoint_conditional (p : CriticalOffspring) :
    ∀ᵐ D ∂observationLaw p, ConditionalLaw (intensity p) D := by
  have he : ∀ᵐ D ∂observationLaw p, ∀ i j, ∀ k : ℕ,
      conditionalCutMean (intensity p) (cap k (jointTest i j)) D =
        conditionalCutMean (intensity p) (paperAverage (cap k (jointTest i j))) D :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦
      joint_capped p i j (Nat.cast_nonneg k)
  have hm := ae_all_iff.mpr (occurrence_le_one (represents p) (normalized p))
  filter_upwards [he,hm,selections p,post_ae (realized p),posterior_data p]
    with D hu ho hs hr hd
  obtain ⟨x,hx,hD⟩ := (hr.and hd).exists
  intro A ha hA
  obtain ⟨i,hi⟩ := hs.1 A ha hA
  refine ⟨(mean_side _ _ ha hi) ▸ ho i,fun f hf ↦ ?_⟩
  obtain ⟨j,hj⟩ := hs.2 f hf.1
  obtain ⟨k,hk⟩ := hx.bounded_finite A ha
  rw [hD,← hi] at hk
  have h := hu i j k
  simp only [conditionalCutMean,paperAverage,crossingSum,joint_uncap hk j] at h
  exact (mean_joint _ D ha f hi hj).symm.trans
    (h.trans (mean_paper_joint (intensity p) D ha hf hi hj))

end BRW.Merged.Star
