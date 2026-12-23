module

public import BRW.MergedContacts
public import BRW.RecurrenceKestenEnds
public import BRW.MeanOccupation
import all BRW.SimplifiedContacts

@[expose] public section

/-! Identifying the four height and bush sums with the actual set of
ordered pairs across the spine edge, including coincident sites. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified
open BRW (InBushAt)
open BRW.Simplified (atDepth near pairAt offsets)
open private mem_offsets from BRW.SimplifiedContacts
variable {d : ℕ} (n : ℕ) (ω : SpatialSample d)

def contactPairs : Set (List ℕ × List ℕ) :=
  {w | w.1 ∈ kestenTree ω.1 ∧ w.2 ∈ kestenTree ω.1 ∧
      ¬(spine ω.1 (n+1) <+: w.1) ∧ (spine ω.1 (n+1) <+: w.2) ∧
      graphNorm (position 0 ω.2 w.2 - position 0 ω.2 w.1) ≤ 3}

private abbrev Indices (m : ℕ) := Fin (m+1) × ℕ × ℕ × ℕ

private def indexed (w : List ℕ × List ℕ) (a : Indices n) : Prop :=
  InBushAt ω.1 (n-a.1.val) a.2.1 w.1 ∧ InBushAt ω.1 (n+1+a.2.2.1) a.2.2.2 w.2 ∧
    near w.1 w.2 ω.2

private theorem contact_of_indexed {w a} (h : indexed n ω w a) : w ∈ contactPairs n ω := by
  obtain ⟨⟨_,hi⟩,⟨_,hj⟩,hd⟩ := h
  exact ⟨hi.1,hj.1,fun h ↦ hi.2.2 ((spine_prefix ω.1
    (show n-a.1.val+1 ≤ n+1 by omega)).trans h),
    (spine_prefix ω.1 (Nat.le_add_right _ _)).trans hj.2.1,hd⟩

private theorem unique_indices {w} (hw : w ∈ contactPairs n ω) : ∃! a, indexed n ω w a := by
  obtain ⟨i,hi,hui⟩ := existsUnique_bush ω.1 hw.1
  obtain ⟨j,hj,huj⟩ := existsUnique_bush ω.1 hw.2.1
  have hin : i ≤ n := by
    by_contra! h
    exact hw.2.2.1 ((spine_prefix ω.1 h).trans hi.2.1)
  have hout : n+1 ≤ j := by
    by_contra! h
    exact hj.2.2 ((spine_prefix ω.1 (by omega : j+1 ≤ n+1)).trans hw.2.2.2.1)
  have huv : i ≤ w.1.length := by simpa using hi.2.1.length_le
  have hvw : j ≤ w.2.length := by simpa using hj.2.1.length_le
  refine ⟨(⟨n-i,by omega⟩,w.1.length-i,j-(n+1),w.2.length-j),?_,?_⟩
  · unfold indexed
    dsimp only
    rw [show n-(n-i)=i by omega, show n+1+(j-(n+1))=j by omega]
    exact ⟨⟨by omega,hi⟩,⟨by omega,hj⟩,hw.2.2.2.2⟩
  · rintro ⟨a,b,c,e⟩ ⟨⟨hu,hi'⟩,⟨hv,hj'⟩,_⟩
    have ha := hui _ hi'
    have hc := huj _ hj'
    have hl := a.isLt
    simp only [Prod.mk.injEq, Fin.ext_iff] at *
    omega

/-- Every pair contributes at a unique pair of bush indices and heights. -/
theorem contact_count_eq :
    blockContactCount n ω =
      ∑' w, if w ∈ contactPairs n ω then (1 : ℝ≥0∞) else 0 := by
  let f (a : Indices n) (w : List ℕ × List ℕ) : ℝ≥0∞ := if indexed n ω w a then 1 else 0
  calc
    _ = ∑' a, ∑' w, f a w := by
      simp only [blockContactCount,atDepth,pairAt,f,indexed,Indices,ENNReal.tsum_prod']
      exact tsum_congr fun _ ↦ tsum_congr fun _ ↦ tsum_congr fun _ ↦ tsum_congr fun _ ↦
        tsum_congr fun _ ↦ tsum_congr fun _ ↦ by congr 1
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro w
      by_cases h : w ∈ contactPairs n ω
      · obtain ⟨a,ha,hu⟩ := unique_indices n ω h
        rw [tsum_eq_single a,ite_eq_left h]
        · exact ite_eq_left ha
        · exact fun b hb ↦ ite_eq_right (fun hie ↦ hb (hu b hie))
      · rw [ite_eq_right h]
        exact ENNReal.tsum_eq_zero.mpr fun a ↦ ite_eq_right (fun ha ↦ h (contact_of_indexed n ω ha))

theorem count_card (hf : (contactPairs n ω).Finite) :
    blockContactCount n ω = ((contactPairs n ω).ncard : ℝ≥0∞) := by
  rw [contact_count_eq,tsum_eq_sum (s := hf.toFinset)
    (fun w hw ↦ ite_eq_right (fun h ↦ hw (hf.mem_toFinset.mpr h)))]
  rw [sum_congr rfl (fun w hw ↦ ite_eq_left (hf.mem_toFinset.mp hw)),sum_const,
    nsmul_eq_mul,mul_one,Set.ncard_eq_toFinset_card _ hf]

theorem contacts_finite_ae [NeZero d] (hd : 4 < d) (p : CriticalOffspring) :
    ∀ᵐ w ∂spatialLaw p d, ∀ k, (contactPairs k w).Finite ∧ blockContactCount k w < ⊤ := by
  filter_upwards [Recurrence.spatial_spine_root_sides_finite_ae p d,
    finite_particles_at_all_sites p hd (0 : Site d)] with w hroot hloc k
  have hf : (contactPairs k w).Finite := by
    let Y (u : List ℕ) := ⋃ x ∈ (offsets d : Set (Site d)),
      {v | v ∈ kestenTree w.1 ∧ position 0 w.2 v = x + position 0 w.2 u}
    have hy (u) : (Y u).Finite := (offsets d).finite_toSet.biUnion fun x _ ↦ hloc _
    apply ((hroot k).biUnion (fun u _ ↦ (hy u).image (fun v ↦ (u,v)))).subset
    rintro ⟨u,v⟩ ⟨hu,hv,hs,_,hc⟩
    refine Set.mem_iUnion₂.mpr ⟨u,⟨hu,hs⟩,v,?_,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨_,mem_offsets hc,hv,(sub_add_cancel ..).symm⟩
  exact ⟨hf,by rw [count_card _ _ hf]; exact ENNReal.natCast_lt_top _⟩

end BRW.Merged
