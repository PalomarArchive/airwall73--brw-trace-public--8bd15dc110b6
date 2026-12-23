module

public import BRW.MergedColonyTree
public import BRW.SimplifiedDimerRepresentatives
public import BRW.RecurrenceProjectedSpine
import all BRW.RecurrenceProjectedSpine

@[expose] public section

/-! Dec23 §7.1. The unique ray in the dimer contraction is obtained
by replacing each constant stretch of the projected spine by one vertex. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical

namespace BRW.Merged.Contracted
open Simplified.Dimer Colonies.FreeTreeRealization
open BRW.Colonies.FreeTreeRealization (RunStarts RunStarts.ofFinite RunStarts.time RunStarts.first
  RunStarts.later RunStarts.constant)
open private RunStarts.before_end RunStarts.pred_succ RunStarts.last_changes
  from BRW.RecurrenceProjectedSpine

variable {d : ℕ} [NeZero d] (ω : SpatialSample d)

def along (n : ℕ) : Colon ω :=
  colonyOf 0 ω ⟨spine ω.1 n,spine_mem_kestenTree _ _⟩

def IsRay (r : ℕ → Colon ω) :=
  r 0 = gammaRoot ω ∧ Function.Injective r ∧ ∀ k, (graph ω).Adj (r k) (r (k+1))

def Compresses (r : ℕ → Colon ω) :=
  ∃ t : ℕ → ℕ, t 0 = 0 ∧ StrictMono t ∧ ∀ k n, t k ≤ n → n < t (k+1) → along ω n = r k

def crossing (n : ℕ) (h : along ω n ≠ along ω (n+1)) : Link ω :=
  ⟨⟨spine ω.1 n,spine_mem_kestenTree _ _⟩,
    ⟨spine ω.1 (n+1),spine_mem_kestenTree _ _⟩,⟨_,rfl⟩,h⟩

theorem crossing_side (n : ℕ) (h : along ω n ≠ along ω (n+1)) (m : ℕ) :
    (crossing ω n h).side (along ω m) ↔ m ≤ n := by
  change ¬spine ω.1 (n+1) <+: spine ω.1 m ↔ _
  refine ⟨fun hn ↦ le_of_not_gt fun ht ↦ hn (spine_prefix _ ht),fun hm hp ↦ ?_⟩
  have := hp.length_le
  simp only [length_spine] at this
  omega

private theorem next_forced {r : ℕ → Colon ω} (hr : IsRay ω r) (e : Link ω)
    (hf : {C | e.side C}.Finite) (k : ℕ) (hk : r k = e.src) : r (k+1) = e.dst := by
  by_contra hn
  have hs (n : ℕ) (h : k ≤ n) : e.side (r n) := by
    induction n, h using Nat.le_induction with
    | base => rw [hk]; exact e.src_in
    | succ n hn' ih =>
      by_contra h
      obtain ⟨h₁,h₂⟩ := e.only_crossing ih h (hr.2.2 n)
      have he := hr.2.1 (h₁.trans hk.symm)
      exact hn (he ▸ h₂)
  obtain ⟨b,hb⟩ := (hf.preimage hr.2.1.injOn).bddAbove
  have h : k+b+1 ≤ b := hb (hs _ (by omega))
  omega

theorem unique_ray (p : CriticalOffspring) (hd : 5 ≤ d) :
    ∀ᵐ ω ∂spatialLaw p d, ∃ r, IsRay ω r ∧ Compresses ω r ∧ ∀ s, IsRay ω s → s = r := by
  filter_upwards [finite_dimer_fibres p hd 0,Recurrence.spatial_spine_root_sides_finite_ae p d]
    with ω hf hs
  let encode (C : Colon ω) := Encodable.encode (colonyKey 0 ω C)
  have hinj : Function.Injective encode :=
    Encodable.encode_injective.comp (colonyKey_injective _ _)
  let v := encode ∘ along ω
  have fin (a : ℕ) : {n | v n = a}.Finite := by
    by_cases ha : ∃ C, encode C = a
    · obtain ⟨C,rfl⟩ := ha
      apply ((hf.1 C).image (fun u ↦ u.val.length)).subset
      exact fun n hn ↦ ⟨⟨spine ω.1 n,spine_mem_kestenTree _ _⟩,
        show along ω n = C from hinj hn, length_spine _ _⟩
    · exact Set.finite_empty.subset (fun n hn ↦ (ha ⟨along ω n,hn⟩).elim)
  let t := RunStarts.ofFinite v fin
  let r := along ω ∘ (RunStarts.time t)
  have hmono := strictMono_nat_of_lt_succ (RunStarts.later t)
  let n (k : ℕ) := (RunStarts.time t) (k+1)-1
  have hc (k : ℕ) : along ω (n k) ≠ along ω (n k+1) :=
    fun he ↦ (RunStarts.last_changes t) k (congrArg encode he)
  let e (k : ℕ) := crossing ω (n k) (hc k)
  have he (k : ℕ) : (e k).src = r k := hinj ((RunStarts.before_end t) k)
  have hx (k : ℕ) : (e k).dst = r (k+1) := congrArg (along ω) ((RunStarts.pred_succ t) k)
  have hside (k) : {C | (e k).side C}.Finite := by
    have h' := (hs (n k)).preimage
      (f := fun u : Colonies.Particle ω.1 ↦ u.val) Subtype.val_injective.injOn
    apply (h'.image (colonyOf 0 ω)).subset
    intro C
    induction C using Quot.inductionOn with
    | _ u => intro hu; exact ⟨u,⟨u.property,hu⟩,rfl⟩
  have hdiff (k m : ℕ) (hkm : k < m) : r k ≠ r m := by
    intro heq
    have hg := (e k).src_in
    rw [he k,heq] at hg
    have hl := (crossing_side ω _ (hc k) ((RunStarts.time t) m)).mp hg
    have h1 := hmono.monotone (show k+1 ≤ m from hkm)
    have h2 := (RunStarts.later t) k
    unfold n at hl
    omega
  have h0 : r 0 = gammaRoot ω := by
    change along ω ((RunStarts.time t) 0) = _
    rw [(RunStarts.first t)]
    rfl
  refine ⟨r,⟨h0,?_,?_⟩,⟨(RunStarts.time t),(RunStarts.first t),hmono,fun k m h₁ h₂ ↦
    hinj ((RunStarts.constant t) k h₁ h₂)⟩,?_⟩
  · intro k m hh
    rcases lt_trichotomy k m with h|h|h
    · exact (hdiff k m h hh).elim
    · exact h
    · exact (hdiff m k h hh.symm).elim
  · intro k
    rw [← he k,← hx k]
    exact (e k).adj
  · intro s hr
    funext k
    induction k with
    | zero => exact hr.1.trans h0.symm
    | succ k ih => exact (next_forced ω hr _ (hside k) k (ih.trans (he k).symm)).trans (hx k)

end BRW.Merged.Contracted
