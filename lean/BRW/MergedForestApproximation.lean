module

public import BRW.MergedTreeWindowLaw

@[expose] public section

/-! Dec23 §1.4. A common limit of all finite-edge distributions for
free restrictions exhausting the network, independent of exhaustion.
The sets do not have to be nested. -/

noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Classical
namespace BRW.Merged.UST
variable {V E : Type*} {G : Network V E} {A B : ℕ → Finset V}

structure Grows (G : Network V E) (A : ℕ → Finset V) : Prop where
  connected : ∀ n, (G.induced (A n)).Connected
  cover : ∀ x, ∀ᶠ n in atTop, x ∈ A n

theorem Grows.contains (ha : Grows G A) (S : Finset V) :
    ∀ᶠ n in atTop, S ⊆ A n := by
  simp only [subset_iff]
  exact (eventually_all_finset S).mpr fun x _ ↦ ha.cover x

theorem Grows.bonds (ha : Grows G A) (S : Finset E) :
    ∀ᶠ n in atTop, S ⊆ G.internal (A n) := by
  simp only [subset_iff,G.mem_internal]
  exact (eventually_all_finset S).mpr fun e _ ↦ (ha.cover _).and (ha.cover _)

variable [Countable E]

def Grows.draw (ha : Grows G A) (n : ℕ) := law G (A n) (ha.connected n)

def values (G : Network V E) (S : Finset E) : Set ℝ :=
  {r | ∃ (U : Finset V) (h : (G.induced U).Connected),
    S ⊆ G.internal U ∧ r = prob (law G U h) S ∅}

theorem Grows.inclusion (ha : Grows G A) (S : Finset E) :
    Tendsto (fun n ↦ prob (ha.draw n) S ∅) atTop (𝓝 (sInf (values G S))) := by
  have hb : BddBelow (values G S) := by
    refine ⟨0,?_⟩
    rintro r ⟨U,h,_,rfl⟩
    exact measureReal_nonneg
  have hn : (values G S).Nonempty := by
    obtain ⟨n,hn⟩ := (ha.bonds S).exists
    exact ⟨_,A n,ha.connected n,hn,rfl⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha'
    filter_upwards [ha.bonds S] with n hn
    exact ha'.trans_le (csInf_le hb ⟨A n,ha.connected n,hn,rfl⟩)
  · intro b h
    obtain ⟨r,⟨U,hU,hs,rfl⟩,hr⟩ := exists_lt_of_csInf_lt hn h
    filter_upwards [ha.contains U] with n he
    exact (monotone hU (ha.connected n) he S hs).trans_lt hr

theorem exhaustion_limit (ha : Grows G A) :
    ∃ ν : ProbabilityMeasure (E → Bool), ∀ {B : ℕ → Finset V} (hb : Grows G B) (S T : Finset E),
      Tendsto (fun n ↦ prob (hb.draw n) S T) atTop (𝓝 (prob ν S T)) := by
  obtain ⟨ν,hν⟩ := limit ha.draw fun S ↦ ⟨_,ha.inclusion S⟩
  refine ⟨ν,fun {B} hb S T ↦ ?_⟩
  induction T using Finset.induction_on generalizing S with
  | empty =>
    rw [← tendsto_nhds_unique (ha.inclusion S) (hν S ∅)]
    exact hb.inclusion S
  | @insert e T _ ih =>
    simp_rw [difference]
    exact (ih S).sub (ih (insert e S))

end BRW.Merged.UST
