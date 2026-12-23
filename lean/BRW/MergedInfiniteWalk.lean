module

public import BRW.MergedRouteWalk
public import BRW.MergedWalkJoin
public import BRW.MergedLocalFiniteness
import all BRW.ProofTelescopeEstimate

@[expose] public section

/-! Dec23 §6.1. A single infinite path in the original trace,
parametrized by individual lattice steps. Its signed counts are
exactly the random variables averaged to make the flow. -/

noncomputable section
open Filter MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Merged.Route
open Simplified Five
open private spine_adj from BRW.ProofTelescopeEstimate

variable [shiftPower : ShiftExponent]

def shifted (ω : SpatialSample 5) (D : Observations 5) (Z : Fin 5 → ℝ) (n : ℕ) :=
  shiftedSite D Z (spatialSpine 0 ω n)

def lengths (ω : SpatialSample 5) (D : Observations 5) (Z : Fin 5 → ℝ) (n : ℕ) :=
  routeLength (shifted ω D Z n) (shifted ω D Z (n+1))

def atStep (ω : SpatialSample 5) (D : Observations 5) (Z : Fin 5 → ℝ) (n : ℕ) :=
  displacedStep D Z (spatialSpine 0 ω n) (spatialSpine 0 ω (n+1))

def Realizes (ω : SpatialSample 5) (D : Observations 5) (Z : Fin 5 → ℝ)
    (w : ℕ → Site 5) : Prop :=
  w 0 = 0 ∧ (∀ k, presentBond 0 ω (w k) (w (k+1))) ∧
  Tendsto (fun k ↦ dist (0 : Site 5) (w k)) atTop atTop ∧
  (∀ n, w (∑ k ∈ range n, lengths ω D Z k) = shifted ω D Z n) ∧
  (∀ n, lengths ω D Z n ≤ 6) ∧
  (∀ n z i,
    let t := ∑ k ∈ range n, lengths ω D Z k
    (∑ k ∈ range (lengths ω D Z n), cross (w (t+k)) (w (t+k+1)) z i) = atStep ω D Z n z i) ∧
  (∀ z i, (∑' k, cross (w k) (w (k+1)) z i) = displacedSpineFlow ω D Z z i)

theorem infinite_path (p : CriticalOffspring) : ∀ᵐ ω ∂spatialLaw p 5,
    ∀ (X : Draw ω) (Z : Fin 5 → ℝ), (∀ i, Z i ∈ Set.Ico 0 1) →
      ∃ w, Realizes ω (observed ω X) Z w := by
  filter_upwards [finite_boxes_and_escape p (d := 5) le_rfl 0,
    finite_particles_at_all_sites p (by decide : 4 < 5) (0 : Site 5)] with ω he hf
  intro X Z hZ
  let D := observed ω X
  have hs : Tendsto (fun n ↦ dist (0 : Site 5) (shifted ω D Z n)) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [(he.2 0).eventually (eventually_ge_atTop (4*r/3))] with n hn
    change 4*r/3 ≤ dist (0 : Site 5) (spatialSpine 0 ω n) at hn
    dsimp [shifted]
    rw [dist_comm] at hn ⊢
    linarith [radius_shiftedSite_ge D hZ (spatialSpine 0 ω n)]
  have hp (n : ℕ) : Block (shifted ω D Z n) (shifted ω D Z (n+1)) (lengths ω D Z n)
      (atStep ω D Z n) := replacement _ _ _ _
  unfold Block at hp
  choose piece h₀ h₁ hu hc using hp
  let b : Blocks :=
    ⟨shifted ω D Z,lengths ω D Z,atStep ω D Z,piece,h₀,h₁,hu,hc,by
      simp [shifted,spatialSpine,spine,shiftedSite_zero],hs⟩
  have hlen (n : ℕ) : b.len n ≤ 6 := replacement_bound _ _ D Z hZ (spine_adj ω n)
  refine ⟨b.path,?_,?_,b.goes_to_infinity hlen,b.arrival,hlen,b.segment_cross,?_⟩
  · simpa [Blocks.time] using (b.arrival 0).trans b.origin
  · intro k
    obtain ⟨n,hn⟩ := b.takes_step k
    exact every_step _ _ Z ω X hZ (spineStep_present ω n) hn
  · intro z i
    exact b.total_cross hlen z i
      (summable_of_finite_support (displacedSpineStep_finite ω hf D hZ z i))

end BRW.Merged.Route
