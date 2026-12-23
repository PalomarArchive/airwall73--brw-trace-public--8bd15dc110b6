module

public import BRW.MergedConnected

@[expose] public section

/-! Finite graph balls in §8.1, independently of spatial coordinates.
The estimate counts distinct vertices, even if the given walks repeat
some vertices. -/

noncomputable section
open Finset
open scoped Classical

namespace BRW.Merged.Network
variable {V E : Type*} (G : Network V E)

def graphBall (o : V) (t : ℕ) := (range (t+1)).biUnion (G.layer o)

theorem mem_graphBall {v o : V} {t : ℕ} :
    v ∈ G.graphBall o t ↔ ∃ i ≤ t, v ∈ G.layer o i := by
  simp only [graphBall,mem_biUnion,mem_range,Nat.lt_succ_iff]

theorem graphBall_root (o : V) (t : ℕ) : o ∈ G.graphBall o t :=
  G.mem_graphBall.mpr ⟨0,Nat.zero_le _,mem_singleton_self _⟩

theorem graphBall_mono (o : V) : Monotone (G.graphBall o) := by
  intro t s h x hx
  obtain ⟨i,hi,hx⟩ := G.mem_graphBall.mp hx
  exact G.mem_graphBall.mpr ⟨i,hi.trans h,hx⟩

theorem graphBall_step {x y o : V} {t : ℕ} (h : x ∈ G.graphBall o t) (e : G.Adj x y) :
    y ∈ G.graphBall o (t+1) := by
  obtain ⟨i,hi,hx⟩ := G.mem_graphBall.mp h
  obtain ⟨a,ha,h'⟩ := e
  exact G.mem_graphBall.mpr ⟨i+1,Nat.succ_le_succ hi,
    mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨a,ha,h'⟩⟩⟩

def Inside (A : Finset V) (o x : V) :=
  Relation.ReflTransGen (fun u v ↦ G.Adj u v ∧ v ∈ A) o x

theorem connected_subset_ball {A : Finset V} {o : V} (ho : o ∈ A)
    (hc : ∀ x ∈ A, G.Inside A o x) {t : ℕ} (ht : A.card ≤ t) :
    A ⊆ G.graphBall o t := by
  let R (n) := A ∩ G.graphBall o n
  have hroot (n : ℕ) : o ∈ R n := mem_inter.mpr ⟨ho,G.graphBall_root o n⟩
  have hstep (n) (h : ¬ A ⊆ G.graphBall o n) : R n ⊂ R (n+1) := by
    refine ⟨fun x hx ↦ mem_inter.mpr ⟨(mem_inter.mp hx).1,
      G.graphBall_mono o (Nat.le_succ n) (mem_inter.mp hx).2⟩,?_⟩
    intro he
    apply h
    have hi (x : V) (p : G.Inside A o x) : x ∈ R n := by
      induction p with
      | refl => exact hroot n
      | tail _ edge ih => exact he (mem_inter.mpr
          ⟨edge.2,G.graphBall_step (mem_inter.mp ih).2 edge.1⟩)
    exact fun x hx ↦ (mem_inter.mp (hi x (hc x hx))).2
  have hsize (n) (h : ¬ A ⊆ G.graphBall o n) : n < (R n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨o,hroot _⟩
    | succ n ih =>
      have hn : ¬ A ⊆ G.graphBall o n := fun hs ↦
        h (Subset.trans hs (G.graphBall_mono o (Nat.le_succ n)))
      exact Nat.lt_of_le_of_lt (ih hn) (card_lt_card (hstep n hn))
  by_contra h
  exact (hsize t h).not_ge ((card_le_card (inter_subset_left : R t ⊆ A)).trans ht)

end BRW.Merged.Network
