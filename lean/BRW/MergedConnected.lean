module

public import BRW.MergedThomson

@[expose] public section

/-! Recover the countable state space and nonzero rates from exactly the
connectivity and infinitude assumptions of the flow criterion. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Network
variable {V E : Type*} (G : Network V E)

def Adj (x y : V) := ∃ e ∈ G.inc x, G.other x e = y

theorem adj_iff (x y : V) :
    G.Adj x y ↔ ∃ e, G.ends e = (x,y) ∨ G.ends e = (y,x) := by
  constructor
  · rintro ⟨e,h,rfl⟩
    refine ⟨e,?_⟩
    rw [other]
    split
    · rename_i he
      left
      rw [← he]
    · rename_i he
      right
      rw [← ((G.mem_inc ..).mp h).resolve_left he]
  · rintro ⟨e,h|h⟩
    · exact ⟨e,(G.mem_inc ..).mpr (Or.inl (congrArg Prod.fst h)),by simp [other,h]⟩
    · refine ⟨e,(G.mem_inc ..).mpr (Or.inr (congrArg Prod.snd h)),?_⟩
      by_cases hxy : y=x <;> simp [other,h,hxy]

def Connected := ∀ x y, Relation.ReflTransGen G.Adj x y

def layer (o : V) : ℕ → Finset V
  | 0 => {o}
  | n+1 => (layer o n).biUnion fun x ↦ (G.inc x).image (G.other x)

theorem reachable_layer {x y : V} (h : Relation.ReflTransGen G.Adj x y) :
    ∃ n, y ∈ G.layer x n := by
  induction h with
  | refl => exact ⟨0,mem_singleton_self _⟩
  | @tail a b _ hab ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨e,he,h⟩ := hab
    exact ⟨n+1,mem_biUnion.mpr ⟨a,hn,mem_image.mpr ⟨e,he,h⟩⟩⟩

theorem countable_of_connected (h : G.Connected) (o : V) : Countable V := by
  have hu : (Set.univ : Set V) ⊆ ⋃ n, (G.layer o n : Set V) :=
    fun y _ ↦ Set.mem_iUnion.mpr (G.reachable_layer (h o y))
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion fun n ↦
    (G.layer o n).countable_toSet).mono hu)

theorem active_of_connected [Nontrivial V] (h : G.Connected) : G.Active := by
  intro x
  by_contra hn
  have he (y : V) (hy : Relation.ReflTransGen G.Adj x y) : y = x := by
    induction hy with
    | refl => rfl
    | tail _ hab ih =>
      subst_vars
      obtain ⟨e,he,_⟩ := hab
      exact (hn ⟨e,he⟩).elim
  obtain ⟨y,hy⟩ := exists_ne x
  exact hy (he y (h x y))

/-- The precise setting of Lemma 2.1, with arbitrary labelled parallel
edges, finite incident sets and strictly positive real conductances. -/
theorem connected_flow_criterion [Infinite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (h : G.Connected) (o : V) :
    letI := G.countable_of_connected h o
    G.returnProb (G.active_of_connected h) o < 1 ↔
      ∃ K, G.UnitFlow o K ∧ G.energy K < ⊤ := by
  let _ := G.countable_of_connected h o
  exact G.flow_criterion _ _

end BRW.Merged.Network
