module

public import BRW.MergedBushComponent
public import BRW.MergedBands

@[expose] public section

/-! Dec23 §1.3. The number of steps in the pair kernel is the
ordinary graph distance between the particles. The band measures
distance to the nearer endpoint of the actual edge. -/

noncomputable section
open SimpleGraph LatticeProb MeasureTheory
open scoped Classical
namespace BRW.Merged.Scale
open Words
variable (g : KestenSample)

theorem dist_across {i j : ℕ} (hij : i < j) {x y : family g}
    (hx : x.val ∈ bush g i) (hy : y.val ∈ bush g j) :
    (graph (family g)).dist x y = (x.val.length-i)+(j-i)+(y.val.length-j) := by
  have hb : spine g (i+1) <+: y.val := (spine_prefix g hij).trans hy.2.1
  rw [across_distance (T := family g) (ordinary_closed (kestenDegree g)) (root_mem_ordinaryTree _)
    (spine_child g i) hx.2.1 hx.2.2 hb]
  have hy' : j ≤ y.val.length := by simpa using hy.2.1.length_le
  simp only [length_spine]
  omega

theorem displacement_graph {d : ℕ} [NeZero d] {i j : ℕ} (hij : i < j)
    {x y : family g} (hx : x.val ∈ bush g i) (hy : y.val ∈ bush g j) (u : Site d) :
    edgeStepLaw d {δ | position 0 δ y.val - position 0 δ x.val = u} =
      srwMass ((graph (family g)).dist x y) 0 u := by
  have hx' : i ≤ x.val.length := by simpa using hx.2.1.length_le
  have hy' : j ≤ y.val.length := by simpa using hy.2.1.length_le
  rw [dist_across g hij hx hy]
  exact displacement g hij hx hy (by omega) (by omega) u

theorem to_spine {i : ℕ} {x : family g} (hx : x.val ∈ bush g i) (n : ℕ) :
    (graph (family g)).dist x (vertex g n) = (x.val.length-i)+(n-i)+(i-n) := by
  rcases le_or_gt n i with hn|hn
  · have hp : spine g n <+: x.val := (spine_prefix g hn).trans hx.2.1
    rw [SimpleGraph.dist_comm,prefix_distance (ordinary_closed (kestenDegree g))
      (u := vertex g n) hp]
    have hl : i ≤ x.val.length := by simpa using hx.2.1.length_le
    simp only [length_spine]
    omega
  · rw [dist_across g hn hx (spine_mem_bush g n)]
    simp only [length_spine]
    omega

def edgeDistance (n : ℕ) (x : family g) :=
  min ((graph (family g)).dist x (vertex g n))
    ((graph (family g)).dist x (vertex g (n+1)))

def rootPart (n : ℕ) (x : family g) : Prop :=
  ((graph (family g)).deleteEdges {link g n}).Reachable (vertex g 0) x

theorem rootPart_iff {i : ℕ} {x : family g} (hx : x.val ∈ bush g i) (n : ℕ) :
    rootPart g n x ↔ i ≤ n := by
  rw [rootPart,spine_component]
  constructor
  · intro he
    by_contra! hn
    exact he ((spine_prefix g hn).trans hx.2.1)
  exact fun hin he ↦ hx.2.2 ((spine_prefix g (by omega : i+1 ≤ n+1)).trans he)

def atScale (n : ℕ) (f : Bool) (x : family g) : Prop :=
  (if f then ¬ rootPart g n x else rootPart g n x) ∧
    n ≤ edgeDistance g n x ∧ edgeDistance g n x ≤ 2*n

theorem atScale_iff {i : ℕ} {x : family g} (hx : x.val ∈ bush g i) (n : ℕ) (f : Bool) :
    atScale g n f x ↔ onSide n f i (x.val.length-i) := by
  rw [atScale,edgeDistance,to_spine g hx,to_spine g hx,rootPart_iff g hx]
  cases f <;> simp only [onSide,Bool.false_eq_true,ite_true,ite_false] <;> omega

end BRW.Merged.Scale
