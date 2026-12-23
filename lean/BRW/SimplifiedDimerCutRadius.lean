module

public import BRW.SimplifiedDimerWindowPorts
public import BRW.CubeSum

@[expose] public section

/-! A root component with at most t colonies lies in a deterministic
physical box. The count uses distinct real colony owners along each
address, even after repeated visits to the same dimer. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- All sites of a single dimer are at distance at most one in the lattice box metric. -/
theorem same_dimer_dist {x y : Site d} (h : base x=base y) : dist x y≤1 := by
  have pair {a b : Site d} (ha : a∈sites b) : a=b ∨ a=b+unit 0 := by simpa only [sites,mem_insert,mem_singleton] using ha
  have bound (b u v : Site d) (hu : u∈sites b) (hv : v∈sites b) : dist u v≤1 := by
    have one : dist b (b+unit 0)≤1 := by rw [dist_self_add_right,unit,Pi.norm_single]; norm_num
    rcases pair hu with rfl | rfl <;> rcases pair hv with rfl | rfl
    · simp
    · exact one
    · rw [dist_comm]; exact one
    · simp
  exact bound (base y) x y ((base_eq_iff ..).mp h) (mem_sites_base y)

/-- The distinct real colonies visited along the ancestral path to one word, including the root. -/
def chainKeys (x : Site d) (δ : StepField d) (w : List ℕ) : Finset (List ℕ) :=
  List.reverseRecOn w {[]} fun u k K ↦ if base (position x δ u)=base (position x δ (u++[k])) then K else insert (u++[k]) K

/-- Appending a true child adds a colony to the ancestral chain exactly when its physical dimer changes. -/
theorem chainKeys_child (x : Site d) (δ : StepField d) (u : List ℕ) (k : ℕ) :
    chainKeys x δ (u++[k])=if base (position x δ u)=base (position x δ (u++[k])) then chainKeys x δ u else insert (u++[k]) (chainKeys x δ u) := by
  simp only [chainKeys,List.reverseRecOn_concat]

/-- Each key in an ancestral chain is the genuine owner of a prefix of that address. -/
theorem chainKeys_prefix (x : Site d) (δ : StepField d) (w r : List ℕ) (hr : r∈chainKeys x δ w) :
    ∃ u, u <+: w ∧ owner x δ u=r := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],List.prefix_refl _,by simpa [owner,chainKeys] using (show r=[] from by simpa [chainKeys] using hr).symm⟩
  | append_singleton u k ih =>
    rw [chainKeys_child] at hr
    have old (h : r∈chainKeys x δ u) : ∃ v, v <+: u++[k] ∧ owner x δ v=r := by
      obtain ⟨v,hv,he⟩ := ih h; exact ⟨v,hv.trans (List.prefix_append ..),he⟩
    split at hr
    next => exact old hr
    next he =>
      rcases mem_insert.mp hr with rfl | h
      · exact ⟨_,List.prefix_refl _,(owner_child ..).trans (ite_eq_right he)⟩
      · exact old h

/-- All physical sites of the terminal dimer of an address are within distance twice the number of colonies along its ancestral chain minus one. -/
theorem chainKeys_dist (x : Site d) (δ : StepField d) (w : List ℕ) (y : Site d) (hy : base y=base (position x δ w)) :
    dist x y+1 ≤ 2*((chainKeys x δ w).card:ℝ) := by
  induction w using List.reverseRecOn generalizing y with
  | nil =>
    have hh := same_dimer_dist (by simpa only [position_nil] using hy.symm)
    simpa only [chainKeys,List.reverseRecOn_nil,card_singleton,Nat.cast_one,mul_one] using (show dist x y+1≤2 by linarith)
  | append_singleton u k ih =>
    let v := u++[k]
    by_cases same : base (position x δ u)=base (position x δ v)
    · rw [chainKeys_child,ite_eq_left same]; exact ih y (hy.trans same.symm)
    · have fresh : v∉chainKeys x δ u := by
        intro h; obtain ⟨a,ha,he⟩ := chainKeys_prefix x δ u v h
        have hpre := (he ▸ owner_prefix x δ a).trans ha
        have hh := hpre.length_le; simp [v] at hh
      have step : dist (position x δ u) (position x δ v)≤1 := by
        obtain ⟨i,h | h⟩ := position_child_adj x δ u k
        · rw [h,dist_self_add_right,unit,Pi.norm_single]; norm_num
        · rw [h,dist_self_add_left,unit,Pi.norm_single]; norm_num
      have last := same_dimer_dist hy.symm
      have path := dist_triangle x (position x δ u) (position x δ v)
      have path' := dist_triangle x (position x δ v) y
      have prev := ih (position x δ u) rfl
      rw [chainKeys_child,ite_eq_right same,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
      change dist (position x δ v) y≤1 at last
      linarith

/-- Every particle on a true root side of cardinality at most t, and its entire dimer, fit in the fixed spatial cutoff box used before the Kesten limit. -/
theorem rayRootKeys_box (ω : SpatialSample d) (n t : ℕ) (hf : (rayRootKeys ω n).Finite) (hc : (rayRootKeys ω n).ncard≤t)
    (w : List ℕ) (hw : w∈kestenTree ω.1) (side : ¬spine ω.1 (n+1) <+: w) (y : Site d) (hy : base y=base (position 0 ω.2 w)) :
    y∈latticeCube 0 (2*(t:ℝ)) := by
  have sub : (chainKeys 0 ω.2 w : Set (List ℕ))⊆rayRootKeys ω n := by
    intro r hr; obtain ⟨u,hpre,rfl⟩ := chainKeys_prefix _ _ _ _ hr
    obtain ⟨v,he⟩ := hpre
    exact ⟨u,⟨Descriptive.Tree.mem_of_append (he.symm ▸ hw : u++v∈kestenTree ω.1),fun h ↦ side (h.trans ⟨v,he⟩)⟩,rfl⟩
  have count : (chainKeys 0 ω.2 w).card≤t := by simpa using (Set.ncard_le_ncard sub hf).trans hc
  have bound := chainKeys_dist 0 ω.2 w y hy
  apply (mem_latticeCube_iff_dist_le _ _ (by positivity)).2
  have hreal : ((chainKeys 0 ω.2 w).card:ℝ)≤t := by exact_mod_cast count
  linarith

end BRW.Simplified.Dimer
