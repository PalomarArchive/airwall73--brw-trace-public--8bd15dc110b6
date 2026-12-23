module

public import BRW.AuditImportProbe
public import BRW.AuditRound11
public import BRW.ProofShellEstimate
public import BRW.ProofTelescopeEstimate
import all BRW.KilledTraceVoltage

@[expose] public section

open LatticeProb MeasureTheory BRW BRW.Five
open scoped Classical ENNReal

#print axioms BRW.Five.energyOn_traceBonds_atRate
#print axioms BRW.Five.shell_allRates
#print axioms BRW.Five.shellEstimate_proved
#print axioms BRW.Five.presentBond_of_terminals_ne_zero
#print axioms BRW.Five.shellEstimate_of_allRates
#print axioms BRW.Five.mem_shellSites
#check BRW.Five.energyOn_traceBonds_atRate
#check BRW.Five.shell_allRates
#check BRW.Five.shellEstimate_of_allRates

noncomputable section
namespace Round14

/-- Same type as the old conditional interface, using only the new shell proof. -/
theorem legacy (p : CriticalOffspring) (_ : ZhuVisitBondDeficit p) : ShellEstimate p :=
  shellEstimate_of_allRates p

/-- Test the original consumer with the same kernel as in the current estimate. -/
theorem regression (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  obtain ⟨K, hDis, hNorm, _, _, _, _, hw⟩ := Round11.joint p
  exact transience_of_weighted p K hw (telescopeEstimate_of_at_rate p K hDis hNorm)
    (shellEstimate_of_allRates p)

#check Round14.legacy
#check Round14.regression
#print axioms Round14.legacy
#print axioms Round14.regression

/-! Actual finite spatial traces. For length m + 1 the spine visits the sites
0 through m + 1, then oscillates across the last bond. The voltage and
physical energy checks below are independent of the finite-bond estimate. -/

def axis (n : ℕ) : Site 5 := n • unit 0

private theorem axis_succ (n : ℕ) : axis (n+1) = axis n + unit 0 := by
  simp only [axis, succ_nsmul]

private theorem axis_inj : Function.Injective axis := by
  intro i j he
  have h := congrFun he 0
  simpa [axis, unit] using h

private theorem axis_step {i j : ℕ} {k : Fin 5} (h : axis j = axis i + unit k) : i+1 = j := by
  have he := congrFun h k
  by_cases hk : k = 0
  · subst k
    simp [axis, unit] at he
    omega
  · simp [axis, unit, Pi.single_eq_of_ne hk] at he

def level (m n : ℕ) : ℕ := if n ≤ m then n else m + (n-m) % 2

def steps (m : ℕ) (w : List ℕ) : Dir 5 :=
  if level m w.length = level m (w.length-1) + 1 then (0,true) else (0,false)

def sample (m : ℕ) : SpatialSample 5 := ((fun _ ↦ ⟨1,0⟩, fun _ ↦ 0), steps m)

private theorem position_eq (m : ℕ) (w : List ℕ) :
    position 0 (steps m) w = axis (level m w.length) := by
  induction w using List.reverseRecOn with
  | nil => simp [axis, level]
  | append_singleton w i ih =>
    rw [position_child, ih]
    simp only [steps, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    split
    · rename_i hp
      rw [dirVec_eq_unit, hp, axis_succ]
    · rename_i hn
      have h : level m w.length = level m (w.length+1) + 1 := by
        unfold level at hn ⊢
        split_ifs at * <;> omega
      rw [dirVec_eq_neg_unit, h, axis_succ]
      simp

abbrev V (m : ℕ) := visitedSites 0 (sample m)
abbrev G (m : ℕ) := spatialTrace 0 (sample m)
abbrev root (m : ℕ) := traceRoot 0 (sample m)

def v (m i : ℕ) : V m :=
  ⟨spatialSpine 0 (sample m) i, spine (sample m).1 i, spine_mem_kestenTree _ _, rfl⟩

private theorem coord (m i : ℕ) (hi : i ≤ m+1) : (v m i).val = axis i := by
  change position 0 (steps m) (spine (sample m).1 i) = _
  have he : level m i = i := by unfold level; split <;> omega
  rw [position_eq, length_spine, he]

private theorem cover (m : ℕ) (y : V m) : ∃ i ≤ m+1, v m i = y := by
  obtain ⟨_, w, _, rfl⟩ := y
  have hi : level m w.length ≤ m+1 := by unfold level; split <;> omega
  exact ⟨_, hi, Subtype.ext ((coord _ _ hi).trans (position_eq m w).symm)⟩

private theorem distinct (m : ℕ) {i j : ℕ} (hi : i ≤ m+1) (hj : j ≤ m+1)
    (he : v m i = v m j) : i = j :=
  axis_inj ((coord m i hi).symm.trans ((congrArg Subtype.val he).trans (coord m j hj)))

private theorem step_adj (m i : ℕ) : (G m).Adj (v m i) (v m (i+1)) := by
  let ω := sample m
  apply (ambientTrace_adj_iff (kestenTree ω.1) 0 ω.2).mpr
  refine ⟨spine ω.1 (i+1), by simp [spine], spine_mem_kestenTree _ _, ?_, Or.inl ⟨?_, rfl⟩⟩
  · rw [spine, List.dropLast_concat]
    exact spine_mem_kestenTree _ _
  · rw [spine, List.dropLast_concat]
    rfl

private theorem adj (m i j : ℕ) (hi : i ≤ m+1) (hj : j ≤ m+1) :
    (G m).Adj (v m i) (v m j) ↔ i+1 = j ∨ j+1 = i := by
  constructor
  · intro h
    have ha : (lattice 5).Adj (v m i).val (v m j).val := h.1
    rw [coord m i hi, coord m j hj] at ha
    obtain ⟨k, he | he⟩ := ha
    · exact Or.inl (axis_step he)
    · exact Or.inr (axis_step he)
  · rintro (rfl | rfl)
    · exact step_adj m i
    · exact (step_adj m j).symm

private def nb (m i : ℕ) := (Finset.range (m+2)).filter fun j ↦ i+1 = j ∨ j+1 = i

private theorem nb_le {m i j : ℕ} (h : j ∈ nb m i) : j ≤ m+1 :=
  Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)

private theorem nb_inj (m i : ℕ) : Set.InjOn (v m) (nb m i) :=
  fun _ hj _ hk ↦ distinct m (nb_le hj) (nb_le hk)

private theorem neighbors (m i : ℕ) (hi : i ≤ m+1) :
    (G m).neighborFinset (v m i) = (nb m i).image (v m) := by
  ext y
  obtain ⟨j, hj, rfl⟩ := cover m y
  rw [SimpleGraph.mem_neighborFinset, adj m i j hi hj, Finset.mem_image]
  constructor
  · exact fun h ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), h⟩, rfl⟩
  · rintro ⟨k, hk, he⟩
    obtain rfl := distinct m (nb_le hk) hj he
    exact (Finset.mem_filter.mp hk).2

def u (m : ℕ) (η : ℝ) (hη : 0 < η) (i : ℕ) : ℝ :=
  voltageAt (G m) (root m) η hη (v m i)

private theorem u_zero (m : ℕ) (η : ℝ) (hη : 0 < η) : u m η hη 0 = 1 := by
  have he : v m 0 = root m := Subtype.ext (position_nil _ _)
  rw [u, he, voltageAt_root]

private theorem harmonic (m : ℕ) (η : ℝ) (hη : 0 < η) (i : ℕ) (hi : 0 < i) (hi' : i ≤ m+1) :
    ((nb m i).card + η) * u m η hη i = ∑ j ∈ nb m i, u m η hη j := by
  have hne : v m i ≠ root m := fun he ↦ hi.ne' (distinct m hi' (Nat.zero_le _)
    (he.trans (show root m = v m 0 from Subtype.ext (position_nil _ _).symm)))
  have h := voltageAt_harmonic (G m) (root m) η hη hne
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors m i hi',
    Finset.card_image_of_injOn (nb_inj m i), Finset.sum_image (nb_inj m i)] at h
  exact h

open BRW (rowCost)
open private rowCost_nonneg from BRW.KilledTraceVoltage

/-- Evaluate the defining supremum on the full vertex set, summing both
orientations with weight 1/2. The ground conductance in the energy is zero. -/
private theorem energy (m : ℕ) (η : ℝ) (hη : 0 < η) :
    traceEnergyAt 0 (sample m) η hη =
      ∑ i ∈ Finset.range (m+2), (∑ j ∈ nb m i, (u m η hη i - u m η hη j)^2) / 2 := by
  let f := voltageAt (G m) (root m) η hη
  let S := (Finset.range (m+2)).image (v m)
  have hall (y : V m) : y ∈ S := by
    obtain ⟨i, hi, rfl⟩ := cover m y
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hsum : penalizedTraceEnergy (G m) 0 f = ENNReal.ofReal (∑ y ∈ S, rowCost (G m) 0 f y) := by
    apply le_antisymm
    · refine iSup_le fun T ↦ ENNReal.ofReal_le_ofReal ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun y _ ↦ hall y)
        fun y _ _ ↦ rowCost_nonneg _ le_rfl f y
    · exact le_iSup (fun T : Finset (V m) ↦ ENNReal.ofReal (∑ y ∈ T, rowCost (G m) 0 f y)) S
  have hinj : Set.InjOn (v m) (Finset.range (m+2)) := fun _ hi _ hj ↦
    distinct m (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  change (penalizedTraceEnergy (G m) 0 f).toReal = _
  rw [hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg fun y _ ↦ rowCost_nonneg _ le_rfl f y),
    Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [rowCost, zero_mul, add_zero, neighbors m i hi', Finset.sum_image (nb_inj m i)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have ha := (adj m i j hi' (nb_le hj)).mpr (Finset.mem_filter.mp hj).2
  simp only [Network.unitCond, ite_eq_left ha, one_mul, f, u]

def edge (m i : ℕ) : Bond := s((v m i).val, (v m (i+1)).val)
def bonds (m : ℕ) := (Finset.range (m+1)).image (edge m)

private theorem edge_inj (m : ℕ) : Set.InjOn (edge m) (Finset.range (m+1)) := by
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases Sym2.eq_iff.mp he with h | h
  · exact distinct m hi'.le hj'.le (Subtype.ext h.1)
  · have := distinct m hi'.le (by omega : j+1 ≤ m+1) (Subtype.ext h.1)
    have := distinct m (by omega : i+1 ≤ m+1) hj'.le (Subtype.ext h.2)
    omega

private theorem drops (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∑ b ∈ bonds m, drop (traceVoltageAt 0 (sample m) η hη) b ^ 2 =
      ∑ i ∈ Finset.range (m+1), (u m η hη i - u m η hη (i+1))^2 := by
  rw [bonds, Finset.sum_image (edge_inj m)]
  apply Finset.sum_congr rfl
  intro i _
  rcases Sym2.eq_iff.mp (bondEnds_mk (edge m i)) with h | h
  · rw [drop, h.1, h.2, traceVoltageAt_coe, traceVoltageAt_coe]
    rfl
  · rw [drop, h.1, h.2, traceVoltageAt_coe, traceVoltageAt_coe, sub_sq_comm]
    rfl

/-- Equality on all bonds and the comparison on every subset. -/
def verifies (m : ℕ) (η : ℝ) (hη : 0 < η) (E : ℝ) : Prop :=
  traceEnergyAt 0 (sample m) η hη = E ∧
    (∑ b ∈ bonds m, drop (traceVoltageAt 0 (sample m) η hη) b ^ 2) = E ∧
    ∀ F ⊆ bonds m, ∑ b ∈ F, drop (traceVoltageAt 0 (sample m) η hη) b ^ 2 ≤
      traceEnergyAt 0 (sample m) η hη

private theorem of_exact {m : ℕ} {η : ℝ} {hη : 0 < η} {E : ℝ}
    (hE : traceEnergyAt 0 (sample m) η hη = E)
    (hd : (∑ b ∈ bonds m, drop (traceVoltageAt 0 (sample m) η hη) b ^ 2) = E) :
    verifies m η hη E := by
  refine ⟨hE, hd, fun F hF ↦ ?_⟩
  rw [hE, ← hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ ↦ sq_nonneg _

private theorem one (η : ℝ) (hη : 0 < η) (a E : ℝ)
    (ha : (1+η)*a = 1) (hE : (1-a)^2 = E) : verifies 0 η hη E := by
  have hn₀ : nb 0 0 = {1} := by decide
  have hn₁ : nb 0 1 = {0} := by decide
  have h₁ : u 0 η hη 1 = a := by
    apply mul_left_cancel₀ (show 1+η ≠ 0 by positivity)
    rw [ha]
    simpa [hn₁, u_zero] using harmonic 0 η hη 1 (by decide) (by decide)
  apply of_exact
  · rw [energy, show Finset.range (0+2) = {0,1} by decide]
    norm_num [hn₀, hn₁, u_zero, h₁]
    linarith only [hE]
  · rw [drops, show Finset.range (0+1) = {0} by decide]
    simpa [u_zero, h₁] using hE

private theorem three (η : ℝ) (hη : 0 < η) (a b c E : ℝ)
    (solve : ∀ x y z : ℝ, (2+η)*x = 1+y → (2+η)*y = x+z → (1+η)*z = y →
      x = a ∧ y = b ∧ z = c)
    (hE : (1-a)^2 + (a-b)^2 + (b-c)^2 = E) : verifies 2 η hη E := by
  have hn₀ : nb 2 0 = {1} := by decide
  have hn₁ : nb 2 1 = {0,2} := by decide
  have hn₂ : nb 2 2 = {1,3} := by decide
  have hn₃ : nb 2 3 = {2} := by decide
  let f := u 2 η hη
  have eq₁ : (2+η)*f 1 = 1+f 2 := by
    simpa [hn₁, u_zero, f] using harmonic 2 η hη 1 (by decide) (by decide)
  have eq₂ : (2+η)*f 2 = f 1+f 3 := by
    simpa [hn₂, f] using harmonic 2 η hη 2 (by decide) (by decide)
  have eq₃ : (1+η)*f 3 = f 2 := by
    simpa [hn₃, f] using harmonic 2 η hη 3 (by decide) (by decide)
  obtain ⟨h₁, h₂, h₃⟩ := solve _ _ _ eq₁ eq₂ eq₃
  dsimp only [f] at h₁ h₂ h₃
  apply of_exact
  · rw [energy, show Finset.range (2+2) = {0,1,2,3} by decide]
    norm_num [hn₀, hn₁, hn₂, hn₃, u_zero, h₁, h₂, h₃]
    linarith only [hE]
  · rw [drops, show Finset.range (2+1) = {0,1,2} by decide]
    norm_num [u_zero, h₁, h₂, h₃]
    linarith only [hE]

theorem length1_rate1 : verifies 0 1 (by norm_num) (1/4) :=
  one 1 (by norm_num) (1/2) _ (by norm_num) (by norm_num)

theorem length1_half : verifies 0 (1/2) (by norm_num) (1/9) :=
  one (1/2) (by norm_num) (2/3) _ (by norm_num) (by norm_num)

theorem length3_rate1 : verifies 2 1 (by norm_num) (74/169) := by
  apply three 1 (by norm_num) (5/13) (2/13) (1/13) _ _ (by norm_num)
  intro x y z hx hy hz
  exact ⟨by linarith, by linarith, by linarith⟩

theorem length3_half : verifies 2 (1/2) (by norm_num) (557/1849) := by
  apply three (1/2) (by norm_num) (22/43) (12/43) (8/43) _ _ (by norm_num)
  intro x y z hx hy hz
  exact ⟨by linarith, by linarith, by linarith⟩

#check Round14.length1_rate1
#check Round14.length1_half
#check Round14.length3_rate1
#check Round14.length3_half
#print axioms Round14.length1_rate1
#print axioms Round14.length1_half
#print axioms Round14.length3_rate1
#print axioms Round14.length3_half

/-- Separately instantiate the new theorem on these very same bond sets. -/
theorem on_chain (m : ℕ) (η : ℝ) (hη : 0 < η) (F : Finset Bond) (hF : F ⊆ bonds m) :
    ∑ b ∈ F, drop (traceVoltageAt 0 (sample m) η hη) b ^ 2 ≤ traceEnergyAt 0 (sample m) η hη := by
  apply energyOn_traceBonds_atRate
  intro b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hF hb)
  rcases Sym2.eq_iff.mp (bondEnds_mk (edge m i)) with he | he
  · rw [he.1, he.2]
    exact step_adj m i
  · rw [he.1, he.2]
    exact (step_adj m i).symm

/-- A bond traversed only by an edge to a leaf has exactly one terminal
on every draw. Its contribution remains even though no pair projects to it. -/
theorem leaf (ω : SpatialSample 5) (z : Draw ω) (w : List ℕ)
    (hw : IsTreeEdge (TreeSet ω) w) (hleaf : ¬ IsStar (TreeSet ω) w)
    (b : Bond) (hb : s(SiteMap ω w.dropLast, SiteMap ω w) = b)
    (honly : ∀ u, IsTreeEdge (TreeSet ω) u → s(SiteMap ω u.dropLast, SiteMap ω u) = b → u = w) :
    terminals (observed ω z) b = 1 ∧ presentBond 0 ω (bondEnds b).1 (bondEnds b).2 ∧
      b ∉ Set.range (@project (observed ω z)) := by
  have hsingle : bondTerminals (TreeSet ω) (SiteMap ω) b = {parentTerminal hw} := by
    ext t
    rw [Set.mem_singleton_iff]
    constructor
    · intro ht
      have he := honly t.val.1 t.property.1 ht
      have hf : t.val.2 = false := Bool.eq_false_iff.mpr fun h ↦
        hleaf (he ▸ t.property.2 h)
      exact Subtype.ext (Prod.ext he hf)
    · rintro rfl
      exact hb
  have hN : terminals (observed ω z) b = 1 := by
    have hlist : (observed ω z).terminalsOn b =
        namedTerminal (SiteMap ω) z.1 '' bondTerminals (TreeSet ω) (SiteMap ω) b :=
      observeTree_terminalsOn (T := TreeSet ω) (SiteMap ω) (root_mem_ordinaryTree _) z.1
        (drawPairs z.2) b
    rw [terminals, hlist, hsingle, Set.image_singleton, Set.ncard_singleton, Nat.cast_one]
  refine ⟨hN, presentBond_of_terminals_ne_zero ω z (hN ▸ one_ne_zero), ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨p, hp, hpe⟩ := e.property
  have h₁ : p.1.bond (SiteMap ω) = b := by
    change e.val.1.bond = b at he
    rw [← hpe] at he
    exact (namedTerminal_bond _ z.1 p.1).symm.trans he
  have ho := drawPairs_opposite z.2 hp
  have uniq (t : Terminal (TreeSet ω)) (ht : t.bond (SiteMap ω) = b) : t = parentTerminal hw :=
    Set.mem_singleton_iff.mp (hsingle ▸ (show t ∈ bondTerminals (TreeSet ω) (SiteMap ω) b from ht))
  exact ho.1 ((uniq _ h₁).trans (uniq _ ((ho.bond_eq _).symm.trans h₁)).symm)

#check Round14.on_chain
#check Round14.leaf
#print axioms Round14.on_chain
#print axioms Round14.leaf

end Round14
end

namespace Round14

/-- Exact rational cross-check. Solve from the free end, enumerate neighbors
by distance one, and compare the ordered energy with every subset of bonds. -/
def report (L : ℕ) (η expected : ℚ) : IO Unit := do
  let mut a : List ℚ := [1]
  for i in [0:L] do
    let next := if i == 0 then 1+η else (2+η)*a[0]! - a[1]!
    a := next :: a
  let h := a.map (· / a[0]!)
  let sites := List.range (L+1)
  let mut ordered : ℚ := 0
  for i in sites do
    let ns := sites.filter fun j ↦ i+1 == j || j+1 == i
    unless (i == 0 && h[i]! == 1) ||
        (i != 0 && (ns.length + η) * h[i]! == (ns.map fun j ↦ h[j]!).sum) do
      throw (IO.userError s!"bad equation at {i}")
    for j in ns do
      ordered := ordered + (h[i]! - h[j]!)^2
  let sq := h.zipWith (fun x y ↦ (x-y)^2) h.tail
  let subsets := sq.sublists
  let E := ordered / 2
  unless E == expected && E == sq.sum && subsets.length == 2^L &&
      subsets.all (fun S ↦ S.sum ≤ E && (S.length == L || S.sum < E)) do
    throw (IO.userError "energy mismatch")
  IO.println s!"L={L} eta={η} h={h} drop^2={sq} E={E} sum={sq.sum} subsets={subsets.length} PASS"

#eval report 1 1 (1/4)
#eval report 1 (1/2) (1/9)
#eval report 3 1 (74/169)
#eval report 3 (1/2) (557/1849)

end Round14
