module

public import BRW.SimplifiedDimerRayProbes
public import BRW.SimplifiedDimerEndpointProbes
public import BRW.SimplifiedDimerCutoffComparison
public import BRW.SimplifiedDimerCutMeasures

@[expose] public section

/-! Unit-conductance exchange for every finite cylinder of the published marked Kesten observation, with any fixed root-size cutoff and arbitrary spatial support. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

attribute [local instance] publicCutSigma

/-- Evaluate a public score at a cut of the infinite Kesten ray. -/
def rayPublicScore (hd : 2≤d) (h : PublicCutData d → ℝ≥0∞) (Z : MarkedInput d) (n : ℕ) (e : Name × Name × Site d × Site d) :=
  h (sampledObservation hd Z,rayRootNames Z n,e)

/-- A Borel cylinder in the public data has a bounded spatial support, independent of the size restriction on the root side. -/
theorem probes_box (L : List (PublicProbe d)) (k : ℕ) :
    ∃ s : ℕ, k≤ s ∧ ∀ q∈L, q.sites⊆latticeCube (0 : Site d) (2*(s:ℝ)) := by
  let S := L.toFinset.biUnion PublicProbe.sites
  obtain ⟨s,hs⟩ := exists_nat_ge (∑ x ∈ S, dist (0 : Site d) x)
  refine ⟨k+s,Nat.le_add_right ..,fun q hq x hx ↦ ?_⟩
  have mem : x∈S := mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,hx⟩
  have bound := Finset.single_le_sum (fun (z : Site d) (_ : z∈S) ↦ dist_nonneg (x := (0:Site d)) (y := z)) mem
  apply (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
  push_cast; linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) s]

omit [NeZero d] in
/-- Finite intersections of Borel generators are measurable in any marked experiment. -/
theorem measurable_probe_list {α : Type} [MeasurableSpace α] (L : List (PublicProbe d)) (P : PublicProbe d → α → Prop)
    (m : ∀ q, MeasurableSet (P q)) : MeasurableSet {x | ∀ q∈L, P q x} := by
  induction L with
  | nil => simp
  | cons q L ih =>
    convert (m q).inter ih using 1
    ext x; simp [List.mem_cons,or_imp,forall_and,Set.mem_ofPred_eq]; rfl

/-- Public score equal to one on a cylinder. -/
def cylinderScore (L : List (PublicProbe d)) (P : PublicCutData d) : ℝ≥0∞ :=
  if P∈probeCylinder L then 1 else 0

/-- Any cylinder of the complete public observation has equal selected
and boundary-resampled cut integrals on the actual infinite Kesten tree.
A bounded root side may be tested against fixed bonds in arbitrarily remote dimers. -/
theorem ray_cylinder_exchange (p : CriticalOffspring) (hd : 5≤d) (k : ℕ) (L : List (PublicProbe d)) :
    let hdim : 2≤d := by omega
    selectedRayIntegral p hdim k (rayPublicScore hdim (cylinderScore L))=
      resampledRayIntegral p hdim k (rayPublicScore hdim (cylinderScore L)) := by
  let hdim : 2≤d := by omega
  obtain ⟨s,ks,spatial⟩ := probes_box L k
  let Q := latticeCube (0 : Site d) (2*(s:ℝ))
  let B := cutWindow Q
  let Φ := rayPublicScore hdim (cylinderScore L)
  let Ψ (Z : MarkedInput d) (n : ℕ) (e : Name × Name × Site d × Site d) := if (rayRootKeys Z.1 n).ncard≤k then Φ Z n e else 0
  let g (n : ℕ) (F : NamedForestInventory hdim n) (e : F.Join) (a : Fin n → Name) : ℝ≥0∞ :=
    if (cutIndices F.graph F.root).card≤k ∧ ∀ q∈L, q.holds (rankedObservation hdim F.root F.table (fun i ↦ (F.marks i).val) a,F.publicCut e a) then 1 else 0
  let φ (Y : MarkedWindowRecord d) (u : List ℕ × ℕ) (e : Name × Name × Site d × Site d) : ℝ≥0∞ :=
    if localSizeGate Q Y.1.1 (u.1++[u.2]) k ∧ ∀ q∈L, q.window hdim Q Y u e then 1 else 0
  have mg (n F e) : Measurable (g n F e) := measurable_const.ite ((MeasurableSet.const _).inter
    (measurable_probe_list L _ fun q ↦ q.measurable_inventory F e)) measurable_const
  have mφ (u : List ℕ × ℕ) (e : MarkedWindowRecord d → Name × Name × Site d × Site d) (hm : Measurable e) :
      Measurable (fun Y ↦ φ Y u (e Y)) := measurable_const.ite (((measurable_fst.comp measurable_fst) (measurable_localSizeGate Q _ k)).inter
        (measurable_probe_list L _ fun q ↦ q.measurable_window hdim Q u e hm)) measurable_const
  have bφ (Y u e) : φ Y u e≤1 := by unfold φ; split <;> simp
  have ann := annular_local_exchange p hdim s g mg φ (by
    intro b C a f U
    dsimp only
    intro gap real marks away c bound e
    let δ := formalExitDir hdim
    let v := C.particleKey a c.far
    let u := parentSlot v
    let V : MarkedWindowRecord d := (fullRead B (finiteWindow (withNeighbours B) (b.record δ)),f,U)
    obtain ⟨w,j,key,_⟩ := C.child_slot a _ real (C.native_cut_side a _ real c).1
    have word : u.1++[u.2]=v := by dsimp [u,v]; rw [key,parentSlot_child]
    have card := (C.endpoint_cut_keys a b δ gap real c).2
    change (cutIndices c.forest.graph c.forest.root).card=(b.rootOwnerKeys δ v).card at card
    have gate : localSizeGate Q V.1.1 (u.1++[u.2]) k ↔ (cutIndices c.forest.graph c.forest.root).card≤k := by
      rw [word,show V.1.1=finiteWindow B (b.record δ) from finite_fullRead_sites ..,card]
      exact b.gate_count δ v s k (card ▸ bound)
    apply if_congr (and_congr gate (forall₂_congr fun q h ↦ q.on_endpoint hdim C a b δ gap real f U marks s (spatial q h) away c bound e)) rfl rfl)
  have mf (u) : Measurable (fun Y ↦ windowSelected φ Y u) := mφ u _ (measurable_windowBond u)
  have mr (u : List ℕ × ℕ) : Measurable (fun Y ↦ windowResample Q φ Y u) := measurable_boundary_average Q _ _ (fun e ↦
    mφ u _ (((measurable_pi_apply e.1).comp (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_pi_apply e.2.1).comp (measurable_fst.comp measurable_snd)).prodMk measurable_const)))
  have infinite := kesten_slot_integral_eq p hd s (windowSelected φ) (windowResample Q φ) mf mr (fun Y u ↦ bφ Y u _)
    (fun Y u ↦ keyedBoundaryAverage_le Q _ _ _ (fun _ ↦ bφ Y u _)) ann
  have _ : IsProbabilityMeasure (seedLaw p hdim) := by unfold seedLaw; infer_instance
  have read := ray_integral_readout p hd s φ Ψ (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Recurrence.spatial_spine_root_sides_finite_ae p d)] with Z fin n free bound e
    let V := kestenView B Z
    let u := raySlot Z.1.1 n
    have gate : localSizeGate Q V.1.1 (u.1++[u.2]) k ↔ (rayRootKeys Z.1 n).ncard≤k := by
      change localSizeGate Q (fullRead B (kestenWindow (withNeighbours B) Z.1)).1 (spine Z.1.1 (n+1)) k ↔ _
      rw [kesten_fullRead_sites]; exact ray_gate_count Z n s k ((fin n).image _) bound
    have allTests := forall₂_congr (fun (q : PublicProbe d) (h : q∈L) ↦ q.on_ray hdim Z n s ((fin n).image _) bound (spatial q h) e)
    calc
      _ = (if (rayRootKeys Z.1 n).ncard≤k ∧ ∀ q∈L, q.holds (sampledObservation hdim Z,rayRootNames Z n,e) then (1:ℝ≥0∞) else 0) :=
        if_congr (and_congr gate allTests) rfl rfl
      _ = Ψ Z n e := by
        by_cases hk : (rayRootKeys Z.1 n).ncard≤k <;> by_cases hit : ∀ q∈L, q.holds (sampledObservation hdim Z,rayRootNames Z n,e) <;>
          simp [Ψ,Φ,rayPublicScore,cylinderScore,probeCylinder,hk,hit]
        all_goals
          have same {c : Prop} (a b : Decidable c) (v w : ℝ≥0∞) : @ite _ c a v w = @ite _ c b v w :=
            congrArg (fun h ↦ @ite _ c h v w) (Subsingleton.elim a b)
          exact same _ _ _ _)
  have eq : selectedRayIntegral p hdim s Ψ=resampledRayIntegral p hdim s Ψ := read.1.symm.trans (infinite.trans read.2)
  have smaller (Z : MarkedInput d) (n : ℕ) : (rayRootKeys Z.1 n).ncard≤k → (rayRootKeys Z.1 n).ncard≤ s := fun h ↦ h.trans ks
  have left : selectedRayIntegral p hdim s Ψ=selectedRayIntegral p hdim k Φ := by
    apply lintegral_congr; intro Z; apply tsum_congr; intro n
    by_cases h : (rayRootKeys Z.1 n).ncard≤k <;> simp [Ψ,h,smaller Z n]
  have right : resampledRayIntegral p hdim s Ψ=resampledRayIntegral p hdim k Φ := by
    apply lintegral_congr; intro Z; apply tsum_congr; intro n
    by_cases h : (rayRootKeys Z.1 n).ncard≤k <;> simp [Ψ,h,smaller Z n]
  exact left.symm.trans (eq.trans right)

end BRW.Simplified.Dimer
