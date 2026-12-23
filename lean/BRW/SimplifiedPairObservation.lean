module

public import BRW.SimplifiedEndpointCuts
public import BRW.SimplifiedPairBoundary
import all BRW.ProofCuttingIdentity

@[expose] public section

/-! A measurable public readout for both ordinary trees and the matching.
The marked facing edge is a member of the actual observed boundary whenever
it occurs in a draw with distinct names. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open BRW.Cut (Forest.toSlots)
open private Forest.listed_toSlots Forest.measurable_toSlots from BRW.ProofCuttingIdentity

/-- The full forest readout is measurable for the public test sigma algebra, even with arbitrary dependence on all names and all matched pairs. -/
theorem measurable_pooled_test {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) : Measurable (fun X : PooledDraw z c f ↦ Φ (pooledTest h X)) := by
  let _ : MeasurableSpace (NamedTerminal starDim) := MeasurableSpace.comap (fun t ↦ (t.name,t.carrier,t.site,t.toward)) inferInstance
  let T : Set (List ℕ) := pooledVertices c f
  let S := pooledSite z c f
  let B := (b : Sym2 (Site starDim)) × (LeftTerminal T S b × RightTerminal T S b)
  let _ : Encodable B := Encodable.ofCountable B
  let _ : Encodable (Star T) := Encodable.ofCountable _
  let _ : Encodable (Terminal T) := Encodable.ofCountable _
  let code (X : PooledDraw z c f) : TestCode :=
    (Forest.toSlots (fun _ : Star T ↦ True) (fun v ↦ (X.1 (.inl v),S v.val)),
     Forest.toSlots (fun _ : Terminal T ↦ True) (namedTerminal S X.1), X.1 (.inl (pooledRoot c f)),
     Forest.toSlots (fun e : B ↦ e.2∈X.2 e.1) (fun e ↦ namedPair S X.1 (forgetBondPair e.2)),
     Forest.toSlots (fun v : Star T ↦ v.val.head?=some 0) (fun v ↦ X.1 (.inl v)),(pooledTest h X).edge)
  have hn (v : Star T ⊕ Terminal T) : Measurable (fun X : PooledDraw z c f ↦ X.1 v) := (measurable_pi_apply v).comp measurable_fst
  have ht (t : Terminal T) : Measurable (fun X : PooledDraw z c f ↦ namedTerminal S X.1 t) :=
    measurable_comap_iff.mpr ((hn (.inr t)).prodMk ((hn (.inl t.carrier)).prodMk (measurable_const.prodMk measurable_const)))
  have he (e : B) : MeasurableSet {X : PooledDraw z c f | e.2∈X.2 e.1} := by
    have hm : Measurable (fun X : PooledDraw z c f ↦ X.2 e.1) := (measurable_pi_apply e.1).comp measurable_snd
    exact hm (measurableSet_mem_finset _)
  have hm : Measurable code := by
    refine (Forest.measurable_toSlots (fun _ ↦ MeasurableSet.const True) (fun v ↦ (hn (.inl v)).prodMk measurable_const)).prodMk ?_
    refine (Forest.measurable_toSlots (fun _ ↦ MeasurableSet.const True) ht).prodMk ((hn _).prodMk ?_)
    refine (Forest.measurable_toSlots he (fun e ↦ (ht e.2.1.val).prodMk (ht e.2.2.val))).prodMk ?_
    exact (Forest.measurable_toSlots (fun v ↦ MeasurableSet.const (v.val.head?=some 0)) (fun v ↦ hn (.inl v))).prodMk
      ((ht (pooledPair h).1.val).prodMk (ht (pooledPair h).2.val))
  have hh (X : PooledDraw z c f) : decodeTest (code X)=pooledTest h X := by
    change TestInput.mk (Observations.mk _ _ _ _) _ _ = TestInput.mk (Observations.mk _ _ _ _) _ _
    rw [TestInput.mk.injEq,Observations.mk.injEq]
    refine ⟨⟨Set.ext fun a ↦ ?_,Set.ext fun a ↦ ?_,rfl,Set.ext fun e ↦ ?_⟩,Set.ext fun a ↦ ?_,rfl⟩
    · exact (Forest.listed_toSlots _ _ _).trans (by simp only [Set.mem_range,true_and,eq_comm]; rfl)
    · exact (Forest.listed_toSlots _ _ _).trans (by simp only [Set.mem_range,true_and,eq_comm]; rfl)
    · refine (Forest.listed_toSlots _ _ _).trans ?_
      constructor
      · rintro ⟨⟨b,q⟩,hq,rfl⟩; exact ⟨_,⟨b,q,hq,rfl⟩,rfl⟩
      · rintro ⟨_,⟨b,q,hq,rfl⟩,rfl⟩; exact ⟨⟨b,q⟩,hq,rfl⟩
    · exact (Forest.listed_toSlots _ _ _).trans (by simp only [Set.mem_image,Set.mem_ofPred_eq,eq_comm]; rfl)
  change Measurable (Φ ∘ decodeTest) at hΦ
  simpa only [Function.comp_def,hh] using hΦ.comp hm

/-- In the forest matching, a present distinguished facing pair goes between the near and far named stars. -/
theorem pooledPair_crosses {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) (X : PooledDraw z c f)
    (hi : Function.Injective X.1) (hp : pooledPair h∈X.2 (pairBond c)) :
    (pooledTest h X).edge∈crossing (pooledObservation X) (pooledTest h X).rootSide := by
  let T : Set (List ℕ) := pooledVertices c f
  let near := parentTerminal (pooled_leaf_edges c f).1
  let far := parentTerminal (pooled_leaf_edges c f).2
  have hn : near.carrier.val.head?=some 0 := by
    obtain ⟨k,r,he⟩ := List.exists_cons_of_ne_nil c.1.exit_nonempty
    simp [near,Terminal.carrier,parentTerminal,he]
  have hf : far.carrier.val.head?=some 1 := by
    obtain ⟨k,r,he⟩ := List.exists_cons_of_ne_nil f.1.exit_nonempty
    simp [far,Terminal.carrier,parentTerminal,he]
  have inSide (u : Star T) : X.1 (.inl u)∈(pooledTest h X).rootSide ↔ u.val.head?=some 0 := by
    constructor
    · rintro ⟨v,hv,he⟩; exact (Sum.inl.inj (hi he)) ▸ hv
    · intro hv; exact ⟨u,hv,rfl⟩
  refine ⟨⟨_,⟨pairBond c,pooledPair h,hp,rfl⟩,rfl⟩,?_⟩
  change (X.1 (.inl (pooledPair h).1.val.carrier)∈_ ∧ X.1 (.inl (pooledPair h).2.val.carrier)∉_) ∨
    (X.1 (.inl (pooledPair h).2.val.carrier)∈_ ∧ X.1 (.inl (pooledPair h).1.val.carrier)∉_)
  simp only [inSide]
  rcases (pooled_oriented h).choose_spec.choose_spec with ho | ho
  · rw [show (pooledPair h).1.val=near from ho.1,show (pooledPair h).2.val=far from ho.2,hn,hf]; simp
  · rw [show (pooledPair h).1.val=far from ho.1,show (pooledPair h).2.val=near from ho.2,hn,hf]; simp

/-- The two-sided named pairing evaluated on the original endpoint-time integral, with the public candidate conductance on the ordinary-forest side. -/
theorem endpoint_named_pairlaw (p : CriticalOffspring) (z : Site starDim) (Φ : TestInput → ℝ≥0∞) :
    endpointPairIntegral p z (fun c f ↦ if h : facingPrefixes z c f then ∫⁻ X, Φ (pooledTest h X) ∂joinedPairLaw h else 0) =
      (2 * (starDim : ℝ≥0∞))/(p.μ 0)^2 * ∫⁻ T, ∑' i : SpatialCutPrefix × SpatialCutPrefix,
        (i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent).indicator (fun _ ↦ if h : facingPrefixes z i.1 i.2 then
          ∫⁻ X : PooledDraw z i.1 i.2, if pooledPair h∈X.2 (pairBond i.1) then
            ((pooledObservation X).conductance (pooledTest h X).edge : ℝ≥0∞) * Φ (pooledTest h X) else 0
            ∂treeRandomization _ _ (pooled_finite z i.1 i.2) else 0) T ∂(Ord.law p starDim).prod (Ord.law p starDim) := by
  rw [← twoSidedCutMass_endpoint]
  exact named_facing_pairlaw p z Φ

end BRW.Simplified
