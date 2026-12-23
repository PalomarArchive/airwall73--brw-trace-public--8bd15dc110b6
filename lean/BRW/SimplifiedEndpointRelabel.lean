module

public import BRW.SimplifiedEndpointSites
public import BRW.SimplifiedEndpointTruePairs
public import BRW.SimplifiedNamedBoundary

@[expose] public section

/-! Transport the true matching of the uncut endpoint tree to the ordinary
coordinates. The map respects the physical bipartition on each bond. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- Terminal equivalence from the uncut sample to the two ordinary components. -/
def toPoolPort {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :=
  (nativePortEquiv h).symm.trans (endpointPortEquiv c d)

/-- Star equivalence from the uncut sample to the two ordinary components. -/
def toPoolStar {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :=
  (nativeStarEquiv h).symm.trans (endpointStarEquiv c d)

/-- The ordered physical sites of a native terminal survive the cut and rerooting. -/
theorem toPool_sites {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) (q) :
    let S := pooledSite z c (reversePrefix d (facingStep c))
    ((toPoolPort h q).site S=position 0 ω.2 q.val.1) ∧ ((toPoolPort h q).toward S=position 0 ω.2 q.val.2) := by
  obtain ⟨a,rfl⟩ := (nativePortEquiv h).surjective q
  simpa only [toPoolPort,Equiv.trans_apply,Equiv.symm_apply_apply,nativePort_words] using endpointPort_sites h hz a

/-- The left class at each physical bond has precisely its native terminal population. -/
def endpointLeft {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) (b : Sym2 (Site starDim)) :
    (vacantNetwork ω (endpointDepth c d)).Left b ≃ LeftTerminal (pooledVertices c (reversePrefix d (facingStep c)))
      (pooledSite z c (reversePrefix d (facingStep c))) b :=
  (toPoolPort h).subtypeEquiv fun q ↦ by
    rw [Terminal.bond_eq_site_toward,(toPool_sites h hz q).1,(toPool_sites h hz q).2]
    rfl

/-- Right classes undergo the same physical-site-preserving coordinate change. -/
def endpointRight {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) (b : Sym2 (Site starDim)) :
    (vacantNetwork ω (endpointDepth c d)).Right b ≃ RightTerminal (pooledVertices c (reversePrefix d (facingStep c)))
      (pooledSite z c (reversePrefix d (facingStep c))) b :=
  (toPoolPort h).subtypeEquiv fun q ↦ by
    rw [Terminal.bond_eq_site_toward,(toPool_sites h hz q).1,(toPool_sites h hz q).2]
    rfl

/-- The unordered key of the extra pair identifies both old cut ends uniquely. -/
theorem cutHalves_keys (c d : SpatialCutPrefix) (a b : EndpointPorts c d) :
    let f := reversePrefix d (facingStep c)
    let e := endpointPortEquiv c d
    cutHalves c d a b ↔ s((e a).val,(e b).val)=s((0::c.1.exitWord,false),(1::f.1.exitWord,false)) := by
  let P := endpointPortEquiv c d
  have h := endpoint_leaf_terminals c d
  have hN : (P (nearEnd c d)).val=(0::c.1.exitWord,false) := congrArg Subtype.val h.1
  have hF : (P (farEnd c d)).val=(1::(reversePrefix d (facingStep c)).1.exitWord,false) := congrArg Subtype.val h.2
  have hi : Function.Injective (fun a ↦ (P a).val) := Subtype.val_injective.comp P.injective
  dsimp only
  rw [← hN,← hF,Sym2.eq_iff]
  exact (or_congr (hi.eq_iff.and hi.eq_iff) (hi.eq_iff.and hi.eq_iff)).symm

/-- Reindex a whole array of physical-bond matchings from original to ordinary coordinates. -/
def endpointMatchingMap {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z)
    (M : (vacantNetwork ω (endpointDepth c d)).Draw) : BondDraw (pooledVertices c (reversePrefix d (facingStep c)))
      (pooledSite z c (reversePrefix d (facingStep c))) :=
  fun b ↦ ((endpointLeft h hz b).prodCongr (endpointRight h hz b)).finsetCongr (M b)

/-- The image of all original mandatory pairs is the actual ordinary true matching with the single facing pair inserted. -/
theorem endpointMatching_required {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) :
    let f := reversePrefix d (facingStep c)
    let m := treeTruePairs (pooledVertices c f) (pooledSite z c f) (pooled_finite z c f)
    let G := vacantNetwork ω (endpointDepth c d)
    endpointMatchingMap h hz (G.required (vacantNetwork_finite h)) =
      Function.update m (pairBond c) (insert (pooledPair ((reversed_facing_iff z c d).mpr hz)) (m (pairBond c))) := by
  let f := reversePrefix d (facingStep c)
  let g := poolGeometry z (c,f)
  let G := vacantNetwork ω (endpointDepth c d)
  let face := (reversed_facing_iff z c d).mpr hz
  let m := treeTruePairs (pooledVertices c f) (pooledSite z c f) (pooled_finite z c f)
  have hpair (b) (q : LeftTerminal g.1 g.2 b × RightTerminal g.1 g.2 b) :
      q∈m b ↔ TruePair q.1.val q.2.val := by
    let _ := leftTerminalFintype _ _ b (pooled_finite z c f b)
    let _ := rightTerminalFintype _ _ b (pooled_finite z c f b)
    exact mem_bondTruePairs _ _ b
  funext b; ext e
  let E := (endpointLeft h hz b).prodCongr (endpointRight h hz b)
  obtain ⟨q,rfl⟩ := E.surjective e
  let i := (nativePortEquiv h).symm q.1.val
  let j := (nativePortEquiv h).symm q.2.val
  have hi : q.1.val.val=originalWords c d i := by rw [← nativePort_words h i,Equiv.apply_symm_apply]
  have hj : q.2.val.val=originalWords c d j := by rw [← nativePort_words h j,Equiv.apply_symm_apply]
  have hk : cutHalves c d i j ↔ terminalKeys (g := g) (E q)=terminalKeys (g := g) (pooledPair face) := by
    rw [pooledPair_keys face]; exact cutHalves_keys c d i j
  change E q∈E.finsetCongr (G.required _ b) ↔ E q∈Function.update m _ _ b
  refine (mem_map' E.toEmbedding).trans ?_
  rw [G.mem_required,hi,hj,original_true_pair,hk]
  change (TruePair (E q).1.val (E q).2.val ∨ _) ↔ _
  by_cases hb : b=pairBond c
  · subst b
    rw [Function.update_self,mem_insert]
    refine or_comm.trans (or_congr ?_ (hpair _ (E q)).symm)
    exact ⟨fun he ↦ by
      have hh := terminalKeys_injective g (a₁ := ⟨_,E q⟩) (a₂ := ⟨_,pooledPair face⟩) he
      exact eq_of_heq (Sigma.mk.inj hh).2,fun he ↦ congrArg (terminalKeys (g := g)) he⟩
  · have hn : terminalKeys (g := g) (E q)≠terminalKeys (g := g) (pooledPair face) := fun he ↦
      hb (congrArg Sigma.fst (terminalKeys_injective g (a₁ := ⟨_,E q⟩) (a₂ := ⟨_,pooledPair face⟩) he))
    rw [Function.update_of_ne hb]
    exact (or_iff_left hn).trans (hpair _ (E q)).symm

end BRW.Simplified
