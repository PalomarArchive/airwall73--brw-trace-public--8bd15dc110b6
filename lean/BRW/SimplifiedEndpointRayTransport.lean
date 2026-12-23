module

public import BRW.SimplifiedEndpointRandomization
public import BRW.SimplifiedEndpointRayTest

@[expose] public section

/-! The distinguished edge, its entire root side and all observable data
agree pointwise under the joint endpoint-to-forest transport. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- An edge at the cut depth has precisely the two original words of the two marked terminal records. -/
theorem native_spine_ends {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d)
    (i : Fin (endpointDepth c d)) (hi : c.1.exitWord.length=i.val+1) :
    vacantSpineEnds ω _ i=(nativePortEquiv h (nearEnd c d),nativePortEquiv h (farEnd c d)) := by
  have hchild : spine ω.1 (i.val+1)=c.1.exitWord := hi ▸ h.2.1.1
  have hparent : spine ω.1 i.val=c.1.exitWord.dropLast := by rw [← hchild,spine,List.dropLast_concat]
  apply Prod.ext <;> apply Subtype.ext <;> rw [nativePort_words]
  · change (spine ω.1 i.val,spine ω.1 (i.val+1))=(c.1.exitWord.dropLast,c.1.exitWord++[])
    simp [hparent,hchild]
  · change (spine ω.1 (i.val+1),spine ω.1 i.val)=(c.1.exitWord++[],c.1.exitWord.dropLast)
    simp [hparent,hchild]

/-- The public root component in the actual tree is exactly the near component in the pooled forest. -/
theorem endpoint_side {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d)
    (i : Fin (endpointDepth c d)) (hi : c.1.exitWord.length=i.val+1) (N : (vacantNetwork ω (endpointDepth c d)).Names) :
    (fun s : (vacantNetwork ω (endpointDepth c d)).Stars ↦ N (.inl s)) '' {s | ¬spine ω.1 (i.val+1) <+: s.val} =
      (fun s : Star (pooledVertices c (reversePrefix d (facingStep c)) : Set _) ↦ endpointNamesMap h N (.inl s)) '' {s | s.val.head?=some 0} := by
  have hchild : spine ω.1 (i.val+1)=c.1.exitWord := hi ▸ h.2.1.1
  have side (s : EndpointStars c d) : (¬spine ω.1 (i.val+1) <+: (nativeStarEquiv h s).val) ↔ (endpointStarEquiv c d s).val.head?=some 0 := by
    rw [hchild,nativeStar_word]
    change _ ↔ (poolStarEquiv c _ _).val.head?=some 0
    rw [poolStar_word]
    cases s with
    | inl u => exact iff_of_true ((c.1.rootSide _).mp u.property.1).2 rfl
    | inr u => exact iff_of_false (fun hn ↦ hn (List.prefix_append ..)) (by change (some 1 : Option ℕ) ≠ some 0; decide)
  ext y
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨u,rfl⟩ := (nativeStarEquiv h).surjective s
    exact ⟨_,(side u).mp hs,(endpoint_name_read h N).1 u⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨u,rfl⟩ := (endpointStarEquiv c d).surjective s
    exact ⟨_,(side u).mpr hs,((endpoint_name_read h N).1 u).symm⟩

/-- The distinguished pair is seen in exactly the same lexicographic orientation on the original and the reconnected drawings. -/
theorem endpoint_edge {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) (i : Fin (endpointDepth c d))
    (hi : c.1.exitWord.length=i.val+1) (X) :
    (vacantRayTest ω _ i X).edge=(pooledTest ((reversed_facing_iff z c d).mpr hz)
      (Prod.map (endpointNamesMap h) (endpointMatchingMap h hz) X)).edge := by
  let f := reversePrefix d (facingStep c)
  let face := (reversed_facing_iff z c d).mpr hz
  let G := vacantNetwork ω (endpointDepth c d)
  let S := pooledSite z c f
  let N := endpointNamesMap h X.1
  let n := parentTerminal (pooled_leaf_edges c f).1
  let a := parentTerminal (pooled_leaf_edges c f).2
  have read (t) : namedTerminal S N (endpointPortEquiv c d t)=G.record X.1 (nativePortEquiv h t) := by
    simpa only [toPoolPort,Equiv.trans_apply,Equiv.symm_apply_apply] using endpoint_named_record h hz X.1 (nativePortEquiv h t)
  have h₁ : G.record X.1 (nativePortEquiv h (nearEnd c d))=namedTerminal S N n := (read _).symm.trans (congrArg (namedTerminal S N) (endpoint_leaf_terminals c d).1)
  have h₂ : G.record X.1 (nativePortEquiv h (farEnd c d))=namedTerminal S N a := (read _).symm.trans (congrArg (namedTerminal S N) (endpoint_leaf_terminals c d).2)
  change (if (G.record X.1 (vacantSpineEnds ω _ i).1).site=_ then _ else _)=namedPair S N (forgetBondPair (pooledPair face))
  rw [native_spine_ends h i hi]
  dsimp only [Prod.fst,Prod.snd]
  rw [h₁,h₂,namedTerminal_bond]
  rcases (pooled_oriented face).choose_spec.choose_spec with he | he
  · have hl : (pooledPair face).1.val=n := he.1
    have hr : (pooledPair face).2.val=a := he.2
    have hs : n.site S=(bondEnds (n.bond S)).1 := by rw [← hl,(pooledPair face).1.property.1]; exact (pooledPair face).1.property.2
    have hs' : (namedTerminal S N n).site=(bondEnds (n.bond S)).1 := hs
    rw [ite_eq_left hs']; exact Prod.ext (congrArg (namedTerminal S N) hl.symm) (congrArg (namedTerminal S N) hr.symm)
  · have hl : (pooledPair face).1.val=a := he.1
    have hr : (pooledPair face).2.val=n := he.2
    have hs : n.site S≠(bondEnds (n.bond S)).1 := by rw [← hr,(pooledPair face).2.property.1]; exact (pooledPair face).2.property.2
    have hs' : (namedTerminal S N n).site≠(bondEnds (n.bond S)).1 := hs
    rw [ite_eq_right hs']; exact Prod.ext (congrArg (namedTerminal S N) hl.symm) (congrArg (namedTerminal S N) hr.symm)

/-- The full uncut public test equals the reconnected test pointwise, on every auxiliary outcome. -/
theorem vacantRayTest_transport {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) (i : Fin (endpointDepth c d))
    (hi : c.1.exitWord.length=i.val+1) (X) :
    vacantRayTest ω _ i X=pooledTest ((reversed_facing_iff z c d).mpr hz)
      (Prod.map (endpointNamesMap h) (endpointMatchingMap h hz) X) := by
  have hr : vacantSpineStar ω (endpointDepth c d) 0 (Nat.zero_le _) = nativeStarEquiv h (.inl (componentRoot c)) := by
    apply Subtype.ext; rw [nativeStar_word]; rfl
  change TestInput.mk _ _ _ = TestInput.mk _ _ _
  rw [TestInput.mk.injEq]
  exact ⟨hr ▸ (endpoint_observe h hz X).symm,endpoint_side h i hi X.1,endpoint_edge h hz i hi X⟩

end BRW.Simplified
