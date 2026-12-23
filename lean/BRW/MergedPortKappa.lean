module

public import BRW.MergedPortRead

@[expose] public section

/-! The lower bound κ ≥ 1 for actual cuts of the native finite
endpoint experiment. We work on a single event for the whole path. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Simplified Cut
variable [ambientStar : StarDimension] {ω : SpatialSample starDim} {n : ℕ}
  (hf : (G ω n).vertices.Finite)

instance native_probability : IsProbabilityMeasure ((G ω n).law hf) := by
  let _ := (G ω n).finite_ends hf
  let _ (b) : Fintype ((G ω n).Left b) := Fintype.ofFinite _
  let _ (b) : Fintype ((G ω n).Right b) := Fintype.ofFinite _
  let _ := Shearer.independentCompletions_probability _ ((G ω n).required_matching hf)
  unfold VacantNetwork.law
  infer_instance

theorem native_good :
    ∀ᵐ X ∂(G ω n).law hf, Function.Injective X.1 ∧ ∀ b, (G ω n).required hf b ⊆ X.2 b := by
  let _ := (G ω n).finite_ends hf
  let _ (b) : Fintype ((G ω n).Left b) := Fintype.ofFinite _
  let _ (b) : Fintype ((G ω n).Right b) := Fintype.ofFinite _
  let _ := Shearer.independentCompletions_probability _ ((G ω n).required_matching hf)
  unfold VacantNetwork.law
  refine (Measure.quasiMeasurePreserving_fst.ae (names_injective_ae _)).and ?_
  exact Measure.quasiMeasurePreserving_snd.ae
    ((Shearer.independentCompletions_good _ ((G ω n).required_matching hf)).mono
      fun _ h b ↦ (h b).2)

variable (X : (G ω n).Names × (G ω n).Draw) (i : Fin n)

theorem native_pair (hkeep : ∀ b, (G ω n).required hf b ⊆ X.2 b) :
    (vacantRayTest ω n i X).edge ∈ (vacantRayTest ω n i X).observations.pairs := by
  let u := (vacantSpineEnds ω n i).1
  let v := (vacantSpineEnds ω n i).2
  let x := (G ω n).site u.val.1
  let y := (G ω n).site u.val.2
  let b := s(x,y)
  have hn : x ≠ y := by
    have ha := ((spineParentTerminal ω.1 i).site_adj_toward 0 ω.2).ne
    rw [← first (ω := ω) i] at ha
    change (toPort u).site (site ω) ≠ (toPort u).toward (site ω) at ha
    rw [Terminal.site,port_owner,toward,address_toPort] at ha
    exact ha
  dsimp only [vacantRayTest]
  split
  · rename_i h
    change x = (bondEnds b).1 at h
    let q : (G ω n).Left b × (G ω n).Right b :=
      (⟨u,rfl,h⟩,⟨v,Sym2.eq_swap,fun hy ↦ hn (h.trans hy.symm)⟩)
    exact ⟨b,q,hkeep b (((G ω n).mem_required hf b q).mpr rfl),rfl⟩
  · rename_i h
    change x ≠ (bondEnds b).1 at h
    have hm : (bondEnds b).1 ∈ s(x,y) := by
      have hm : (bondEnds b).1 ∈ s((bondEnds b).1,(bondEnds b).2) := Sym2.mem_mk_left _ _
      rw [bondEnds_mk] at hm
      exact hm
    have hy := ((Sym2.mem_iff.mp hm).resolve_left (Ne.symm h)).symm
    let q : (G ω n).Left b × (G ω n).Right b := (⟨v,Sym2.eq_swap,hy⟩,⟨u,rfl,h⟩)
    exact ⟨b,q,hkeep b (((G ω n).mem_required hf b q).mpr rfl),rfl⟩

theorem parent_in :
    X.1 (.inl (vacantSpineStar ω n i.val i.isLt.le)) ∈ (vacantRayTest ω n i X).rootSide :=
  ⟨_,fun h ↦ by have hl := h.length_le; simp [vacantSpineStar] at hl,rfl⟩

theorem native_cross (hx : Function.Injective X.1)
    (hkeep : ∀ b, (G ω n).required hf b ⊆ X.2 b) :
    (vacantRayTest ω n i X).edge ∈ crossing (vacantRayTest ω n i X).observations
      (vacantRayTest ω n i X).rootSide := by
  have hout : X.1 (.inl (vacantSpineStar ω n (i.val+1) i.isLt)) ∉
      (vacantRayTest ω n i X).rootSide := by
    rintro ⟨v,hv,he⟩
    have ha : v = vacantSpineStar ω n (i.val+1) i.isLt := Sum.inl.inj (hx he)
    subst v
    exact hv (List.prefix_refl _)
  refine ⟨native_pair hf X i hkeep,?_⟩
  dsimp only [vacantRayTest]
  split
  · exact Or.inl ⟨parent_in X i,hout⟩
  · exact Or.inr ⟨parent_in X i,hout⟩

theorem native_kappa :
    ∀ᵐ X ∂(G ω n).law hf, ∀ i : Fin n, 1 ≤ cutConductance
      (vacantRayTest ω n i X).observations (vacantRayTest ω n i X).rootSide := by
  filter_upwards [native_good hf] with Y h j
  let u := vacantRayTest ω n j Y
  have hc := native_cross hf Y j h.1 h.2
  have ht : u.edge.1 ∈ u.observations.terminals := by
    obtain ⟨_,q,_,he⟩ := hc.1
    exact ⟨q.1.val,congrArg Prod.fst he⟩
  let _ := (G ω n).finite_ends hf
  have hf' : u.observations.terminals.Finite := Set.finite_range _
  have hm : (u.observations.terminalsOn u.edge.1.bond).Finite :=
    hf'.subset fun _ h ↦ h.1
  have hp := (Set.ncard_pos hm).mpr ⟨u.edge.1,ht,rfl⟩
  refine le_trans ?_ (ENNReal.le_tsum (f := fun q : crossing u.observations u.rootSide ↦
    (u.observations.conductance q.val : ℝ≥0∞)) ⟨u.edge,hc⟩)
  change 1 ≤ ((4 * (u.observations.terminalsOn u.edge.1.bond).ncard : ℕ) : ℝ≥0∞)
  exact_mod_cast (show 1 ≤ 4 * (u.observations.terminalsOn u.edge.1.bond).ncard by omega)

end BRW.Merged.Ports
