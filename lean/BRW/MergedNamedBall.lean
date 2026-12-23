module

public import BRW.MergedGraphBall
public import BRW.MergedFiniteSides

@[expose] public section

/-! The graph ball assertion at the start of §8.1. Transfer a path
in the hidden tree to a walk in the *given* labelled Gamma network by
using equality of the observations. Names are only used as identifiers. -/

noncomputable section
open LatticeProb Finset
open scoped Classical

namespace BRW.Merged
open Simplified.Dimer Colonies
variable {d : ℕ} [NeZero d] {hd : 2 ≤ d} {Z W : MarkedInput d} (h : Good hd Z)

theorem Good.bond_adj {C D : Colon Z.1} {x y : Site d}
    (hb : (sampledObservation hd Z).hasBond (nameAt Z C) (nameAt Z D) (x,y)) :
    (gammaNet Z.1 h.localFinite).Adj C D := by
  rw [Network.adj_iff]
  obtain ⟨u,v,⟨C',hc⟩,⟨D',hd'⟩,hb⟩ := hb
  change (nameAt Z C',colonyBase 0 Z.1 C') = (nameAt Z C,u) at hc
  change (nameAt Z D',colonyBase 0 Z.1 D') = (nameAt Z D,v) at hd'
  obtain ⟨hc₁,rfl⟩ := Prod.mk.inj hc
  obtain ⟨hd₁,rfl⟩ := Prod.mk.inj hd'
  have he : C' = C := nameAt_injective Z h.names hc₁
  have he' : D' = D := nameAt_injective Z h.names hd₁
  subst C' D'
  rcases forward_or_reverse (physicalBond_fields hb).2.2 with hf|hf
  · exact ⟨⟨((C,D),x,y),hb,hf⟩,Or.inl rfl⟩
  · exact ⟨⟨((D,C),y,x),reverse_join hb,hf⟩,Or.inr rfl⟩

theorem Good.move (he : sampledObservation hd W = sampledObservation hd Z)
    {C D : Colon Z.1} {w : List ℕ} {j : ℕ} (hw : w ++ [j] ∈ kestenTree W.1.1)
    (hc : nameAt Z C = wordName W w) (hd' : nameAt Z D = wordName W (w++[j])) :
    C = D ∨ (gammaNet Z.1 h.localFinite).Adj C D := by
  by_cases hn : C = D
  · exact Or.inl hn
  right
  let u : Particle W.1.1 := ⟨w,Descriptive.Tree.mem_of_append hw⟩
  let v : Particle W.1.1 := ⟨w++[j],hw⟩
  have hne : colonyOf 0 W.1 u ≠ colonyOf 0 W.1 v := by
    intro ha
    apply hn
    apply nameAt_injective Z h.names
    exact hc.trans ((congrArg (nameAt W) ha).trans hd'.symm)
  apply h.bond_adj (x := position 0 W.1.2 u.val) (y := position 0 W.1.2 v.val)
  rw [← he,hc,hd']
  exact ⟨_,_,⟨colonyOf 0 W.1 u,rfl⟩,⟨colonyOf 0 W.1 v,rfl⟩,
    tree_join (u := u) (v := v) (.inl ⟨j,rfl⟩) hne⟩

theorem Good.side_connected (he : sampledObservation hd W = sampledObservation hd Z)
    {A : Finset (Colon Z.1)} {n : ℕ} (ha : namedSide Z A = rayRootNames W n)
    (C : Colon Z.1) (hc : C ∈ A) :
    (gammaNet Z.1 h.localFinite).Inside A (gammaRoot Z.1) C := by
  have hu := (namedSide_mem Z h.names).mpr hc
  rw [ha,ray_name_mem] at hu
  obtain ⟨w,hw,hn⟩ := hu
  induction w using List.reverseRecOn generalizing C with
  | nil =>
    have hr : wordName W [] = nameAt Z (gammaRoot Z.1) := congrArg MarkedObservation.rootName he
    rw [nameAt_injective Z h.names (hn.symm.trans hr)]
    exact .refl
  | append_singleton w j ih =>
    have hh : W ∈ rootWord n w :=
      ⟨Descriptive.Tree.mem_of_append hw.1, fun hpre ↦ hw.2 (hpre.trans (List.prefix_append _ _))⟩
    have hm : wordName W w ∈ namedSide Z A := by
      rw [ha,ray_name_mem]
      exact ⟨w,hh,rfl⟩
    obtain ⟨D,hd',he'⟩ := hm
    have hi := ih D hd' hh he'.symm
    rcases h.move he hw.1 he' hn.symm with eq|adj
    · exact eq ▸ hi
    · exact Relation.ReflTransGen.tail hi ⟨adj,hc⟩

theorem Good.side_in_ball (he : sampledObservation hd W = sampledObservation hd Z)
    {A : Finset (Colon Z.1)} {t n : ℕ} (hA : A ∈ h.candidates t)
    (ha : namedSide Z A = rayRootNames W n) :
    A ⊆ (gammaNet Z.1 h.localFinite).graphBall (gammaRoot Z.1) t :=
  Network.connected_subset_ball _ (h.conditions hA).1 (h.side_connected he ha)
    (h.conditions hA).2.1

end BRW.Merged
