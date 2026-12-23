module

public import BRW.MergedTransfer
public import BRW.SimplifiedDimerBoundaryWindow

@[expose] public section

/-! The named outward boundary is the exact image of the unoriented
Gamma cut under the choice of outward orientation. The choice retains
the two physical sites as well as both colony names. -/

noncomputable section
open LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer Simplified.Segment
variable {d : ℕ} [NeZero d]

abbrev Directed (d : ℕ) := Name × Name × Site d × Site d

def namedBoundary (D : MarkedObservation d) (B : Set Name) : Set (Directed d) :=
  {e | e.1 ∈ B ∧ e.2.1 ∉ B ∧ D.hasBond e.1 e.2.1 e.2.2}

variable (hd : 2 ≤ d) (Z : MarkedInput d) (hl : LocFin Z.1)

def nameAt (C : Colon Z.1) := Z.2.1 (colonyKey 0 Z.1 C)

theorem nameAt_injective (hn : Function.Injective Z.2.1) : Function.Injective (nameAt Z) :=
  hn.comp (colonyKey_injective 0 Z.1)

def namedSide (A : Finset (Colon Z.1)) : Set Name := nameAt Z '' (A : Set (Colon Z.1))

theorem namedSide_mem (hn : Function.Injective Z.2.1) {C : Colon Z.1} {A : Finset (Colon Z.1)} :
    nameAt Z C ∈ namedSide Z A ↔ C ∈ A :=
  ⟨fun ⟨_,hc,he⟩ ↦ (nameAt_injective Z hn he) ▸ hc,fun h ↦ ⟨C,h,rfl⟩⟩

theorem namedSide_injective (hn : Function.Injective Z.2.1) : Function.Injective (namedSide Z) :=
  fun _ _ he ↦ coe_injective (Set.image_injective.mpr (nameAt_injective Z hn) he)

theorem namedSide_card (hn : Function.Injective Z.2.1) (A : Finset (Colon Z.1)) :
    (namedSide Z A).ncard = A.card := by
  rw [namedSide, ← coe_image, Set.ncard_coe_finset,card_image_of_injective _ (nameAt_injective Z hn)]

def crossing (A : Finset (Colon Z.1)) : Finset (GammaEdge Z.1) :=
  ((gammaNet Z.1 hl).edgesAt A).filter (fun e ↦ cutSign (gammaNet Z.1 hl).ends A e ≠ 0)

theorem mem_crossing (A : Finset (Colon Z.1)) (e : GammaEdge Z.1) :
    e ∈ crossing Z hl A ↔ (e.val.1.1 ∈ A ∧ e.val.1.2 ∉ A) ∨ (e.val.1.2 ∈ A ∧ e.val.1.1 ∉ A) := by
  rw [crossing,mem_filter,Network.mem_edgesAt,cutSign]
  change (e.val.1.1 ∈ A ∨ e.val.1.2 ∈ A) ∧
    ((if e.val.1.1 ∈ A then (1:ℝ) else 0) - (if e.val.1.2 ∈ A then 1 else 0) ≠ 0) ↔ _
  by_cases h : e.val.1.1 ∈ A <;> by_cases g : e.val.1.2 ∈ A <;> simp [h,g]

def positiveBond (e : GammaEdge Z.1) : Directed d :=
  (nameAt Z e.val.1.1,nameAt Z e.val.1.2,e.val.2)

def negativeBond (e : GammaEdge Z.1) : Directed d :=
  (nameAt Z e.val.1.2,nameAt Z e.val.1.1,e.val.2.swap)

def outward (A : Finset (Colon Z.1)) (e : GammaEdge Z.1) : Directed d :=
  if e.val.1.1 ∈ A then positiveBond Z e else negativeBond Z e

theorem positive_injective (hn : Function.Injective Z.2.1) : Function.Injective (positiveBond Z) := by
  intro e f he
  obtain ⟨ha,hb,hc⟩ : nameAt Z e.val.1.1 = nameAt Z f.val.1.1 ∧
      nameAt Z e.val.1.2 = nameAt Z f.val.1.2 ∧ e.val.2 = f.val.2 := by
    simpa only [positiveBond,Prod.mk.injEq] using he
  exact Subtype.ext (Prod.ext (Prod.ext (nameAt_injective Z hn ha) (nameAt_injective Z hn hb)) hc)

theorem negative_injective (hn : Function.Injective Z.2.1) : Function.Injective (negativeBond Z) := by
  intro e f he
  apply positive_injective Z hn
  exact congrArg (fun q : Directed d ↦ (q.2.1,q.1,q.2.2.swap)) he

theorem positive_ne_negative (e f : GammaEdge Z.1) : positiveBond Z e ≠ negativeBond Z f := by
  intro he
  have h : e.val.2 = f.val.2.swap := congrArg (fun q ↦ q.2.2) he
  have hf : Forward e.val.2.1 e.val.2.2 := e.property.2
  rw [h] at hf
  exact f.property.2.asymm hf

theorem outward_injective (hn : Function.Injective Z.2.1) (A : Finset (Colon Z.1)) :
    Function.Injective (outward Z A) := by
  intro e f h
  unfold outward at h
  split_ifs at h
  · exact positive_injective Z hn h
  · exact (positive_ne_negative Z _ _ h).elim
  · exact (positive_ne_negative Z _ _ h.symm).elim
  · exact negative_injective Z hn h

theorem outward_mem (hn : Function.Injective Z.2.1) {A : Finset (Colon Z.1)}
    {e : GammaEdge Z.1} (he : e ∈ crossing Z hl A) :
    outward Z A e ∈ namedBoundary (sampledObservation hd Z) (namedSide Z A) := by
  rcases (mem_crossing Z hl A e).mp he with ⟨h,g⟩|⟨h,g⟩
  · rw [outward,ite_eq_left h]
    exact ⟨(namedSide_mem Z hn).mpr h,mt (namedSide_mem Z hn).mp g,
      _,_,⟨e.val.1.1,rfl⟩,⟨e.val.1.2,rfl⟩,e.property.1⟩
  · rw [outward,ite_eq_right g]
    exact ⟨(namedSide_mem Z hn).mpr h,mt (namedSide_mem Z hn).mp g,
      _,_,⟨e.val.1.2,rfl⟩,⟨e.val.1.1,rfl⟩,reverse_join e.property.1⟩

theorem namedBoundary_eq (hn : Function.Injective Z.2.1) (A : Finset (Colon Z.1)) :
    namedBoundary (sampledObservation hd Z) (namedSide Z A) =
      ↑((crossing Z hl A).image (outward Z A)) := by
  ext q
  rw [mem_coe,mem_image]
  constructor
  · rcases q with ⟨a,b,x,y⟩
    rintro ⟨ha,hb,u,v,⟨C,hC⟩,⟨D,hD⟩,h⟩
    change (nameAt Z C,colonyBase 0 Z.1 C) = (a,u) at hC
    change (nameAt Z D,colonyBase 0 Z.1 D) = (b,v) at hD
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hC
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hD
    have hi : C ∈ A := (namedSide_mem Z hn).mp ha
    have ho : D ∉ A := mt (namedSide_mem Z hn).mpr hb
    rcases forward_or_reverse (physicalBond_fields h).2.2 with hxy|hyx
    · let e : GammaEdge Z.1 := ⟨((C,D),x,y),h,hxy⟩
      exact ⟨e,(mem_crossing Z hl A e).mpr (.inl ⟨hi,ho⟩),ite_eq_left hi⟩
    · let e : GammaEdge Z.1 := ⟨((D,C),y,x),reverse_join h,hyx⟩
      exact ⟨e,(mem_crossing Z hl A e).mpr (.inr ⟨hi,ho⟩),ite_eq_right ho⟩
  · rintro ⟨e,he,rfl⟩
    exact outward_mem hd Z hl hn he

theorem gamma_kappa (A : Finset (Colon Z.1)) :
    (gammaNet Z.1 hl).kappa A = (crossing Z hl A).card := by
  rw [Network.kappa,crossing,card_eq_sum_ones,sum_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  change (if cutSign (gammaNet Z.1 hl).ends A e = 0 then 0 else (1:ℝ)) = _
  by_cases hc : cutSign (gammaNet Z.1 hl).ends A e = 0 <;> simp [hc]

theorem namedBoundary_card (hn : Function.Injective Z.2.1) (A : Finset (Colon Z.1)) :
    (namedBoundary (sampledObservation hd Z) (namedSide Z A)).ncard = (crossing Z hl A).card := by
  rw [namedBoundary_eq hd Z hl hn,Set.ncard_coe_finset,card_image_of_injective _ (outward_injective Z hn A)]

end BRW.Merged
