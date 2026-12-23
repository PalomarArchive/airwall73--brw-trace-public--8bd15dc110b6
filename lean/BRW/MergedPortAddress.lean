module

public import BRW.SimplifiedEndpointRayTest
import all BRW.ProofCuttingIdentity

@[expose] public section

/-! The same terminal can be addressed by its owner and neighbour,
or by the child and the bit selecting the end of the edge. Match the
native endpoint data to the actual infinite data before drawing names. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Simplified Cut
open BRW.Cut (WordAdjacent SpatialCutPrefix.wordTerminalRecord SpatialCutPrefix.wordTerminalEquiv)
open BRW.Cut (SpatialCutPrefix.wordTerminalRecord_carrier SpatialCutPrefix.wordTerminalRecord_toward)
open private SpatialCutPrefix.star_iff_childCount SpatialCutPrefix.wordTerminalRecord_true_iff from
  BRW.ProofCuttingIdentity
variable [ambientStar : StarDimension]

abbrev T (ω : SpatialSample starDim) : Set (List ℕ) := kestenTree ω.1
abbrev site (ω : SpatialSample starDim) := position 0 ω.2
abbrev G := vacantNetwork

variable {ω : SpatialSample starDim} {n : ℕ}

theorem positive {w : List ℕ} (hw : w ∈ T ω) :
    IsStar (T ω) w ↔ 0 < kestenDegree ω.1 w := by
  refine (SpatialCutPrefix.star_iff_childCount (kestenDegree ω.1) hw).trans ?_
  refine ⟨?_,Or.inr⟩
  rintro (rfl|h)
  case inr => exact h
  change 0 < kestenDegree ω.1 (spine ω.1 0)
  simpa [kestenDegree] using Nat.zero_lt_of_lt (ω.1.1 0).2.isLt

def toStar (u : (G ω n).Stars) : BRW.Star (T ω) :=
  ⟨u.val,u.property.1.1,(positive u.property.1.1).mpr u.property.2⟩

def toPort (q : (G ω n).Ends) : Terminal (T ω) :=
  (SpatialCutPrefix.wordTerminalEquiv (kestenDegree ω.1)).symm
    ⟨toStar (ω := ω) (n := n) ⟨q.val.1,q.property.1,q.property.2.2.1⟩,
      ⟨q.val.2,q.property.2.1.1,q.property.2.2.2⟩⟩

def address (ω : SpatialSample starDim) (u : Terminal (T ω)) :=
  let q := SpatialCutPrefix.wordTerminalRecord (kestenDegree ω.1) u
  (q.1.val,q.2.val)

theorem address_owner (u : Terminal (T ω)) : (address ω u).1 = u.carrier.val :=
  congrArg Subtype.val (SpatialCutPrefix.wordTerminalRecord_carrier _ u)

theorem address_neighbour (u : Terminal (T ω)) :
    (address ω u).2 = if u.val.2 = true then u.val.1.dropLast else u.val.1 :=
  SpatialCutPrefix.wordTerminalRecord_toward _ u

theorem address_injective (ω : SpatialSample starDim) : Function.Injective (address ω) := by
  intro a b he
  apply (SpatialCutPrefix.wordTerminalEquiv (kestenDegree ω.1)).injective
  have aux (x y : (s : BRW.Star (T ω)) × {w : List ℕ // w ∈ T ω ∧ WordAdjacent s.val w})
      (h : (x.1.val,x.2.val) = (y.1.val,y.2.val)) : x = y := by
    rcases x with ⟨x,u⟩
    rcases y with ⟨y,v⟩
    have hh : x = y := Subtype.ext (congrArg Prod.fst h)
    subst y
    exact congrArg (Sigma.mk x) (Subtype.ext (congrArg Prod.snd h))
  exact aux _ _ he

theorem address_toPort (q : (G ω n).Ends) : address ω (toPort q) = q.val := by
  let r := SpatialCutPrefix.wordTerminalEquiv (kestenDegree ω.1)
  let u : (G ω n).Stars := ⟨q.val.1,q.property.1,q.property.2.2.1⟩
  let i : (s : BRW.Star (T ω)) × {w : List ℕ // w ∈ T ω ∧ WordAdjacent s.val w} :=
    ⟨toStar u,⟨q.val.2,q.property.2.1.1,q.property.2.2.2⟩⟩
  exact congrArg (fun v ↦ (v.1.val,v.2.val)) (r.apply_symm_apply i)

theorem toPort_injective (ω : SpatialSample starDim) (n : ℕ) :
    Function.Injective (toPort (ω := ω) (n := n)) := by
  intro q r he
  apply Subtype.ext
  rw [← address_toPort q,← address_toPort r,he]

theorem true_pair (q r : (G ω n).Ends) : TruePair (toPort q) (toPort r) ↔ q.val = r.val.swap := by
  have hh : TruePair (toPort q) (toPort r) ↔
      (address ω (toPort q)).1 = (address ω (toPort r)).2 ∧
      (address ω (toPort q)).2 = (address ω (toPort r)).1 :=
    SpatialCutPrefix.wordTerminalRecord_true_iff (kestenDegree ω.1) _ _
  rw [hh,address_toPort,address_toPort]
  exact ⟨fun h ↦ Prod.ext h.1 h.2,fun h ↦ ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem port_owner (q : (G ω n).Ends) : (toPort q).carrier.val = q.val.1 := by
  rw [← address_owner (ω := ω),address_toPort]

theorem toward (u : Terminal (T ω)) :
    u.toward (site ω) = site ω (address ω u).2 := by
  rw [address_neighbour,Terminal.toward,apply_ite (site ω)]

theorem port_bond (q : (G ω n).Ends) :
    (toPort q).bond (site ω) = s(site ω q.val.1,site ω q.val.2) := by
  rw [Terminal.bond_eq_site_toward,Terminal.site,port_owner,toward,address_toPort]

end BRW.Merged.Ports
