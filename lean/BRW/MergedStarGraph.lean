module

public import BRW.MergedNetwork
public import BRW.MergedStarDraw
public import BRW.StarNetworkProperties

@[expose] public section

/-! The observed network as a locally finite labelled network on names.
Unused names have no incident edges. Parallel edges retain both terminal
identities and conductance 4 N. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified.Segment
variable [ambientStar : StarDimension]

def ends (e : NamedEdge starDim) : Name × Name := (e.1.carrier,e.2.carrier)

def touch (D : Observations starDim) (a : Name) : Set D.pairs :=
  {e | e.val.1.carrier = a ∨ e.val.2.carrier = a}

structure Geometry (D : Observations starDim) : Prop where
  inc : ∀ a, (touch D a).Finite
  pos : ∀ e ∈ D.pairs, 0 < D.conductance e

theorem geometry_of_draw {ω : SpatialSample starDim} (u : Draw ω)
    (hf : FiniteFibers ω) (hi : Function.Injective u.1) : Geometry (observed ω u) := by
  let D := observed ω u
  constructor
  · intro a
    let F := {x ∈ D.stars | x.1 = a}
    have hF : F.Subsingleton := by
      rintro _ ⟨⟨s,rfl⟩,hs⟩ _ ⟨⟨t,rfl⟩,ht⟩
      have he : s = t := Sum.inl.inj (hi (hs.trans ht.symm))
      rw [he]
    have h := hF.finite.biUnion (fun v _ ↦
      (show (D.network.incident v).Finite from finite_incident_candidates
        (hr := root_mem_ordinaryTree _) (f := u.1) (M := u.2) v))
    apply (h.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    intro e he
    have hv (v : Name × Site starDim) (hv : v ∈ D.network.endpoints e.val) (ha : v.1 = a) :
        e.val ∈ ⋃ v ∈ F, D.network.incident v :=
      Set.mem_biUnion (show v ∈ F from ⟨candidate_endpoints_mem
        (hr := root_mem_ordinaryTree _) (f := u.1) (M := u.2) e.property hv,ha⟩)
        ⟨e.property,hv⟩
    rcases he with ha|ha
    · exact hv _ (Sym2.mem_iff.mpr (Or.inl rfl)) ha
    · exact hv _ (Sym2.mem_iff.mpr (Or.inr rfl)) ha
  · exact fun _ he ↦ candidate_conductance_pos
      (hr := root_mem_ordinaryTree _) (f := u.1) (M := u.2) hf he

variable {D : Observations starDim}

theorem Realized.geometry {x : Sample} (h : Realized x) : Geometry (publicData x) := by
  obtain ⟨hf,u,hi,_,he,_⟩ := h
  rw [he]
  exact geometry_of_draw u hf hi

def net (h : Geometry D) : Network Name D.pairs where
  ends e := ends e.val
  inc a := (h.inc a).toFinset
  mem_inc a _ := (h.inc a).mem_toFinset
  c e := D.conductance e.val
  pos e := Nat.cast_pos.mpr (h.pos _ e.property)

def sep (A : Set Name) (e : NamedEdge starDim) :=
  (e.1.carrier ∈ A ∧ e.2.carrier ∉ A) ∨ (e.2.carrier ∈ A ∧ e.1.carrier ∉ A)

theorem cut_sign (A : Finset Name) (e : NamedEdge starDim) :
    cutSign ends A e ≠ 0 ↔ sep A e := by
  by_cases h : e.1.carrier ∈ A <;> by_cases k : e.2.carrier ∈ A <;>
    simp [cutSign,ends,sep,h,k]

theorem cut_conductance (h : Geometry D) (A : Finset Name) :
    cutConductance D A = ENNReal.ofReal ((net h).kappa A) := by
  let w (e : NamedEdge starDim) : ℝ≥0∞ := if sep A e then D.conductance e else 0
  have he : cutConductance D A = ∑' e : D.pairs, w e.val := by
    rw [cutConductance,tsum_subtype (crossing D A) (fun e ↦ (D.conductance e : ℝ≥0∞)),
      tsum_subtype D.pairs w]
    apply tsum_congr
    intro e
    change (D.pairs ∩ {f | sep A f}).indicator _ e = _
    by_cases hp : e ∈ D.pairs <;> simp [Set.indicator_apply,w,hp]
  rw [he,tsum_eq_sum (s := (net h).edgesAt A),Network.kappa,
    ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ by
      split <;> first | exact le_rfl | exact ((net h).pos e).le)]
  · apply sum_congr rfl
    intro e _
    change w e.val = ENNReal.ofReal (if cutSign ends A e.val = 0 then 0 else
      (D.conductance e.val : ℝ))
    by_cases hc : cutSign ends A e.val = 0
    · simp [w,hc,mt (cut_sign A e.val).mpr (not_not.mpr hc)]
    · simp [w,hc,(cut_sign A e.val).mp hc]
  · intro e he
    exact if_neg fun hs ↦ (cut_sign A e.val).mpr hs ((net h).sign_zero he)

end BRW.Merged.Star
