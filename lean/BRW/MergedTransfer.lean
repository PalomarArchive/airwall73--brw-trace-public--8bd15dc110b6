module

public import BRW.MergedTrace
public import BRW.SimplifiedDimers

@[expose] public section

/-! Dec23 Lemma 7.1. The vertices here are the actual connected components
of internal genealogical edges. Two labels may have the same colony pair.
Unvisited bonds between occupied dimers are included. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer
variable {d : ℕ} [NeZero d] (ω : SpatialSample d)

abbrev Colon := Colony 0 ω

abbrev GammaLabel := (Colon ω × Colon ω) × Site d × Site d

abbrev GammaEdge := {q : GammaLabel ω //
  q.2 ∈ joiningBonds q.1.1 q.1.2 ∧ Forward q.2.1 q.2.2}

def LocFin := ∀ C : Colon ω, {D | (joiningBonds C D).Nonempty}.Finite

theorem reverse_join {a b x y : Site d} (h : (x,y) ∈ bonds a b) : (y,x) ∈ bonds b a := by
  by_cases he : a = b
  · simp [bonds,he] at h
  rw [bonds, ite_eq_right he] at h
  rw [bonds, ite_eq_right (Ne.symm he)]
  obtain ⟨hm,ha⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,ha.symm⟩

theorem finite_gamma_inc (hl : LocFin ω) (C : Colon ω) :
    {e : GammaEdge ω | e.val.1.1 = C ∨ e.val.1.2 = C}.Finite := by
  let F (D : Colon ω) : Set (GammaLabel ω) :=
    (fun b ↦ ((C,D),b)) '' (joiningBonds C D : Set (Site d × Site d)) ∪
    (fun b ↦ ((D,C),b)) '' (joiningBonds D C : Set (Site d × Site d))
  have hF (D) : (F D).Finite :=
    ((joiningBonds C D).finite_toSet.image _).union ((joiningBonds D C).finite_toSet.image _)
  apply (((hl C).biUnion fun D _ ↦ hF D).preimage (f := fun e : GammaEdge ω ↦ e.val)
    Subtype.val_injective.injOn).subset
  rintro ⟨⟨⟨D,E⟩,b⟩,hb,_⟩ (h | h) <;> apply Set.mem_iUnion₂.mpr
  · change D = C at h
    subst D
    exact ⟨E,⟨b,hb⟩,Or.inl ⟨b,hb,rfl⟩⟩
  · change E = C at h
    subst E
    exact ⟨D,⟨b.swap,reverse_join hb⟩,Or.inr ⟨b,hb,rfl⟩⟩

def gammaNet (hl : LocFin ω) : Network (Colon ω) (GammaEdge ω) :=
  Network.unitNetwork (fun e ↦ e.val.1) (finite_gamma_inc ω hl)

def gammaRoot : Colon ω := colonyOf 0 ω ⟨[],root_mem_ordinaryTree _⟩

theorem gammaRoot_base : colonyBase 0 ω (gammaRoot ω) = base 0 := by
  change base (position 0 ω.2 []) = base 0
  rw [position_nil]

/-- One choice per occupied dimer, with prescribed value at the root.
A value on an unoccupied dimer is never used. -/
def representative (a : Site d) : Colon ω :=
  if a = base 0 then gammaRoot ω else
    if h : ∃ C : Colon ω, colonyBase 0 ω C = a then h.choose else gammaRoot ω

def project (x : Vertex ω) : Colon ω := representative ω (base x.val)

theorem project_root : project ω (traceRoot 0 ω) = gammaRoot ω := by
  exact ite_eq_left rfl

theorem project_base (x : Vertex ω) : colonyBase 0 ω (project ω x) = base x.val := by
  have h : ∃ C : Colon ω, colonyBase 0 ω C = base x.val := by
    obtain ⟨v,hv,he⟩ := x.property
    exact ⟨colonyOf 0 ω ⟨v,hv⟩,congrArg base he⟩
  unfold project representative
  split
  · rename_i ha
    exact (gammaRoot_base ω).trans ha.symm
  · exact h.choose_spec

theorem project_finite (C : Colon ω) : {v | project ω v = C}.Finite := by
  apply ((sites (colonyBase 0 ω C)).finite_toSet.preimage (f := fun v : Vertex ω ↦ v.val)
    Subtype.val_injective.injOn).subset
  intro v hv
  change project ω v = C at hv
  rw [← hv, project_base]
  exact mem_sites_base v.val

/-- The physical bond itself identifies a copied edge uniquely. -/
def copyBond : (traceNet ω).External (project ω) ↪ GammaEdge ω where
  toFun e := by
    let x := e.val.val.1
    let y := e.val.val.2
    refine ⟨((project ω x,project ω y),x.val,y.val),?_,e.val.property.2⟩
    have hn : base x.val ≠ base y.val := fun h ↦ e.property (congrArg (representative ω) h)
    change (x.val,y.val) ∈ bonds (colonyBase 0 ω (project ω x)) (colonyBase 0 ω (project ω y))
    rw [project_base, project_base, bonds, ite_eq_right hn]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_sites_base _,mem_sites_base _⟩,e.val.property.1.1⟩
  inj' := by
    intro e f he
    have h := congrArg (fun q : GammaEdge ω ↦ q.val.2) he
    exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h))))

theorem transfer (hl : LocFin ω) (J : TraceEdge ω → ℝ)
    (hu : (traceNet ω).UnitFlow (traceRoot 0 ω) J) :
    ∃ K, (gammaNet ω hl).UnitFlow (gammaRoot ω) K ∧
      (gammaNet ω hl).energy K ≤ (traceNet ω).energy J := by
  refine ⟨(traceNet ω).push (project ω) (copyBond ω) J, ?_,
    (traceNet ω).push_energy (gammaNet ω hl) (project ω) (copyBond ω) (fun _ ↦ rfl) J⟩
  rw [← project_root]
  exact (traceNet ω).push_unit (gammaNet ω hl) (project ω) (copyBond ω) (fun _ ↦ rfl)
    (project_finite ω) hu

/-- The same full measure event works for all flows, including those of
infinite energy. No measurable choice of the competing current is needed. -/
theorem transfer_ae (p : CriticalOffspring) (hd : 6 ≤ d) :
    ∀ᵐ w ∂spatialLaw p d, ∃ hl : LocFin w, ∀ J, (traceNet w).UnitFlow (traceRoot 0 w) J →
      ∃ K, (gammaNet w hl).UnitFlow (gammaRoot w) K ∧
        (gammaNet w hl).energy K ≤ (traceNet w).energy J := by
  filter_upwards [locallyFinite_ae p (d := d) (by omega) 0] with w hw
  exact ⟨hw,transfer w hw⟩

end BRW.Merged
