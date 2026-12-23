module

public import BRW.RecurrenceNamedPrefixFibres
public import BRW.RecurrencePlaneAssembly
public import BRW.RecurrenceFiniteReconnection

@[expose] public section

/-! Count the image of the gluing map in the very same type of named
readings used in the physical probability expansion. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal
namespace BRW.Recurrence.ColonyRoutes
open Colonies NamedCut
variable {d k : ℕ} [NeZero d] (S : ColonyRoutes) (dir : List ℕ → ℕ → Dir d)

abbrev Choices := ∀ v : S.vertices,
  {c : PlaneColonyCode // c.Valid k (S.inventory v.val) (dir v.val) (S.entrance v.val)}

def extend (a : Choices (k := k) S dir) (v : List ℕ) : PlaneColonyCode :=
  if h : v ∈ S.vertices then (a ⟨v,h⟩).val else ⟨∅,fun _ ↦ (false,[])⟩

theorem extended_valid (a : Choices (k := k) S dir) (v) (hv : v ∈ S.vertices) :
    (extend S dir a v).Valid k (S.inventory v) (dir v) (S.entrance v) := by
  simpa [extend,hv] using (a ⟨v,hv⟩).property

variable {C : NamedCut} (tag : S.vertices ≃ C.inside)

/-- Each vertex of the rooted diagram is assigned its original site/rank slot. -/
def assemble (a : Choices (k := k) S dir) : Reading C d :=
  let r := namedReading S dir (extend S dir a) (extended_valid S dir a)
  ⟨r.1,fun i ↦ tag (r.2 i)⟩

theorem assemble_injective : Function.Injective (assemble (k := k) S dir tag) := by
  intro a b h
  let undo (r : Reading C d) : RouteReading (d := d) S := ⟨r.1,fun i ↦ tag.symm (r.2 i)⟩
  have eq := congrArg undo h
  simp only [undo,assemble,Equiv.symm_apply_apply] at eq
  funext v
  apply Subtype.ext
  simpa only [extend,dite_eq_left v.property] using
    codes_eq_of_namedReading_eq S dir _ (extended_valid S dir a) (extended_valid S dir b) eq v

/-- Original, undirected site/rank bond labels of the rooted diagram. -/
def diagramTree : Finset ℕ :=
  ((C.inside ×ˢ C.inside).image (fun ab ↦ Nat.pair ab.1 ab.2)).filter fun j ↦
    (Nat.unpair j).1 < (Nat.unpair j).2 ∧ ∃ v w : S.vertices,
      (tag v).val = (Nat.unpair j).1 ∧ (tag w).val = (Nat.unpair j).2 ∧
        ((∃ i, w.val = v.val ++ [i]) ∨ ∃ i, v.val = w.val ++ [i])

theorem assemble_tree (a : Choices (k := k) S dir) :
    readingTree C (assemble S dir tag a) = diagramTree S tag := by
  let cfg := extend S dir a
  let valid := extended_valid S dir a
  let R := namedReading S dir cfg valid
  ext j
  simp only [readingTree,diagramTree,Finset.mem_filter]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hlt
  constructor
  · rintro ⟨x,y,hxy,hx,hy⟩
    change (tag (R.2 x)).val = _ at hx
    change (tag (R.2 y)).val = _ at hy
    have ne : R.2 x ≠ R.2 y := by rintro eq; exact hlt.ne (hx.symm.trans ((congrArg (fun v ↦ (tag v).val) eq).trans hy))
    refine ⟨R.2 x,R.2 y,hx,hy,?_⟩
    rcases hxy with h | h
    · exact Or.inl ((namedArc_iff S dir cfg valid _ _ ne).mp ⟨x,y,rfl,rfl,h⟩)
    · exact Or.inr ((namedArc_iff S dir cfg valid _ _ ne.symm).mp ⟨y,x,rfl,rfl,h⟩)
  · rintro ⟨v,w,hv,hw,h⟩
    have ne : v ≠ w := by rintro rfl; exact hlt.ne (hv.symm.trans hw)
    rcases h with h | h
    · obtain ⟨x,y,hx,hy,ha⟩ := (namedArc_iff S dir cfg valid v w ne).mpr h
      exact ⟨x,y,Or.inl ha,(congrArg (fun u ↦ (tag u).val) hx).trans hv,
        (congrArg (fun u ↦ (tag u).val) hy).trans hw⟩
    · obtain ⟨y,x,hy,hx,ha⟩ := (namedArc_iff S dir cfg valid w v ne.symm).mpr h
      exact ⟨x,y,Or.inr ha,(congrArg (fun u ↦ (tag u).val) hx).trans hv,
        (congrArg (fun u ↦ (tag u).val) hy).trans hw⟩

/-- Coloured model weight of the actual image, with each distinct named
reading counted once. Its plane factor is the physical prefix marginal.
Identifying this model sum with a public-event fibre still requires the
name, colour and exterior tests of that fibre. -/
theorem assembled_colour_mass {p : CriticalOffspring} (W : WeightExpansion p k d)
    (ha : ∀ v : S.vertices, S.entrance v.val ∈ S.inventory v.val)
    (J : ∀ v : S.vertices, (S.inventory v.val).powerset) :
    (∑' r : Set.range (assemble (k := k) S dir tag), markedLaw p d r.val.1.event *
        ∏ v : S.vertices, W.fixedSubsetLaw (S.inventory v.val) (dir v.val) (J v)) =
      ∏ v : S.vertices, coloringMass W.ε W.B (S.inventory v.val) (dir v.val) (J v) := by
  let E := Equiv.ofInjective _ (assemble_injective (k := k) S dir tag)
  let ind := Fintype.equivFin S.vertices
  let L (v : S.vertices) :=
    {c : PlaneColonyCode // c.Valid k (S.inventory v.val) (dir v.val) (S.entrance v.val)}
  let w (v : S.vertices) (a : L v) := PlaneColonyCode.weight d p (S.inventory v.val) a.val *
    W.fixedSubsetLaw (S.inventory v.val) (dir v.val) (J v)
  let reindex := Equiv.piCongrLeft' L ind
  rw [← E.tsum_eq]
  calc
    _ = ∑' a : Choices (k := k) S dir, ∏ v, w v (a v) := by
      apply tsum_congr
      intro a
      change markedLaw p d (decorated S dir _ (extended_valid S dir a)).event * _ = _
      rw [decorated_mass]
      simp only [w,Finset.prod_mul_distrib,extend,dite_eq_left (Subtype.property _)]
    _ = ∑' b : (∀ i, L (ind.symm i)), ∏ i, w (ind.symm i) (b i) := by
      rw [← reindex.tsum_eq]
      apply tsum_congr
      intro a
      exact (ind.symm.prod_comp (fun v ↦ w v (a v))).symm
    _ = _ := (W.sum_coloured_plane_codes (fun i ↦ S.inventory (ind.symm i).val)
      (fun i ↦ dir (ind.symm i).val) (fun i ↦ S.entrance (ind.symm i).val)
      (fun i ↦ ha (ind.symm i)) (fun i ↦ J (ind.symm i))).trans
        (ind.symm.prod_comp (fun v ↦ coloringMass W.ε W.B (S.inventory v.val) (dir v.val) (J v)))

end BRW.Recurrence.ColonyRoutes

#print axioms BRW.Recurrence.ColonyRoutes.assemble_tree
#print axioms BRW.Recurrence.ColonyRoutes.assemble_injective
#print axioms BRW.Recurrence.ColonyRoutes.assembled_colour_mass
