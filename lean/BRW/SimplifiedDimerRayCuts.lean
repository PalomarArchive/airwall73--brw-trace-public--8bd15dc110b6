module

public import BRW.SimplifiedDimerPublicLaw
public import BRW.RecurrenceKestenEnds

@[expose] public section

/-! Actual free cuts of the contracted Kesten ray, indexed once at the
external steps of the original spine. The cutoff by root-side colony count
leaves at most that many free edges, independent of all mark outcomes. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The ancestor key of a colony lies on the path to each particle in it. -/
theorem owner_prefix (x : Site d) (δ : StepField d) (w : List ℕ) : owner x δ w <+: w := by
  induction w using List.reverseRecOn with
  | nil => simp [owner]
  | append_singleton u k ih => rw [owner_child]; split; exact ih.trans (List.prefix_append ..); exact List.prefix_refl _

/-- After an external step, every descendant's colony is wholly below that edge. -/
theorem owner_below_entry (x : Site d) (δ : StepField d) {u : List ℕ} (hu : owner x δ u=u) (v : List ℕ) :
    u <+: owner x δ (u++v) := by
  induction v using List.reverseRecOn with
  | nil => simp [hu]
  | append_singleton w k ih =>
    rw [← List.append_assoc,owner_child]; split
    · exact ih
    · rw [List.append_assoc]; exact List.prefix_append ..

/-- Distinct-dimer spine steps are exactly the edges retained in the contracted ray. -/
def externalRayStep (ω : SpatialSample d) (n : ℕ) : Prop :=
  base (spatialSpine 0 ω n)≠base (spatialSpine 0 ω (n+1))

/-- The mark rule on the actual intercolony edge, including both incidence keys. -/
def freeRayStep (hd : 2≤d) (Z : MarkedInput d) (n : ℕ) : Prop :=
  let u := spine Z.1.1 n
  let v := spine Z.1.1 (n+1)
  externalRayStep Z.1 n ∧ wordMark hd Z u (some (u,v))=false ∧ wordMark hd Z v (some (v,u))=false

/-- The representative keys on the root side of a contracted spine cut. -/
def rayRootKeys (ω : SpatialSample d) (n : ℕ) : Set (List ℕ) :=
  owner 0 ω.2 '' {w | w∈kestenTree ω.1 ∧ ¬spine ω.1 (n+1) <+: w}

/-- At a genuine external step different sides never share a colony, even when their particles visit the same physical dimer. -/
theorem rayRootKeys_owner (ω : SpatialSample d) {n : ℕ} (hn : externalRayStep ω n) {w : List ℕ} (hw : w∈kestenTree ω.1) :
    owner 0 ω.2 w∈rayRootKeys ω n ↔ ¬spine ω.1 (n+1) <+: w := by
  let v := spine ω.1 (n+1)
  have hv : owner 0 ω.2 v=v := by
    change owner 0 ω.2 (spine ω.1 n++[_])=_
    rw [owner_child]; exact ite_eq_right (fun h ↦ hn h)
  constructor
  · rintro ⟨a,⟨_,hpre⟩,he⟩ ⟨b,hb⟩
    have hle := owner_below_entry 0 ω.2 hv b
    rw [show v++b=w from hb,← he] at hle
    exact hpre (hle.trans (owner_prefix 0 ω.2 a))
  · intro h; exact ⟨w,⟨hw,h⟩,rfl⟩

/-- The root sides are nested by spine time and strictly increase after each external edge. -/
theorem rayRootKeys_strict (ω : SpatialSample d) {i j : ℕ} (hij : i<j) (he : externalRayStep ω i) :
    rayRootKeys ω i ⊂ rayRootKeys ω j := by
  have le : rayRootKeys ω i ⊆ rayRootKeys ω j := by
    apply Set.image_mono; exact fun _ ⟨hw,hp⟩ ↦ ⟨hw,fun h ↦ hp ((spine_prefix ω.1 (by omega : i+1≤j+1)).trans h)⟩
  refine Set.ssubset_iff_subset_ne.mpr ⟨le,fun eq ↦ ?_⟩
  have old := (rayRootKeys_owner ω he (spine_mem_kestenTree ω.1 (i+1))).mp
  have hin : owner 0 ω.2 (spine ω.1 (i+1))∈rayRootKeys ω j := by
    refine ⟨_,⟨spine_mem_kestenTree _ _,fun h ↦ ?_⟩,rfl⟩
    have hh := h.length_le; simp at hh; omega
  exact old (eq.symm ▸ hin) (List.prefix_refl _)

/-- The number of free cuts with a root side of at most t colonies is at most t on the infinite Kesten sample. -/
theorem bounded_free_ray_cuts (p : CriticalOffspring) (hd : 2≤d) :
    ∀ᵐ Z ∂markedInputLaw p hd, ∀ t : ℕ, let S := {n | freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard≤t}
      S.Finite ∧ S.ncard≤t := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have hω : ∀ᵐ Z ∂markedInputLaw p hd, ∀ n, {w | w∈kestenTree Z.1.1 ∧ ¬spine Z.1.1 (n+1) <+: w}.Finite :=
    Measure.quasiMeasurePreserving_fst.ae (Recurrence.spatial_spine_root_sides_finite_ae p d)
  filter_upwards [hω] with Z hZ t
  let S := {n | freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard≤t}
  let C (n) := (rayRootKeys Z.1 n).ncard
  have hf (n) : (rayRootKeys Z.1 n).Finite := (hZ n).image _
  have pos (n) : 0<C n := (Set.ncard_pos (hf n)).mpr ⟨_,⟨[],⟨spine_mem_kestenTree Z.1.1 0,fun h ↦ by have := h.length_le; simp at this⟩,rfl⟩⟩
  have inj : Set.InjOn C S := by
    intro i hi j hj h
    have lt (u v : ℕ) (hu : u∈S) (huv : u<v) : C u<C v := Set.ncard_lt_ncard (rayRootKeys_strict Z.1 huv hu.1.1) (hf v)
    exact le_antisymm (le_of_not_gt (fun hh ↦ (lt j i hj hh).ne h.symm)) (le_of_not_gt (fun hh ↦ (lt i j hi hh).ne h))
  have mem (u) (hu : u∈S) : C u∈(Icc 1 t : Finset ℕ) := mem_Icc.mpr ⟨pos u,hu.2⟩
  have finite := finite_toSet (Icc 1 t)
  refine ⟨Set.Finite.of_finite_image (finite.subset (Set.image_subset_iff.mpr mem)) inj,?_⟩
  have hle := Set.ncard_le_ncard_of_injOn C mem inj (finite_toSet (Icc 1 t))
  simpa using hle

end BRW.Simplified.Dimer
