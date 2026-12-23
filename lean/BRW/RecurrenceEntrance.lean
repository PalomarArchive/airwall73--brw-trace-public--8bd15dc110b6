module

public import BRW.RecurrenceColonyWeights

@[expose] public section

/-! Entrance invariance and relabelling of the concrete configuration sum.
An internal child of the root prevents the bud test at that root. With no
internal child, the entire configuration consists of the root and its exits;
the exceptional test then checks the directions of every label in the set.
This permits a direct bijection by permuting the exit labels. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal NNReal Classical

namespace BRW.Colonies

variable {d : ℕ} [NeZero d]

private theorem prefix_mem_code {c : PlaneColonyCode} {k e : ℕ} {I : Finset ℕ} {dir : ℕ → Dir d}
    (h : c.Valid k I dir e) (a b : List ℕ) (hw : a ++ b ∈ c.1) : a ∈ c.1 := by
  induction b using List.reverseRecOn with
  | nil => simpa using hw
  | append_singleton b j ih =>
    apply ih
    have hb : (a ++ b) ++ [j] ∈ c.1 := by simpa only [List.append_assoc] using hw
    simpa using h.parent_mem ⟨_,hb⟩ (by simp)

private theorem all_west {c : PlaneColonyCode} {k e : ℕ} {I : Finset ℕ} {dir dir' : ℕ → Dir d}
    (h : c.Valid k I dir e) (u : c.1) (hu : u.val = []) (he : dir' e = (0,false))
    (hs : ∀ a ∈ (c.2 u).2, ∃ i, a = some i ∧ dir' i = (0,false)) :
    ∀ i ∈ I, dir' i = (0,false) := by
  have hnone (j : ℕ) : [j] ∉ c.1 := by
    intro hj
    have hc := (h.internal_children u j).mp (by simpa [hu] using hj)
    have hn : none ∈ (c.2 u).2 := List.mem_iff_getElem?.mpr ⟨j,hc⟩
    obtain ⟨i,hi,_⟩ := hs _ hn
    contradiction
  have hu' (v : c.1) : v = u := by
    apply Subtype.ext
    rw [hu]
    obtain ⟨w,hw⟩ := v
    cases w with
    | nil => rfl
    | cons j b => exact (hnone j (prefix_mem_code h [j] b hw)).elim
  intro i hi
  by_cases hie : i = e
  · simpa [hie] using he
  obtain ⟨⟨v,j⟩,hlabel,_⟩ := h.distinct_exits i (mem_erase.mpr ⟨hie,hi⟩)
  have hv := hu' v
  subst v
  have hm : (c.2 u).2.get j ∈ (c.2 u).2 := List.get_mem _ _
  obtain ⟨l, hl, hwest⟩ := hs _ hm
  exact (Option.some.inj (hlabel.symm.trans hl)) ▸ hwest

private theorem valid_of_all_west {c : PlaneColonyCode} {k e : ℕ} {I : Finset ℕ} {dir dir' : ℕ → Dir d}
    (h : c.Valid k I dir e) (hwest : (∀ i ∈ I, dir' i = (0,false)) → ∀ i ∈ I, dir i = (0,false)) :
    c.Valid k I dir' e := by
  refine ⟨h.entrance_mem,h.root_mem,h.parent_mem,h.internal_children,h.allowed_exits,h.distinct_exits,
    h.bud_test,?_⟩
  rintro u hu ⟨hc,hk,he,hs⟩
  have hall := hwest (all_west h u hu he hs)
  apply h.entrance_core u hu
  refine ⟨hc,hk,hall e h.entrance_mem,?_⟩
  intro a ha
  obtain ⟨i,rfl,_⟩ := hs a ha
  obtain ⟨j,hj⟩ := List.get_of_mem ha
  exact ⟨i,rfl,hall i (mem_of_mem_erase (h.allowed_exits ⟨u,j⟩ i hj))⟩

private theorem weightAtEntrance_of_all_west (p : CriticalOffspring) (k : ℕ) (I : Finset ℕ)
    (e : ℕ) {dir dir' : ℕ → Dir d}
    (hw : (∀ i ∈ I, dir i = (0,false)) ↔ (∀ i ∈ I, dir' i = (0,false))) :
    weightAtEntrance p k I dir e = weightAtEntrance p k I dir' e := by
  let a : {c : PlaneColonyCode // c.Valid k I dir e} ≃ {c : PlaneColonyCode // c.Valid k I dir' e} :=
    ⟨fun c ↦ ⟨c.val,valid_of_all_west c.property hw.mpr⟩, fun c ↦ ⟨c.val,valid_of_all_west c.property hw.mp⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact a.tsum_eq (fun c ↦ PlaneColonyCode.weight d p I c.val)

namespace PlaneColonyCode

private def relabel (f : Equiv.Perm ℕ) (c : PlaneColonyCode) : PlaneColonyCode :=
  ⟨c.1, fun u ↦ ((c.2 u).1,(c.2 u).2.map (Option.map f))⟩

private theorem relabel_undo (f : Equiv.Perm ℕ) (c : PlaneColonyCode) : relabel f.symm (relabel f c) = c := by
  obtain ⟨s,r⟩ := c
  apply congrArg (Sigma.mk s)
  funext u
  refine Prod.ext rfl ?_
  change ((r u).2.map (Option.map f)).map (Option.map f.symm) = (r u).2
  simp [List.map_map]

private def slotEquiv (f : Equiv.Perm ℕ) (c : PlaneColonyCode) : c.Slot ≃ (relabel f c).Slot :=
  Equiv.sigmaCongrRight (fun u ↦ finCongr (by simp [relabel]))

private theorem label_relabel (f : Equiv.Perm ℕ) (c : PlaneColonyCode) (s : c.Slot) :
    (relabel f c).slotLabel (slotEquiv f c s) = (c.slotLabel s).map f := by
  obtain ⟨u,j⟩ := s
  change ((c.2 u).2.map (Option.map f))[j.val]'_ = ((c.2 u).2.get j).map f
  exact List.getElem_map (Option.map f)

private theorem valid_relabel {c : PlaneColonyCode} {k e e' : ℕ} {I I' : Finset ℕ} {dir dir' : ℕ → Dir d}
    (f : Equiv.Perm ℕ) (h : c.Valid k I dir e) (he : f e = e')
    (hm : ∀ i, f i ∈ I' ↔ i ∈ I) (hd : ∀ i, dir' (f i) = dir i) : (relabel f c).Valid k I' dir' e' := by
  subst e'
  have herase (i : ℕ) : f i ∈ I'.erase (f e) ↔ i ∈ I.erase e := by
    simp only [mem_erase, f.injective.ne_iff, hm]
  refine ⟨(hm e).mpr h.entrance_mem,h.root_mem,h.parent_mem,?_,?_,?_,?_,?_⟩
  · intro u j
    change ↥c.1 at u
    change u.val ++ [j] ∈ c.1 ↔ ((c.2 u).2.map (Option.map f))[j]? = some none
    rw [h.internal_children u j]
    simp only [List.getElem?_map]
    cases hq : (c.2 u).2[j]? with
    | none => simp
    | some a => cases a <;> simp
  · intro s i hi
    obtain ⟨s,rfl⟩ := (slotEquiv f c).surjective s
    rw [label_relabel] at hi
    cases hs : c.slotLabel s with
    | none => simp [hs] at hi
    | some t =>
      obtain rfl : f t = i := by simpa [hs] using hi
      exact (herase t).mpr (h.allowed_exits s _ hs)
  · intro i hi
    obtain ⟨i,rfl⟩ := f.surjective i
    obtain ⟨s,hs,hu⟩ := h.distinct_exits i ((herase i).mp hi)
    refine ⟨slotEquiv f c s, by simp [label_relabel, hs], ?_⟩
    intro t ht
    obtain ⟨t,rfl⟩ := (slotEquiv f c).surjective t
    apply congrArg (slotEquiv f c)
    apply hu
    rw [label_relabel] at ht
    cases hq : c.slotLabel t with
    | none => simp [hq] at ht
    | some j => simpa only [hq,Option.map_some,Option.some.injEq,f.injective.eq_iff] using ht
  · intro u hu
    obtain ⟨hc,hl,ha⟩ := h.bud_test u hu
    refine ⟨hc, by simpa only [relabel,List.length_map] using hl, ?_⟩
    intro x hx
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hx
    rw [ha a ha']
    rfl
  · rintro u hu ⟨hc,hlen,hdir,hs⟩
    apply h.entrance_core u hu
    refine ⟨hc,by simpa only [relabel,List.length_map] using hlen,(hd e).symm.trans hdir,?_⟩
    intro a ha
    have hm : a.map f ∈ ((relabel f c).2 u).2 := List.mem_map_of_mem ha
    obtain ⟨i,hi,hw⟩ := hs _ hm
    cases a with
    | none => contradiction
    | some j =>
      obtain rfl : f j = i := Option.some.inj hi
      exact ⟨j,rfl,(hd j).symm.trans hw⟩

end PlaneColonyCode

private theorem atEntrance_relabel (p : CriticalOffspring) (k : ℕ) {I I' : Finset ℕ} {e e' : ℕ}
    {dir dir' : ℕ → Dir d} (f : Equiv.Perm ℕ) (he : f e = e')
    (hm : ∀ i, f i ∈ I' ↔ i ∈ I) (hd : ∀ i, dir' (f i) = dir i) :
    weightAtEntrance p k I dir e = weightAtEntrance p k I' dir' e' := by
  let E : {c : PlaneColonyCode // c.Valid k I dir e} ≃ {c : PlaneColonyCode // c.Valid k I' dir' e'} :=
    { toFun := fun c ↦ ⟨PlaneColonyCode.relabel f c.val,PlaneColonyCode.valid_relabel f c.property he hm hd⟩
      invFun := fun c ↦ ⟨PlaneColonyCode.relabel f.symm c.val,PlaneColonyCode.valid_relabel f.symm c.property
        (by simp [← he]) (fun i ↦ by simpa only [Equiv.apply_symm_apply] using (hm (f.symm i)).symm)
        (fun i ↦ by simpa only [Equiv.apply_symm_apply] using (hd (f.symm i)).symm)⟩
      left_inv := fun c ↦ Subtype.ext (PlaneColonyCode.relabel_undo f c.val)
      right_inv := fun c ↦ Subtype.ext (PlaneColonyCode.relabel_undo f.symm c.val) }
  have hemp : I.map f.toEmbedding = I' := by
    ext j
    simpa only [mem_map_equiv,Equiv.apply_symm_apply] using (hm (f.symm j)).symm
  have hcard : I.card = I'.card := by rw [← hemp,card_map]
  calc
    _ = ∑' c : {c : PlaneColonyCode // c.Valid k I dir e}, PlaneColonyCode.weight d p I' (E c).val := by
      apply tsum_congr
      intro c
      change PlaneColonyCode.weight d p I c.val =
        PlaneColonyCode.weight d p I' (PlaneColonyCode.relabel f c.val)
      change _ = (2 : ℝ≥0∞)⁻¹ ^ c.val.1.card * (2*d : ℝ≥0∞)⁻¹ ^ (c.val.1.card+I'.card-2) *
        ∏ u : c.val.1, p.μ ((c.val.2 u).2.map (Option.map f)).length
      simp only [PlaneColonyCode.weight,List.length_map,hcard]
    _ = _ := E.tsum_eq (fun c ↦ PlaneColonyCode.weight d p I' c.val)

/-- The literal plane configuration sum is independent of its entrance. -/
theorem entranceInvariant (p : CriticalOffspring) (k : ℕ) : EntranceInvariant p k d := by
  intro I dir i hi
  have hI := (show I.Nonempty from ⟨i,hi⟩)
  let j := I.min' hI
  have hj : j ∈ I := I.min'_mem hI
  let f := Equiv.swap i j
  have fm (t : ℕ) : f t ∈ I ↔ t ∈ I := by
    by_cases ht : t = i
    · simp [f,ht,hi,hj]
    by_cases ht' : t = j
    · simp [f,ht',hi,hj]
    simp [f,Equiv.swap_apply_of_ne_of_ne ht ht']
  let dir' := dir ∘ f.symm
  have hdir (t : ℕ) : dir' (f t) = dir t := by simp [dir']
  have hw : (∀ t ∈ I, dir' t = (0,false)) ↔ (∀ t ∈ I, dir t = (0,false)) := by
    constructor
    · intro h t ht
      exact (hdir t).symm.trans (h (f t) ((fm t).mpr ht))
    · intro h t ht
      obtain ⟨t,rfl⟩ := f.surjective t
      exact (hdir t).trans (h t ((fm t).mp ht))
  rw [colonyWeight,dite_eq_left hI]
  exact (atEntrance_relabel p k f (Equiv.swap_apply_left i j) fm hdir).trans
    (weightAtEntrance_of_all_west p k I j hw)

/-- Simultaneous relabelling of the incidence set and its directions
preserves the weight, including for a permutation moving the least label. -/
theorem colonyWeight_relabel (p : CriticalOffspring) (k : ℕ) (I : Finset ℕ)
    (dir : ℕ → Dir d) (f : Equiv.Perm ℕ) :
    colonyWeight p k (I.map f.toEmbedding) (dir ∘ f.symm) = colonyWeight p k I dir := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  obtain ⟨i,hi⟩ := hI
  have hf := mem_map_of_mem f.toEmbedding hi
  rw [← entranceInvariant p k I dir i hi, ← entranceInvariant p k _ (dir ∘ f.symm) (f i) hf]
  exact (atEntrance_relabel p k f rfl (fun t ↦ by simp) (fun t ↦ by simp)).symm

namespace WeightExpansion

variable {p : CriticalOffspring} {k : ℕ} (W : WeightExpansion p k d)

private def term (I : Finset ℕ) (dir : ℕ → Dir d) (J : Finset ℕ) : ℝ≥0 :=
  W.B J (fun j ↦ dir j.val) * W.ε ^ (I \ J).card

private theorem row_total (I : Finset ℕ) (dir : ℕ → Dir d) :
    ((∑ J ∈ I.ssubsets, W.term I dir J) + W.B I (fun i ↦ dir i.val) : ℝ≥0) =
    (∑ J ∈ I.powerset, W.term I dir J) := by
  rw [← sum_erase_add _ _ (mem_powerset_self I)]
  simp [term,ssubsets]

private theorem row_measure (I : Finset ℕ) (dir : ℕ → Dir d) :
    (((∑ J ∈ I.ssubsets, W.term I dir J) + W.B I (fun i ↦ dir i.val) : ℝ≥0) : ℝ≥0∞) =
      colonyWeight p k I dir := by
  rw [W.row_total, ENNReal.ofNNReal_finsetSum,W.expansion]
  exact (sum_attach I.powerset (fun J ↦ (↑(W.term I dir J) : ℝ≥0∞))).symm

/-- For any choice of the positive expansion, its coefficients inherit
the invariance under simultaneous relabelling of incidences and directions.
The diagonal term in each finite subset sum has coefficient one. -/
theorem B_relabel (I : Finset ℕ) (dir : ℕ → Dir d) (f : Equiv.Perm ℕ) :
    W.B (I.map f.toEmbedding) (fun j ↦ dir (f.symm j.val)) = W.B I (fun j ↦ dir j.val) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    let I' := I.map f.toEmbedding
    let dir' := dir ∘ f.symm
    have hall := (W.row_measure I' dir').trans
      ((colonyWeight_relabel p k I dir f).trans (W.row_measure I dir).symm)
    have hsum := ENNReal.coe_injective hall
    have hset : I'.ssubsets = I.ssubsets.map (Equiv.finsetCongr f).toEmbedding := by
      ext J
      obtain ⟨J,rfl⟩ := (Equiv.finsetCongr f).surjective J
      simp [I',mem_map_equiv,Equiv.finsetCongr_symm,Finset.map_map]
    have hs : ∑ J ∈ I'.ssubsets, W.term I' dir' J = ∑ J ∈ I.ssubsets, W.term I dir J := by
      rw [hset,sum_map]
      apply sum_congr rfl
      intro J hJ
      change W.B (J.map f.toEmbedding) (fun j ↦ dir (f.symm j.val)) *
          W.ε ^ (I.map f.toEmbedding \ J.map f.toEmbedding).card = _
      rw [ih J (mem_ssubsets.mp hJ), ← Finset.map_sdiff, card_map]
      rfl
    rw [hs] at hsum
    exact add_left_cancel hsum

end WeightExpansion

end BRW.Colonies
