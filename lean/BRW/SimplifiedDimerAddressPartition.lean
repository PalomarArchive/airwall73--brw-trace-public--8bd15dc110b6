module

public import BRW.SimplifiedDimerAddressLaw

@[expose] public section

/-! The addressed and ranked readings of all eligible charts of one
native finite endpoint. The incidence permutation is determined from
the record and the true names before any mark is drawn. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- Use the neighbouring colony's rank to recover its original
incidence at an owner. The formal root has its own missing rank. -/
def rankPort (lab : List ℕ → ℕ) (n : ℕ) (r : List ℕ) (k : ℕ) : PortKey :=
  if k=n then none else if h : ∃ w, lab w=k then
    let w := h.choose
    if r <+: w then outgoingAddress w else incomingAddress r
  else none

/-- At the rank of a real neighbour the two possible orientations are
determined by the ancestor order of the two actual entries. -/
theorem rankPort_real (lab : List ℕ → ℕ) (inj : Function.Injective lab) (n : ℕ) (avoid : ∀ w, lab w≠n) (r w : List ℕ) :
    rankPort lab n r (lab w)=(if r <+: w then outgoingAddress w else incomingAddress r) := by
  have ex : ∃ v, lab v=lab w := ⟨w,rfl⟩
  simp only [rankPort,ite_eq_right (avoid w),dite_eq_left ex,inj ex.choose_spec]

/-- For every realized rank-labelled shape the one global rank decoder
returns all actual addresses, including both formal rows. This holds
at all absolute prefixes of the recursive ordinary filling. -/
theorem BranchShape.rankPort_rows (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd)
    (lab : List ℕ → ℕ) (inj : Function.Injective lab) (n : ℕ) (avoid : ∀ w, lab w≠n)
    (r : List ℕ) (j₀ : ℕ) (enter : rankPort lab n r j₀=incomingAddress r)
    (labels : S.labelled hd a (fun w ↦ lab (r++w)) j₀) (u : S.Nodes) (b : (S.tableAt u).2.1) :
    rankPort lab n (r++S.nodeKey hd a u) b.val=S.incidenceAddress hd a r u b := by
  induction S generalizing r j₀ with
  | vacant => exact Empty.elim u
  | colony T j J ch ih =>
    let g := a.1.val.1
    have positive (i : ↥(T.2.1.erase j.val)) : g i≠[] := by
      obtain ⟨X,_,_,fit⟩ := a.1.property
      exact (show g i∈exits T.1 _ X from fit.2.1 ▸ Set.mem_range_self i).1
    cases u with
    | none =>
      change rankPort lab n (r++[]) b.val=stoppedAddress j g r b
      rw [List.append_nil]
      by_cases h : b.val=j.val
      · simp only [stoppedAddress,dite_eq_left h]
        rw [h,labels.1]; exact enter
      · let i : ↥(T.2.1.erase j.val) := ⟨b.val,mem_erase.mpr ⟨h,b.property⟩⟩
        have l : b.val=lab (r++g i) := labels.2.1 i
        simp only [stoppedAddress,dite_eq_right h]
        change rankPort lab n r b.val=outgoingAddress (r++g i)
        conv_lhs => rw [l,rankPort_real lab inj n avoid,ite_eq_left (List.prefix_append ..)]
    | some q =>
      obtain ⟨i,v⟩ := q
      have bad : ¬r++g i <+: r := by
        intro pre
        have le : r.length+(g i).length≤r.length := by simpa only [List.length_append] using pre.length_le
        exact positive i (List.length_eq_zero_iff.mp (by omega))
      have parent : rankPort lab n (r++g i) (lab r)=incomingAddress (r++g i) := by rw [rankPort_real lab inj n avoid,ite_eq_right bad]
      have fit : (ch i).labelled hd (a.2 i) (fun w ↦ lab ((r++g i)++w)) (lab r) := by
        simpa only [List.append_assoc,List.append_nil,g] using labels.2.2 i
      change rankPort lab n (r++(g i++(ch i).nodeKey hd (a.2 i) v)) b.val=(ch i).incidenceAddress hd (a.2 i) (r++g i) v b
      rw [←List.append_assoc]; exact ih i (a.2 i) _ _ parent fit v b

/-- Permutation at one fixed owner and candidate ranked table as
determined by the original record and the sorted actual colony names. -/
def decodedPermutation (lab : List ℕ → ℕ) (n : ℕ) (r : List ℕ) (T : Table d) : Equiv.Perm ℕ :=
  let f := fun i : T.2.1 ↦ Encodable.encode (rankPort lab n r i.val)
  if h : Function.Injective f then portPermutation f h else Equiv.refl _

/-- Evaluate the common field of addressed mark seeds in the ranked
coordinates determined by this one unmarked endpoint and its names. -/
def rankSeeds (lab : List ℕ → ℕ) (n : ℕ) (U : (List ℕ × Table d) → Finset ℕ) (q : List ℕ × Table d) : Finset ℕ :=
  let e := decodedPermutation lab n q.1 q.2
  e.finsetCongr.symm (U (q.1,renameTable q.2 e))

/-- The reconstructed ranked seed field is valid at every table whenever
the one original address-labelled field uses valid subsets. -/
theorem rankSeeds_valid (lab : List ℕ → ℕ) (n : ℕ) (U : (List ℕ × Table d) → Finset ℕ) (valid : ∀ q, U q⊆q.2.2.1) (q) :
    rankSeeds lab n U q⊆q.2.2.1 := by
  let e := decodedPermutation lab n q.1 q.2
  have h := valid (q.1,renameTable q.2 e)
  apply (map_subset_map (f := e.toEmbedding)).mp
  change e.finsetCongr (e.finsetCongr.symm (U (q.1,renameTable q.2 e)))⊆(renameTable q.2 e).2.1
  rwa [e.finsetCongr.apply_symm_apply]

/-- Simultaneous equality of the ranked and addressed full-chart events
on an original endpoint with fixed names and a single field of addressed
marks. All charts and all name tests use that same reconstructed field. -/
theorem RankedChart.address_iff_ranked {hd : 2≤d} (C : RankedChart hd) (c : EndpointCode d)
    (f : List ℕ → Name) (hf : Function.Injective f) (U : (List ℕ × Table d) → Finset ℕ) (B : Set (Fin C.count → Name)) :
    let δ := formalExitDir hd
    let K := c.realOwners δ
    let lab := rankLabel K (nameOrder K f hf) c.1.exitWord
    (c.record δ,f,U)∈C.addressEvent B ↔ (c.record δ,f,rankSeeds lab K.card U)∈C.shape.namedShapeEvent hd C.gap δ C.order B := by
  let δ := formalExitDir hd
  let K := c.realOwners δ
  let lab := rankLabel K (nameOrder K f hf) c.1.exitWord
  obtain ⟨inj,avoid,_,_⟩ := rankLabel_keys K (nameOrder K f hf) c.1.exitWord (c.vacancy_not_owner δ)
  have eq (a : C.shape.Assignment hd) (fit : C.shape.fitsEndpoint hd a C.gap δ (c.record δ)) (mono : StrictMono (fun i ↦ f (C.shape.nodeKey hd a (C.order i)))) :
      U∈C.shape.addressSeedEvent hd a ↔ rankSeeds lab K.card U∈C.shape.seedEvent hd a := by
    obtain ⟨b,hR,gap,actual⟩ := fit
    have same : b=c := (endpointCode_record_injective _ hR).symm
    subst b
    have labels := C.assignment_labelled c δ f hf a gap actual mono
    have perm (u : C.shape.Nodes) : decodedPermutation lab K.card (C.shape.nodeKey hd a u) (C.shape.tableAt u)=C.shape.addressPermutation hd a [] u := by
      let F (i : (C.shape.tableAt u).2.1) := Encodable.encode (rankPort lab K.card (C.shape.nodeKey hd a u) i.val)
      have keys : F=Encodable.encode ∘ C.shape.incidenceAddress hd a [] u := by
        funext i; exact congrArg Encodable.encode (C.shape.rankPort_rows hd a lab inj K.card avoid [] K.card (by simp [rankPort,incomingAddress]) labels u i)
      have good : Function.Injective F := keys ▸ Encodable.encode_injective.comp (C.shape.incidenceAddress_injective hd a [] u)
      change (if hi : Function.Injective F then portPermutation F hi else Equiv.refl _)=_
      rw [dite_eq_left good]
      exact (by unfold BranchShape.addressPermutation; congr 1 : portPermutation F good=C.shape.addressPermutation hd a [] u)
    constructor
    · intro h u; unfold rankSeeds; rw [perm]; exact ((C.shape.addressPermutation hd a [] u).finsetCongr.symm_apply_eq).mpr (h u)
    · intro h u; have m := h u; unfold rankSeeds at m; rw [perm] at m; exact ((C.shape.addressPermutation hd a [] u).finsetCongr.symm_apply_eq).mp m
  dsimp only
  exact ⟨fun ⟨a,h,t,m,M⟩ ↦ ⟨a,h,t,m,(eq a h m).mp M⟩,fun ⟨a,h,t,m,M⟩ ↦ ⟨a,h,t,m,(eq a h m).mpr M⟩⟩

/-- A single original native endpoint with addressed mark seeds has
exactly one complete ranked marked chart almost surely. -/
theorem addressed_chart_partition (p : CriticalOffspring) (hd : 2≤d) (z : Site d) :
    ∀ᵐ Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)),
      ∃! C : RankedChart hd, Y∈C.addressEvent Set.univ := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have valid : ∀ᵐ Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)), ∀ q, Y.2.2 q⊆q.2.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (seed_valid_ae p hd))
  filter_upwards [native_ranked_endpoint_ae p hd z,valid] with Y hc ok
  obtain ⟨c,inj,eq,_,_⟩ := hc
  let K := c.realOwners (formalExitDir hd)
  let lab := rankLabel K (nameOrder K Y.2.1 inj) c.1.exitWord
  let V := rankSeeds lab K.card Y.2.2
  have hv := rankSeeds_valid lab K.card Y.2.2 ok
  obtain ⟨C,h⟩ := original_chart_exists hd c Y.2.1 inj V hv
  have convert (D : RankedChart hd) : Y∈D.addressEvent Set.univ ↔ (c.record (formalExitDir hd),Y.2.1,V)∈D.shape.namedShapeEvent hd D.gap (formalExitDir hd) D.order Set.univ := by
    have hY : Y=(c.record (formalExitDir hd),Y.2.1,Y.2.2) := Prod.ext eq rfl
    conv_lhs => rw [hY]
    exact D.address_iff_ranked c Y.2.1 inj Y.2.2 Set.univ
  exact ⟨C,(convert C).mpr h,fun D t ↦ RankedChart.shape_injective hd (ranked_charts_separate hd c Y.2.1 inj V hv D C ((convert D).mp t) h)⟩

end BRW.Simplified.Dimer
