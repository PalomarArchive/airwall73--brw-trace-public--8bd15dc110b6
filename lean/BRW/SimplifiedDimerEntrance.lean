module

public import BRW.ProofGluingReconstruction
public import BRW.SimplifiedDimerReroot
public import BRW.SimplifiedDimerConfigurationSum
import all BRW.ProofGluingReconstruction

@[expose] public section

/-! Independence of the entrance and the unconditional positive expansion
for the sampled dimer weights. The change of variables is made separately
for each labelled exit address and hence retains multiplicities. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal NNReal
namespace BRW.Simplified.Dimer
open private directionVector_injective from BRW.ProofGluingReconstruction
variable {d : ℕ} [NeZero d]

/-- Interchanging entrance labels bijects the two lists of labels assigned to outgoing ports. -/
def swapExitLabels {I : Finset ℕ} {j k : ℕ} (hj : j∈I) (hk : k∈I) :
    ↥(I.erase k) ≃ ↥(I.erase j) :=
  (Equiv.swap j k).subtypeEquiv fun i ↦ by
    by_cases hi : i=j
    · subst i; by_cases h : j=k <;> simp [h,hj,hk,Ne.symm]
    by_cases hi' : i=k
    · subst i; simp
    · simp [Equiv.swap_apply_of_ne_of_ne hi hi',hi,hi']

/-- Move each existing exit address with its vertex and give the old entrance the new boundary word. -/
def reversedLabels {I : Finset ℕ} {j k : ℕ} (hj : j∈I) (hk : k∈I) (h : k≠j)
    (g : ↥(I.erase j) → List ℕ) (b : ↥(I.erase k)) : List ℕ :=
  reverseAddress (g ⟨k,mem_erase.mpr ⟨h,hk⟩⟩) (g (swapExitLabels hj hk b))

/-- Reading the new exit at the old entrance recovers the reverse of the distinguished word. -/
theorem reversedLabels_entrance {I : Finset ℕ} {j k : ℕ} (hj : j∈I) (hk : k∈I) (h : k≠j)
    (g : ↥(I.erase j) → List ℕ) :
    reversedLabels hj hk h g ⟨j,mem_erase.mpr ⟨h.symm,hj⟩⟩ = (g ⟨k,mem_erase.mpr ⟨h,hk⟩⟩).reverse := by
  have he : swapExitLabels hj hk ⟨j,mem_erase.mpr ⟨h.symm,hj⟩⟩ = ⟨k,mem_erase.mpr ⟨h,hk⟩⟩ :=
    Subtype.ext (Equiv.swap_apply_left ..)
  unfold reversedLabels
  rw [he]
  simpa using reverseAddress_below (g ⟨k,_⟩) []

/-- The address assignments can be recovered even when several ports prescribe the same bond. -/
theorem reversedLabels_injective {I : Finset ℕ} {j k : ℕ} (hj : j∈I) (hk : k∈I) (h : k≠j) :
    Function.Injective (reversedLabels hj hk h) := by
  intro g f he
  let z : I.erase j := ⟨k,mem_erase.mpr ⟨h,hk⟩⟩
  have hm := congrFun he ⟨j,mem_erase.mpr ⟨h.symm,hj⟩⟩
  have hpath : g z = f z := List.reverse_inj.mp (by simpa only [reversedLabels_entrance] using hm)
  funext b
  obtain ⟨b,rfl⟩ := (swapExitLabels hj hk).surjective b
  have hh := congrFun he b
  change reverseAddress (g z) _ = reverseAddress (f z) _ at hh
  rw [← hpath] at hh
  exact (reverseAddressEquiv (g z)).injective hh

/-- Each individual exit assignment is a measurable event in the ordinary field. -/
theorem measurableSet_fits {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) (j : ℕ) (g : ↥(I.erase j) → List ℕ) :
    MeasurableSet {X : Ord.Sample d | Fits port I j g X} := by
  have hr : MeasurableSet {X : Ord.Sample d | Set.range g = exits a (port j).inside X} := by
    simp only [Set.ext_iff,Set.ofPred_forall]
    apply MeasurableSet.iInter; intro w
    by_cases hw : w∈Set.range g
    · simpa only [hw,true_iff] using measurableSet_exit a (port j).inside w
    · simp only [hw,false_iff]
      exact (measurableSet_exit a (port j).inside w).compl
  apply (MeasurableSet.const _).inter (hr.inter ?_)
  change MeasurableSet {X : Ord.Sample d | ∀ b, position (port j).inside X.2 (g b).dropLast=(port b).inside ∧
    position (port j).inside X.2 (g b)=(port b).outside}
  simp only [Set.ofPred_forall]
  exact .iInter fun b ↦ (measurableSet_eq_fun ((measurable_position _ _).comp measurable_snd) measurable_const).inter
    (measurableSet_eq_fun ((measurable_position _ _).comp measurable_snd) measurable_const)

/-- Transport an actual compatible stopped-tree labelling to the new entrance. -/
theorem fits_reversed {a : Site d} (port : ℕ → Port a) {I : Finset ℕ} {j k : ℕ}
    (hj : j∈I) (hk : k∈I) (h : k≠j) (g : ↥(I.erase j) → List ℕ) (X : Ord.Sample d)
    (hf : Fits port I j g X) :
    Fits port I k (reversedLabels hj hk h g)
      (rerootFields (g ⟨k,mem_erase.mpr ⟨h,hk⟩⟩) (outwardStep (port k)) (outwardStep (port j)) X) := by
  let z : I.erase j := ⟨k,mem_erase.mpr ⟨h,hk⟩⟩
  let v := g z
  let Y := rerootFields v (outwardStep (port k)) (outwardStep (port j)) X
  have hx b : g b∈exits a (port j).inside X := hf.2.1 ▸ Set.mem_range_self b
  have hpar := (hf.2.2 z).1
  have htip := (hf.2.2 z).2
  have hdir : X.2 v=outwardStep (port k) := by
    apply directionVector_injective
    apply add_left_cancel (a := (port k).inside)
    rw [outwardStep_spec,← hpar]
    have he := position_child (port j).inside X.2 v.dropLast (v.getLast (hx z).1)
    rw [List.dropLast_append_getLast] at he
    exact he.symm.trans htip
  have hb := reroot_boundary (port j) (port k) X v (hx z) hpar.symm hdir
  let e := swapExitLabels hj hk
  refine ⟨(reverseAddressEquiv v).injective.comp (hf.1.comp e.injective),Set.ext fun w ↦ ?_,fun b ↦ ?_⟩
  · constructor
    · rintro ⟨b,rfl⟩
      exact (hb _).1.mpr (hx (e b))
    · intro hw
      obtain ⟨u,rfl⟩ := (reverseAddressEquiv v).surjective w
      obtain ⟨b,rfl⟩ := hf.2.1.symm ▸ (hb u).1.mp hw
      exact ⟨e.symm b,by change reverseAddress v (g (e (e.symm b))) = _; rw [e.apply_symm_apply]; rfl⟩
  · by_cases hjb : b.val=j
    · obtain rfl : b = ⟨j,mem_erase.mpr ⟨h.symm,hj⟩⟩ := Subtype.ext hjb
      rw [reversedLabels_entrance]
      exact (reversed_exit (port j) (port k) X v (hx z) hpar.symm hdir).2
    · have heb : (e b).val=b.val := Equiv.swap_apply_of_ne_of_ne hjb (mem_erase.mp b.property).1
      have hne : g (e b) ≠ v := by
        intro hh
        exact (mem_erase.mp b.property).1 (heb.symm.trans (congrArg Subtype.val (hf.1 hh)))
      have he := (hb (g (e b))).2 (hx _) hne
      exact ⟨he.1.trans (by simpa [heb] using (hf.2.2 (e b)).1),he.2.trans (by simpa [heb] using (hf.2.2 (e b)).2)⟩

/-- The actual stopped-tree mass is the same at every entrance. -/
theorem rootedWeight_eq (p : CriticalOffspring) {a : Site d} (port : ℕ → Port a) (I : Finset ℕ)
    {j k : ℕ} (hj : j∈I) (hk : k∈I) : rootedWeight p port I j = rootedWeight p port I k := by
  suffices bound : ∀ j k : ℕ, j∈I → k∈I → rootedWeight p port I j ≤ rootedWeight p port I k from
    le_antisymm (bound j k hj hk) (bound k j hk hj)
  intro j k hj hk
  by_cases h : k=j
  · exact h ▸ le_rfl
  let test (l : ℕ) (g : ↥(I.erase l) → List ℕ) (X : Ord.Sample d) : ℝ≥0∞ := if Fits port I l g X then 1 else 0
  have hm l g : Measurable (test l g) := Measurable.ite (measurableSet_fits ..) measurable_const measurable_const
  have hsum l (hl : l∈I) : rootedWeight p port I l = ∑' g, ∫⁻ X, test l g X ∂Ord.law p d := by
    rw [rootedWeight,ite_eq_right (nonempty_iff_ne_empty.mp ⟨_,hl⟩)]
    exact lintegral_tsum fun g ↦ (hm l g).aemeasurable
  rw [hsum j hj,hsum k hk]
  refine (ENNReal.tsum_le_tsum (g := fun g ↦ ∫⁻ X, test k (reversedLabels hj hk h g) X ∂Ord.law p d) ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective (reversedLabels_injective hj hk h) (fun f ↦ ∫⁻ X, test k f X ∂Ord.law p d))
  intro g
  let v := g ⟨k,mem_erase.mpr ⟨h,hk⟩⟩
  rw [← (rerootFields_preserving p v (outwardStep (port k)) (outwardStep (port j))).lintegral_comp (hm k _)]
  apply lintegral_mono
  intro X
  by_cases hf : Fits port I j g X
  · exact le_of_eq (by simp [test,hf,fits_reversed port hj hk h g X hf,v])
  · simp [test,hf]

/-- The stopped weights defining the dimer model are entrance independent without any additional hypothesis. -/
theorem entranceIndependent (p : CriticalOffspring) : EntranceIndependent p d := by
  intro a port I j hj
  let hI : I.Nonempty := ⟨_,hj⟩
  rw [weight,dite_eq_left hI]
  exact rootedWeight_eq p port I (min'_mem I hI) hj

/-- Lemma 6.1 for the stopped dimer model, with one positive epsilon uniform in the dimer and all prescribed ports. -/
theorem coefficients (p : CriticalOffspring) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (a : Site d) (port : ℕ → Port a),
      ∃ B : Finset ℕ → ℝ≥0, ∀ I, 0 < B I ∧
        weight p port I = ∑ J ∈ I.powerset, (B J : ℝ≥0∞)*(ε:ℝ≥0∞)^(I.card-J.card) :=
  coefficients_of_entrance p (entranceIndependent p)

end BRW.Simplified.Dimer
