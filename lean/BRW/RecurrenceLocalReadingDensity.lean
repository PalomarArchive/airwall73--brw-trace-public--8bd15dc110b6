module

public import BRW.RecurrenceAssembledReadings
public import BRW.RecurrencePrefixSeedLaw

@[expose] public section

/-! A one-reading criterion for the remaining density calculation in §5.2.
An exterior coefficient is shared across reconnections and local plane orders.
The index records the named root and the fixed incidences at every slot.
The local colour law and the physical plane marginal are specified. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical ENNReal
namespace BRW.Recurrence.NamedCut
open Colonies

variable {d k : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)

/-- One rooted incidence diagram over a prescribed set of named slots. -/
structure Completion (d : ℕ) [NeZero d] (C : NamedCut) (root : C.inside)
    (J : C.inside → Finset ℕ) (fixedDir : C.inside → ℕ → Dir d) where
  routes : ColonyRoutes
  tag : routes.vertices ≃ C.inside
  root_tag : tag ⟨[],routes.root⟩ = root
  dir : List ℕ → ℕ → Dir d
  entrance_mem : ∀ v : routes.vertices, routes.entrance v.val ∈ routes.inventory v.val
  subset : ∀ v : routes.vertices, J (tag v) ⊆ routes.inventory v.val
  agree : ∀ v : routes.vertices, ∀ i ∈ J (tag v), dir v.val i = fixedDir (tag v) i

namespace Completion
variable {C : NamedCut} {o : C.inside} {J : C.inside → Finset ℕ} {δ : C.inside → ℕ → Dir d}
    (M : Completion d C o J δ)

def marks (v : M.routes.vertices) : (M.routes.inventory v.val).powerset :=
  ⟨J (M.tag v),Finset.mem_powerset.mpr (M.subset v)⟩

def modelWeight (U : WeightExpansion p k d) (r : Reading C d) : ℝ≥0∞ :=
  (Set.range (M.routes.assemble (k := k) M.dir M.tag)).indicator (fun t ↦ markedLaw p d t.1.event *
    ∏ v : M.routes.vertices, U.fixedSubsetLaw (M.routes.inventory v.val) (M.dir v.val) (M.marks v)) r

theorem sum_modelWeight (U : WeightExpansion p k d) :
    ∑' r, M.modelWeight U r = (∏ a : C.inside, (U.B (J a) (fun i ↦ δ a i.val) : ℝ≥0∞)) *
      (U.ε : ℝ≥0∞) ^ (2 * C.inside.card - ∑ a : C.inside, (J a).card) := by
  unfold modelWeight
  rw [← tsum_subtype]
  rw [ColonyRoutes.assembled_colour_mass M.routes M.dir M.tag U M.entrance_mem M.marks]
  have card : M.routes.vertices.card = C.inside.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr M.tag
  have sizes (v : M.routes.vertices) :
      (M.routes.inventory v.val \ J (M.tag v)).card + (J (M.tag v)).card =
      (M.routes.inventory v.val).card := by
    rw [Finset.card_sdiff_of_subset (M.subset v),Nat.sub_add_cancel (Finset.card_le_card (M.subset v))]
  have hcount := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ ↦ sizes v)
  rw [Finset.sum_add_distrib,M.routes.inventory_sum M.entrance_mem,card,
    M.tag.sum_comp (fun a ↦ (J a).card)] at hcount
  have power : (∑ v : M.routes.vertices, (M.routes.inventory v.val \ J (M.tag v)).card) =
      2 * C.inside.card - ∑ a : C.inside, (J a).card := by omega
  simp only [coloringMass,marks,ENNReal.coe_mul,ENNReal.coe_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,power]
  congr 1
  calc
    _ = ∏ v : M.routes.vertices, (U.B (J (M.tag v)) (fun i ↦ δ (M.tag v) i.val) : ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro v _
      rw [show (fun i : J (M.tag v) ↦ M.dir v.val i.val) = (fun i ↦ δ (M.tag v) i.val) from
        funext fun i ↦ M.agree v i.val i.property]
    _ = _ := M.tag.prod_comp (fun a ↦ (U.B (J a) (fun i ↦ δ a i.val) : ℝ≥0∞))

end Completion

/-- Actual joint mass for one prescribed named reading on a given tree. -/
def physicalWeight (A B : Finset ℕ) (s : Set (PublicData d)) (C : NamedCut) (T : Finset ℕ)
    (r : Reading C d) : ℝ≥0∞ :=
  {t : Reading C d | readingTree C t = T}.indicator
    (fun t ↦ markedLaw p d (gate W A B s ∩ selected W B C ∩ readingEvent (p := p) C t)) r

/-- Evaluating a proposed reconstruction predicate only requires identifying
its event on the physical samples. Its joint seed/continuation measure is
the explicit product measure even for name comparisons across the cut. -/
theorem physicalWeight_of_seed_test (A B : Finset ℕ) (s : Set (PublicData d)) (C : NamedCut)
    (r : Reading C d) (U : Set (r.1.Seeds × MarkedSample d)) (hU : MeasurableSet U)
    (recognizes : gate W A B s ∩ selected W B C ∩ readingEvent (p := p) C r =ᵐ[markedLaw p d]
      r.1.record ⁻¹' U ∩ r.1.event) :
    physicalWeight W A B s C (readingTree C r) r =
      markedLaw p d r.1.event * (r.1.seedsLaw.prod (markedLaw p d)) U := by
  rw [physicalWeight,Set.indicator_of_mem (show r ∈ {t : Reading C d | readingTree C t = readingTree C r} from rfl),
    measure_congr recognizes,← Measure.restrict_apply (r.1.record_meas hU),
    ← Measure.map_apply r.1.record_meas hU,r.1.record_law,Measure.smul_apply,smul_eq_mul]

/-- Open Step 2 identification. For one erased forest and public test,
integrating the independent names and common continuation should give one
coefficient for each possible root and fixed-incidence record. For each
completion and *each individual reading*, this coefficient multiplies the
bare prefix mass and its prescribed colouring probability. Membership in
the image of the gluing map is tested in the definition of modelWeight. -/
def LocalReadingDensity : Prop :=
  ∀ (A B : Finset ℕ) (e f : ℕ), e ∈ B → f ∈ B → e < f →
    ∀ s : Set (PublicData d), PublicCylinder s → ∀ (C : NamedCut) (F : Finset ℕ), Disjoint F B →
      ∃ (I : Set (C.inside × (C.inside → Finset ℕ))) (exterior : I → ℝ≥0∞)
        (δ : I → C.inside → ℕ → Dir d)
        (M : ∀ i : I, Bool → Completion d C i.val.1 i.val.2 (δ i)),
        (∀ i b, (M i b).routes.diagramTree (M i b).tag = insert (if b then f else e) F) ∧
        ∀ (b : Bool) (r : Reading C d), readingTree C r = insert (if b then f else e) F →
          markedLaw p d (gate W A B s ∩ selected W B C ∩ readingEvent (p := p) C r) =
            ∑' i : I, exterior i * (M i b).modelWeight W r

theorem fixedBoundaryBalance_of_localReadingDensity (hd : 6 ≤ d) (h : LocalReadingDensity W) :
    FixedBoundaryBalance W := by
  apply fixedBoundaryBalance_of_localReadingBalance W hd
  intro A B e f he hf hef s hs C F hF
  obtain ⟨I,ext,δ,M,tree,density⟩ := h A B e f he hf hef s hs C F hF
  have law (b : Bool) (r : Reading C d) :
      physicalWeight W A B s C (insert (if b then f else e) F) r =
        ∑' i : I, ext i * (M i b).modelWeight W r := by
    by_cases ht : readingTree C r = insert (if b then f else e) F
    · exact (Set.indicator_of_mem (s := {t : Reading C d | readingTree C t = _}) ht _).trans (density b r ht)
    · rw [physicalWeight,Set.indicator_of_notMem (s := {t : Reading C d | readingTree C t = _}) ht]
      symm
      apply ENNReal.tsum_eq_zero.mpr
      intro i
      have outside : r ∉ Set.range ((M i b).routes.assemble
          (k := (exists_bud_offspring_count p).choose) (M i b).dir (M i b).tag) := by
        rintro ⟨a,rfl⟩
        exact ht (((M i b).routes.assemble_tree _ _ a).trans (tree i b))
      rw [Completion.modelWeight,Set.indicator_of_notMem outside,mul_zero]
  have one (b : Bool) : readingMass W A B s C (insert (if b then f else e) F) =
      ∑' i : I, ext i * ((∏ a : C.inside, (W.B (i.val.2 a) (fun x ↦ δ i a x.val) : ℝ≥0∞)) *
        (W.ε : ℝ≥0∞) ^ (2 * C.inside.card - ∑ a : C.inside, (i.val.2 a).card)) := by
    let T := insert (if b then f else e) F
    have mass : readingMass W A B s C T = ∑' r, physicalWeight W A B s C T r :=
      tsum_subtype {r : Reading C d | readingTree C r = T}
        (fun r ↦ markedLaw p d (gate W A B s ∩ selected W B C ∩ readingEvent (p := p) C r))
    rw [show insert (if b then f else e) F = T from rfl,mass]
    dsimp only [T]
    simp_rw [law b]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro i
    rw [ENNReal.tsum_mul_left,Completion.sum_modelWeight]
  exact (one false).trans (one true).symm

end BRW.Recurrence.NamedCut

#print axioms BRW.Recurrence.NamedCut.physicalWeight_of_seed_test
#print axioms BRW.Recurrence.NamedCut.Completion.sum_modelWeight
#print axioms BRW.Recurrence.NamedCut.fixedBoundaryBalance_of_localReadingDensity
