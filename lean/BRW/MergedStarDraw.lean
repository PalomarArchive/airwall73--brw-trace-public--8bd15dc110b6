module

public import BRW.ProofCutIntensity
public import BRW.SpineCandidates
import all BRW.ProofCutIntensity

@[expose] public section

/-! A simultaneous realization of the entire sequence of cut marks, on
the original sample of names and completions, in every dimension d ≥ 5. -/

noncomputable section
open LatticeProb MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Simplified

/-- On a countable state space the sampled singleton has positive mass almost surely. -/
theorem sampled_atom_ne_zero {A : Type*} [MeasurableSpace A] [Countable A] (μ : Measure A) :
    ∀ᵐ a ∂μ, μ {a} ≠ 0 := by
  have hp (a : A) : ∀ᵐ w ∂μ, w=a → μ {a} ≠ 0 := by
    by_cases h : μ {a}=0
    · exact (measure_eq_zero_iff_ae_notMem.mp h).mono fun w hw he ↦ (hw he).elim
    · exact ae_of_all _ fun _ _ ↦ h
  exact (ae_all_iff.mpr hp).mono fun a h ↦ h a rfl

end BRW.Simplified

namespace BRW.Merged.Star
open Cut Five
open BRW.Cut (Seed TreeAddress TerminalIndex PairIndex indexedBondLaw finiteSide seedKernel
  completionKernel completionGivenTree encodePair encodeCompletion restrictNames restrictNameIndex
  sampleCode spineTest codedObservation levelLaw codedMark)
open private measurable_finiteSide indexedBondLaw_eq decode_sampleCode measurable_sampleCode
  measurable_codedObservation levelLaw_fst measurable_observedCode measurable_codedMark
  from BRW.ProofCutIntensity

variable [ambientStar : StarDimension]

abbrev Sample := SpatialSample starDim × Seed

def law (p : CriticalOffspring) : Measure Sample := (spatialLaw p starDim) ⊗ₘ seedKernel

instance (p : CriticalOffspring) : IsProbabilityMeasure (law p) := by
  unfold law
  infer_instance

theorem tree_law (p : CriticalOffspring) :
    MeasurePreserving Prod.fst (law p) (spatialLaw p starDim) :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

def publicData (x : Sample) := codedObservation (sampleCode 0 x)
def mark (n : ℕ) (x : Sample) := codedMark (sampleCode n x)

theorem measurable_publicData : Measurable publicData :=
  measurable_codedObservation.comp (measurable_sampleCode 0)

theorem measurable_mark (n : ℕ) : Measurable (mark n) :=
  measurable_codedMark.comp (measurable_sampleCode n)

theorem observed_law (p : CriticalOffspring) :
    MeasurePreserving publicData (law p) (observationLaw p) := by
  refine ⟨measurable_publicData, ?_⟩
  have he := levelLaw_fst p 0
  unfold levelLaw Measure.fst at he
  rw [Measure.map_map measurable_fst (measurable_observedCode 0)] at he
  exact he

def Realized (x : Sample) : Prop :=
  ∃ (hf : FiniteFibers x.1) (u : Draw x.1), Function.Injective u.1 ∧
    (∀ b, Shearer.IsMatching (u.2 b) ∧ treeTruePairs (TreeSet x.1) (SiteMap x.1) hf b ⊆ u.2 b) ∧
    publicData x = observed x.1 u ∧ ∀ n, mark n x =
      (⟨kestenRootSide x.1.1 u.1 n,namedSpineEdge x.1 u.1 n⟩ : CutMark)

theorem realized (p : CriticalOffspring) : ∀ᵐ x ∂law p, Realized x := by
  let base := (spatialLaw p starDim) ⊗ₘ seedKernel
  let law (ω : SpatialSample starDim) (b : Sym2 (Site starDim)) := indexedBondLaw (finiteSide ω b true,finiteSide ω b false)
  have hlaw b : Measurable (fun ω ↦ law ω b) :=
    (measurable_of_countable indexedBondLaw).comp ((measurable_finiteSide b true).prodMk (measurable_finiteSide b false))
  have hgood (b : Sym2 (Site starDim)) : ∀ᵐ q ∂base, law q.1 b {q.2.2 b} ≠ 0 := by
    apply Measure.ae_compProd_of_ae_ae
    · have hv : Measurable (fun q : SpatialSample starDim × Seed ↦ q.2.2 b) := ((measurable_pi_apply b).comp measurable_snd).comp measurable_snd
      have eq : {q : SpatialSample starDim × Seed | law q.1 b {q.2.2 b} ≠ 0} =
          ⋃ v : Finset PairIndex, {q | q.2.2 b = v} ∩ {q | law q.1 b {v} ≠ 0} := by
        ext q
        refine ⟨fun h ↦ Set.mem_iUnion.mpr ⟨_,rfl,h⟩,?_⟩
        intro h
        obtain ⟨v,he,hm⟩ := Set.mem_iUnion.mp h
        change q.2.2 b = v at he
        change law q.1 b {q.2.2 b} ≠ 0
        rw [he]; exact hm
      rw [eq]
      exact MeasurableSet.iUnion fun v ↦ (measurableSet_eq_fun hv measurable_const).inter
        (measurableSet_eq_fun (((Measure.measurable_coe (measurableSet_singleton v)).comp (hlaw b)).comp measurable_fst) measurable_const).compl
    · apply ae_of_all; intro ω
      rw [seedKernel,Kernel.prod_apply,Kernel.const_apply]
      have hb : MeasurePreserving (fun M ↦ M b) (completionKernel ω) (law ω b) :=
        ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩
      exact Measure.quasiMeasurePreserving_snd.ae (hb.quasiMeasurePreserving.ae (Simplified.sampled_atom_ne_zero _))
  have hnames : ∀ᵐ q ∂base, Function.Injective q.2.1 := by
    apply Measure.ae_compProd_of_ae_ae
    · change MeasurableSet {q : SpatialSample starDim × Seed | ∀ a b, q.2.1 a = q.2.1 b → a=b}
      simp only [Set.ofPred_forall]
      have hv (a : TreeAddress ⊕ TerminalIndex) : Measurable (fun q : SpatialSample starDim × Seed ↦ q.2.1 a) :=
        ((measurable_pi_apply a).comp measurable_fst).comp measurable_snd
      exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        (measurableSet_eq_fun (hv a) (hv b)).himp (MeasurableSet.const (a=b))
    · apply ae_of_all; intro ω
      rw [seedKernel,Kernel.prod_apply,Kernel.const_apply]
      exact Measure.quasiMeasurePreserving_fst.ae (names_injective_ae _)
  filter_upwards [hnames,ae_all_iff.mpr hgood,(tree_law p).quasiMeasurePreserving.ae
    (finite_bondTerminals_ae p starDim_gt (0 : Site starDim))] with t hi ht hf
  let ω := t.1
  have hslot (b : Sym2 (Site starDim)) : ∃ M,
      (Shearer.IsMatching M ∧ treeTruePairs (TreeSet ω) (SiteMap ω) hf b ⊆ M) ∧
      M.map (encodePair ω b) = t.2.2 b := by
    let := leftTerminalFintype (TreeSet ω) (SiteMap ω) b (hf b)
    let := rightTerminalFintype (TreeSet ω) (SiteMap ω) b (hf b)
    by_contra hh
    apply ht b
    rw [show law ω b = _ from indexedBondLaw_eq ω hf b,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),measure_eq_zero_iff_ae_notMem]
    exact (Shearer.conditionedLaw_good _ (treeTruePairs_matching _ _ hf b)).mono
      fun M hM hE ↦ hh ⟨M,hM,hE⟩
  choose M hM hcode using hslot
  refine ⟨hf,(restrictNames ω t.2.1,M),hi.comp (Sum.map_injective.mpr
    ⟨Subtype.val_injective,Subtype.val_injective⟩),hM,?_⟩
  have henc : encodeCompletion ω M = t.2.2 := funext hcode
  have hd := fun n ↦ decode_sampleCode ω t.2.1 M n
  rw [henc] at hd
  exact ⟨congrArg TestInput.observations (hd 0),fun n ↦
    congrArg (fun z ↦ (⟨z.rootSide,z.edge⟩ : CutMark)) (hd n)⟩

end BRW.Merged.Star
