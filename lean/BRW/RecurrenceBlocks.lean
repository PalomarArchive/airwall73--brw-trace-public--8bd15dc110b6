module

public import BRW.RecurrenceMarkedLaw
public import BRW.RecurrenceContacts
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

/-! Disjoint three-step forcing blocks before Proposition 5.6. The incoming
step at spine level `3b+1` and all offspring steps at levels `3b+1,3b+2`
are prescribed. At both spine particles the marked child is zero and the
first uniform color variable is below the prescribed all-free threshold. -/

noncomputable section

namespace BRW.Recurrence

open MeasureTheory ProbabilityTheory LatticeProb
open scoped ENNReal

variable {d : ℕ} [NeZero d]

def blockK (p : CriticalOffspring) := (Colonies.exists_bud_offspring_count p).choose

def blockFamily (p : CriticalOffspring) : MarkedFamily :=
  ⟨blockK p, ⟨0, by have h := (Colonies.exists_bud_offspring_count p).choose_spec.1
                    dsimp [blockK]; omega⟩⟩

def blockLevel (b : ℕ) (r : Bool) : ℕ := 3*b + 1 + (if r then 1 else 0)

/-- Incoming step, followed by one slot per child at each of the two spine families. -/
abbrev StepSlot (k : ℕ) := Option (Bool × Fin k)

def blockAddress {k : ℕ} (g : KestenSample) (b : ℕ) : StepSlot k → List ℕ
  | none => spine g (3*b+1)
  | some (r,j) => spine g (blockLevel b r) ++ [j.val]

def blockEvent (p : CriticalOffspring) (a : Dir d) (t : Name) (b : ℕ) : Set (MarkedSample d) :=
  {z | (∀ r : Bool, z.1.1.1 (blockLevel b r) = blockFamily p) ∧
    (∀ s : StepSlot (blockK p), z.1.2 (blockAddress z.1.1 b s) = a) ∧
    ∀ r : Bool, z.2.2.1 (spine z.1.1 (blockLevel b r)) < t}

private theorem level_injective : Function.Injective (fun q : ℕ × Bool ↦ blockLevel q.1 q.2) := by
  rintro ⟨b,r⟩ ⟨c,s⟩ h
  change blockLevel b r = blockLevel c s at h
  have hbc : b = c := by cases r <;> cases s <;> simp [blockLevel] at h <;> omega
  subst c
  cases r <;> cases s <;> simp_all [blockLevel]

private def phase {k : ℕ} : StepSlot k → ℕ
  | none => 0
  | some (false,_) => 1
  | some (true,_) => 2

private theorem address_length {k : ℕ} (g : KestenSample) (b : ℕ) (s : StepSlot k) :
    (blockAddress g b s).length = 3*b+1+phase s := by
  rcases s with _|⟨r,j⟩
  · simp [blockAddress, phase]
  · cases r <;> simp [blockAddress, blockLevel, phase]

private theorem address_injective {k : ℕ} (g : KestenSample) :
    Function.Injective (fun q : ℕ × StepSlot k ↦ blockAddress g q.1 q.2) := by
  rintro ⟨b,s⟩ ⟨c,t⟩ h
  change blockAddress g b s = blockAddress g c t at h
  have hl := congrArg List.length h
  simp only [address_length] at hl
  have bound (v : StepSlot k) : phase v ≤ 2 := by
    rcases v with _|⟨r,j⟩
    · simp [phase]
    · cases r <;> simp [phase]
  obtain rfl : b = c := by have := bound s; have := bound t; omega
  apply congrArg (Prod.mk b)
  rcases s with _|⟨r,i⟩ <;> rcases t with _|⟨q,j⟩
  · rfl
  · cases q <;> simp [phase] at hl
  · cases r <;> simp [phase] at hl
  · cases r <;> cases q <;> simp_all [phase, blockAddress, Fin.ext_iff]

private theorem spine_injective (g : KestenSample) : Function.Injective (spine g) :=
  fun n m h ↦ by simpa only [length_spine] using congrArg List.length h

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ ↦ trivial⟩

private theorem spine_measurable (n : ℕ) : Measurable (fun g : KestenSample ↦ spine g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (f := fun q : List ℕ × MarkedFamily ↦ q.1 ++ [q.2.2.val])).comp
      (ih.prodMk ((measurable_pi_apply n).comp measurable_fst))

private theorem address_measurable {k : ℕ} (b : ℕ) (s : StepSlot k) :
    Measurable (fun g : KestenSample ↦ blockAddress g b s) := by
  rcases s with _|⟨r,j⟩
  · exact spine_measurable _
  · exact (measurable_of_countable (fun u : List ℕ ↦ u ++ [j.val])).comp (spine_measurable _)

private theorem eval_at {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (u : Ω → List ℕ) (X : Ω → List ℕ → α) (hu : Measurable u) (hX : Measurable X) :
    Measurable (fun z ↦ X z (u z)) :=
  (measurable_from_prod_countable_right (f := fun q : List ℕ × (List ℕ → α) ↦ q.2 q.1)
    (fun i ↦ measurable_pi_apply i)).comp (hu.prodMk hX)

private theorem read_field {I J α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : I → J) (hf : Function.Injective f) :
    MeasurePreserving (fun x : J → α ↦ fun i ↦ x (f i))
      (BranchingProcess.fieldMeasure μ) (BranchingProcess.fieldMeasure μ) :=
  ⟨Measurable.of_eval (fun i ↦ measurable_pi_apply (f i)), Measure.map_infinitePi_infinitePi_of_inj hf⟩

private def restrictBlocks {I : Type*} (F : Finset ℕ) (q : F × I) : ℕ × I := (q.1.val, q.2)

private theorem restrictBlocks_injective {I : Type*} (F : Finset ℕ) :
    Function.Injective (restrictBlocks (I := I) F) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  obtain ⟨hbc,hij⟩ := Prod.mk.inj h
  exact Prod.ext (Subtype.ext hbc) hij

private abbrev Packet (d k : ℕ) (F : Finset ℕ) :=
  (((F × Bool → MarkedFamily) × (F × StepSlot k → Dir d)) × (F × Bool → Name))

private def packetRead (p : CriticalOffspring) (F : Finset ℕ) (z : MarkedSample d) :
    Packet d (blockK p) F :=
  (((fun i ↦ z.1.1.1 (blockLevel i.1.val i.2)), fun i ↦ z.1.2 (blockAddress z.1.1 i.1.val i.2)),
    fun i ↦ z.2.2.1 (spine z.1.1 (blockLevel i.1.val i.2)))

private def packetLaw (p : CriticalOffspring) (d : ℕ) [NeZero d] (F : Finset ℕ) :
    Measure (Packet d (blockK p) F) :=
  ((BranchingProcess.fieldMeasure p.markedLaw.toMeasure).prod
    (BranchingProcess.fieldMeasure (stepLaw d))).prod (nameLaw _)

/-- Conditional on the tree the requested addresses are always distinct.
Consequently the conditional joint law of the step coordinates is constant;
the same holds for the color coordinates after fixing the spatial tree. -/
private theorem packet_preserving (p : CriticalOffspring) (F : Finset ℕ) :
    MeasurePreserving (packetRead (d := d) p F) (markedLaw p d) (packetLaw p d F) := by
  let fam := fun (g : KestenSample) (q : F × Bool) ↦ g.1 (blockLevel q.1.val q.2)
  let dirs := fun (g : KestenSample) (X : StepField d) (q : F × StepSlot (blockK p)) ↦
    X (blockAddress g q.1.val q.2)
  let colors := fun (z : SpatialSample d) (M : MarkFields) (q : F × Bool) ↦
    M.2.1 (spine z.1 (blockLevel q.1.val q.2))
  have hf : MeasurePreserving fam (kestenLaw p) (BranchingProcess.fieldMeasure p.markedLaw.toMeasure) :=
    (read_field p.markedLaw.toMeasure _ (level_injective.comp (restrictBlocks_injective F))).comp
      measurePreserving_fst
  have hd' : Measurable (Function.uncurry dirs) :=
    Measurable.of_eval fun q ↦ eval_at _ _ ((address_measurable _ _).comp measurable_fst) measurable_snd
  have hd (g : KestenSample) : MeasurePreserving (dirs g) (edgeStepLaw d)
      (BranchingProcess.fieldMeasure (stepLaw d)) :=
    read_field _ _ ((address_injective g).comp (restrictBlocks_injective F))
  have hfd := hf.skew_product hd' (ae_of_all _ fun g ↦ (hd g).map_eq)
  have hc' : Measurable (Function.uncurry colors) :=
    Measurable.of_eval fun q ↦ eval_at _ _ ((spine_measurable _).comp (measurable_fst.comp measurable_fst))
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hcoin : IsProbabilityMeasure Colonies.budCoinLaw := by
    unfold Colonies.budCoinLaw
    infer_instance
  let := hcoin
  have hselect : MeasurePreserving (fun M : MarkFields ↦ M.2.1) markLaw (nameLaw (List ℕ)) :=
    measurePreserving_fst.comp measurePreserving_snd
  have hc (z : SpatialSample d) : MeasurePreserving (colors z) markLaw (nameLaw (F × Bool)) :=
    (read_field (volume : Measure Name) _
      ((spine_injective z.1).comp (level_injective.comp (restrictBlocks_injective F)))).comp hselect
  exact hfd.skew_product hc' (ae_of_all _ fun z ↦ (hc z).map_eq)

def every (I : Type*) {α : Type*} (s : Set α) : Set (I → α) :=
  Set.univ.pi fun _ ↦ s

private theorem measurable_every (I : Type*) [Countable I] {α : Type*}
    [MeasurableSpace α] {s : Set α} (hs : MeasurableSet s) : MeasurableSet (every I s) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ ↦ hs)

private theorem field_every (I : Type*) [Fintype I] {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) :
    BranchingProcess.fieldMeasure μ (every I s) = (μ s) ^ Fintype.card I := by
  simp [BranchingProcess.fieldMeasure, Measure.infinitePi_eq_pi, every, Measure.pi_pi]

private def packetEvent (p : CriticalOffspring) (a : Dir d) (t : Name) (F : Finset ℕ) :
    Set (Packet d (blockK p) F) :=
  (every _ {blockFamily p} ×ˢ every _ {a}) ×ˢ every _ (Set.Iio t)

omit [NeZero d] in
private theorem packetEvent_measurable (p : CriticalOffspring) (a : Dir d) (t : Name) (F : Finset ℕ) :
    MeasurableSet (packetEvent p a t F) :=
  ((measurable_every _ (measurableSet_singleton _)).prod (measurable_every _ (measurableSet_singleton _))).prod
    (measurable_every _ measurableSet_Iio)

omit [NeZero d] in
private theorem inter_blockEvent_eq (p : CriticalOffspring) (a : Dir d) (t : Name) (F : Finset ℕ) :
    (⋂ b ∈ F, blockEvent p a t b) = packetRead p F ⁻¹' packetEvent p a t F := by
  ext z
  simp only [Set.mem_iInter, blockEvent, Set.mem_ofPred_eq, Set.mem_preimage, packetEvent,
    Set.mem_prod, every, Set.mem_pi, Set.mem_univ, forall_const, packetRead, Set.mem_singleton_iff,
    Set.mem_Iio]
  constructor
  · intro h
    exact ⟨⟨fun i ↦ (h i.1.val i.1.property).1 i.2, fun i ↦ (h i.1.val i.1.property).2.1 i.2⟩,
      fun i ↦ (h i.1.val i.1.property).2.2 i.2⟩
  · rintro ⟨⟨hf, hd⟩, hc⟩ b hb
    exact ⟨fun r ↦ hf (⟨b,hb⟩,r), fun s ↦ hd (⟨b,hb⟩,s), fun r ↦ hc (⟨b,hb⟩,r)⟩

theorem measurableSet_blockEvent (p : CriticalOffspring) (a : Dir d) (t : Name) (b : ℕ) :
    MeasurableSet (blockEvent p a t b) := by
  have h := (packet_preserving p {b}).measurable (packetEvent_measurable p a t {b})
  rw [← inter_blockEvent_eq] at h
  simpa using h

/-- The cost of fixing two marked families, all the prescribed directions, and
two independent uniforms. Fixing the continuing child removes a factor `k` from
each size-biased family mass. -/
def blockMass (p : CriticalOffspring) (d : ℕ) (t : Name) : ℝ≥0∞ :=
  (p.μ (blockK p))^2 * (((2*d : ℕ) : ℝ≥0∞)⁻¹)^(2*blockK p+1) * (ENNReal.ofReal (t : ℝ))^2

theorem blockEvent_inter_mass (p : CriticalOffspring) (a : Dir d) (t : Name) (F : Finset ℕ) :
    markedLaw p d (⋂ b ∈ F, blockEvent p a t b) = (blockMass p d t)^F.card := by
  rw [inter_blockEvent_eq, (packet_preserving p F).measure_preimage
    (packetEvent_measurable p a t F).nullMeasurableSet]
  simp only [packetLaw, packetEvent, Measure.prod_prod, nameLaw, field_every, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_bool, Fintype.card_option, Fintype.card_fin, StepSlot,
    unitInterval.volume_Iio, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    stepLaw_singleton, blockMass, mul_pow, ← pow_mul]
  change (p.μ (blockK p)) ^ _ * _ * _ = _
  simp only [Nat.mul_comm F.card]

theorem blockEvent_mass (p : CriticalOffspring) (a : Dir d) (t : Name) (b : ℕ) :
    markedLaw p d (blockEvent p a t b) = blockMass p d t := by
  simpa using blockEvent_inter_mass p a t {b}

theorem successfulBlocks_blockEvent (p : CriticalOffspring) (a : Dir d) (t : Name)
    (ht : 0 < (t : ℝ)) : SuccessfulBlocks (markedLaw p d) (blockEvent p a t) := by
  have hm := measurableSet_blockEvent p a t
  have hi : iIndepSet (blockEvent p a t) (markedLaw p d) := by
    apply (iIndepSet_iff_meas_biInter hm).mpr
    intro F
    simp [blockEvent_inter_mass, blockEvent_mass]
  refine ⟨hm, fun _ _ hij ↦ (hi.iIndepFun_indicator (β := ℝ)).indepFun hij, ?_, ?_⟩
  · intro i
    have h := hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := markedLaw p d) (hm i).nullMeasurableSet
    have h₀ := hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := markedLaw p d) (hm 0).nullMeasurableSet
    refine ⟨h.aemeasurable, h₀.aemeasurable, ?_⟩
    simp only [h.map_eq, h₀.map_eq, Measure.real, blockEvent_mass]
  · rw [blockEvent_mass]
    have hk : 0 < p.μ (blockK p) := (Colonies.exists_bud_offspring_count p).choose_spec.2
    have hx : 0 < (((2*d : ℕ) : ℝ≥0∞)⁻¹) := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.mul_pos_iff.mpr ⟨ENNReal.pow_pos hk _, ENNReal.pow_pos hx _⟩,
      ENNReal.pow_pos (ENNReal.ofReal_pos.mpr ht) _⟩

end BRW.Recurrence
