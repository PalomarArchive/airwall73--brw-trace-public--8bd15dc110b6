module

public import BRW.SimplifiedDimerPublicProbes
public import BRW.SimplifiedDimerWindowIdentification

@[expose] public section

/-! Read a smaller root-size cutoff in a larger observation window. This permits tests on public fixed bonds arbitrarily far from a small root piece. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- The distinct owners of the visible root-side particles in a spatial window. -/
def localRootOwners (Q : Finset (Site d)) (W : Window d) (v : List ℕ) : Set (List ℕ) :=
  {r | ∃ w x, ¬v <+: w ∧ windowSite W w=some x ∧ x∈Q ∧ windowOwner W w=r}

/-- The public names on one side are the image of its distinct owner keys. -/
theorem localRootOwners_names (Q : Finset (Site d)) (W : Window d) (v : List ℕ) (f : List ℕ → Name) :
    f '' localRootOwners Q W v=windowRootNames Q W f v := by
  ext n
  exact ⟨fun ⟨r,⟨w,x,p,s,h,eq⟩,nm⟩ ↦ ⟨w,x,p,s,h,(congrArg f eq).trans nm⟩,
    fun ⟨w,x,p,s,h,eq⟩ ↦ ⟨_,⟨w,x,p,s,h,rfl⟩,eq⟩⟩

/-- The owner set detects any smaller size threshold, without having to limit the physical support of other observations. -/
def localSizeGate (Q : Finset (Site d)) (W : Window d) (v : List ℕ) (k : ℕ) : Prop :=
  ∃ K : Finset (List ℕ), K.card≤k ∧ localRootOwners Q W v⊆(K : Set (List ℕ))

/-- A root-size gate in any chosen viewing window is Borel. -/
theorem measurable_localSizeGate (Q : Finset (Site d)) (v : List ℕ) (k : ℕ) :
    MeasurableSet {W | localSizeGate Q W v k} := by
  have eq : {W | localSizeGate Q W v k}={W : Window d | ∃ K : Finset (List ℕ), K.card≤k ∧
      ∀ w x, ¬v <+: w → windowSite W w=some x → x∈Q → windowOwner W w∈K} := by
    ext W; exact ⟨fun ⟨K,h,b⟩ ↦ ⟨K,h,fun w x p s q ↦ b (show windowOwner W w∈localRootOwners Q W v from ⟨w,x,p,s,q,rfl⟩)⟩,
      fun ⟨K,h,b⟩ ↦ ⟨K,h,by rintro r ⟨w,x,p,s,q,eq⟩; exact eq ▸ b w x p s q⟩⟩
  rw [eq]; simp only [Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  refine .iUnion fun K ↦ (MeasurableSet.const _).inter (.iInter fun w ↦ .iInter fun x ↦ .iInter fun _ ↦ ?_)
  by_cases h : x∈Q
  · have z := (measurableSet_windowSite w x).compl.union ((measurable_windowOwner w) K.measurableSet)
    convert z using 1; ext W; simp [h,imp_iff_not_or]
  · simp [h]

/-- Count comparison for a visible finite owner set. -/
theorem localSizeGate_card (Q : Finset (Site d)) (W : Window d) (v : List ℕ) (k : ℕ) {S : Set (List ℕ)}
    (finite : S.Finite) (eq : localRootOwners Q W v=S) : localSizeGate Q W v k ↔ S.ncard≤k := by
  unfold localSizeGate; rw [eq]
  constructor
  · rintro ⟨K,h,sub⟩; exact (Set.ncard_le_ncard sub K.finite_toSet).trans (by simpa using h)
  · intro h; exact ⟨finite.toFinset,by rwa [←Set.ncard_eq_toFinset_card S finite],fun x h ↦ finite.mem_toFinset.mpr h⟩

/-- For a bounded root side of the native finite tree, the gate is exactly its true count of distinct colonies. -/
theorem EndpointCode.gate_count (b : EndpointCode d) (δ : Dir d) (v : List ℕ) (s k : ℕ) (bound : (b.rootOwnerKeys δ v).card≤ s) :
    let Q := latticeCube (0 : Site d) (2*(s:ℝ))
    localSizeGate Q (finiteWindow (cutWindow Q) (b.record δ)) v k ↔ (b.rootOwnerKeys δ v).card≤k := by
  let Q := latticeCube (0 : Site d) (2*(s:ℝ))
  obtain ⟨f,hf⟩ := (names_injective_ae (List ℕ)).exists
  have names := (localRootOwners_names Q _ v f).trans (b.window_root_names δ v s bound f)
  simpa using localSizeGate_card Q _ _ k (b.rootOwnerKeys δ v).finite_toSet (Set.image_injective.mpr hf names)

/-- The same gate in the Kesten window counts all colonies of the genuine root piece. -/
theorem ray_gate_count (Z : MarkedInput d) (n s k : ℕ) (fin : (rayRootKeys Z.1 n).Finite) (bound : (rayRootKeys Z.1 n).ncard≤ s) :
    let Q := latticeCube (0 : Site d) (2*(s:ℝ))
    localSizeGate Q (kestenWindow (cutWindow Q) Z.1) (spine Z.1.1 (n+1)) k ↔ (rayRootKeys Z.1 n).ncard≤k := by
  let Q := latticeCube (0 : Site d) (2*(s:ℝ))
  obtain ⟨f,hf⟩ := (names_injective_ae (List ℕ)).exists
  let Z' : MarkedInput d := (Z.1,f,Z.2.2)
  have names := (localRootOwners_names Q _ _ f).trans (window_root_names_eq Z' n s fin bound)
  exact localSizeGate_card Q _ _ k fin (Set.image_injective.mpr hf names)

end BRW.Simplified.Dimer
