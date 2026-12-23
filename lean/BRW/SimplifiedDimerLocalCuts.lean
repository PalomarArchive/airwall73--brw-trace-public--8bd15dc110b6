module

public import BRW.SimplifiedDimerCutReadout

@[expose] public section

/-! Recognize each actual free ray cut with bounded root-side size in
one deterministic spatial window, including the marks at both ends. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

/-- Include the two sites and all incident external endpoints of each dimer adjacent to the root-side core. -/
def cutWindow (Q : Finset (Site d)) : Finset (Site d) :=
  withNeighbours Q ∪ (withNeighbours Q).biUnion (fun x ↦ withNeighbours (sites (base x)))

/-- A real particle at a core or neighbouring site has its original owner and its full marked port table visible. -/
theorem cutWindow_marks (hd : 2≤d) (Q : Finset (Site d)) (Z : MarkedInput d) (w : List ℕ) (hw : w∈kestenTree Z.1.1)
    (x : Site d) (hx : position 0 Z.1.2 w=x) (vis : x∈withNeighbours Q) :
    let W := kestenWindow (cutWindow Q) Z.1
    windowMarks hd (base x) (windowOwner W w) W Z.2.2 = sampleMarks hd Z.1 Z.2.2 (owner 0 Z.1.2 w) := by
  have halo : withNeighbours (sites (base x))⊆cutWindow Q := fun _ h ↦ mem_union_right _ (mem_biUnion.mpr ⟨x,vis,h⟩)
  have inside : sites (base (position 0 Z.1.2 w))⊆cutWindow Q := hx.symm ▸ (fun _ h ↦ halo (mem_union_left _ h) : sites (base x)⊆cutWindow Q)
  dsimp only
  rw [windowOwner_kesten _ _ w hw inside]
  exact windowMarks_kesten hd _ _ _ _ ((owner_base ..).trans (congrArg base hx)) halo _

/-- Read a particular outgoing child slot on the hidden, directed ray, testing its two actual mark bits, its root-side size, and the physical change of dimer. -/
def windowFreeCut (hd : 2≤d) (Q : Finset (Site d)) (t : ℕ) (W : Window d) (U : (List ℕ × Table d) → Finset ℕ)
    (u : List ℕ) (k : ℕ) : Prop :=
  let v := u++[k]
  ∃ x y : Site d, W u=.inr (x,true) ∧ W v=.inr (y,true) ∧ x∈Q ∧ y∈withNeighbours Q ∧ base x≠base y ∧
    Encodable.encode (some (u,v) : PortKey)∉windowMarks hd (base x) (windowOwner W u) W U ∧
    Encodable.encode (some (v,u) : PortKey)∉windowMarks hd (base y) (windowOwner W v) W U ∧ windowCutSize Q v t W

omit [NeZero d] in
/-- A spine row in a Kesten window gives both its physical location and its actual genealogical ray address. -/
theorem windowSpine_iff (B : Finset (Site d)) (ω : SpatialSample d) (w : List ℕ) (x : Site d) :
    kestenWindow B ω w=.inr (x,true) ↔ w=spine ω.1 w.length ∧ position 0 ω.2 w=x ∧ x∈B := by
  by_cases mem : w∈kestenTree ω.1
  · by_cases hb : position 0 ω.2 w∈B <;> simp [kestenWindow,entry,mem,hb]
    · exact ⟨fun ⟨hx,hs⟩ ↦ ⟨hs,hx,hx ▸ hb⟩,fun ⟨hs,hx,_⟩ ↦ ⟨hx,hs⟩⟩
    · rintro _ h; exact h ▸ hb
  · have off : w≠spine ω.1 w.length := fun h ↦ mem (h.symm ▸ spine_mem_kestenTree ω.1 _)
    simp [kestenWindow,mem,off]

/-- The local predicate on arbitrary addresses selects exactly the actual free Kesten ray step at that depth with at most t root-side colonies. -/
theorem local_free_cut_iff (hd : 2≤d) (Z : MarkedInput d) (t : ℕ) (u : List ℕ) (k : ℕ)
    (finite : (rayRootKeys Z.1 u.length).Finite) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    windowFreeCut hd Q t (kestenWindow (cutWindow Q) Z.1) Z.2.2 u k ↔
      u=spine Z.1.1 u.length ∧ u++[k]=spine Z.1.1 (u.length+1) ∧ freeRayStep hd Z u.length ∧
      (rayRootKeys Z.1 u.length).ncard≤t := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let W := kestenWindow B Z.1
  let v := u++[k]
  have halo : withNeighbours Q⊆B := fun _ h ↦ mem_union_left _ h
  have size := windowCutSize_iff Z.1 u.length t finite Q B rfl halo
  have lv : v.length=u.length+1 := by simp [v]
  have read {w : List ℕ} (hw : w∈kestenTree Z.1.1) {x : Site d} (hx : position 0 Z.1.2 w=x) (vis : x∈withNeighbours Q) (l : PortKey) :
      Encodable.encode l∉windowMarks hd (base x) (windowOwner W w) W Z.2.2 ↔ wordMark hd Z w l=false := by
    rw [cutWindow_marks hd Q Z w hw x hx vis]; simp [wordMark]
  constructor
  · rintro ⟨x,y,hu,hv,hx,hy,cross,m₁,m₂,sz⟩
    obtain ⟨us,ux,_⟩ := (windowSpine_iff B Z.1 u x).mp hu
    obtain ⟨vs,vy,_⟩ := (windowSpine_iff B Z.1 v y).mp hv
    rw [lv] at vs
    have memu := us.symm ▸ spine_mem_kestenTree Z.1.1 u.length
    have memv := vs.symm ▸ spine_mem_kestenTree Z.1.1 (u.length+1)
    refine ⟨us,vs,⟨?_,?_,?_⟩,size.mp (vs ▸ sz)⟩
    · change base (spatialSpine 0 Z.1 u.length)≠base (spatialSpine 0 Z.1 (u.length+1))
      simpa only [spatialSpine,← us,← vs,ux,vy] using cross
    · have h := (read memu ux (mem_union_left _ hx) (some (u,v))).mp m₁
      change wordMark hd Z _ _=false; simpa only [← us,← vs] using h
    · have h := (read memv vy hy (some (v,u))).mp m₂
      change wordMark hd Z _ _=false; simpa only [← us,← vs] using h
  · rintro ⟨us,vs,hfree,hc⟩
    change v=spine Z.1.1 (u.length+1) at vs
    let x := position 0 Z.1.2 u
    let y := position 0 Z.1.2 v
    have memu : u∈kestenTree Z.1.1 := us.symm ▸ spine_mem_kestenTree Z.1.1 _
    have memv : v∈kestenTree Z.1.1 := vs.symm ▸ spine_mem_kestenTree Z.1.1 _
    have side : ¬spine Z.1.1 (u.length+1) <+: u := fun h ↦ by have := h.length_le; simp at this
    have hx : x∈Q := rayRootKeys_box Z.1 u.length t finite hc u memu side x rfl
    have vis := endpoints_mem_withNeighbours Q (position_child_adj 0 Z.1.2 u k) (.inl hx)
    have cross := hfree.1
    change base (position 0 Z.1.2 (spine Z.1.1 u.length))≠base (position 0 Z.1.2 (spine Z.1.1 (u.length+1))) at cross
    rw [← us,← vs] at cross
    refine ⟨x,y,(windowSpine_iff B Z.1 u x).mpr ⟨us,rfl,halo vis.1⟩,
      (windowSpine_iff B Z.1 v y).mpr ⟨lv.symm ▸ vs,rfl,halo vis.2⟩,hx,vis.2,cross,
      (read memu rfl vis.1 _).mpr ?_,(read memv rfl vis.2 _).mpr ?_,(congrArg (fun a ↦ windowCutSize Q a t W) vs).mpr (size.mpr hc)⟩
    · simpa only [← us,← vs] using hfree.2.1
    · simpa only [← us,← vs] using hfree.2.2

/-- The genealogical child slot at depth n on the original Kesten spine. -/
def raySlot (ω : KestenSample) (n : ℕ) : List ℕ × ℕ := (spine ω n,(ω.1 n).2.val)

/-- Different depths yield different actual addressed child slots. -/
theorem raySlot_injective (ω : KestenSample) : Function.Injective (raySlot ω) :=
  fun i j h ↦ by simpa only [raySlot,length_spine] using congrArg (fun q : List ℕ × ℕ ↦ q.1.length) h

/-- A bounded root-side free cut read at an arbitrary addressed slot is precisely an actual eligible spine step with that slot, with no extra multiplicity from other visits to its dimer. -/
theorem windowFreeCut_raySlot (hd : 2≤d) (Z : MarkedInput d) (t : ℕ) (u : List ℕ × ℕ)
    (finite : ∀ n, (rayRootKeys Z.1 n).Finite) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    windowFreeCut hd Q t (kestenWindow (cutWindow Q) Z.1) Z.2.2 u.1 u.2 ↔
      ∃ n, raySlot Z.1.1 n=u ∧ freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard≤t := by
  obtain ⟨w,k⟩ := u
  dsimp only
  have h := local_free_cut_iff hd Z t w k (finite w.length)
  dsimp only at h
  rw [h]
  constructor
  · rintro ⟨hw,hv,free,sz⟩
    have step : w++[k]=w++[(Z.1.1.1 w.length).2.val] := hv.trans (congrArg (· ++ [(Z.1.1.1 w.length).2.val]) hw.symm)
    exact ⟨w.length,Prod.ext hw.symm (List.singleton_inj.mp (List.append_cancel_left step)).symm,free,sz⟩
  · rintro ⟨n,h,free,sz⟩
    have word : spine Z.1.1 n=w := congrArg Prod.fst h
    have child : (Z.1.1.1 n).2.val=k := congrArg Prod.snd h
    have len : w.length=n := (congrArg List.length word).symm.trans (length_spine ..)
    rw [len]
    exact ⟨word.symm,congrArg₂ (· ++ ·) word.symm (congrArg List.singleton child.symm),free,sz⟩

/-- The entire random set of eligible ray depths is in bijection with the cut slots detected by a single fixed spatial window. -/
def windowRayCutsEquiv (hd : 2≤d) (Z : MarkedInput d) (t : ℕ) (finite : ∀ n, (rayRootKeys Z.1 n).Finite) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    {n : ℕ // freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard≤t} ≃
      {u : List ℕ × ℕ // windowFreeCut hd Q t (kestenWindow (cutWindow Q) Z.1) Z.2.2 u.1 u.2} := by
  dsimp only
  let push (n : {n : ℕ // freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard≤t}) :=
    (⟨raySlot Z.1.1 n,(windowFreeCut_raySlot hd Z t _ finite).mpr ⟨n,rfl,n.property⟩⟩ : {u : List ℕ × ℕ // windowFreeCut hd (latticeCube (0 : Site d) (2*(t:ℝ))) t (kestenWindow (cutWindow (latticeCube 0 (2*(t:ℝ)))) Z.1) Z.2.2 u.1 u.2})
  apply Equiv.ofBijective push
  refine ⟨fun a b he ↦ Subtype.ext (raySlot_injective _ (congrArg Subtype.val he)),?_⟩
  rintro ⟨u,hu⟩
  obtain ⟨n,eq,ok⟩ := (windowFreeCut_raySlot hd Z t u finite).mp hu
  exact ⟨⟨n,ok⟩,Subtype.ext eq⟩

/-- Reindex the sum over all eligible local rows by the actual free edges of the Kesten ray, for arbitrary nonnegative weights on addressed rows. -/
theorem windowFreeCut_sum (hd : 2≤d) (Z : MarkedInput d) (t : ℕ) (f : List ℕ × ℕ → ℝ≥0∞) (finite : ∀ n, (rayRootKeys Z.1 n).Finite) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    (∑' u : List ℕ × ℕ, if windowFreeCut hd Q t (kestenWindow (cutWindow Q) Z.1) Z.2.2 u.1 u.2 then f u else 0)=
      ∑' n : ℕ, if freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard≤t then f (raySlot Z.1.1 n) else 0 := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let A := {n : ℕ | freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard≤t}
  let B := {u : List ℕ × ℕ | windowFreeCut hd Q t (kestenWindow (cutWindow Q) Z.1) Z.2.2 u.1 u.2}
  have h : (∑' u, B.indicator f u)=∑' n, A.indicator (f ∘ raySlot Z.1.1) n := by
    rw [←tsum_subtype B f,←tsum_subtype A (f ∘ raySlot Z.1.1)]
    exact ((windowRayCutsEquiv hd Z t finite).tsum_eq (fun u : B ↦ f u.val)).symm
  simpa only [B,A,Q,Set.indicator_apply,Set.mem_ofPred_eq,Function.comp_apply] using h

/-- Recognizing a bounded free cut is measurable jointly in the local record and the whole auxiliary mark seed. -/
theorem measurable_windowFreeCut (hd : 2≤d) (Q : Finset (Site d)) (t : ℕ) (u : List ℕ) (k : ℕ) :
    MeasurableSet {Y : Window d × ((List ℕ × Table d) → Finset ℕ) | windowFreeCut hd Q t Y.1 Y.2 u k} := by
  have slot (w : List ℕ) (x : Site d) : MeasurableSet {Y : Window d × ((List ℕ × Table d) → Finset ℕ) | Y.1 w=.inr (x,true)} := by
    have singleton : MeasurableSet ({Sum.inr (x,true)} : Set (Unit ⊕ (Site d × Bool))) := by
      simpa using (measurableSet_singleton (x,true)).inr_image (α := Unit)
    have read : Measurable (fun Y : Window d × ((List ℕ × Table d) → Finset ℕ) ↦ Y.1 w) := (measurable_pi_apply w).comp measurable_fst
    exact read singleton
  have missing (a : Site d) (w : List ℕ) (l : PortKey) :
      MeasurableSet {Y : Window d × ((List ℕ × Table d) → Finset ℕ) | Encodable.encode l∉windowMarks hd a (windowOwner Y.1 w) Y.1 Y.2} := by
    have mr := (measurable_from_prod_countable_right (f := fun q : List ℕ × (Window d × ((List ℕ × Table d) → Finset ℕ)) ↦
      windowMarks hd a q.1 q.2.1 q.2.2) (fun r ↦ measurable_windowMarks hd a r)).comp
        (((measurable_windowOwner w).comp measurable_fst).prodMk measurable_id)
    exact mr ((Set.to_countable {s : Finset ℕ | Encodable.encode l∉s}).measurableSet)
  unfold windowFreeCut; simp only [Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun x ↦ .iUnion fun y ↦ (slot u x).inter ((slot (u++[k]) y).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((missing _ _ _).inter
      ((missing _ _ _).inter (measurable_fst (measurableSet_windowCutSize Q (u++[k]) t))))))))

end BRW.Simplified.Dimer
