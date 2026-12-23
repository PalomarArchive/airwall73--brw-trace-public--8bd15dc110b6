module

public import BRW.SimplifiedDimerNativePartition
public import BRW.SimplifiedDimerCutInverse
public import BRW.SimplifiedDimerJoinedTree
public import BRW.SimplifiedDimerTreeShape
public import BRW.SimplifiedDimerForestPairLaw

@[expose] public section

/-! Native endpoint probabilities for every physical reconnection of an
arbitrary named two-component inventory, including changes of the far
entrance. No family of compatible reconnected shapes is assumed. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {n d : ℕ} [NeZero d] {hd : 2≤d}

/-- A separated named tree with the prescribed formal sites supplies the entire endpoint diagram used in the native product density. -/
def NamedTreeInventory.diagram (T : NamedTreeInventory hd n) (z r : Site d) (δ : Dir d) (sep : T.root≠T.tip)
    (rootSite : (tablePort hd (T.table T.root) n).inside=0)
    (tipBond : ((tablePort hd (T.table T.tip) (n+1)).inside,(tablePort hd (T.table T.tip) (n+1)).outside)=(z,z+dirVec δ)) :
    EndpointDiagram hd z r δ T.table (fun i ↦ (T.marks i).val) := by
  let b := T.build T.root
  let k : T.TipBelow T.root := ⟨⟨T.tip,T.below_root T.tip⟩,rfl⟩
  let gap := b.gaps.symm k
  let e := b.nodes.trans T.rootBelowEquiv
  have index (i : Fin n) : (b.nodes (e.symm i)).val=i := e.apply_symm_apply i
  have ent := b.entrance
  rw [show T.entrance T.root=n from by simp [NamedTreeInventory.entrance],rootSite] at ent
  have start : b.shape.startsAt hd 0 := by
    generalize bh : b.shape=S at ent ⊢
    cases S with
    | vacant => trivial
    | colony _ _ _ _ => exact ent.1.symm
  exact ⟨b.shape,b.normal,b.consistent,gap,fun v ↦ b.gaps.injective (Subtype.ext (Subtype.ext ((b.gaps v).property.trans (b.gaps gap).property.symm))),
    (b.depth gap).2 sep,start,(b.bond gap (r,0)).trans tipBond,e.symm,fun i ↦ (b.tables _).trans (congrArg T.table (index i)),
    fun i ↦ (b.marked _).trans (congrArg (fun u ↦ (T.marks u).val) (index i))⟩

/-- The finite shape produced by rerooting the actual two-component inventory at a particular physical join. Both inherited formal bonds keep their original sites. -/
def NamedForestInventory.diagram (F : NamedForestInventory hd n) (z r : Site d) (δ : Dir d)
    (rootSite : (tablePort hd (F.table F.root) n).inside=0)
    (tipBond : ((tablePort hd (F.table F.tip) (n+1)).inside,(tablePort hd (F.table F.tip) (n+1)).outside)=(z,z+dirVec δ))
    (q : F.Join) : EndpointDiagram hd z r δ (F.joinedTable q) (fun i ↦ (F.marks i).val) := by
  have rootMem := (F.labels F.root n).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have tipMem := (F.labels F.tip (n+1)).mpr (.inr (.inr ⟨rfl,rfl⟩))
  have sep : F.root≠F.tip := fun h ↦ F.separate ((congrArg (F.graph.Reachable F.root) h).mp SimpleGraph.Reachable.rfl)
  exact (F.joinedInventory q).diagram z r δ sep
    ((congrArg Prod.fst (F.joined_port_old q F.root n rootMem)).trans rootSite) ((F.joined_port_old q F.tip (n+1) tipMem).trans tipBond)

/-- Read the finite public observation from ranks: named dimers, the formal root mark, and all fixed bonds in both orientations, with both incidence flags. The hidden tip row is never listed. -/
def rankedObservation (hd : 2≤d) (root : Fin n) (T : Fin n → Table d) (J : Fin n → Finset ℕ)
    (names : Fin n → Name) : MarkedObservation d where
  dimers := Set.range fun i ↦ (names i,(T i).1)
  rootName := names root
  rootMarked := decide (n∈J root)
  fixed := {v | ∃ i j : Fin n, (j.val∈J i ∨ i.val∈J j) ∧
    v=(names i,names j,(tablePort hd (T i) j).inside,(tablePort hd (T i) j).outside,
      decide (j.val∈J i),decide (i.val∈J j))}

/-- Rejoining at any physical boundary bond leaves the entire public finite observation, including all displayed physical coordinates and mark bits, unchanged. -/
theorem NamedForestInventory.rejoin_observation (F : NamedForestInventory hd n) (q : F.Join) (names : Fin n → Name) :
    rankedObservation hd F.root (F.joinedTable q) (fun i ↦ (F.marks i).val) names =
      rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) names := by
  unfold rankedObservation; rw [MarkedObservation.mk.injEq]
  refine ⟨?_,rfl,rfl,Set.ext fun v ↦ ?_⟩
  · simp_rw [F.joinedTable_base]
  · have row (i j : Fin n) (h : j.val∈(F.marks i).val ∨ i.val∈(F.marks j).val) :=
      F.joined_port_old q i j (h.elim (mem_powerset.mp (F.marks i).property ·)
        (fun h ↦ (F.neighbour_mem i j).mpr (((F.neighbour_mem j i).mp (mem_powerset.mp (F.marks j).property h)).symm)))
    have ins (i j : Fin n) (h) : (tablePort hd (F.joinedTable q i) j).inside=(tablePort hd (F.table i) j).inside := congrArg Prod.fst (row i j h)
    have out (i j : Fin n) (h) : (tablePort hd (F.joinedTable q i) j).outside=(tablePort hd (F.table i) j).outside := congrArg Prod.snd (row i j h)
    constructor <;> rintro ⟨i,j,h,hv⟩ <;> refine ⟨i,j,h,?_⟩
    · simpa only [ins i j h,out i j h] using hv
    · simpa only [ins i j h,out i j h] using hv

/-- The mass of each possible joined named endpoint and its selected physical bond equals the two-tree density times the coefficient of the finite pairing. -/
theorem NamedForestInventory.pairing_density (F : NamedForestInventory hd n) (p : CriticalOffspring)
    (z r : Site d) (δ : Dir d) (rootSite : (tablePort hd (F.table F.root) n).inside=0)
    (tipBond : ((tablePort hd (F.table F.tip) (n+1)).inside,(tablePort hd (F.table F.tip) (n+1)).outside)=(z,z+dirVec δ))
    (q : F.Join) {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    let D := F.diagram z r δ rootSite tipBond q
    ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))) (D.shape.namedShapeEvent hd D.gap δ D.order B) =
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*(Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {v | StrictMono v}) *
        ∏ i, markedFactor p hd (F.table i) (F.marks i).val) := by
  dsimp only
  rw [(F.diagram z r δ rootSite tipBond q).probability p hB,F.ranked_join_mass]; ac_rfl

/-- On any realized complete ordinary forest inventory the pairing probability is valid for every physical joining bond and every measurable joint test of the entire sorted name vector. -/
theorem NamedForestInventory.pairing_probability (F : NamedForestInventory hd n) (p : CriticalOffspring)
    (z r : Site d) (δ : Dir d) (rootSite : (tablePort hd (F.table F.root) n).inside=0)
    (tipBond : ((tablePort hd (F.table F.tip) (n+1)).inside,(tablePort hd (F.table F.tip) (n+1)).outside)=(z,z+dirVec δ))
    (ordinary : ForestDiagram hd 0 z F.table (fun i ↦ (F.marks i).val)) (q : F.Join) {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    let D := F.diagram z r δ rootSite tipBond q
    ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))) (D.shape.namedShapeEvent hd D.gap δ D.order B) =
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*markedForestLaw p hd (markedForestEvent hd ordinary.left ordinary.right ordinary.order B) := by
  rw [ordinary.probability p hB]
  exact F.pairing_density p z r δ rootSite tipBond q hB

/-- Uniform replacement of a distinguished free edge for the native endpoint experiment above a fixed residual named forest. All reconnected shapes are constructed; the Borel test of the entire name vector can differ at every candidate physical bond. -/
theorem NamedForestInventory.physical_exchange (F : NamedForestInventory hd n) (p : CriticalOffspring)
    (z r : Site d) (δ : Dir d) (rootSite : (tablePort hd (F.table F.root) n).inside=0)
    (tipBond : ((tablePort hd (F.table F.tip) (n+1)).inside,(tablePort hd (F.table F.tip) (n+1)).outside)=(z,z+dirVec δ))
    (B : F.Join → Set (Fin n → Name)) (hB : ∀ q, MeasurableSet (B q)) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    let event := fun (q e : F.Join) ↦ let D := F.diagram z r δ rootSite tipBond q; D.shape.namedShapeEvent hd D.gap δ D.order (B e)
    (∑ q : F.Join, μ (event q q))=∑ q : F.Join, (Fintype.card F.Join : ℝ≥0∞)⁻¹*∑ e : F.Join, μ (event q e) := by
  dsimp only
  simp_rw [fun (q e : F.Join) ↦ F.pairing_density p z r δ rootSite tipBond q (hB e)]
  rcases isEmpty_or_nonempty F.Join with empty | nonempty
  · let _ := empty; simp
  · let _ := nonempty
    let N : ℝ≥0∞ := Fintype.card F.Join
    have hn : N≠0 := by dsimp [N]; exact_mod_cast (Fintype.card_ne_zero (α := F.Join))
    rw [sum_const,card_univ,nsmul_eq_mul]
    change _=N*(N⁻¹*_)
    rw [← mul_assoc,ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _),one_mul]

/-- Read one physical boundary bond and the root-side name set from the public finite observation. Both endpoints are distinguished even for parallel physical bonds. -/
def NamedForestInventory.publicCut (F : NamedForestInventory hd n) (e : F.Join) (names : Fin n → Name) :
    Set Name × Name × Name × Site d × Site d :=
  (names '' (cutIndices F.graph F.root : Set (Fin n)),names e.1.val,names e.2.1.val,e.2.2.val)

/-- Finite endpoint exchange above a fixed residual forest for tests of the full public observation, root side and physical edge. The measurability condition is on the observed names in the finite simplex chart. -/
theorem NamedForestInventory.public_exchange (F : NamedForestInventory hd n) (p : CriticalOffspring)
    (z r : Site d) (δ : Dir d) (rootSite : (tablePort hd (F.table F.root) n).inside=0)
    (tipBond : ((tablePort hd (F.table F.tip) (n+1)).inside,(tablePort hd (F.table F.tip) (n+1)).outside)=(z,z+dirVec δ))
    (Φ : MarkedObservation d → (Set Name × Name × Name × Site d × Site d) → Prop)
    (meas : ∀ e : F.Join, MeasurableSet {a | Φ (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a) (F.publicCut e a)}) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    let event := fun (q e : F.Join) ↦
      let D := F.diagram z r δ rootSite tipBond q
      D.shape.namedShapeEvent hd D.gap δ D.order {a | Φ (rankedObservation hd F.root (F.joinedTable q) (fun i ↦ (F.marks i).val) a) (F.publicCut e a)}
    (∑ q : F.Join, μ (event q q))=∑ q : F.Join, (Fintype.card F.Join : ℝ≥0∞)⁻¹*∑ e : F.Join, μ (event q e) := by
  dsimp only
  simp_rw [F.rejoin_observation]
  exact F.physical_exchange p z r δ rootSite tipBond _ meas

/-- There are countably many finite complete ranked marked tree inventories at each size. All labels and physical rows are discrete, before any continuous names are sampled. -/
instance countableTreeInventory (hd : 2≤d) (n : ℕ) : Countable (NamedTreeInventory hd n) := by
  let key (T : NamedTreeInventory hd n) := (T.graph,T.root,T.tip,T.table,fun i ↦ (T.marks i).val)
  apply Function.Injective.countable (f := key)
  intro S T h
  simp only [key,Prod.mk.injEq] at h
  exact NamedTreeInventory.ext_data h.1 h.2.1 h.2.2.1 (congrFun h.2.2.2.1) (congrFun h.2.2.2.2)

/-- A complete marked tree inventory has only finitely many possible oriented free path cuts. -/
instance finiteNamedCut (T : NamedTreeInventory hd n) : Finite (NamedCut T) :=
  Finite.of_injective (fun c ↦ (c.near,c.far)) (fun a b h ↦ eq_of_heq (NamedCut.heq_of_ranks rfl a b (congrArg Prod.fst h) (congrArg Prod.snd h)))

/-- There are countably many residual ranked forest inventories, including their formal pairs and all surviving marks. -/
instance countableForestInventory (hd : 2≤d) (n : ℕ) : Countable (NamedForestInventory hd n) := by
  let key (F : NamedForestInventory hd n) := (F.graph,F.root,F.tip,F.table,fun i ↦ (F.marks i).val)
  apply Function.Injective.countable (f := key)
  intro F G h
  simp only [key,Prod.mk.injEq] at h
  exact NamedForestInventory.ext_data h.1 h.2.1 h.2.2.1 (congrFun h.2.2.2.1) (congrFun h.2.2.2.2)


/-- Recover a tree's graph and the two formal vertices from its physical rank tables, including marks at each real name. -/
theorem NamedTreeInventory.ext_tables {T V : NamedTreeInventory hd n}
    (tabs : T.table=V.table) (mark : ∀ i, (T.marks i).val=(V.marks i).val) : T=V := by
  have real (G : NamedTreeInventory hd n) (i j : Fin n) : j.val∈(G.table i).2.1 ↔ G.graph.Adj i j := by
    rw [G.labels]; constructor
    · rintro (⟨k,h,e⟩ | h | h)
      · exact (show k=j from Fin.ext e) ▸ h
      · exact (j.isLt.ne h.2).elim
      · have := j.isLt; have := h.2; omega
    · exact fun h ↦ .inl ⟨j,h,rfl⟩
  have rootAt (G : NamedTreeInventory hd n) (i : Fin n) : n∈(G.table i).2.1 ↔ i=G.root := by
    rw [G.labels]; constructor
    · rintro (⟨k,_,h⟩ | h | h)
      · exact (k.isLt.ne h).elim
      · exact h.1
      · have := h.2; omega
    · exact fun h ↦ .inr (.inl ⟨h,rfl⟩)
  have tipAt (G : NamedTreeInventory hd n) (i : Fin n) : n+1∈(G.table i).2.1 ↔ i=G.tip := by
    rw [G.labels]; constructor
    · rintro (⟨k,_,h⟩ | h | h)
      · have := k.isLt; omega
      · have := h.2; omega
      · exact h.1
    · exact fun h ↦ .inr (.inr ⟨h,rfl⟩)
  have cell (i : Fin n) (k : ℕ) : k∈(T.table i).2.1 ↔ k∈(V.table i).2.1 := by rw [tabs]
  apply NamedTreeInventory.ext_data
  · ext i j; exact (real T i j).symm.trans ((cell i j).trans (real V i j))
  · exact (rootAt V T.root).mp ((cell T.root n).mp ((rootAt T T.root).mpr rfl))
  · exact (tipAt V T.tip).mp ((cell T.tip (n+1)).mp ((tipAt T T.tip).mpr rfl))
  · exact congrFun tabs
  · exact mark

/-- Every complete named tree with the manuscript's root entrance yields a canonical chart using precisely its original ranks, real ports and hidden slot. -/
def NamedTreeInventory.chart (T : NamedTreeInventory hd n)
    (rootBond : ((tablePort hd (T.table T.root) n).inside,(tablePort hd (T.table T.root) n).outside)=(0,(formalRootPort hd).outside)) : RankedChart hd := by
  let b := T.build T.root
  let k : T.TipBelow T.root := ⟨⟨T.tip,T.below_root T.tip⟩,rfl⟩
  let gap := b.gaps.symm k
  let e := b.nodes.trans T.rootBelowEquiv
  have incoming : T.entrance T.root=n := by simp [NamedTreeInventory.entrance]
  have ent := b.entrance
  rw [incoming] at ent
  have x : (tablePort hd (T.table T.root) n).inside=0 := congrArg Prod.fst rootBond
  have y : (tablePort hd (T.table T.root) n).outside=(formalRootPort hd).outside := congrArg Prod.snd rootBond
  rw [x,y] at ent
  refine ⟨b.shape,n,e.symm,gap,fun v ↦ b.gaps.injective (Subtype.ext (Subtype.ext ((b.gaps v).property.trans (b.gaps gap).property.symm))),ent,b.normal,b.consistent,?_⟩
  change b.shape.rankLayout (fun u ↦ (b.nodes u).val.val) n (n+1)
  simpa only [incoming] using b.layout

/-- The observable table and mark data on a chart, preserving its actual finite-dimensional name space. -/
def RankedChart.inventoryRows (C : RankedChart hd) : (m : ℕ) × (Fin m → Table d) × (Fin m → Finset ℕ) :=
  ⟨C.count,fun i ↦ C.shape.tableAt (C.order i),fun i ↦ C.shape.marksAt (C.order i)⟩

/-- Extracting chart rows from a represented graph reproduces all original physical tables and all incidence marks. -/
theorem NamedTreeInventory.chart_rows (T : NamedTreeInventory hd n) (bond) :
    (T.chart bond).inventoryRows=⟨n,T.table,fun i ↦ (T.marks i).val⟩ := by
  let b := T.build T.root
  let e := b.nodes.trans T.rootBelowEquiv
  have ix (i : Fin n) : (b.nodes (e.symm i)).val=i := e.apply_symm_apply i
  apply congrArg (Sigma.mk n)
  exact Prod.ext (funext fun i ↦ (b.tables _).trans (congrArg T.table (ix i)))
    (funext fun i ↦ (b.marked _).trans (congrArg (fun k ↦ (T.marks k).val) (ix i)))

/-- Equality of the canonical ranked charts determines the entire underlying named tree. -/
theorem NamedTreeInventory.chart_injective {T V : NamedTreeInventory hd n} (a b)
    (eq : T.chart a=V.chart b) : T=V := by
  have h := (T.chart_rows a).symm.trans ((congrArg RankedChart.inventoryRows eq).trans (V.chart_rows b))
  have rows := Sigma.mk.inj_iff.mp h
  have pairs : (T.table,fun i ↦ (T.marks i).val)=(V.table,fun i ↦ (V.marks i).val) := eq_of_heq rows.2
  exact NamedTreeInventory.ext_tables (congrArg Prod.fst pairs) (congrFun (congrArg Prod.snd pairs))


/-- Both formal incidence rows have the prescribed physical positions before the hidden exit and its mark are forgotten. -/
def formalPlacement (hd : 2≤d) (z : Site d) (root tip : Fin n) (T : Fin n → Table d) : Prop :=
  ((tablePort hd (T root) n).inside,(tablePort hd (T root) n).outside)=(0,(formalRootPort hd).outside) ∧
  ((tablePort hd (T tip) (n+1)).inside,(tablePort hd (T tip) (n+1)).outside)=(z,z+dirVec (formalExitDir hd))

/-- Reattaching at an unmarked real edge preserves both physical formal incidences. -/
theorem NamedForestInventory.join_formal_iff (F : NamedForestInventory hd n) (q : F.Join) (z : Site d) :
    formalPlacement hd z F.root F.tip (F.joinedTable q) ↔ formalPlacement hd z F.root F.tip F.table := by
  unfold formalPlacement
  rw [F.joined_port_old q F.root n ((F.labels ..).mpr (.inr (.inl ⟨rfl,rfl⟩))),
    F.joined_port_old q F.tip (n+1) ((F.labels ..).mpr (.inr (.inr ⟨rfl,rfl⟩)))]

set_option maxHeartbeats 900000 in
/-- The recovered root piece and oriented physical bond use the same names after reattaching and cutting again. -/
theorem NamedForestInventory.rejoin_publicCut (F : NamedForestInventory hd n) (q : F.Join) (a : Fin n → Name) :
    (F.freeCut q).forest.publicCut (F.freeCut q).candidate a=F.publicCut q a :=
  congrArg (fun f : (G : NamedForestInventory hd n) × G.Join ↦ f.1.publicCut f.2 a)
    ((markedCutRejoin hd n).apply_symm_apply ⟨F,q⟩)

/-- A separated true path cut forces different root and tip ranks. -/
theorem NamedCut.root_ne_tip {T : NamedTreeInventory hd n} (c : NamedCut T) : T.root≠T.tip := by
  intro e; apply c.cutEdge.separates; exact (congrArg (c.forestGraph.Reachable T.root) e).mp SimpleGraph.Reachable.rfl

/-- The complete native endpoint event of a named tree with a specified real free cut. Its public test sees the actual dimer observation, the root component, and the selected oriented physical bond. -/
def namedCutEvent (hd : 2≤d) (z : Site d)
    (Φ : MarkedObservation d → (Set Name × Name × Name × Site d × Site d) → Prop)
    (t : (T : NamedTreeInventory hd n) × NamedCut T) : Set (EndpointDraw d) :=
  if h : formalPlacement hd z t.1.root t.1.tip t.1.table then
    let D := t.1.diagram z (formalRootPort hd).outside (formalExitDir hd) t.2.root_ne_tip (congrArg Prod.fst h.1) h.2
    D.shape.namedShapeEvent hd D.gap (formalExitDir hd) D.order
      {a | Φ (rankedObservation hd t.1.root t.1.table (fun i ↦ (t.1.marks i).val) a) (t.2.forest.publicCut t.2.candidate a)}
  else ∅

/-- The available directed physical boundary alternatives of a ranked residual forest carry its original named two-tree density on the increasing simplex. -/
def namedForestBondMass (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (Φ : MarkedObservation d → (Set Name × Name × Name × Site d × Site d) → Prop)
    (f : (F : NamedForestInventory hd n) × F.Join) : ℝ≥0∞ :=
  if formalPlacement hd z f.1.root f.1.tip f.1.table then
    Measure.pi (fun _ : Fin n ↦ (volume : Measure Name))
      ({a | Φ (rankedObservation hd f.1.root f.1.table (fun i ↦ (f.1.marks i).val) a) (f.1.publicCut f.2 a)} ∩ {a | StrictMono a}) *
      ∏ i, markedFactor p hd (f.1.table i) (f.1.marks i).val
  else 0

/-- Every summand in the pointed native endpoint count is the two-tree simplex mass times the same pairing constant. Each ordered physical lattice bond has its own summand. -/
theorem namedCutEvent_rejoin (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (Φ : MarkedObservation d → (Set Name × Name × Name × Site d × Site d) → Prop)
    (F : NamedForestInventory hd n) (q : F.Join)
    (hm : MeasurableSet {a | Φ (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a) (F.publicCut q a)}) :
    ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)))
      (namedCutEvent hd z Φ ((markedCutRejoin hd n).symm ⟨F,q⟩)) =
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*namedForestBondMass p hd z Φ ⟨F,q⟩ := by
  let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
  by_cases legal : formalPlacement hd z F.root F.tip F.table
  · have hj := (F.join_formal_iff q z).mpr legal
    have eq (a : Fin n → Name) := F.rejoin_publicCut q a
    unfold namedCutEvent namedForestBondMass
    change μ (if h : formalPlacement hd z F.root F.tip (F.joinedTable q) then _ else ∅)=_* (if formalPlacement hd z F.root F.tip F.table then _ else 0)
    rw [dite_eq_left hj,ite_eq_left legal]
    change μ ((F.diagram z (formalRootPort hd).outside (formalExitDir hd) (congrArg Prod.fst legal.1) legal.2 q).shape.namedShapeEvent hd _ _ _
      {a | Φ (rankedObservation hd F.root (F.joinedTable q) (fun i ↦ (F.marks i).val) a) ((F.freeCut q).forest.publicCut (F.freeCut q).candidate a)})=_
    simp_rw [F.rejoin_observation,eq]
    exact F.pairing_density p z _ _ _ _ q hm
  · have h := mt (F.join_formal_iff q z).mp legal
    unfold namedCutEvent namedForestBondMass
    change μ (if h : formalPlacement hd z F.root F.tip (F.joinedTable q) then _ else ∅)=_* (if formalPlacement hd z F.root F.tip F.table then _ else 0)
    rw [dite_eq_right h,ite_eq_right legal,measure_empty,mul_zero]

/-- Sum all native pointed marked endpoint events across all tree inventories of a given size. On the forest side every physical boundary bond of every residual inventory contributes once; the constant is independent of the inventory, its name order and its cut. -/
theorem all_named_cut_masses (p : CriticalOffspring) (hd : 2≤d) (z : Site d) (n : ℕ)
    (Φ : MarkedObservation d → (Set Name × Name × Name × Site d × Site d) → Prop)
    (hm : ∀ (F : NamedForestInventory hd n) (q : F.Join), MeasurableSet {a | Φ (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a) (F.publicCut q a)}) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∑' t : (T : NamedTreeInventory hd n) × NamedCut T, μ (namedCutEvent hd z Φ t))=
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*∑' F : NamedForestInventory hd n, ∑ q : F.Join, namedForestBondMass p hd z Φ ⟨F,q⟩ := by
  let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
  dsimp only
  rw [← (markedCutRejoin hd n).symm.tsum_eq (fun t ↦ μ (namedCutEvent hd z Φ t))]
  trans ∑' f : (F : NamedForestInventory hd n) × F.Join, (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*namedForestBondMass p hd z Φ f
  · exact tsum_congr fun ⟨F,q⟩ ↦ namedCutEvent_rejoin p hd z Φ F q (hm F q)
  · rw [ENNReal.tsum_mul_left,ENNReal.tsum_sigma']
    simp_rw [tsum_fintype]


/-- The pointed event is measurable for every fixed physical tree and real free cut when its public name test is Borel. -/
theorem measurable_namedCutEvent (hd : 2≤d) (z : Site d)
    (Φ : MarkedObservation d → (Set Name × Name × Name × Site d × Site d) → Prop)
    (t : (T : NamedTreeInventory hd n) × NamedCut T)
    (hm : MeasurableSet {a | Φ (rankedObservation hd t.1.root t.1.table (fun i ↦ (t.1.marks i).val) a) (t.2.forest.publicCut t.2.candidate a)}) :
    MeasurableSet (namedCutEvent hd z Φ t) := by
  unfold namedCutEvent
  split
  · exact BranchShape.measurable_namedShapeEvent hd _ _ _ _ hm
  · exact .empty

/-- Count all specified real free cut events on one draw of the endpoint, names and marks. Integrating this count gives the sum of the marked forest densities over every residual inventory and physical boundary bond. -/
theorem endpoint_counted_pairlaw (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (Φ : MarkedObservation d → (Set Name × Name × Name × Site d × Site d) → Prop)
    (hm : ∀ (n : ℕ) (F : NamedForestInventory hd n) (q : F.Join), MeasurableSet {a | Φ (rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a) (F.publicCut q a)}) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∫⁻ Y, ∑' (n : ℕ) (t : (T : NamedTreeInventory hd n) × NamedCut T), (namedCutEvent hd z Φ t).indicator (fun _ ↦ 1) Y ∂μ) =
    (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2) * ∑' (n : ℕ) (F : NamedForestInventory hd n), ∑ q : F.Join, namedForestBondMass p hd z Φ ⟨F,q⟩ := by
  let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
  have meas (n) (t : (T : NamedTreeInventory hd n) × NamedCut T) : MeasurableSet (namedCutEvent hd z Φ t) := by
    apply measurable_namedCutEvent
    let F := t.2.forest
    let q := t.2.candidate
    have eq (a : Fin n → Name) : rankedObservation hd t.1.root t.1.table (fun i ↦ (t.1.marks i).val) a=
        rankedObservation hd F.root F.table (fun i ↦ (F.marks i).val) a := by
      let obs (G : NamedTreeInventory hd n) := rankedObservation hd G.root G.table (fun i ↦ (G.marks i).val) a
      exact (congrArg obs t.2.join_after_cut).symm.trans (F.rejoin_observation q a)
    simp_rw [eq]; exact hm n F q
  let f (n) (t : (T : NamedTreeInventory hd n) × NamedCut T) := (namedCutEvent hd z Φ t).indicator (fun _ ↦ (1:ℝ≥0∞))
  have agg (n) : (∫⁻ Y, ∑' t, f n t Y ∂μ)=∑' t : (T : NamedTreeInventory hd n) × NamedCut T, μ (namedCutEvent hd z Φ t) := by
    rw [lintegral_tsum (fun t ↦ (measurable_const.indicator (meas n t)).aemeasurable)]
    exact tsum_congr fun t ↦ lintegral_indicator_one (meas n t)
  change (∫⁻ Y, ∑' n : ℕ, ∑' t, f n t Y ∂μ)=_
  rw [lintegral_tsum (fun n ↦ (Measurable.tsum fun t ↦ measurable_const.indicator (meas n t)).aemeasurable)]
  calc
    _ = ∑' n : ℕ, ((2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2) * ∑' F : NamedForestInventory hd n, ∑ q : F.Join, namedForestBondMass p hd z Φ ⟨F,q⟩) :=
      tsum_congr fun n ↦ (agg n).trans (all_named_cut_masses p hd z n Φ (hm n))
    _ = _ := ENNReal.tsum_mul_left

end BRW.Simplified.Dimer
