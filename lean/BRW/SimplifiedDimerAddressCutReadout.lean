module

public import BRW.SimplifiedDimerCutAddresses
public import BRW.SimplifiedDimerAddressPartition
public import BRW.SimplifiedDimerAddressExchange

@[expose] public section

/-! One native name vector and one field of addressed marks evaluate all endpoint cuts, jointly, under the original endpoint and annular measures. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- Reading one realized addressed chart collapses the all-inventory
sum to its genuine free cuts. The names are exactly those of its actual
representatives, simultaneously for every score. -/
theorem addressed_cut_readout (p : CriticalOffspring) (hd : 2≤d) (z : Site d) :
    let δ := formalExitDir hd
    ∀ᵐ Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)),
      ∃ (b : EndpointCode d) (C : RankedChart hd) (a : C.shape.Assignment hd),
        Y.1=b.record δ ∧ C.shape.gapKey hd a C.gap=b.1.exitWord ∧ b.sample δ∈C.shape.realEvent hd a ∧
        Y.2.2∈C.shape.addressSeedEvent hd a ∧
        ∀ g, addressCutSum hd (terminalSite Y.1) g Y=
          ∑' c : NamedCut C.inventory, g C.count C.inventory c (fun i ↦ Y.2.1 (C.particleKey a i)) := by
  let δ := formalExitDir hd
  dsimp only
  filter_upwards [addressed_chart_partition p hd z,native_ranked_endpoint_ae p hd z,terminalSite_ae p hd z] with Y part code endpos
  obtain ⟨C,ev,unique⟩ := part
  obtain ⟨b,inj,eq,pos,_⟩ := code
  have raw : (b.record δ,Y.2.1,Y.2.2)∈C.addressEvent Set.univ := by
    change (b.record (formalExitDir hd),Y.2.1,Y.2.2)∈C.addressEvent Set.univ
    rw [←eq]; exact ev
  have legal := C.actual_placement z b pos Y.2.1 _ ((C.address_iff_ranked b Y.2.1 inj Y.2.2 univ).mp raw)
  obtain ⟨a,⟨b',record,gap,real⟩,_,mono,marks⟩ := ev
  obtain rfl : b'=b := endpointCode_record_injective _ (record.symm.trans eq)
  let v := fun i ↦ Y.2.1 (C.particleKey a i)
  let D := C.inventory.chart legal.1
  have actual : D=C := C.inventory_chart
  have evD : Y∈D.addressReader.event univ := actual.symm ▸ ⟨a,⟨b',record,gap,real⟩,mem_univ _,mono,marks⟩
  have names : D.addressReader.value (zeroNames _) Y=v := by
    let test (E : RankedChart hd) : Set (Fin E.count → Name) := {h | ∀ (i : Fin E.count) (j : Fin C.count), i.val=j.val → h i=v j}
    have event : Y∈C.addressEvent (test C) := ⟨a,⟨b',record,gap,real⟩,fun i j eq ↦ congrArg v (Fin.ext eq),mono,marks⟩
    have hit : Y∈D.addressEvent (test D) := (congrArg (fun E : RankedChart hd ↦ E.addressEvent (test E)) actual).symm ▸ event
    have bounds := (D.addressReader.value_mem (zeroNames D.count) Y inj evD (test D)).mpr hit
    exact funext fun i ↦ bounds i i rfl
  refine ⟨b',C,a,record,gap,real,marks,fun g ↦ ?_⟩
  rw [endpos]
  let H (q : (n : ℕ) × NamedTreeInventory hd n) := ∑' c : NamedCut q.2, c.addressScore z (g q.1 q.2 c) Y
  have reindex : addressCutSum hd z g Y=∑' q, H q := by unfold addressCutSum H; simp_rw [ENNReal.tsum_sigma']
  rw [reindex,tsum_eq_single (⟨C.count,C.inventory⟩ : (n : ℕ) × NamedTreeInventory hd n)]
  · apply tsum_congr; intro c
    simp only [NamedCut.addressScore,dite_eq_left legal,NameReader.score]
    exact (Set.indicator_of_mem evD _).trans (congrArg (g _ _ c) names)
  · rintro ⟨n,T⟩ ne
    apply ENNReal.tsum_eq_zero.mpr; intro c
    by_cases ok : formalPlacement hd z T.root T.tip T.table
    · have miss : Y∉(T.chart ok.1).addressReader.event univ := by
        intro h; have charts := unique _ h
        have raw := congrArg (fun E ↦ ((chartInventoryEquiv hd) E).val) charts
        exact ne (((congrArg Subtype.val ((chartInventoryEquiv hd).apply_symm_apply ⟨⟨n,T⟩,ok.1⟩)).symm).trans raw)
      simp only [NamedCut.addressScore,dite_eq_left ok,NameReader.score,Set.indicator_of_notMem miss]
    · simp only [NamedCut.addressScore,dite_eq_right ok]

/-- A property holding under every native marked endpoint also holds under every real annular mixture. -/
theorem marked_annulus_ae (p : CriticalOffspring) (hd : 2≤d) (R : ℝ) (P : EndpointDraw d → Prop)
    (each : ∀ z∈realAnnulus d R, ∀ᵐ Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)), P Y) :
    ∀ᵐ Y ∂(realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)), P Y := by
  let ν := (nameLaw (List ℕ)).prod (seedLaw p hd)
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have add (S : Finset (Site d)) : (cloud p S).prod ν=∑ z ∈ S, (endpointMeasure p z).prod ν := by
    ext A hA
    rw [Measure.prod_apply hA,cloud,lintegral_finsetSum_measure,Measure.finsetSum_apply]
    exact sum_congr rfl fun z _ ↦ (Measure.prod_apply hA).symm
  change ∀ᵐ Y ∂(realSpineLaw p R).prod ν, P Y
  unfold realSpineLaw
  rw [Measure.prod_smul_left]
  apply Measure.ae_smul_measure
  rw [add,ae_finsetSum_measure_iff]; exact each

end BRW.Simplified.Dimer
