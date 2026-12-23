module

public import BRW.SimplifiedDimerMarkedPairLaw

@[expose] public section

/-! Native whole-tree and whole-forest readouts of the finite marked
pairing. Each realized chart uses one draw of all names for every cut
and for every possible physical boundary edge. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Almost surely the endpoint sum for *every* score is exactly the sum
over cuts of its one realized physical tree, with the same true name
vector at every cut. -/
theorem native_marked_cut_sum (p : CriticalOffspring) (hd : 2≤d) (z : Site d) :
    ∀ᵐ Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)),
      ∃ (C : RankedChart hd) (ok : formalPlacement hd z C.inventory.root C.inventory.tip C.inventory.table)
        (v : Fin C.count → Name), (∀ B, Y∈(C.inventory.chart ok.1).reader.event B ↔ v∈B) ∧
        ∀ g, markedEndpointCutSum hd z g Y=∑' c : NamedCut C.inventory, g C.count C.inventory c v := by
  filter_upwards [native_chart_partition p hd z,native_ranked_endpoint_ae p hd z] with Y part code
  obtain ⟨C,ev,unique⟩ := part
  obtain ⟨k,inj,hk,pos,_⟩ := code
  have legal := C.actual_placement z k pos Y.2.1 Y.2.2 (by simpa only [← hk] using ev)
  let D := C.inventory.chart legal.1
  have evD : Y∈D.reader.event univ := by
    have h := congrArg (fun E : RankedChart hd ↦ E.reader.event univ) C.inventory_chart
    exact h.symm ▸ ev
  let v := D.reader.value (zeroNames _) Y
  refine ⟨C,legal,v,fun B ↦ (D.reader.value_mem _ _ inj evD B).symm,fun g ↦ ?_⟩
  let H (q : (n : ℕ) × NamedTreeInventory hd n) := ∑' c : NamedCut q.2, c.score z (g q.1 q.2 c) Y
  have reindex : markedEndpointCutSum hd z g Y=∑' q, H q := by unfold markedEndpointCutSum H; simp_rw [ENNReal.tsum_sigma']
  rw [reindex,tsum_eq_single (⟨C.count,C.inventory⟩ : (n : ℕ) × NamedTreeInventory hd n)]
  · apply tsum_congr; intro c
    simp only [NamedCut.score,dite_eq_left legal,NameReader.score]
    exact Set.indicator_of_mem evD _
  · rintro ⟨n,T⟩ ne
    apply ENNReal.tsum_eq_zero.mpr; intro c
    by_cases ok : formalPlacement hd z T.root T.tip T.table
    · have miss : Y∉(T.chart ok.1).reader.event univ := by
        intro h; have charts := unique _ h
        have raw := congrArg (fun E ↦ ((chartInventoryEquiv hd) E).val) charts
        exact ne (((congrArg Subtype.val ((chartInventoryEquiv hd).apply_symm_apply ⟨⟨n,T⟩,ok.1⟩)).symm).trans raw)
      simp only [NamedCut.score,dite_eq_left ok,NameReader.score,Set.indicator_of_notMem miss]
    · simp only [NamedCut.score,dite_eq_right ok]

/-- All scores of all physical boundary bonds on the original pair of
ordinary trees simultaneously use its one actual forest and one shared
name vector. This includes the empty joining boundary. -/
theorem native_marked_boundary_sum (p : CriticalOffspring) (hd : 2≤d) (z : Site d) :
    ∀ᵐ Y ∂markedForestLaw p hd, ∃ (C : RankedForestChart hd 0 z) (v : Fin C.count → Name),
      (∀ B, Y∈(C.inventory.rankedOrdinary z C.actual_placement).reader.event B ↔ v∈B) ∧
      ∀ g, markedForestBoundarySum hd z g Y=∑ q : C.inventory.Join, g C.count C.inventory q v := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have inj : ∀ᵐ Y ∂markedForestLaw p hd, Function.Injective Y.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (names_injective_ae (List ℕ)))
  filter_upwards [native_forest_partition p hd 0 z,inj] with Y part good
  obtain ⟨C,ev,unique⟩ := part
  let D := C.inventory.rankedOrdinary z C.actual_placement
  have evD : Y∈D.reader.event univ := by
    have h := congrArg (fun E : RankedForestChart hd 0 z ↦ E.reader.event univ) C.inventory_reroot
    exact h.symm ▸ ev
  let v := D.reader.value (zeroNames _) Y
  refine ⟨C,v,fun B ↦ (D.reader.value_mem _ _ good evD B).symm,fun g ↦ ?_⟩
  let H (q : (m : ℕ) × NamedForestInventory hd m) := ∑ e : q.2.Join, q.2.score z (g q.1 q.2 e) Y
  have reindex : markedForestBoundarySum hd z g Y=∑' q, H q := by unfold markedForestBoundarySum H; rw [ENNReal.tsum_sigma']
  rw [reindex,tsum_eq_single (⟨C.count,C.inventory⟩ : (m : ℕ) × NamedForestInventory hd m)]
  · apply sum_congr rfl; intro q _
    simp only [NamedForestInventory.score,dite_eq_left C.actual_placement,NameReader.score]
    exact Set.indicator_of_mem evD _
  · rintro ⟨n,F⟩ ne
    apply Finset.sum_eq_zero; intro q _
    by_cases ok : formalPlacement hd z F.root F.tip F.table
    · have miss : Y∉(F.rankedOrdinary z ok).reader.event univ := by
        intro h; have charts := unique _ h
        have raw := congrArg (fun E ↦ ((forestChartEquiv hd z) E).val) charts
        exact ne (((congrArg Subtype.val ((forestChartEquiv hd z).apply_symm_apply ⟨⟨n,F⟩,ok⟩)).symm).trans raw)
      simp only [NamedForestInventory.score,dite_eq_left ok,NameReader.score,Set.indicator_of_notMem miss]
    · simp only [NamedForestInventory.score,dite_eq_right ok]

/-- On the original marked endpoint, the sum testing its selected free
edges equals the sum uniformly resampling the directed physical boundary
of each cut, for arbitrary nonnegative measurable marked-forest scores. -/
theorem original_marked_exchange (p : CriticalOffspring) (hd : 2≤d) (z : Site d)
    (g : (n : ℕ) → (F : NamedForestInventory hd n) → F.Join → (Fin n → Name) → ℝ≥0∞) (hg : ∀ n F q, Measurable (g n F q)) :
    let avg := fun n (F : NamedForestInventory hd n) (a : Fin n → Name) ↦
      (Fintype.card F.Join : ℝ≥0∞)⁻¹ * ∑ q : F.Join, g n F q a
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∫⁻ Y, markedEndpointCutSum hd z (fun n _ c ↦ g n c.forest c.candidate) Y ∂μ)=
      ∫⁻ Y, markedEndpointCutSum hd z (fun n _ c ↦ avg n c.forest) Y ∂μ := by
  let avg (n : ℕ) (F : NamedForestInventory hd n) (_q : F.Join) (a : Fin n → Name) :=
    (Fintype.card F.Join : ℝ≥0∞)⁻¹ * ∑ e : F.Join, g n F e a
  have hm (n F q) : Measurable (avg n F q) := measurable_const.mul (Finset.measurable_fun_sum _ fun e _ ↦ hg n F e)
  have same : ∀ᵐ Y ∂markedForestLaw p hd, markedForestBoundarySum hd z g Y=markedForestBoundarySum hd z avg Y := by
    filter_upwards [native_marked_boundary_sum p hd z] with Y realized
    obtain ⟨C,v,_,count⟩ := realized
    rw [count,count]; unfold avg
    rcases isEmpty_or_nonempty C.inventory.Join with h|h
    · let _ := h; simp
    · let _ := h
      have nz : (Fintype.card C.inventory.Join : ℝ≥0∞)≠0 := by exact_mod_cast (Fintype.card_ne_zero (α := C.inventory.Join))
      rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,ENNReal.mul_inv_cancel nz (ENNReal.natCast_ne_top _),one_mul]
  exact (original_marked_pairing p hd z g hg).trans ((congrArg (fun x : ℝ≥0∞ ↦ (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*x) (lintegral_congr_ae same)).trans (original_marked_pairing p hd z avg hm).symm)

end BRW.Simplified.Dimer
