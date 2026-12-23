module

public import BRW.SimplifiedDimerMarkedCutSums
public import BRW.SimplifiedRealRadius
import all BRW.SimplifiedFiniteSpine

@[expose] public section

/-! Uniform resampling over *all* native finite marked cuts after
averaging the endpoint over the spatial annulus, using the single
terminal site actually read on each finite endpoint tree. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]
open Local
open private measurable_slot measurable_particle from BRW.SimplifiedFiniteSpine

/-- Recover the endpoint site at the real parent of the hidden slot. -/
def terminalSite (r : SpineRecord d) : Site d := (r.particles r.emptySlot.dropLast).elim (fun _ ↦ 0) id

omit [NeZero d] in
/-- The terminal site of a native endpoint is measurable in the original
finite genealogy record. -/
theorem measurable_terminalSite : Measurable (terminalSite (d := d)) := by
  have h := (measurable_from_prod_countable_right (f := fun t : List ℕ × SpineRecord d ↦ t.2.particles t.1)
    measurable_particle).comp (((measurable_of_countable (fun w : List ℕ ↦ w.dropLast)).comp measurable_slot).prodMk measurable_id)
  exact (Measurable.sumElim (measurable_const : Measurable (fun _ : Unit ↦ (0 : Site d))) measurable_id).comp h

omit [NeZero d] in
/-- The canonical ordinary filling recovers the site of the actual
parent before the unsampled last step. -/
theorem EndpointCode.terminal_site (c : EndpointCode d) (s : Dir d) :
    terminalSite (c.record s)=position 0 (c.steps s) c.1.exitWord.dropLast := by
  let w := c.1.exitWord
  have hn : w≠[] := c.1.exit_nonempty
  have parent : w.dropLast∈c.1.parents := by
    apply (c.1.rootSide _).mpr
    have eq := List.dropLast_append_getLast hn
    have live : w∈ordinaryTree c.1.degree := c.1.legal
    exact ⟨Descriptive.Tree.mem_of_append (eq.symm ▸ live),fun pre ↦ by
      have h := pre.length_le; have pos := List.length_pos_iff.mpr hn
      change w.length≤w.dropLast.length at h
      rw [List.length_dropLast] at h; omega⟩
  change c.1.exitWord.dropLast∈c.1.parents at parent
  simp only [terminalSite,EndpointCode.record,ite_eq_left parent,Sum.elim_inr,id_eq]

/-- Under the original endpoint measure the measured final site equals
the endpoint parameter almost surely. -/
theorem terminalSite_ae (p : CriticalOffspring) (hd : 2≤d) (z : Site d) :
    ∀ᵐ Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)), terminalSite Y.1=z := by
  filter_upwards [native_ranked_endpoint_ae p hd z] with Y ⟨c,_,eq,h,_⟩
  rw [eq,c.terminal_site]; exact h

/-- The integral on the genuine marked annulus is its normalized sum
of marked endpoint integrals, for any nonnegative readout. -/
theorem marked_annulus_integral (p : CriticalOffspring) (hd : 2≤d) (R : ℝ) (g : EndpointDraw d → ℝ≥0∞) :
    let ν := (nameLaw (List ℕ)).prod (seedLaw p hd)
    (∫⁻ Y, g Y ∂(realSpineLaw p R).prod ν)=((cloud p (realAnnulus d R)) Set.univ)⁻¹ *
      ∑ z ∈ realAnnulus d R, ∫⁻ Y, g Y ∂(endpointMeasure p z).prod ν := by
  let ν := (nameLaw (List ℕ)).prod (seedLaw p hd)
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have add (S : Finset (Site d)) : (cloud p S).prod ν=∑ z ∈ S, (endpointMeasure p z).prod ν := by
    ext A hA
    rw [Measure.prod_apply hA,cloud,lintegral_finsetSum_measure,Measure.finsetSum_apply]
    exact sum_congr rfl fun z _ ↦ (Measure.prod_apply hA).symm
  dsimp only
  unfold realSpineLaw
  rw [Measure.prod_smul_left,lintegral_smul_measure,smul_eq_mul,add,lintegral_finsetSum_measure]

/-- The finite marked exchange identity holds under every real annular
mixture, summing every genuine free endpoint cut. Both sides use the
same sampled tree, names, terminal site and marks; alternative bonds are
normalized separately for each residual physical forest. -/
theorem annular_marked_exchange (p : CriticalOffspring) (hd : 2≤d) (R : ℝ)
    (g : (n : ℕ) → (F : NamedForestInventory hd n) → F.Join → (Fin n → Name) → ℝ≥0∞) (hg : ∀ n F q, Measurable (g n F q)) :
    let ν := (realSpineLaw p R).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    let avg := fun n (F : NamedForestInventory hd n) (v : Fin n → Name) ↦ (Fintype.card F.Join : ℝ≥0∞)⁻¹ * ∑ e : F.Join, g n F e v
    (∫⁻ Y, markedEndpointCutSum hd (terminalSite Y.1) (fun n _ c ↦ g n c.forest c.candidate) Y ∂ν)=
      ∫⁻ Y, markedEndpointCutSum hd (terminalSite Y.1) (fun n _ c ↦ avg n c.forest) Y ∂ν := by
  let avg (n : ℕ) (F : NamedForestInventory hd n) (v : Fin n → Name) := (Fintype.card F.Join : ℝ≥0∞)⁻¹ * ∑ e : F.Join, g n F e v
  let aux := (nameLaw (List ℕ)).prod (seedLaw p hd)
  have pin (z : Site d) (f : (n : ℕ) → (T : NamedTreeInventory hd n) → NamedCut T → (Fin n → Name) → ℝ≥0∞) :
      (∫⁻ Y, markedEndpointCutSum hd (terminalSite Y.1) f Y ∂(endpointMeasure p z).prod aux)=
        ∫⁻ Y, markedEndpointCutSum hd z f Y ∂(endpointMeasure p z).prod aux := by
    apply lintegral_congr_ae; filter_upwards [terminalSite_ae p hd z] with Y h; rw [h]
  dsimp only
  rw [marked_annulus_integral,marked_annulus_integral]
  apply congrArg (fun x : ℝ≥0∞ ↦ ((cloud p (realAnnulus d R)) Set.univ)⁻¹*x)
  apply sum_congr rfl; intro z _
  exact (pin z _).trans ((original_marked_exchange p hd z g hg).trans (pin z _).symm)

end BRW.Simplified.Dimer
