module

public import BRW.MergedFiniteExit

@[expose] public section

/-! Exact identities for finite spatial domains in the proof of Lemma 2.1.
The killed voltage is a hitting probability, including its boundary values. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Classical Topology

namespace BRW.Merged.Network
open Markov
variable {V E : Type*}

def interiorOf (S : Finset V) (o : V) := {x | x ∈ S ∧ x ≠ o}

theorem interior_disjoint (S : Finset V) (o : V) :
    Disjoint (interiorOf S o) {o} :=
  Set.disjoint_left.mpr fun _ h h' ↦ h.2 h'

def exitsFirst (S : Finset V) (o : V) : Set (ℕ → V) :=
  {w | ∃ n : ℕ, w n ∉ S ∧ ∀ i, i+1 < n → w (i+1) ≠ o}

theorem exitsFirst_iff {S : Finset V} {o : V} (ho : o ∈ S) {w : ℕ → V}
    (hw : w 0 = o) (hout : ∃ n, w n ∉ S) :
    w ∈ exitsFirst S o ↔ w ∉ before (interiorOf S o) {o} 1 := by
  constructor
  · rintro ⟨n,hn,hr⟩ he
    obtain ⟨k,hk,hk'⟩ := mem_before.mp he
    change w (1+k) = o at hk'
    rcases lt_trichotomy n (1+k) with hl|rfl|hl
    · cases n with
      | zero => exact hn (hw.symm ▸ ho)
      | succ n => exact hn (by rw [show n+1 = 1+n from Nat.add_comm ..]; exact (hk n (by omega)).1)
    · exact hn (hk'.symm ▸ ho)
    · exact hr k (by omega) (by rw [Nat.add_comm]; exact hk')
  · intro he
    let n := Nat.find hout
    refine ⟨n,Nat.find_spec hout,fun i hi h ↦ ?_⟩
    have hr : ∃ k, w (1+k) = o := ⟨i,by rw [Nat.add_comm]; exact h⟩
    have hr' := Nat.find_min' hr (show w (1+i) = o by rw [Nat.add_comm]; exact h)
    apply he
    refine mem_before.mpr ⟨Nat.find hr,fun j hj ↦ ?_,Nat.find_spec hr⟩
    exact ⟨of_not_not (Nat.find_min hout (show 1+j < n by omega)),Nat.find_min hr hj⟩

variable (G : Network V E) [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
variable (h : G.Active)

def killed (S : Finset V) (o : V) := G.hitProb h (interiorOf S o) {o}

@[simp] theorem killed_source (S : Finset V) (o : V) : G.killed h S o o = 1 := by
  unfold killed
  rw [G.hitProb_out h (by simp [interiorOf]),if_pos (Set.mem_singleton _)]

theorem killed_zero {S : Finset V} {o : V} (ho : o ∈ S) :
    ∀ x ∉ S, G.killed h S o x = 0 := by
  intro x hx
  have he : x ≠ o := ne_of_mem_of_not_mem ho hx |>.symm
  unfold killed
  rw [G.hitProb_out h (fun ha ↦ hx ha.1),if_neg (show x ∉ ({o} : Set _) from he)]

theorem killed_harmonic {S : Finset V} {o x : V} (hx : x ∈ S) (hne : x ≠ o) :
    G.div (G.current (G.killed h S o)) x = 0 := by
  have he : G.killed h S o x = G.average (G.killed h S o) x :=
    G.hitProb_harmonic h (interior_disjoint ..) ⟨hx,hne⟩
  rw [G.div_current h,he,sub_self,mul_zero]

def finiteCapacity (S : Finset V) (o : V) :=
  G.div (G.current (G.killed h S o)) o

theorem finiteCapacity_eq {S : Finset V} {o : V} :
    G.finiteCapacity h S o = G.volume o *
      (law (G.step h) o).real (before (interiorOf S o) {o} 1)ᶜ := by
  rw [finiteCapacity,G.div_current h,G.killed_source,
    probReal_compl_eq_one_sub (measurable_before ..),Measure.real,G.hitProb_step h
      (interior_disjoint ..)]
  rfl

theorem finiteCapacity_exit [Infinite V] (hc : G.Connected) {S : Finset V} {o : V} (ho : o ∈ S) :
    G.finiteCapacity h S o = G.volume o * (law (G.step h) o).real (exitsFirst S o) := by
  rw [G.finiteCapacity_eq h,Measure.real,Measure.real]
  congr 2
  apply measure_congr
  have hm : MeasurableSet {w : ℕ → V | ∃ n, w n ∉ S} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n ↦ (measurable_pi_apply (X := fun _ : ℕ ↦ V) n
      S.countable_toSet.measurableSet).compl
  have hs : MeasurableSet {w : ℕ → V | w 0 = o} :=
    measurable_pi_apply (X := fun _ : ℕ ↦ V) 0 (measurableSet_singleton o)
  filter_upwards [(mem_ae_iff_prob_eq_one hs).mpr (start (G.step h) o),
    (mem_ae_iff_prob_eq_one hm).mpr (G.leave_finite h hc S o)] with w hw hout
  exact propext (exitsFirst_iff ho hw hout).symm

theorem killed_dirichlet {S : Finset V} {o : V} (ho : o ∈ S) :
    ∑ e ∈ G.edgesAt S, G.c e * G.grad (G.killed h S o) e ^ 2 =
      G.finiteCapacity h S o := by
  let v := G.killed h S o
  have he (e : E) : G.c e * G.grad v e ^ 2 = G.grad v e * G.current v e := by
    unfold current
    ring
  rw [sum_congr rfl (fun e _ ↦ he e),G.sum_by_parts v S (G.killed_zero h ho),
    sum_eq_single_of_mem o ho]
  · change G.killed h S o o * _ = _
    rw [G.killed_source,one_mul]
    rfl
  · exact fun x hx hne ↦ by rw [G.killed_harmonic h hx hne,mul_zero]

theorem killed_energy {S : Finset V} {o : V} (ho : o ∈ S) :
    G.energy (G.current (G.killed h S o)) = ENNReal.ofReal (G.finiteCapacity h S o) := by
  let v := G.killed h S o
  have he (e : E) : (G.current v e)^2 / G.c e = G.c e * G.grad v e ^ 2 := by
    have hp := G.pos e
    unfold current
    field_simp
  have hz : ∀ e ∉ G.edgesAt S, G.current v e = 0 :=
    fun e he ↦ by rw [current,G.grad_zero v (G.killed_zero h ho) he,mul_zero]
  rw [G.energy_eq _ _ hz,sum_congr rfl (fun e _ ↦ he e),G.killed_dirichlet h ho]

theorem finite_capacity_bound {S : Finset V} {o : V} (ho : o ∈ S)
    {J : E → ℝ} (hu : G.UnitFlow o J) (hf : G.energy J < ⊤) :
    1 ≤ G.finiteCapacity h S o * (G.energy J).toReal := by
  let v := G.killed h S o
  have he := G.sum_by_parts v S (G.killed_zero h ho) J
  unfold UnitFlow at hu
  simp [hu,mul_ite,ho,v] at he
  have hs := G.weighted_cs (G.edgesAt S) (G.grad (G.killed h S o)) J
  rw [he,one_pow,G.killed_dirichlet h ho] at hs
  have hle := ENNReal.toReal_mono hf.ne (G.local_le_energy J (G.edgesAt S))
  rw [ENNReal.toReal_ofReal (sum_nonneg fun e _ ↦ div_nonneg (sq_nonneg _) (G.pos e).le)] at hle
  have hp : 0 ≤ G.finiteCapacity h S o := by
    rw [G.finiteCapacity_eq h]
    exact mul_nonneg (G.volume_pos h o).le ENNReal.toReal_nonneg
  exact hs.trans (mul_le_mul_of_nonneg_left hle hp)

end BRW.Merged.Network
