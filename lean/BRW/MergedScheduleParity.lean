module

public import BRW.MergedScheduleTail

@[expose] public section

/-! After the first r coordinate choices, exactly d further choices
can correct all parities. Distinct prefixes give distinct completions. -/

noncomputable section
open LatticeProb Finset
open scoped Classical

namespace BRW.Merged.Heat
variable {d r : ℕ}

theorem counts_realized (m : Fin d → ℕ) (hm : ∑ i, m i = d) :
    ∃ b : Fin d → Fin d, ∀ i, cnt b i = m i := by
  let e : Fin d ≃ Σ i, Fin (m i) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma,Fintype.card_fin]
    simpa using hm.symm)
  refine ⟨fun t ↦ (e t).1,fun i ↦ ?_⟩
  rw [cnt,e.sum_comp (fun t ↦ if t.1 = i then (1:ℕ) else 0),Fintype.sum_sigma]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hj
    simp [hj]

theorem counts_append (a : Fin r → Fin d) (b : Fin d → Fin d) (i : Fin d) :
    cnt (Fin.append a b) i = cnt a i + cnt b i := by
  simp only [cnt,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

variable [NeZero d]

theorem parity_suffix (x : Site d)
    (hp : (graphNorm x : ZMod 2) = ((r+d : ℕ) : ZMod 2)) (a : Fin r → Fin d) :
    ∃ b : Fin d → Fin d, ∀ i, ((x i).natAbs : ZMod 2) = (cnt (Fin.append a b) i : ZMod 2) := by
  let need (i : Fin d) : ZMod 2 := (x i).natAbs - (cnt a i : ZMod 2)
  let B := ∑ i, (need i).val
  have hB : B ≤ d := by
    have he : ∀ i, (need i).val ≤ 1 := fun i ↦ Nat.le_of_lt_succ (ZMod.val_lt _)
    simpa using (sum_le_sum (s := univ) fun i _ ↦ he i)
  have hev : (B : ZMod 2) = (d : ZMod 2) := by
    simp only [B,Nat.cast_sum,ZMod.natCast_zmod_val,need]
    calc
      _ = (∑ i, ((x i).natAbs : ZMod 2)) - ∑ i, (cnt a i : ZMod 2) :=
        Finset.sum_sub_distrib (fun i ↦ ((x i).natAbs : ZMod 2)) (fun i ↦ (cnt a i : ZMod 2))
      _ = (d : ZMod 2) := by
        rw [← Nat.cast_sum,← Nat.cast_sum,← graphNorm,sum_cnt,hp,Nat.cast_add]
        abel
  let m := fun i : Fin d ↦ (need i).val + if i = 0 then d-B else 0
  have hm : ∑ i, m i = d := by
    simp only [m,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    exact Nat.add_sub_of_le hB
  obtain ⟨b,hb⟩ := counts_realized m hm
  refine ⟨b,fun i ↦ ?_⟩
  rw [counts_append,hb]
  have hz : ((d-B : ℕ) : ZMod 2) = 0 := by rw [Nat.cast_sub hB,hev,sub_self]
  simp only [m,Nat.cast_add,ZMod.natCast_zmod_val,apply_ite Nat.cast,hz,Nat.cast_zero,
    ite_self,add_zero,need]
  abel

theorem parity_injection (x : Site d)
    (hp : (graphNorm x : ZMod 2) = ((r+d : ℕ) : ZMod 2)) :
    ∃ e : (Fin r → Fin d) ↪ (Fin (r+d) → Fin d), ∀ a i,
      cnt a i ≤ cnt (e a) i ∧ ((x i).natAbs : ZMod 2) = (cnt (e a) i : ZMod 2) := by
  choose b hb using parity_suffix x hp
  let e := fun a ↦ Fin.append a (b a)
  have he : Function.Injective e := by
    intro a a' h
    funext i
    simpa [e] using congrFun h (Fin.castAdd d i)
  refine ⟨⟨e,he⟩,fun a i ↦ ⟨?_,hb a i⟩⟩
  change cnt a i ≤ cnt (Fin.append a (b a)) i
  rw [counts_append]
  exact Nat.le_add_right _ _

end BRW.Merged.Heat
