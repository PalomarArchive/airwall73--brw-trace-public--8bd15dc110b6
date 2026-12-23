module

public import BRW.Spatial

@[expose] public section

/-! Stars, terminals, and the true matching of §3.1. For a fixed genealogy a
terminal is represented privately in the construction by the address of the
child of its edge and a bit indicating its end. The two ends of a traversed
bond are unordered in the projection. -/

noncomputable section

namespace BRW

open LatticeProb
open scoped ENNReal

variable {d : ℕ} {T : Set (List ℕ)}

/-- A star is an actual particle that has a child or is the root. -/
abbrev Star (T : Set (List ℕ)) := {w : List ℕ // w ∈ T ∧ IsStar T w}

def rootStar (h : [] ∈ T) : Star T := ⟨[], h, Or.inl rfl⟩

/-- The address of the child determines an incident tree edge. -/
def IsTreeEdge (T : Set (List ℕ)) (w : List ℕ) : Prop :=
  w ≠ [] ∧ w ∈ T ∧ w.dropLast ∈ T

theorem IsTreeEdge.parent_isStar {w : List ℕ} (h : IsTreeEdge T w) : IsStar T w.dropLast :=
  Or.inr ⟨w.getLast h.1, (List.dropLast_append_getLast h.1).symm ▸ h.2.1⟩

/-- False denotes the parent end. True denotes the child end, present only
when the child itself is a star. -/
def IsTerminal (T : Set (List ℕ)) (p : List ℕ × Bool) : Prop :=
  IsTreeEdge T p.1 ∧ (p.2 = true → IsStar T p.1)

abbrev Terminal (T : Set (List ℕ)) := {p : List ℕ × Bool // IsTerminal T p}

def parentTerminal {w : List ℕ} (h : IsTreeEdge T w) : Terminal T :=
  ⟨(w, false), h, by simp⟩

def childTerminal {w : List ℕ} (h : IsTreeEdge T w) (hs : IsStar T w) : Terminal T :=
  ⟨(w, true), h, fun _ ↦ hs⟩

theorem childTerminal_exists_iff {w : List ℕ} (h : IsTreeEdge T w) :
    (∃ t : Terminal T, t.val = (w, true)) ↔ IsStar T w := by
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact hp.2 rfl
  · intro hs
    exact ⟨childTerminal h hs, rfl⟩

def Terminal.carrier (t : Terminal T) : Star T :=
  if h : t.val.2 = true then ⟨t.val.1, t.property.1.2.1, t.property.2 h⟩
  else ⟨t.val.1.dropLast, t.property.1.2.2, t.property.1.parent_isStar⟩

variable (S : List ℕ → Site d)

def Terminal.site (t : Terminal T) : Site d := S t.carrier.val

def Terminal.toward (t : Terminal T) : Site d :=
  if t.val.2 = true then S t.val.1.dropLast else S t.val.1

def Terminal.bond (t : Terminal T) : Sym2 (Site d) := s(S t.val.1.dropLast, S t.val.1)

theorem Terminal.bond_eq_site_toward (t : Terminal T) :
    t.bond S = s(t.site S, t.toward S) := by
  by_cases h : t.val.2 = true
  · simp [Terminal.bond, Terminal.site, Terminal.carrier, Terminal.toward, h]
  · simp [Terminal.bond, Terminal.site, Terminal.carrier, Terminal.toward, h]

theorem Terminal.site_adj_toward (y : Site d) (δ : StepField d) (t : Terminal T) :
    (lattice d).Adj (t.site (position y δ)) (t.toward (position y δ)) := by
  have h := t.property.1
  have ha := traverses_adj T y δ
    (w := t.val.1) (x := position y δ t.val.1.dropLast) (y := position y δ t.val.1)
    ⟨h.1, h.2.1, h.2.2, Or.inl ⟨rfl, rfl⟩⟩
  by_cases hc : t.val.2 = true
  · simpa [Terminal.site, Terminal.carrier, Terminal.toward, hc] using ha.symm
  · simpa [Terminal.site, Terminal.carrier, Terminal.toward, hc] using ha

/-- Two distinct terminals point towards each other's sites. -/
def Opposite (t u : Terminal T) : Prop :=
  t ≠ u ∧ t.site S = u.toward S ∧ t.toward S = u.site S

theorem Opposite.bond_eq {t u : Terminal T} (h : Opposite S t u) : t.bond S = u.bond S := by
  rw [t.bond_eq_site_toward S, u.bond_eq_site_toward S, h.2.1, h.2.2, Sym2.eq_swap]

/-- True pairs come from the same child address and have complementary ends. -/
def TruePair (t u : Terminal T) : Prop := t.val.1 = u.val.1 ∧ (!t.val.2) = u.val.2

theorem TruePair.symm {t u : Terminal T} (h : TruePair t u) : TruePair u t :=
  ⟨h.1.symm, by simp [← h.2]⟩

theorem TruePair.ne {t u : Terminal T} (h : TruePair t u) : t ≠ u := by
  rintro rfl
  have hb := h.2
  cases t.val.2 <;> simp_all

theorem TruePair.unique_partner {t u v : Terminal T} (hu : TruePair t u) (hv : TruePair t v) :
    u = v :=
  Subtype.ext (Prod.ext (hu.1.symm.trans hv.1) (hu.2.symm.trans hv.2))

theorem truePair_parent_child {w : List ℕ} (h : IsTreeEdge T w) (hs : IsStar T w) :
    TruePair (parentTerminal h) (childTerminal h hs) := ⟨rfl, rfl⟩

theorem TruePair.opposite {t u : Terminal T} (h : TruePair t u) : Opposite S t u := by
  refine ⟨h.ne, ?_⟩
  obtain ⟨he, hb⟩ := h
  by_cases ht : t.val.2 = true
  · have hu : u.val.2 = false := by simpa [ht] using hb.symm
    simp [Terminal.site, Terminal.toward, Terminal.carrier, ht, hu, he]
  · have ht' : t.val.2 = false := Bool.eq_false_iff.mpr ht
    have hu : u.val.2 = true := by simpa [ht'] using hb.symm
    simp [Terminal.site, Terminal.toward, Terminal.carrier, ht', hu, he]

/-- The true matching as a set of unordered pairs. -/
def trueMatching (T : Set (List ℕ)) : Set (Sym2 (Terminal T)) :=
  Sym2.fromRel (r := TruePair) ⟨fun _ _ h ↦ h.symm⟩

@[simp] theorem mem_trueMatching_iff {t u : Terminal T} :
    s(t, u) ∈ trueMatching T ↔ TruePair t u := Iff.rfl

def bondTerminals (T : Set (List ℕ)) (S : List ℕ → Site d) (b : Sym2 (Site d)) :
    Set (Terminal T) := {t | t.bond S = b}

/-- The finite-bond count used for conductances. Its extended version is
`(bondTerminals T S b).encard` on arbitrary genealogies. -/
def bondTerminalNumber (T : Set (List ℕ)) (S : List ℕ → Site d) (b : Sym2 (Site d)) : ℕ :=
  (bondTerminals T S b).ncard

/-- The cardinal of the actual terminal fiber agrees with the address sum
already used for the occupation bound, including at infinity. -/
theorem encard_bondTerminals (x y : Site d) :
    ((bondTerminals T S s(x, y)).encard : ℝ≥0∞) = terminalCount T S x y := by
  classical
  let A : Set (List ℕ × Bool) :=
    {p | IsTerminal T p ∧ s(S p.1.dropLast, S p.1) = s(x, y)}
  let e : ↥(bondTerminals T S s(x, y)) ≃ A :=
    { toFun := fun t ↦ ⟨t.val.val, t.val.property, t.property⟩
      invFun := fun t ↦ ⟨⟨t.val, t.property.1⟩, t.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hc : (bondTerminals T S s(x, y)).encard = A.encard := ENat.card_congr e
  rw [hc, ← ENNReal.tsum_set_one, tsum_subtype A (fun _ ↦ (1 : ℝ≥0∞)), ENNReal.tsum_prod']
  apply tsum_congr
  intro w
  rw [tsum_fintype, Fintype.sum_bool]
  have htr : Traverses T S w x y ↔
      IsTreeEdge T w ∧ s(S w.dropLast, S w) = s(x, y) := by
    simp only [Traverses, IsTreeEdge, Sym2.eq_iff]
    tauto
  by_cases h : Traverses T S w x y
  · obtain ⟨he, hb⟩ := htr.mp h
    have hor := Sym2.eq_iff.mp hb
    by_cases hs : IsStar T w <;>
      simp [A, IsTerminal, he, hor, hs, h, one_add_one_eq_two]
  · have hn := mt htr.mpr h
    by_cases he : IsTreeEdge T w <;> simp_all [A, IsTerminal]

theorem finite_bondTerminals_of_localTime {x y : Site d}
    (hx : localTime T S x < ∞) (hy : localTime T S y < ∞) :
    (bondTerminals T S s(x, y)).Finite := by
  rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt_top, encard_bondTerminals]
  exact (terminalCount_le T S x y).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hx, hy⟩))

end BRW
