module

public import BRW.StarObservations

@[expose] public section

/-! Invariance of the observation map under relabelling of its public data. -/

namespace BRW

open LatticeProb

/-- Two presentations with corresponding named stars, terminal records and
completed pairs define the same observation. The site of a terminal is the
site of its carrier. No genealogical relation enters the hypotheses. -/
theorem observeTree_invariant {d : ℕ} {T U : Set (List ℕ)}
    (S R : List ℕ → Site d) (hT : [] ∈ T) (hU : [] ∈ U)
    (f : TreeNames T) (g : TreeNames U)
    (P : Set (Terminal T × Terminal T)) (Q : Set (Terminal U × Terminal U))
    (a : Star T ≃ Star U) (b : Terminal T ≃ Terminal U)
    (hroot : a (rootStar hT) = rootStar hU)
    (hstar : ∀ v, g (.inl (a v)) = f (.inl v))
    (hsite : ∀ v, R (a v).val = S v.val)
    (hmark : ∀ t, g (.inr (b t)) = f (.inr t))
    (hcarrier : ∀ t, (b t).carrier = a t.carrier)
    (htoward : ∀ t, (b t).toward R = t.toward S)
    (hpairs : ∀ t u, (b t, b u) ∈ Q ↔ (t, u) ∈ P) :
    observeTree S hT f P = observeTree R hU g Q := by
  have star_eq (v : Star T) :
      (g (.inl (a v)), R (a v).val) = (f (.inl v), S v.val) := by rw [hstar, hsite]
  have term_eq (t : Terminal T) : namedTerminal R g (b t) = namedTerminal S f t := by
    unfold namedTerminal Terminal.site
    rw [hmark, hcarrier, hstar, hsite, htoward]
  have stars : Set.range (fun v : Star T ↦ (f (.inl v), S v.val)) =
      Set.range (fun v : Star U ↦ (g (.inl v), R v.val)) := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨a v, star_eq v⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨w, rfl⟩ := a.surjective v
      exact ⟨w, (star_eq w).symm⟩
  have terminals : Set.range (namedTerminal S f) = Set.range (namedTerminal R g) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨b t, term_eq t⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨u, rfl⟩ := b.surjective t
      exact ⟨u, (term_eq u).symm⟩
  have root : f (.inl (rootStar hT)) = g (.inl (rootStar hU)) := by
    rw [← hroot, hstar]
  have pairs : namedPair S f '' P = namedPair R g '' Q := by
    ext z
    constructor
    · rintro ⟨⟨t,u⟩, h, rfl⟩
      exact ⟨(b t,b u), (hpairs t u).mpr h, Prod.ext (term_eq t) (term_eq u)⟩
    · rintro ⟨⟨t,u⟩, h, rfl⟩
      obtain ⟨v, rfl⟩ := b.surjective t
      obtain ⟨w, rfl⟩ := b.surjective u
      exact ⟨(v,w), (hpairs v w).mp h, Prod.ext (term_eq v).symm (term_eq w).symm⟩
  unfold observeTree
  rw [stars, terminals, root, pairs]

end BRW
