module

public import BRW.SimplifiedDimerActualShape

@[expose] public section

/-! Uniqueness of the physical incidence table when exit labels are the
identifiers of neighbouring colonies. The argument reads every row from
the same actual spatial sample, allowing repeated physical bonds. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Extensionality for dependent physical port tables from their base, label set and ordered physical endpoint values. -/
theorem table_eq_of_rows (hd : 2≤d) {T U : Table d} (hb : T.1=U.1) (hi : T.2.1=U.2.1)
    (rows : ∀ i∈T.2.1, ((tablePort hd T i).inside,(tablePort hd T i).outside)=((tablePort hd U i).inside,(tablePort hd U i).outside)) : T=U := by
  obtain ⟨b,I,P⟩ := T; obtain ⟨a,K,Q⟩ := U
  dsimp only at hb hi; subst a; subst K
  congr 2; funext i; apply port_ext
  simpa only [tablePort,dite_eq_left i.property] using rows i i.property

/-- The actual stopped configuration determines precisely which labels have table rows, including the incoming label. -/
theorem labelled_rows (hd : 2≤d) (T : Table d) (j : T.2.1) (g : ↥(T.2.1.erase j.val) → List ℕ)
    (X : Ord.Sample d) (fit : Fits (tablePort hd T) _ j g X) (f : List ℕ → ℕ) (row : ∀ i, i.val=f (g i)) (l : ℕ) :
    l∈T.2.1 ↔ l=j.val ∨ ∃ w∈exits T.1 (tablePort hd T j).inside X, f w=l := by
  constructor
  · intro hl; by_cases h : l=j.val
    · exact .inl h
    · let i : ↥(T.2.1.erase j.val) := ⟨l,mem_erase.mpr ⟨h,hl⟩⟩
      exact .inr ⟨g i,fit.2.1 ▸ Set.mem_range_self i,(row i).symm⟩
  · rintro (rfl | ⟨w,hw,rfl⟩)
    · exact j.property
    · obtain ⟨i,rfl⟩ := fit.2.1.symm ▸ hw
      rw [← row i]; exact mem_of_mem_erase i.property

/-- Two labelled descriptions of the same stopped original colony with the same incoming port give exactly the same finite port table. -/
theorem labelled_table_unique (hd : 2≤d) (X : Ord.Sample d) (f : List ℕ → ℕ) (inj : Function.Injective f)
    (T U : Table d) (j : T.2.1) (k : U.2.1) (g : ↥(T.2.1.erase j.val) → List ℕ) (s : ↥(U.2.1.erase k.val) → List ℕ)
    (normT : base T.1=T.1) (normU : base U.1=U.1) (incoming : j.val=k.val)
    (hin : (tablePort hd T j).inside=(tablePort hd U k).inside) (hout : (tablePort hd T j).outside=(tablePort hd U k).outside)
    (fitT : Fits (tablePort hd T) _ j g X) (fitU : Fits (tablePort hd U) _ k s X)
    (labelsT : ∀ i, i.val=f (g i)) (labelsU : ∀ i, i.val=f (s i)) : T=U := by
  have centre (V : Table d) (v : ℕ) (hn : base V.1=V.1) : base (tablePort hd V v).inside=V.1 :=
    ((base_eq_iff _ _).mpr (hn.symm ▸ (tablePort hd V v).inside_mem)).trans hn
  have hbase := (centre T j normT).symm.trans ((congrArg base hin).trans (centre U k normU))
  have exitsEq := congrArg₂ (fun a x ↦ exits a x X) hbase hin
  have ids : T.2.1=U.2.1 := by
    ext l; rw [labelled_rows hd T j g X fitT f labelsT,labelled_rows hd U k s X fitU f labelsU,exitsEq,incoming]
  apply table_eq_of_rows hd hbase ids; intro l hl
  by_cases eq : l=j.val
  · obtain rfl := eq
    exact (Prod.ext hin hout).trans (congrArg (fun t ↦ ((tablePort hd U t).inside,(tablePort hd U t).outside)) incoming.symm)
  · let t : ↥(T.2.1.erase j.val) := ⟨l,mem_erase.mpr ⟨eq,hl⟩⟩
    let u : ↥(U.2.1.erase k.val) := ⟨l,mem_erase.mpr ⟨fun h ↦ eq (h.trans incoming.symm),ids ▸ hl⟩⟩
    have ar : g t=s u := inj ((labelsT t).symm.trans (labelsU u))
    exact Prod.ext ((fitT.2.2 t).1.symm.trans ((congrArg₂ (fun x w ↦ position x X.2 w.dropLast) hin ar).trans (fitU.2.2 u).1))
      ((fitT.2.2 t).2.symm.trans ((congrArg₂ (fun x w ↦ position x X.2 w) hin ar).trans (fitU.2.2 u).2))

end BRW.Simplified.Dimer
