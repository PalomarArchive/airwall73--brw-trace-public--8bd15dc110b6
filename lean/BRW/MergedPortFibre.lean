module

public import BRW.MergedPortAddress

@[expose] public section

/-! A physical bond carries the identical two sets of ports as soon as
all the particles at its two sites have appeared. This includes the end
of a leaf edge whose other endpoint is not a star. -/

noncomputable section
open LatticeProb Finset
open scoped Classical

namespace BRW.Merged.Ports
open Simplified Cut
open BRW.Cut (SpatialCutPrefix.wordTerminalRecord)
variable [ambientStar : StarDimension] {ω : SpatialSample starDim} {n : ℕ}
    {b : Sym2 (Site starDim)}

def Covered (ω : SpatialSample starDim) (n : ℕ) (b : Sym2 (Site starDim)) :=
  ∀ w ∈ T ω, site ω w ∈ b → w ∈ (G ω n).vertices

theorem Covered.surj (h : Covered ω n b) (u : Terminal (T ω)) (hu : u.bond (site ω) = b) :
    ∃ q : (G ω n).Ends, toPort q = u := by
  have he : s(site ω (address ω u).1,site ω (address ω u).2) = b := by
    rw [address_owner,← toward]
    exact (u.bond_eq_site_toward _).symm.trans hu
  let r := SpatialCutPrefix.wordTerminalRecord (kestenDegree ω.1) u
  have hl := h (address ω u).1 r.1.property.1 (by rw [← he]; exact Sym2.mem_iff.mpr (Or.inl rfl))
  have hr := h (address ω u).2 r.2.property.1 (by rw [← he]; exact Sym2.mem_iff.mpr (Or.inr rfl))
  have hp : (G ω n).positive (address ω u).1 := (positive (ω := ω) r.1.property.1).mp r.1.property.2
  let q : (G ω n).Ends := ⟨address ω u,hl,hr,hp,r.2.property.2⟩
  exact ⟨q,address_injective ω (address_toPort q)⟩

abbrev L (ω : SpatialSample starDim) (b : Sym2 (Site starDim)) :=
  LeftTerminal (T ω) (site ω) b
abbrev R (ω : SpatialSample starDim) (b : Sym2 (Site starDim)) :=
  RightTerminal (T ω) (site ω) b

def toLeft (q : (G ω n).Left b) : L ω b :=
  ⟨toPort q.val,(port_bond q.val).trans q.property.1,by
    rw [Terminal.site,port_owner]; exact q.property.2⟩

def toRight (q : (G ω n).Right b) : R ω b :=
  ⟨toPort q.val,(port_bond q.val).trans q.property.1,by
    rw [Terminal.site,port_owner]; exact q.property.2⟩

def Covered.left (h : Covered ω n b) : (G ω n).Left b ≃ L ω b := by
  refine Equiv.ofBijective toLeft ⟨fun _ _ he ↦
    Subtype.ext (toPort_injective ω n (congrArg Subtype.val he)),?_⟩
  rintro ⟨u,hu,hs⟩
  obtain ⟨q,rfl⟩ := h.surj u hu
  rw [Terminal.site,port_owner] at hs
  exact ⟨⟨q,(port_bond q).symm.trans hu,hs⟩,rfl⟩

def Covered.right (h : Covered ω n b) : (G ω n).Right b ≃ R ω b := by
  refine Equiv.ofBijective toRight ⟨fun _ _ he ↦
    Subtype.ext (toPort_injective ω n (congrArg Subtype.val he)),?_⟩
  rintro ⟨u,hu,hs⟩
  obtain ⟨q,rfl⟩ := h.surj u hu
  rw [Terminal.site,port_owner] at hs
  exact ⟨⟨q,(port_bond q).symm.trans hu,hs⟩,rfl⟩

def Covered.pair (h : Covered ω n b) :
    (G ω n).Left b × (G ω n).Right b ≃ L ω b × R ω b := h.left.prodCongr h.right

theorem Covered.truth (h : Covered ω n b) (hf : (G ω n).vertices.Finite)
    (hi : ∀ a, (bondTerminals (T ω) (site ω) a).Finite) :
    h.pair.finsetCongr ((G ω n).required hf b) = treeTruePairs (T ω) (site ω) hi b := by
  let _ := leftTerminalFintype (T ω) (site ω) b (hi b)
  let _ := rightTerminalFintype (T ω) (site ω) b (hi b)
  ext u
  obtain ⟨q,rfl⟩ := h.pair.surjective u
  rw [Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply,(G ω n).mem_required]
  exact (true_pair q.1.val q.2.val).symm.trans
    (mem_bondTruePairs (T ω) (site ω) b (p := h.pair q)).symm

end BRW.Merged.Ports
