/-
The ends of a piece as rims of its triangulation.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Piece
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedGlue

/-!
# The ends of pieces are rims

A triangulation with a full end of a surface out of the empty manifold has that end as a rim of
its positive orderings, and a rim along a union of components of a curve is one along each of
them.  So both ends of a piece are rims of the piece read with both ends outgoing.

## Main results

* `TuraevViro.Surfaces.isRim_end`: the end of a surface.
* `TuraevViro.Surfaces.IsRim.comp`: a component.
* `ShortProofs.TuraevViroExtended.Pieces.Piece.isRim_out`, `isRim_in`: the ends of a piece.
-/

open Set BordismB DefectTQFT AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

/-- **The end of a surface is a rim.** -/
theorem isRim_end {N : BordismB.ClosedOrientedManifold 1}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
    {T₀ : TriangulationB (BordismB.ClosedOrientedManifold.empty 1).carrier}
    {T₁ : TriangulationB N.carrier}
    (A : FullEndsTriangulation S T₀ T₁) (h₁ : T₁.IsOfClass (𝓡 1) 1) :
    IsRim A.T.complex.toPreAbstractSimplicialComplex (positive A) T₁ A.ι₁ where
  strictMono := A.strictMono₁
  mem_iff := A.mem_iff₁
  free_or _ _ hne _ d hd := isFree_or_of_end A hne d hd
  end_of_free d hd u hu := by
    obtain ⟨u', w, hd₁, hne, he⟩ := exists_of_isFree A hd
    obtain rfl : u' = u := A.strictMono₁.injective ((congrArg Prod.fst hd₁).symm.trans hu)
    exact ⟨w, congrArg Prod.snd hd₁, hne, he⟩
  exists_edge u := by
    obtain ⟨e, he, hec, hue⟩ := h₁.exists_top_containing (T₁.singleton_mem u)
    rw [finrank_euclideanSpace_fin] at hec
    obtain ⟨x, hxe, hxu⟩ := Finset.exists_mem_ne (s := e) (by omega) u
    exact ⟨x, hxu.symm, T₁.down_closed e he _ (Finset.insert_subset
      (hue (Finset.mem_singleton_self u)) (Finset.singleton_subset_iff.2 hxe))
      (Finset.insert_nonempty _ _)⟩

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] {E : TriangulationB Y}
  {E' : TriangulationB Y'} {ι : Fin E.numVertices → Fin n}
  {i : Fin E'.numVertices → Fin E.numVertices}

/-- **A component of a rim is a rim.** -/
theorem IsRim.comp (h : IsRim K P E ι) (hi : StrictMono i)
    (hmem : ∀ s, s.image i ∈ E.faces ↔ s ∈ E'.faces)
    (hclosed : ∀ u z, {i u, z} ∈ E.faces → z ∈ range i) : IsRim K P E' (ι ∘ i) where
  strictMono := h.strictMono.comp hi
  mem_iff s := by
    rw [← Finset.image_image, h.mem_iff, hmem]
  free_or u w hne he d hd := h.free_or _ _ (hi.injective.ne hne)
    (by
      have := (hmem _).2 he
      rwa [Finset.image_insert, Finset.image_singleton] at this) d hd
  end_of_free d hd u hu := by
    obtain ⟨z, hz, hne, he⟩ := h.end_of_free d hd (i u) hu
    obtain ⟨w, rfl⟩ := hclosed u z he
    refine ⟨w, hz, fun e => hne (congrArg i e), (hmem _).1 ?_⟩
    rwa [Finset.image_insert, Finset.image_singleton]
  exists_edge u := by
    obtain ⟨z, hne, he⟩ := h.exists_edge (i u)
    obtain ⟨w, rfl⟩ := hclosed u z he
    refine ⟨w, fun e => hne (congrArg i e), (hmem _).1 ?_⟩
    rwa [Finset.image_insert, Finset.image_singleton]

end TuraevViro.Surfaces

namespace ShortProofs.TuraevViroExtended.Pieces

open TuraevViro.Surfaces

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f : BordismB M N} (P : Piece A B f)

namespace Piece

/-- The outgoing end is a rim of the piece with both ends outgoing. -/
theorem isRim_out : IsRim P.T.complex.toPreAbstractSimplicialComplex (positive P.bend)
    B.triangulation P.ι₁ := by
  have h := (isRim_end P.bend (B.sum A.reverse).isOfClass).comp
    (i := inlV (T₂ := A.triangulation)) strictMono_inlV (fun s => image_inlV_mem) fun u z hz => by
      rcases exists_inlV_or_inrV z with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨a, rfl⟩
      · exact absurd (by simp) (inrV_notMem_of_inlV_mem hz (a := u) (b := a) (by simp))
  have he : P.ι₁ = P.bend.ι₁ ∘ inlV (T₂ := A.triangulation) :=
    funext fun a => (sumCasesV_inlV P.ι₁ P.ι₀ a).symm
  rw [he]
  exact h

/-- The incoming end is a rim of the piece with both ends outgoing. -/
theorem isRim_in : IsRim P.T.complex.toPreAbstractSimplicialComplex (positive P.bend)
    A.triangulation P.ι₀ := by
  have h := (isRim_end P.bend (B.sum A.reverse).isOfClass).comp
    (i := inrV (T₁ := B.triangulation)) strictMono_inrV (fun s => image_inrV_mem) fun u z hz => by
      rcases exists_inlV_or_inrV z with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact absurd (by simp) (inrV_notMem_of_inlV_mem hz (a := a) (b := u) (by simp))
      · exact ⟨a, rfl⟩
  have he : P.ι₀ = P.bend.ι₁ ∘ inrV (T₁ := B.triangulation) :=
    funext fun a => (sumCasesV_inrV P.ι₁ P.ι₀ a).symm
  rw [he]
  exact h

/-- A piece is coherent. -/
theorem isCoherent : IsCoherent P.T.complex.toPreAbstractSimplicialComplex (positive P.bend) :=
  TuraevViro.Surfaces.isCoherent P.bend (B.sum A.reverse).isOfClass

end Piece

end ShortProofs.TuraevViroExtended.Pieces
