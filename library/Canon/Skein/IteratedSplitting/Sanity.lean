/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.IteratedSplitting
import Canon.Skein.Splitting.Sanity
import Canon.Lemmas.Skein.IteratedSplitting
import Canon.Lemmas.Skein.Cut.LiftCount
import Canon.Surface.IdealTriangulation.Sanity
import Canon.Lemmas.Surface.IdealRealization.MapSmooth

/-!
# Tests for `Skein.IsIteratedSplitting`

The tests first give the two rules back: for a disjoint union of triangles the chain sends a
stated tangle to the tensor product of its parts in the triangles, and for every gluing of two
boundary edges, whether or not it was the last one used, the chain of the glued surface is the
chain of the surface before the gluing after the splitting map of the gluing, which exists and
is unique.  Then the chain is compared with the triangular decomposition defined by its state
sum (`Skein.IsTriangularDecomposition`): the two agree, so the chain exists for every smooth
triangulation, is unique and does not depend on the order of the gluings, and it has the state
sum of the sources on the tangles transverse to the edges.  The last section is on real
surfaces: the triangle, where the chain is the identity; the square, with the value of the chain
on an arc across the diagonal; a triangle with two of its sides glued; the once-punctured torus,
with three glued pairs; and the square with the reversed orientation, which has no chain.
-/

namespace Skein.IteratedSplittingSanity

open scoped Manifold ContDiff TensorProduct
open Set Function Surface
open Surface.IdealTriangulation hiding triangle square squareSide twoTriangles

universe u v t w

section General

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)} {R : Type w} [CommRing R] {r : Rˣ}
  {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type t}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam : IdealTriangulation S F E}
  {ρ₁ : StatedSkein o₁ R r →ₐ[R] ⨂[R] _ : F₁, StatedSkein o' R r}
  {ρ ρ' : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r}
  {θ : StatedSkein o R r →ₐ[R] StatedSkein o₁ R r} {χ : F → D → S}

/-! ### The two rules -/

/-- **The first rule given back.**  In a disjoint union of triangles, where no two sides of
faces carry the same edge, a chain of splitting maps sends the class of every stated tangle to
the tensor product of the classes of its parts in the faces, read on the triangle: no splitting
map is performed and nothing is summed. -/
theorem apply_mk_of_isIteratedSplitting_of_injective (h : IsIteratedSplitting τ lam ρ)
    (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2) (hχ : lam.IsFaceMapFamily τ χ)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) (T₀ : F → StatedSurfaceTangle (𝓡∂ 2) D)
    (hT₀ : T₀ ∈ IsTriangularDecomposition.lifts χ K) :
    ρ (StatedSkein.mk o R r K) =
      PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f) :=
  h.apply_mk_of_injective hinj hχ hT₀

/-- **The first rule fixes the homomorphism.**  In a disjoint union of triangles, where no two
sides of faces carry the same edge, every stated tangle has exactly one family of parts in the
faces, read on the triangle, and a chain of splitting maps sends its class to the tensor product
of the classes of these parts: the first rule gives the value of the homomorphism on the class
of every stated tangle. -/
theorem existsUnique_mem_lifts_of_isIteratedSplitting (h : IsIteratedSplitting τ lam ρ)
    (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2) (hχ : lam.IsFaceMapFamily τ χ)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃! T₀ : F → StatedSurfaceTangle (𝓡∂ 2) D, T₀ ∈ IsTriangularDecomposition.lifts χ K ∧
      ρ (StatedSkein.mk o R r K) =
        PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f) := by
  obtain ⟨c, hc⟩ := exists_forall_faceMap_eq_of_injective lam τ hinj
  have e := IsTriangularDecomposition.lifts_eq_singleton_boundaryPart
    (fun f => hχ.isSummand_of_injective h.isSmooth h.isSmooth_triangle hinj hc f)
    (fun f g hfg => hχ.disjoint_range_of_injective hinj hfg) K
  have hmem := e ▸ mem_singleton _
  exact ⟨_, ⟨hmem, h.apply_mk_of_injective hinj hχ hmem⟩, fun T₀ hT₀ => by
    have h₀ := hT₀.1
    rwa [e] at h₀⟩

/-- **The splitting map of a gluing exists and is unique.**  When two boundary edges of a
triangulated surface are glued, by a smooth map that preserves the orientations, onto a smoothly
triangulated surface, exactly one homomorphism of the stated skein algebras sends the class of
every stated tangle that is vertically transverse to the glued edge to the sum of the classes of
its lifts.  This is the map performed at each step of a chain. -/
theorem existsUnique_algHom_finsum_lifts (G : SelfGluing lam₁ lam) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map) :
    ∃! θ : StatedSkein o R r →ₐ[R] StatedSkein o₁ R r,
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
        θ (StatedSkein.mk o R r K) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁ := by
  obtain ⟨θ, hθ⟩ := G.exists_algHom_finsum_lifts (R := R) (r := r) h hG hG'
  exact ⟨θ, hθ, fun θ' hθ' => G.algHom_eq_of_finsum_lifts h hθ' hθ⟩

/-- **The map of a step is the splitting homomorphism.**  If `θ` is the splitting homomorphism
(`Skein.IsSplittingHom`) of the gluing of the two boundary edges of a self-gluing of
triangulated surfaces, then it has the property asked of the map performed at a step of a
chain: the arc along which the surface is cut is the glued edge of the triangulation. -/
theorem apply_mk_of_isSplittingHom (G : SelfGluing lam₁ lam)
    (hθ : IsSplittingHom (lam₁.edgeSet G.edge₁) (lam₁.edgeSet G.edge₂) G.map θ)
    (K : StatedSurfaceTangle (𝓡∂ 2) S)
    (hK : K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁))) :
    θ (StatedSkein.mk o R r K) =
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁ :=
  hθ.2 K (by rwa [SelfGluingSanity.image_edgeSet])

/-- **The second rule given back, for every gluing.**  Let `(S, lam)` be obtained from
`(S₁, lam₁)` by gluing two boundary edges, by a smooth map that preserves the orientations, and
let `θ` be the splitting map of this gluing.  Then the chain of `lam` is the chain of `lam₁`
after `θ`, the tensor factors being matched through the identification of the faces.  The
gluing need not be the one that was used last to obtain the chain: a chain may begin with the
splitting map of any glued pair of edges. -/
theorem reindex_apply_of_isIteratedSplitting (h : IsIteratedSplitting τ lam ρ)
    (hρ₁ : IsIteratedSplitting τ lam₁ ρ₁) (G : SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    (hθ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
      θ (StatedSkein.mk o R r K) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁)
    (x : StatedSkein o R r) :
    PiTensorProduct.reindex R (fun _ : F => StatedSkein o' R r)
      (Equiv.ofBijective G.faceMap G.faceMap_bijective).symm (ρ x) = ρ₁ (θ x) :=
  h.reindex_apply hρ₁ G hG hG' hθ x

/-- The second rule with the splitting homomorphism of the sources: if `θ` is the splitting
homomorphism (`Skein.IsSplittingHom`) of the gluing of the two boundary edges, the chain of the
glued surface is the chain of the surface before the gluing after `θ`. -/
theorem reindex_apply_of_isSplittingHom (h : IsIteratedSplitting τ lam ρ)
    (hρ₁ : IsIteratedSplitting τ lam₁ ρ₁) (G : SelfGluing lam₁ lam)
    (hθ : IsSplittingHom (lam₁.edgeSet G.edge₁) (lam₁.edgeSet G.edge₂) G.map θ)
    (x : StatedSkein o R r) :
    PiTensorProduct.reindex R (fun _ : F => StatedSkein o' R r)
      (Equiv.ofBijective G.faceMap G.faceMap_bijective).symm (ρ x) = ρ₁ (θ x) :=
  h.reindex_apply hρ₁ G hθ.1.2.2.2.1 hθ.1.2.2.2.2.1 (apply_mk_of_isSplittingHom G hθ) x

/-- **The second rule with the splitting homomorphism of the sources.**  Let `(S, lam)` be
obtained from `(S₁, lam₁)` by gluing two boundary edges, let `θ` be the splitting homomorphism
(`Skein.IsSplittingHom`) of this gluing, and let `ρ₁` be the chain of `lam₁`.  Then a
homomorphism is the chain of `lam` exactly when it is `ρ₁` after `θ`, the tensor factors being
matched through the identification of the faces. -/
theorem isIteratedSplitting_iff_of_isSplittingHom (hρ₁ : IsIteratedSplitting τ lam₁ ρ₁)
    (G : SelfGluing lam₁ lam) (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hθ : IsSplittingHom (lam₁.edgeSet G.edge₁) (lam₁.edgeSet G.edge₂) G.map θ) :
    IsIteratedSplitting τ lam ρ ↔
      ∀ x, PiTensorProduct.reindex R (fun _ : F => StatedSkein o' R r)
        (Equiv.ofBijective G.faceMap G.faceMap_bijective).symm (ρ x) = ρ₁ (θ x) :=
  ⟨fun h x => reindex_apply_of_isSplittingHom h hρ₁ G hθ x, fun hρ =>
    .glue lam₁ lam G θ ρ₁ ρ hlam hθ.1.2.2.2.1 hθ.1.2.2.2.2.1 (apply_mk_of_isSplittingHom G hθ)
      hρ₁ hρ⟩

/-- **The map of a step is exactly the splitting homomorphism of the sources.**  When the gluing
of the two boundary edges of a self-gluing is an edge gluing of oriented punctured bordered
surfaces (`Surface.IsEdgeGluing`), a homomorphism of the stated skein algebras has the property
asked of the map performed at a step of a chain if and only if it is the splitting homomorphism
(`Skein.IsSplittingHom`) of that gluing. -/
theorem isSplittingHom_iff_apply_mk (G : SelfGluing lam₁ lam)
    (hG : Surface.IsEdgeGluing o₁ o (lam₁.edgeSet G.edge₁) (lam₁.edgeSet G.edge₂) G.map) :
    IsSplittingHom (lam₁.edgeSet G.edge₁) (lam₁.edgeSet G.edge₂) G.map θ ↔
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
        θ (StatedSkein.mk o R r K) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁ := by
  rw [IsSplittingHom, SelfGluingSanity.image_edgeSet]
  exact and_iff_right hG

/-- **A step is a finite state sum.**  Let `(S, lam)` be obtained from `(S₁, lam₁)` by gluing
two boundary edges, by a smooth map that preserves the orientations, and let `K` be a stated
tangle that is vertically transverse to the glued edge.  Then `K` has exactly `2 ^ k` lifts,
for some `k`: it crosses the wall over the edge in `k` vertical segments, and a lift is the
choice of one of the two states on each segment.  The chain of `lam` sends the class of `K` to
the sum, over these lifts, of their images under the chain of `lam₁`: a sum of finitely many
terms, so that the value zero given to a sum over infinitely many terms is never taken. -/
theorem exists_card_eq_two_pow_and_reindex_apply_mk (h : IsIteratedSplitting τ lam ρ)
    (hρ₁ : IsIteratedSplitting τ lam₁ ρ₁) (G : SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    (K : StatedSurfaceTangle (𝓡∂ 2) S)
    (hK : K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁))) :
    ∃ (k : ℕ) (s : Finset (StatedSurfaceTangle (𝓡∂ 2) S₁)), s.card = 2 ^ k ∧
      (s : Set (StatedSurfaceTangle (𝓡∂ 2) S₁)) = IsSplittingHom.lifts G.map K ∧
      PiTensorProduct.reindex R (fun _ : F => StatedSkein o' R r)
        (Equiv.ofBijective G.faceMap G.faceMap_bijective).symm (ρ (StatedSkein.mk o R r K)) =
          ∑ T₁ ∈ s, ρ₁ (StatedSkein.mk o₁ R r T₁) := by
  have := lam₁.t2Space
  obtain ⟨θ, hθ⟩ := G.exists_algHom_finsum_lifts (R := R) (r := r) h.isSmooth hG hG'
  obtain ⟨k, -, -, -, -, -, -, hfin, hk⟩ :=
    (G.isCutMap hG hG'.injective_mfderiv).exists_ncard_lifts_eq
      ((StatedTangle.isWallTransverse_iff (lam.isConnected_edgeSet _).isPreconnected K).2 hK)
  refine ⟨k, hfin.toFinset, ?_, hfin.coe_toFinset, ?_⟩
  · rw [← hk, Set.ncard_eq_toFinset_card _ hfin]
  · rw [h.reindex_apply hρ₁ G hG hG' hθ, hθ K hK, finsum_mem_eq_finite_toFinset_sum _ hfin,
      map_sum]

omit [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- On a pure tensor, the identification of the faces of a gluing moves the factor of a face of
the glued triangulation to the corresponding face of the triangulation before the gluing. -/
theorem reindex_tprod (G : SelfGluing lam₁ lam) (y : F → StatedSkein o' R r) :
    PiTensorProduct.reindex R (fun _ : F => StatedSkein o' R r)
      (Equiv.ofBijective G.faceMap G.faceMap_bijective).symm (PiTensorProduct.tprod R y) =
        PiTensorProduct.tprod R fun f => y (G.faceMap f) :=
  G.faceTensorEquiv_tprod y

omit [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The characteristic maps of the faces, read on the triangle, are determined by the two
triangulations: the first rule does not rest on a choice of these maps. -/
theorem eq_of_isFaceMapFamily {χ' : F → D → S} (h : lam.IsFaceMapFamily τ χ)
    (h' : lam.IsFaceMapFamily τ χ') : χ = χ' :=
  h.eq h'

/-! ### The chain is the triangular decomposition -/

/-- **The chain of splitting maps is the triangular decomposition given by its state sum.**  A
homomorphism is obtained by performing splitting maps successively, one for each glued pair of
edges, exactly when it is the triangular decomposition `Skein.IsTriangularDecomposition`. -/
theorem isIteratedSplitting_iff_isTriangularDecomposition :
    IsIteratedSplitting τ lam ρ ↔ IsTriangularDecomposition lam τ ρ :=
  Skein.isIteratedSplitting_iff_isTriangularDecomposition

/-- **The state sum of a chain.**  A chain of splitting maps sends the class of every stated
tangle that is vertically transverse to all the glued edges at once to the sum, over the lifts
of the tangle to the faces, of the tensor product of the classes of the pieces: one term for
each choice of states at the points where the tangle crosses the edges. -/
theorem apply_mk_of_isIteratedSplitting (h : IsIteratedSplitting τ lam ρ)
    (hχ : lam.IsFaceMapFamily τ χ) (K : StatedSurfaceTangle (𝓡∂ 2) S)
    (hK : K.IsJointlyVerticallyTransverse
      fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) :
    ρ (StatedSkein.mk o R r K) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
        PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f) := by
  obtain ⟨-, -, χ', hχ', -, hsum⟩ := h.isTriangularDecomposition
  obtain rfl := hχ.eq hχ'
  exact hsum K ((StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2 hK)

/-- **Existence and uniqueness.**  For a smooth ideal triangulation of an oriented surface, its
faces being read on a smooth ideal triangle, exactly one homomorphism is obtained by performing
splitting maps successively, one for each glued pair of edges. -/
theorem existsUnique_isIteratedSplitting (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃! ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsIteratedSplitting τ lam ρ :=
  Skein.existsUnique_isIteratedSplitting hτ h

/-- **The order of the gluings does not matter.**  Two homomorphisms obtained by performing the
splitting maps successively, in whatever orders, are equal. -/
theorem eq_of_isIteratedSplitting (h : IsIteratedSplitting τ lam ρ)
    (h' : IsIteratedSplitting τ lam ρ') : ρ = ρ' :=
  h.eq h'

/-- A chain of splitting maps is one for smooth triangulations compatible with the
orientations, of the surface and of the triangle. -/
theorem isSmooth_of_isIteratedSplitting (h : IsIteratedSplitting τ lam ρ) :
    lam.IsSmooth (𝓡∂ 2) o ∧ τ.IsSmooth (𝓡∂ 2) o' :=
  ⟨h.isSmooth, h.isSmooth_triangle⟩

/-- The orientation of the surface matters: if a triangulation with at least one face has a
chain of splitting maps on the surface oriented by `o`, it has none on the surface with the
reversed orientation, for which the sides of the faces follow each other clockwise. -/
theorem not_isIteratedSplitting_neg [Nonempty F] (h : IsIteratedSplitting τ lam ρ)
    (ρ' : StatedSkein (-o) R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r) :
    ¬ IsIteratedSplitting τ lam ρ' := fun h' =>
  IdealTriangulationSmoothSanity.not_isSmooth_neg h.isSmooth h'.isSmooth

/-! ### One triangle -/

/-- **One triangle, nothing glued.**  For an ideal triangle read on itself, the chain of
splitting maps is the identification of the stated skein algebra with its one-fold tensor
power, and nothing else. -/
theorem isIteratedSplitting_self_iff (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (ρ : StatedSkein o' R r →ₐ[R] ⨂[R] _ : Unit, StatedSkein o' R r) :
    IsIteratedSplitting τ τ ρ ↔
      ρ = PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Unit => StatedSkein o' R r) () :=
  Skein.isIteratedSplitting_iff_isTriangularDecomposition.trans
    (SplittingSanity.isTriangularDecomposition_self_iff hτ ρ)

/-- In one triangle the chain sends every element to itself, in the one tensor factor. -/
theorem apply_of_isIteratedSplitting_self
    {ρ : StatedSkein o' R r →ₐ[R] ⨂[R] _ : Unit, StatedSkein o' R r}
    (h : IsIteratedSplitting τ τ ρ) (x : StatedSkein o' R r) :
    ρ x = PiTensorProduct.tprod R fun _ => x :=
  h.isTriangularDecomposition.apply_self x

/-- In one triangle the chain is injective: the decomposition is an embedding, here the
identification itself. -/
theorem injective_of_isIteratedSplitting_self
    {ρ : StatedSkein o' R r →ₐ[R] ⨂[R] _ : Unit, StatedSkein o' R r}
    (h : IsIteratedSplitting τ τ ρ) : Injective ρ := by
  rw [(isIteratedSplitting_self_iff h.isSmooth_triangle ρ).1 h]
  exact SplittingSanity.injective_singleAlgHom

/-- **The model is one ideal triangle, with nothing glued.**  The triangulation on which the
faces of a chain of splitting maps are read is smooth, the three sides of its one face lie on
three different edges, every edge being a side, and the characteristic map of the face is a
homeomorphism from the ideal triangle onto the surface.  So the surface `D` is an ideal
triangle: a triangle with two of its sides glued cannot take its place. -/
theorem isHomeomorph_faceMap_of_isIteratedSplitting (h : IsIteratedSplitting τ lam ρ) :
    τ.IsSmooth (𝓡∂ 2) o' ∧ Injective (τ.side ()) ∧ IsHomeomorph (τ.faceMap ()) :=
  ⟨h.isSmooth_triangle, side_unit_injective τ, isHomeomorph_faceMap_unit τ⟩

/-- **The names of the edges do not matter.**  Renaming the three edges of the triangle on which
the faces are read through a permutation, for instance rotating the names, and renaming the
edges of the triangulated surface through a bijection, does not change the chains of splitting
maps: the chain depends on the two triangulations only through their faces and the gluing of
their sides, so the choice of the names in the model triangle is harmless. -/
theorem isIteratedSplitting_relabel_iff (σ : Equiv.Perm (Fin 3)) {E' : Type t} (π : E ≃ E') :
    IsIteratedSplitting (τ.relabel σ) (lam.relabel π) ρ ↔ IsIteratedSplitting τ lam ρ :=
  Skein.isIteratedSplitting_iff_isTriangularDecomposition.trans
    ((show IsTriangularDecomposition (lam.relabel π) (τ.relabel σ) ρ ↔
        IsTriangularDecomposition lam τ ρ from Iff.rfl).trans
      Skein.isIteratedSplitting_iff_isTriangularDecomposition.symm)

/-! ### Surfaces without a triangulation -/

/-- **A closed surface has no triangular decomposition.**  No homomorphism is a chain of
splitting maps for a triangulation, with at least one face, of a compact surface: a closed
surface, without punctures, and a compact surface with boundary have no ideal triangulation. -/
theorem not_isIteratedSplitting_of_compactSpace [Nonempty F] [CompactSpace S] :
    ¬ IsIteratedSplitting τ lam ρ := fun _ =>
  lam.not_compactSpace ‹_›

/-- **The spheres and the discs with at most two punctures.**  A surface homeomorphic to the
plane (the sphere minus one point), to the open annulus `S¹ × ℝ` (the sphere minus two points),
to the closed half-plane (the closed disc minus one point of its circle) or to the closed strip
`ℝ × [0, 1]` (the closed disc minus two points of its circle) has no ideal triangulation, and
so no homomorphism is a chain of splitting maps for it. -/
theorem not_isIteratedSplitting_of_homeomorph
    (hS : Nonempty (S ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨ Nonempty (S ≃ₜ Circle × ℝ) ∨
      Nonempty (S ≃ₜ EuclideanHalfSpace 2) ∨ Nonempty (S ≃ₜ ℝ × unitInterval)) :
    ¬ IsIteratedSplitting τ lam ρ := fun _ => by
  rcases hS with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact IdealTriangulationSanity.isEmpty_idealTriangulation_plane.false (lam.congr e)
  · exact IdealTriangulationSanity.isEmpty_idealTriangulation_annulus.false (lam.congr e)
  · exact IdealTriangulationSanity.isEmpty_idealTriangulation_halfPlane.false (lam.congr e)
  · exact IdealTriangulationSanity.isEmpty_idealTriangulation_strip.false (lam.congr e)

end General

/-! ### Real surfaces -/

section Real

open Surface.IdealRealization QuantumTraceSanity SquareCut
open GluingSanity (squareSide square twoTriangles twoTrianglesSide twoTrianglesSelfGluing)
open SelfGluingSanity (monogonSide monogon annulusSide annulus torusSide torus)

variable {R : Type w} [CommRing R] {r : Rˣ}

/-- Every edge of the triangle with two of its sides glued is one or two sides. -/
instance factSideLeTwoMonogonSide : Fact (SideLeTwo monogonSide) :=
  ⟨by unfold SideLeTwo; decide⟩

/-- Every edge of the once-punctured torus is two sides. -/
instance factSideLeTwoTorusSide : Fact (SideLeTwo torusSide) :=
  ⟨by unfold SideLeTwo; decide⟩

/-- **The triangle.**  On the ideal triangle with its charts, triangulated by itself, the
identification of the stated skein algebra with its one-fold tensor power is the chain of
splitting maps: the degenerate case with no glued pair, where the decomposition is the
identity. -/
theorem isIteratedSplitting_triangle [ht : Fact (SideLeTwo triangleSide)] :
    IsIteratedSplitting (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) ht.out)
      (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) ht.out)
      (PiTensorProduct.singleAlgHom (R := R)
        (A := fun _ : Unit => StatedSkein (IdealRealization.orientation (side := triangleSide))
          R r) ()) :=
  (isIteratedSplitting_self_iff
    (IdealTriangulationSmoothSanity.ofSide_isSmooth (side := triangleSide) _) _).2 rfl

/-- **The square.**  The square cut by its diagonal into two ideal triangles, one glued pair,
has exactly one chain of splitting maps, and this homomorphism sends the class of the arc across
the diagonal, with the states `ε₁` and `ε₂` at its ends, to the sum over the two states at the
diagonal of the tensor products of the classes of its two pieces. -/
theorem existsUnique_isIteratedSplitting_square :
    ∃! ρ : StatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
        ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r,
      IsIteratedSplitting triangle square ρ ∧
        ∀ ε₁ ε₂ : ℤˣ, ρ (StatedSkein.mk IdealRealization.orientation R r (squareArc ε₁ ε₂)) =
          PiTensorProduct.tprod R
              ![StatedSkein.mk IdealRealization.orientation R r (lowerPiece ε₁ 1),
                StatedSkein.mk IdealRealization.orientation R r (upperPiece ε₂ 1)] +
            PiTensorProduct.tprod R
              ![StatedSkein.mk IdealRealization.orientation R r (lowerPiece ε₁ (-1)),
                StatedSkein.mk IdealRealization.orientation R r (upperPiece ε₂ (-1))] := by
  obtain ⟨ρ, hρ, hu⟩ := Skein.existsUnique_isIteratedSplitting (R := R) (r := r)
    triangle_isSmooth square_isSmooth
  exact ⟨ρ, ⟨hρ, SplittingSanity.apply_mk_squareArc_of_isTriangularDecomposition
    hρ.isTriangularDecomposition⟩, fun ρ' hρ' => hu ρ' hρ'.1⟩

/-- **The value on an arc that stays in one triangle.**  The chain of the square sends the class
of the arc around a corner of its face `0`, which does not meet the diagonal, to the class of
the same arc of the triangle in the factor of the face `0`, tensor the unit in the factor of the
face `1`. -/
theorem apply_mk_squareCornerArc_of_isIteratedSplitting
    {ρ : StatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
      ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r}
    (h : IsIteratedSplitting triangle square ρ) (ε₁ ε₂ : ℤˣ) :
    ρ (StatedSkein.mk IdealRealization.orientation R r (squareCornerArc ε₁ ε₂)) =
      PiTensorProduct.tprod R
        ![StatedSkein.mk IdealRealization.orientation R r (SquareCut.cornerArc ε₁ ε₂), 1] :=
  SplittingSanity.apply_mk_squareCornerArc_of_isTriangularDecomposition
    h.isTriangularDecomposition ε₁ ε₂

/-- **The one step of the square.**  The square is two disjoint triangles with a side of the
first glued to a side of the second.  The splitting map `θ` of this gluing exists, the two
disjoint triangles have their chain `ρ₁`, which performs no splitting map, and the chain of the
square is `ρ₁ ∘ θ`. -/
theorem exists_comp_eq_square :
    ∃ (θ : StatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
        StatedSkein (IdealRealization.orientation (side := twoTrianglesSide)) R r)
      (ρ₁ : StatedSkein (IdealRealization.orientation (side := twoTrianglesSide)) R r →ₐ[R]
        ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r),
      (∀ K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization squareSide),
        K.IsVerticallyTransverse (square.edgeSet 0) →
        θ (StatedSkein.mk IdealRealization.orientation R r K) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts twoTrianglesSelfGluing.map K,
            StatedSkein.mk IdealRealization.orientation R r T₁) ∧
      IsIteratedSplitting triangle twoTriangles ρ₁ ∧
      Injective (fun p : Fin 2 × Fin 3 => twoTriangles.side p.1 p.2) ∧
      ∀ ρ : StatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
          ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r,
        IsIteratedSplitting triangle square ρ ↔ ρ = ρ₁.comp θ := by
  have hG := contMDiff_map (side₁ := twoTrianglesSide) (side := squareSide) id (by decide)
    ![0, 1, 2, 0, 3, 4] (by decide) ∞
  have hG' := preserves_map (side₁ := twoTrianglesSide) (side := squareSide) id (by decide)
    ![0, 1, 2, 0, 3, 4] (by decide)
  obtain ⟨θ, hθ⟩ := twoTrianglesSelfGluing.exists_algHom_finsum_lifts (R := R) (r := r)
    square_isSmooth hG hG'
  obtain ⟨ρ₁, hρ₁⟩ := exists_isIteratedSplitting R r triangle_isSmooth twoTriangles_isSmooth
  have key : ∀ ρ : StatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
      ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r,
      IsIteratedSplitting triangle square ρ → ρ = ρ₁.comp θ := fun ρ hρ => by
    refine AlgHom.ext fun x => ?_
    have e := hρ.reindex_apply hρ₁ twoTrianglesSelfGluing hG hG' hθ x
    have hid : (Equiv.ofBijective twoTrianglesSelfGluing.faceMap
        twoTrianglesSelfGluing.faceMap_bijective).symm = Equiv.refl (Fin 2) :=
      Equiv.ext fun f => (Equiv.symm_apply_eq _).2 rfl
    rw [hid, PiTensorProduct.reindex_refl] at e
    exact e
  refine ⟨θ, ρ₁, hθ, hρ₁, by decide, fun ρ => ⟨key ρ, ?_⟩⟩
  rintro rfl
  obtain ⟨ρ, hρ⟩ := exists_isIteratedSplitting R r triangle_isSmooth square_isSmooth
  rwa [← key ρ hρ]

/-- **Every gluing pattern.**  Take any finite gluing pattern of triangles in which every edge
is one or two sides: the disjoint union of the triangles with the sides glued as the pattern
says, with its smooth structure, its orientation and its triangulation by the faces of the
pattern.  It has exactly one chain of splitting maps, whatever the number of its triangles and
of its glued pairs, and whether the two sides of a pair belong to two triangles or to one. -/
theorem existsUnique_isIteratedSplitting_ofSide {F E : Type} [Finite F] {side : F → Fin 3 → E}
    [hs : Fact (SideLeTwo side)] [ht : Fact (SideLeTwo triangleSide)]
    (hsurj : ∀ e : E, ∃ f k, side f k = e) :
    ∃! ρ : StatedSkein (IdealRealization.orientation (side := side)) R r →ₐ[R]
        ⨂[R] _ : F, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r,
      IsIteratedSplitting (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) ht.out)
        (ofSide side hsurj hs.out) ρ :=
  Skein.existsUnique_isIteratedSplitting
    (IdealTriangulationSmoothSanity.ofSide_isSmooth (side := triangleSide) _)
    (IdealTriangulationSmoothSanity.ofSide_isSmooth hsurj)

/-- **A triangle with two of its sides glued.**  The two edges of a glued pair may be sides of
one triangle: the disc with one puncture inside and one on its boundary, an ideal triangle with
its sides `0` and `1` glued to each other, has exactly one chain of splitting maps. -/
theorem existsUnique_isIteratedSplitting_monogon :
    ∃! ρ : StatedSkein (IdealRealization.orientation (side := monogonSide)) R r →ₐ[R]
        ⨂[R] _ : Fin 1, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r,
      IsIteratedSplitting triangle monogon ρ :=
  Skein.existsUnique_isIteratedSplitting triangle_isSmooth
    (IdealTriangulationSmoothSanity.ofSide_isSmooth (side := monogonSide) (by decide))

/-- **The once-punctured torus.**  Two triangles with the same three edges, three glued pairs:
the once-punctured torus has exactly one chain of splitting maps, whatever the order in which
its three edges are cut. -/
theorem existsUnique_isIteratedSplitting_torus :
    ∃! ρ : StatedSkein (IdealRealization.orientation (side := torusSide)) R r →ₐ[R]
        ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r,
      IsIteratedSplitting triangle torus ρ :=
  Skein.existsUnique_isIteratedSplitting triangle_isSmooth
    (IdealTriangulationSmoothSanity.ofSide_isSmooth (side := torusSide) (by decide))

/-- The orientation of the square matters: with the reversed orientation, for which the sides
of its two faces follow each other clockwise, the square has no chain of splitting maps. -/
theorem not_isIteratedSplitting_square_neg
    (ρ : StatedSkein (-IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
      ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r) :
    ¬ IsIteratedSplitting QuantumTraceSanity.triangle GluingSanity.square ρ := fun h =>
  IdealTriangulationSmoothSanity.not_isSmooth_neg square_isSmooth h.isSmooth

end Real

end Skein.IteratedSplittingSanity
