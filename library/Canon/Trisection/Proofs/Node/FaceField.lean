/-
The field of the face of a diagram and what it asks of a field on the manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.Trisection.Proofs.Face.Flow
import Canon.Trisection.Proofs.Node.FaceMap

/-!
# Fields on the face of a diagram

The face between the second and the third piece is a handlebody in which the curves of the last
colour bound discs, so it carries a field pointing inward along the surface whose saddles have
these curves as their circles.  A field of the diagram is a field of the manifold for the cut along
the first opened piece which continues this one and is normally repelling at its saddles.

## Main definitions

* `HandleCalculus.IsFaceField`: a field of the face.
* `HandleCalculus.IsDiagramField`: a field of the manifold continuing a field of the face.

## Main results

* `HandleCalculus.IsFaceMap.exists_faceField`: the face has such a field.
-/

open Set Filter Metric Topology Function
open Canon (IsFlowOf IsFlowCut IsLinearZero IsNondegenerateCriticalPoint IsMorseFunction
  IsPseudoGradient differential)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The field `V` with the flow `φ` on the side `A` of the thickened surface `c` points into the
side along the surface and rises the function `ψ`, and its saddles `p` of index two are where the
curves of the last colour flow to. -/
structure IsFaceField (T : Trisection.Diagram)
    (c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier)
    (A : Set (PieceSplitting.boundary (T.k 1)).carrier)
    (ψ : (PieceSplitting.boundary (T.k 1)).carrier → ℝ)
    (V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ → (PieceSplitting.boundary (T.k 1)).carrier → (PieceSplitting.boundary (T.k 1)).carrier)
    (p : Fin T.genus → (PieceSplitting.boundary (T.k 1)).carrier) : Prop where
  /-- The function is smooth. -/
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y =>
    (⟨y, V y⟩ : TangentBundle (𝓡 3) (PieceSplitting.boundary (T.k 1)).carrier)
  /-- The flow of the field. -/
  isFlow : IsFlowOf φ V
  /-- It has finitely many zeros in the side. -/
  finite_zeros : {y ∈ A | V y = 0}.Finite
  /-- They are inside, linear of index two or three and non-degenerate for the function, which
  rises near them. -/
  zero : ∀ y ∈ A, V y = 0 → y ∈ interior A ∧ ∃ i, (i = 2 ∨ i = 3) ∧ IsLinearZero V y i ∧
    IsNondegenerateCriticalPoint (𝓡 3) ψ y ∧
      ∀ᶠ z in 𝓝[≠] y, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) ψ z (V z)
  /-- The function rises along the field. -/
  rise : ∀ y ∈ A, V y ≠ 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) ψ y (V y)
  /-- Along the surface the field points into the side. -/
  inward : ∀ x u, mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) c (x, 0) u = V (c (x, 0)) → u.2 0 < 0
  /-- No orbit within the side tends to a saddle of index two. -/
  eq_of_tendsto : ∀ y q, (∀ t, φ t y ∈ A) → IsLinearZero V q 2 →
    Tendsto (fun t => φ t y) atTop (𝓝 q) → y = q
  /-- The saddles are distinct. -/
  injective : Injective p
  /-- They are saddles of index two in the side. -/
  saddle : ∀ i, p i ∈ A ∧ IsLinearZero V (p i) 2
  /-- There are no others. -/
  mem_range : ∀ y ∈ A, IsLinearZero V y 2 → y ∈ range p
  /-- Their circles on the surface are the curves. -/
  tendsto_iff : ∀ i x, Tendsto (fun t => φ t (c (x, 0))) atTop (𝓝 (p i)) ↔
    x ∈ range (T.curve 2 i)

/-- The field `Z` with the flow `χ` of the manifold has the cut `τ`, is the pseudo-gradient of a
Morse function, continues the field `V` of the side `A` along the map `J`, has the zeros of index
two at the saddles `p` and is linear in the normal direction there. -/
structure IsDiagramField (T : Trisection.Diagram) {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (τ : X.carrier → ℝ) (A : Set (PieceSplitting.boundary (T.k 1)).carrier)
    (J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier)
    (V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3))
    (p : Fin T.genus → (PieceSplitting.boundary (T.k 1)).carrier)
    (Z : X.carrier → EuclideanSpace ℝ (Fin 4)) (χ : ℝ → X.carrier → X.carrier) : Prop where
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 4) X.carrier)
  /-- The flow of the field. -/
  isFlow : IsFlowOf χ Z
  /-- Its zeros are linear. -/
  isLinearZero : ∀ y, Z y = 0 → ∃ i, IsLinearZero Z y i
  /-- It crosses the cut upwards. -/
  isFlowCut : IsFlowCut Z τ
  /-- Exactly the zeros of index at most one lie below. -/
  neg_iff : ∀ y i, IsLinearZero Z y i → (τ y < 0 ↔ i ≤ 1)
  /-- It is a pseudo-gradient. -/
  exists_pseudoGradient : ∃ f : X.carrier → ℝ, IsMorseFunction (𝓡 4) f ∧ IsPseudoGradient f Z
  /-- On the face it is the field of the face. -/
  apply_face : ∀ y ∈ A, Z (J y) = mfderiv (𝓡 3) (𝓡 4) J y (V y)
  /-- The zeros of index two are the saddles. -/
  two_iff : ∀ y, IsLinearZero Z y 2 ↔ ∃ i, J (p i) = y
  /-- At these it is linear across the face. -/
  exists_chart : ∀ i, ∃ θ : (PieceSplitting.boundary (T.k 1)).carrier × ℝ → X.carrier,
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ θ (p i, 0) ∧
      (∀ᶠ y in 𝓝 (p i), θ (y, 0) = J y) ∧
      ∀ᶠ z in 𝓝 (p i, (0 : ℝ)),
        Z (θ z) = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ z (V z.1, z.2)

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier}
  {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
  {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}

/-- The curves of the last colour are disjoint and do not separate the surface. -/
theorem curve_two_cutSystem (T : Trisection.Diagram) :
    (Pairwise fun i l => Disjoint (range (T.curve 2 i)) (range (T.curve 2 l))) ∧
      IsConnected (⋃ i, range (T.curve 2 i))ᶜ := by
  have h := Standard.isCutSystem_colourCurve T 2
  simp only [Canon.IsCutSystem, Standard.colourCurve, Canon.SimpleClosedCurve.range_ofCircle] at h
  exact h

/-- **The face has a field.** -/
theorem IsFaceMap.exists_faceField (hJ : IsFaceMap T Φ piece c A U J)
    (h : IsDiagramTube T X Φ piece) : ∃ ψ V φ p, IsFaceField T c A ψ V φ p := by
  have := h.compactSpace_surface
  have := h.connectedSpace_surface
  have : T2Space T.surface.carrier :=
    (h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 :
      EuclideanSpace ℝ (Fin 2)))).t2Space
  obtain ⟨hd, hc⟩ := curve_two_cutSystem T
  obtain ⟨ψ, V, φ, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    exists_faceFlow T.surface.orientation.toOther hJ.isOpenEmbedding hJ.isLocalDiffeomorph
      hJ.isSmoothHandlebody hJ.mem_iff hJ.frontier_eq (T.curve 2)
      (T.isSmoothEmbedding 2) hd hc hJ.exists_disc
  exact ⟨ψ, V, φ, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end HandleCalculus

end
