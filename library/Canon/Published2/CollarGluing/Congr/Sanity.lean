/-
Tests of diffeomorphisms between manifolds glued along collars.
-/
import Canon.Published2.CollarGluing.Congr
import Canon.Published2.CollarGluing.Map.Sanity

/-!
# Tests of diffeomorphisms between manifolds glued along collars

The glued diffeomorphism is the given one on each piece; inverses, identities and composites are
glued to inverses, identities and composites.  A manifold glued from pieces with other names for
their points is the same manifold.  The translations of two half planes along their common edge are
glued to a translation of the plane.
-/

namespace Published2.CollarGluingCongrSanity

noncomputable section

open Set Filter Topology Manifold CollarGluing
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {Z Z' W : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace Z'] [ChartedSpace H Z'] [IsManifold I ∞ Z']
  [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J ∞ W]
  {c : CollarGluing I J X X' Y} {d : CollarGluing I J Z Z' W}

section Laws

variable (e : X ≃ₘ⟮I, I⟯ Z) (e' : X' ≃ₘ⟮I, I⟯ Z') (g : Y ≃ₘ⟮J, J⟯ W)
  (h : PreservesCollars c d e e' g)

/-- On the first piece the glued diffeomorphism is the first diffeomorphism. -/
theorem congr_inl (x : X) : congr e e' g h (c.inl x) = d.inl (e x) := rfl

/-- On the second piece the glued diffeomorphism is the second diffeomorphism. -/
theorem congr_inr (x : X') : congr e e' g h (c.inr x) = d.inr (e' x) := rfl

/-- On the common piece the glued diffeomorphism is the given one. -/
theorem congr_seam (y : Y) : congr e e' g h (c.inl (c.left (0, y))) = d.inl (d.left (0, g y)) :=
  congrArg d.inl (h.left y).self_of_nhds

/-- The inverse is glued from the inverse diffeomorphisms. -/
theorem congr_symm : (congr e e' g h).symm = congr e.symm e'.symm g.symm h.symm := rfl

/-- The glued diffeomorphism is the glued map. -/
theorem coe_congr : ⇑(congr e e' g h) = map h := rfl

/-- Identities are glued to the identity. -/
theorem congr_refl (h : PreservesCollars c c (Diffeomorph.refl I X ∞) (Diffeomorph.refl I X' ∞)
    (Diffeomorph.refl J Y ∞)) :
    congr (Diffeomorph.refl I X ∞) (Diffeomorph.refl I X' ∞) (Diffeomorph.refl J Y ∞) h =
      Diffeomorph.refl I c.Space ∞ := by
  ext p
  rcases c.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl

/-- Composites are glued to the composite. -/
theorem congr_trans {P P' V : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P'] [TopologicalSpace V]
    [ChartedSpace H' V] [IsManifold J ∞ V] {b : CollarGluing I J P P' V} (k : Z ≃ₘ⟮I, I⟯ P)
    (k' : Z' ≃ₘ⟮I, I⟯ P') (l : W ≃ₘ⟮J, J⟯ V) (h' : PreservesCollars d b k k' l) :
    ∃ h'' : PreservesCollars c b (e.trans k) (e'.trans k') (g.trans l),
      congr (e.trans k) (e'.trans k') (g.trans l) h'' =
        (congr e e' g h).trans (congr k k' l h') := by
  obtain ⟨h'', -⟩ := CollarGluingMapSanity.map_comp h g.continuous h'
  refine ⟨h'', ?_⟩
  ext p
  rcases c.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl

end Laws

/-- Gluing data for `Z` and `Z'` obtained from those for `X` and `X'` by diffeomorphisms. -/
def transport (c : CollarGluing I J X X' Y) (e : X ≃ₘ⟮I, I⟯ Z) (e' : X' ≃ₘ⟮I, I⟯ Z') :
    CollarGluing I J Z Z' Y where
  left := e ∘ c.left
  right := e' ∘ c.right
  isLocalDiffeomorph_left p := (c.isLocalDiffeomorph_left p).comp I Z (e.isLocalDiffeomorph _)
  isLocalDiffeomorph_right p := (c.isLocalDiffeomorph_right p).comp I Z' (e'.isLocalDiffeomorph _)
  injective_left := e.injective.comp c.injective_left
  injective_right := e'.injective.comp c.injective_right
  isClosed_left := by
    have h := e.toHomeomorph.isClosedMap _ c.isClosed_left
    rwa [← range_comp] at h
  isClosed_right := by
    have h := e'.toHomeomorph.isClosedMap _ c.isClosed_right
    rwa [← range_comp] at h

/-- The manifold glued from diffeomorphic pieces along the transported collars is diffeomorphic to
the given one. -/
theorem exists_diffeomorph_transport (c : CollarGluing I J X X' Y) (e : X ≃ₘ⟮I, I⟯ Z)
    (e' : X' ≃ₘ⟮I, I⟯ Z') :
    ∃ D : c.Space ≃ₘ⟮I, I⟯ (transport c e e').Space,
      (∀ x, D (c.inl x) = (transport c e e').inl (e x)) ∧
        ∀ x, D (c.inr x) = (transport c e e').inr (e' x) :=
  ⟨congr e e' (Diffeomorph.refl J Y ∞) ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun _ => Eventually.of_forall fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- Reparametrising the common piece by a diffeomorphism `φ` does not change the glued manifold: if
both collars of `d` are those of `c` with the point `y` renamed `φ y`, the identity maps are glued
to a diffeomorphism. -/
theorem exists_diffeomorph_reparametrise {c : CollarGluing I J X X' Y} {d : CollarGluing I J X X' W}
    (φ : Y ≃ₘ⟮J, J⟯ W) (hl : ∀ t y, d.left (t, φ y) = c.left (t, y))
    (hr : ∀ t y, d.right (t, φ y) = c.right (t, y)) :
    ∃ D : c.Space ≃ₘ⟮I, I⟯ d.Space, (∀ x, D (c.inl x) = d.inl x) ∧ ∀ x, D (c.inr x) = d.inr x :=
  ⟨congr (Diffeomorph.refl I X ∞) (Diffeomorph.refl I X' ∞) φ
    ⟨fun _ => Eventually.of_forall fun p => (hl p.1 p.2).symm,
      fun _ => Eventually.of_forall fun p => (hr p.1 p.2).symm⟩, fun _ => rfl, fun _ => rfl⟩

/-! ### Two half planes -/

open CollarGluingMapSanity (halfPlanes preservesCollars_translate)

/-- The translation of the line by `a`. -/
def translate (a : ℝ) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := Equiv.addRight a
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- The translation of a half plane by `a` along its edge. -/
def translateHalf (a : ℝ) : (EuclideanHalfSpace 1 × ℝ) ≃ₘ⟮(𝓡∂ 1).prod 𝓘(ℝ), (𝓡∂ 1).prod 𝓘(ℝ)⟯
    (EuclideanHalfSpace 1 × ℝ) :=
  (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr (translate a)

/-- The diffeomorphism of the plane, made of two half planes, that is glued from their
translations. -/
def translatePlane (a : ℝ) : halfPlanes.Space ≃ₘ⟮(𝓡∂ 1).prod 𝓘(ℝ), (𝓡∂ 1).prod 𝓘(ℝ)⟯
    halfPlanes.Space :=
  congr (translateHalf a) (translateHalf a) (translate a) (preservesCollars_translate a)

/-- In the coordinates of the plane it is the translation `(s, y) ↦ (s, y + a)`. -/
theorem translatePlane_apply (a s y : ℝ) :
    translatePlane a (halfPlanes.bicollar (s, y)) = halfPlanes.bicollar (s, y + a) := by
  rcases le_total s 0 with hs | hs
  · rw [halfPlanes.bicollar_of_nonpos hs, halfPlanes.bicollar_of_nonpos hs]
    rfl
  · rw [halfPlanes.bicollar_of_nonneg hs, halfPlanes.bicollar_of_nonneg hs]
    rfl

/-- The translation by `3` moves the point `(2, 1)` of the plane to `(2, 4)`, another point. -/
theorem translatePlane_three :
    translatePlane 3 (halfPlanes.bicollar (2, 1)) = halfPlanes.bicollar (2, 4) ∧
      halfPlanes.bicollar (2, 1) ≠ halfPlanes.bicollar (2, 4) := by
  refine ⟨(translatePlane_apply 3 2 1).trans (by norm_num), fun h => ?_⟩
  have h1 := congrArg Prod.snd (halfPlanes.isOpenEmbedding_bicollar.injective h)
  norm_num at h1

end

end Published2.CollarGluingCongrSanity
