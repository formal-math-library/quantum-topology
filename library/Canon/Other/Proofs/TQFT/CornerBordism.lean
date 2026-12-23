import Canon.Other.Proofs.TQFT.Bordism

/-!
# Bordisms with corners between bordisms

For two bordisms `W` and `W'` from `X` to `Y`, a bordism with corners from `W` to `W'` is a
compact oriented manifold with corners of dimension `d + 2` whose boundary has four faces: the
bottom `W`, the top `W'` and the two sides `X × [0, 1]` and `Y × [0, 1]`. For `d = 1` these are
the 2-morphisms of the oriented bordism bicategory of 1-, 2- and 3-dimensional manifolds.

## Main definitions

* `Canon.CornerBordism W W'`;
* `Canon.CornerBordism.IsEquivalent`: orientation-preserving diffeomorphisms relative to the
  boundary.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon

/-- The model with corners of collared `(d + 2)`-manifolds with corners:
`(ℝ^d × [0, ∞)) × [0, ∞)`. Its corners have codimension at most two, all that bordisms with
corners have, and the index `d` is their dimension. -/
abbrev cornerModel (d : ℕ) : ModelWithCorners ℝ
    ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
      (EuclideanHalfSpace 1)) :=
  (collarModel d).prod (𝓡∂ 1)

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The space `W × [0, ∞)` of collars of a bordism as a face. -/
abbrev Collar : Type := W.carrier × EuclideanHalfSpace 1

/-- `W × [0, ∞)` with the product orientation, the factor `W` first. -/
def collarOrientation : ManifoldOrientation (cornerModel d) W.Collar :=
  W.orientation.prod (ManifoldOrientation.halfSpace 1)

end Bordism

namespace ClosedOrientedManifold

variable {d : ℕ} (X : ClosedOrientedManifold d)

/-- The space `(X × [0, 1]) × [0, ∞)` of collars of a side. -/
abbrev SideCollar : Type := (X.carrier × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1

/-- `(X × [0, 1]) × [0, ∞)` with the product orientation. -/
def sideCollarOrientation : ManifoldOrientation (cornerModel d) X.SideCollar :=
  X.cylinderOrientation.prod (ManifoldOrientation.halfSpace 1)

end ClosedOrientedManifold

/-- An oriented bordism with corners from `W` to `W'`, two bordisms from `X` to `Y`: a compact
oriented `(d + 2)`-manifold with corners, with collars of the bottom face `W`, of the top face
`W'` and of the sides `X × [0, 1]` and `Y × [0, 1]`, whose zero sections make up the whole
boundary. Near each of the four corners the two collars meeting there are the two orders of the
product of the collar of `W` or `W'` with the collar of an end of `[0, 1]`. With the collar
spaces oriented as products, the face first, the bottom collar and the collar of the side over
`Y` preserve orientation, the top collar and the collar of the side over `X` reverse it.

-/
structure CornerBordism {d : ℕ} {X Y : ClosedOrientedManifold d} (W W' : Bordism X Y) :
    Type 1 where
  /-- The underlying type. -/
  carrier : Type
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The atlas of charts into `(ℝ^d × [0, ∞)) × [0, ∞)`. -/
  [chartedSpace : ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d))
    (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) carrier]
  /-- The atlas is smooth. -/
  [isManifold : IsManifold (cornerModel d) ∞ carrier]
  /-- The manifold is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- The manifold is compact. -/
  [compactSpace : CompactSpace carrier]
  /-- The orientation. -/
  orientation : ManifoldOrientation (cornerModel d) carrier
  /-- The collar of the bottom face. -/
  botCollar : W.Collar → carrier
  /-- The collar of the top face. -/
  topCollar : W'.Collar → carrier
  /-- The collar of the side over the source object. -/
  inSide : X.SideCollar → carrier
  /-- The collar of the side over the target object. -/
  outSide : Y.SideCollar → carrier
  isOpenEmbedding_botCollar : IsOpenEmbedding botCollar
  isOpenEmbedding_topCollar : IsOpenEmbedding topCollar
  isOpenEmbedding_inSide : IsOpenEmbedding inSide
  isOpenEmbedding_outSide : IsOpenEmbedding outSide
  isLocalDiffeomorph_botCollar :
    IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ botCollar
  isLocalDiffeomorph_topCollar :
    IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ topCollar
  isLocalDiffeomorph_inSide : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ inSide
  isLocalDiffeomorph_outSide : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ outSide
  isOrientationPreserving_botCollar :
    IsOrientationPreserving W.collarOrientation orientation botCollar
  isOrientationReversing_topCollar :
    IsOrientationReversing W'.collarOrientation orientation topCollar
  isOrientationReversing_inSide :
    IsOrientationReversing X.sideCollarOrientation orientation inSide
  isOrientationPreserving_outSide :
    IsOrientationPreserving Y.sideCollarOrientation orientation outSide
  disjoint_faces : Disjoint (range botCollar) (range topCollar)
  disjoint_sides : Disjoint (range inSide) (range outSide)
  boundary_eq : (cornerModel d).boundary carrier =
    (botCollar '' {p | p.2 = 0} ∪ topCollar '' {p | p.2 = 0}) ∪
      (inSide '' {p | p.2 = 0} ∪ outSide '' {p | p.2 = 0})
  botCollar_inCollar : ∀ x, ∀ᶠ q : X.Collar × EuclideanHalfSpace 1 in 𝓝 ((x, 0), 0),
    botCollar (W.inCollar q.1, q.2) =
      inSide (Manifold.cylinderCollarBot X.carrier (q.1.1, q.2), q.1.2)
  botCollar_outCollar : ∀ y, ∀ᶠ q : Y.Collar × EuclideanHalfSpace 1 in 𝓝 ((y, 0), 0),
    botCollar (W.outCollar q.1, q.2) =
      outSide (Manifold.cylinderCollarBot Y.carrier (q.1.1, q.2), q.1.2)
  topCollar_inCollar : ∀ x, ∀ᶠ q : X.Collar × EuclideanHalfSpace 1 in 𝓝 ((x, 0), 0),
    topCollar (W'.inCollar q.1, q.2) =
      inSide (Manifold.cylinderCollarTop X.carrier (q.1.1, q.2), q.1.2)
  topCollar_outCollar : ∀ y, ∀ᶠ q : Y.Collar × EuclideanHalfSpace 1 in 𝓝 ((y, 0), 0),
    topCollar (W'.outCollar q.1, q.2) =
      outSide (Manifold.cylinderCollarTop Y.carrier (q.1.1, q.2), q.1.2)

namespace CornerBordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y}

instance (M : CornerBordism W W') : TopologicalSpace M.carrier :=
  M.topologicalSpace

instance (M : CornerBordism W W') : ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d))
    (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) M.carrier :=
  M.chartedSpace

instance (M : CornerBordism W W') : IsManifold (cornerModel d) ∞ M.carrier :=
  M.isManifold

instance (M : CornerBordism W W') : T2Space M.carrier :=
  M.t2Space

instance (M : CornerBordism W W') : CompactSpace M.carrier :=
  M.compactSpace

/-- Two bordisms with corners are equivalent if an orientation-preserving diffeomorphism between
them agrees with the four pairs of collars near the zero sections.

-/
def IsEquivalent (M M' : CornerBordism W W') : Prop :=
  ∃ φ : M.carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ M'.carrier,
    IsOrientationPreserving M.orientation M'.orientation φ ∧
    (∀ w, φ ∘ M.botCollar =ᶠ[𝓝 (w, 0)] M'.botCollar) ∧
    (∀ w, φ ∘ M.topCollar =ᶠ[𝓝 (w, 0)] M'.topCollar) ∧
    (∀ x, φ ∘ M.inSide =ᶠ[𝓝 (x, 0)] M'.inSide) ∧
    ∀ y, φ ∘ M.outSide =ᶠ[𝓝 (y, 0)] M'.outSide

theorem IsEquivalent.refl (M : CornerBordism W W') : IsEquivalent M M :=
  ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl,
    fun _ ↦ .rfl, fun _ ↦ .rfl⟩

theorem IsEquivalent.symm {M M' : CornerBordism W W'} (h : IsEquivalent M M') :
    IsEquivalent M' M := by
  obtain ⟨φ, hφ, hb, ht, hi, ho⟩ := h
  exact ⟨φ.symm, hφ.symm_diffeomorph,
    fun w ↦ (hb w).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun w ↦ (ht w).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun x ↦ (hi x).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun y ↦ (ho y).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm⟩

theorem IsEquivalent.trans {M M' M'' : CornerBordism W W'} (h : IsEquivalent M M')
    (h' : IsEquivalent M' M'') : IsEquivalent M M'' := by
  obtain ⟨φ, hφ, hb, ht, hi, ho⟩ := h
  obtain ⟨ψ, hψ, hb', ht', hi', ho'⟩ := h'
  refine ⟨φ.trans ψ, hψ.comp hφ (ψ.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
    fun w ↦ ?_, fun w ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · filter_upwards [hb w, hb' w] with p hp hp'
    simp_all
  · filter_upwards [ht w, ht' w] with p hp hp'
    simp_all
  · filter_upwards [hi x, hi' x] with p hp hp'
    simp_all
  · filter_upwards [ho y, ho' y] with p hp hp'
    simp_all

/-- Equivalence of bordisms with corners, as a setoid. -/
instance setoid (W W' : Bordism X Y) : Setoid (CornerBordism W W') :=
  ⟨IsEquivalent, ⟨IsEquivalent.refl, IsEquivalent.symm, IsEquivalent.trans⟩⟩

end CornerBordism

end Canon
