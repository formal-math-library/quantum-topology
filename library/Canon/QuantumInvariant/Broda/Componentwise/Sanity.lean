import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Topology.OpensConnectedClosed
import Canon.QuantumInvariant.Broda.Componentwise
import Canon.QuantumInvariant.Broda.Sanity

/-!
# Tests for the generalized Broda invariant of a manifold with several components

* What it gives back.  On a connected manifold the product over the components has one factor
  and is the generalized Broda invariant of the source.
* Values.  The empty manifold has only the product `1`; for vector spaces with the trivial
  twist and `x = 1` every product is `1`; the disjoint union of a manifold presented by the
  unknot with framing `1` and one presented by the unknot with framing `-1` has the product
  `(a₊ / x) * (a₋ / x)`, as two complex projective planes with opposite orientations have.
* Examples.  The 4-sphere has the product `1`.  The disjoint union of two 4-spheres, a closed
  oriented 4-manifold with two components, has the product `1 * 1 = 1`, and no invariant of
  the source.  Two concrete categories, with nothing assumed: for rational vector spaces, where
  `b = 1`, with `x = 1` and with `x = -1`, and for rational super vector spaces, where `b = 4`,
  with `x = 2`, the 4-sphere and the two 4-spheres have the product `1`; for rational vector
  spaces and `x = 1` the two 4-spheres have no other product, and `1 + 1` is not one.
* Properties.  The products of the disjoint union of two connected manifolds are exactly the
  products of an invariant of the one and an invariant of the other; a manifold with a product
  is compact, and its category is 4-conformed.
* What fails.  The space `ℝ⁴` has no product; no manifold, the empty one included, has a
  product for a category that is not 4-conformed.
-/

namespace Broda

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev

section Componentwise

open scoped Manifold ContDiff

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {x z z' : k}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace H W']

/-- Property. On a connected manifold the product over the components has one factor: the
relation is the generalized Broda invariant of the source, `Broda.IsInvariant`. -/
theorem isComponentwiseInvariant_iff_of_connectedSpace [IsManifold I ∞ W] [ConnectedSpace W]
    {o : Manifold.Orientation I W} :
    IsComponentwiseInvariant k θ x W o z ↔ IsInvariant k θ x W o z := by
  constructor
  · rintro ⟨-, -, s, v, hs, hv, rfl⟩
    have htop : (⊤ : TopologicalSpace.Opens W) ∈ s :=
      (hs ⊤).2 TopologicalSpace.Opens.isConnected_isClosed_top
    have hs' : s = {⊤} := by
      ext U
      rw [Finset.mem_singleton]
      exact ⟨fun hU => TopologicalSpace.Opens.eq_top_of_isConnected_of_isClosed
        ((hs U).1 hU).1 ((hs U).1 hU).2, fun hU => hU ▸ htop⟩
    rw [hs', Finset.prod_singleton]
    exact (hv ⊤ htop).of_diffeomorphic
      ⟨(Manifold.diffeomorphOpensTop I W ∞).symm, o.restrictOpens_preserves ⊤⟩
  · intro h
    refine ⟨h.1, h.2.1, {⊤}, fun _ => z, fun U => ?_, fun U hU => ?_, by
      rw [Finset.prod_singleton]⟩
    · rw [Finset.mem_singleton]
      exact ⟨fun hU => hU ▸ TopologicalSpace.Opens.isConnected_isClosed_top,
        fun hU => TopologicalSpace.Opens.eq_top_of_isConnected_of_isClosed hU.1 hU.2⟩
    · rw [Finset.mem_singleton] at hU
      subst hU
      exact h.of_diffeomorphic
        ⟨Manifold.diffeomorphOpensTop I W ∞, o.preserves_diffeomorphOpensTop⟩

/-- Value. The empty manifold has no component: its only invariant is the empty product `1`,
for a 4-conformed category and a square root `x` of the value `b` of the Hopf link. -/
theorem isComponentwiseInvariant_iff_of_isEmpty [IsManifold I 1 W] [IsEmpty W]
    {o : Manifold.Orientation I W} :
    IsComponentwiseInvariant k θ x W o z ↔
      IsFourConformed k θ ∧ x ^ 2 = hopfValue k θ ∧ z = 1 := by
  constructor
  · rintro ⟨h4, hx, s, v, hs, -, rfl⟩
    have hs' : s = ∅ := Finset.eq_empty_of_forall_notMem fun U hU =>
      TopologicalSpace.Opens.not_isConnected_of_isEmpty U ((hs U).1 hU).1
    rw [hs', Finset.prod_empty]
    exact ⟨h4, hx, rfl⟩
  · rintro ⟨h4, hx, rfl⟩
    exact ⟨h4, hx, ∅, fun _ => 1, fun U =>
      ⟨fun hU => absurd hU (Finset.notMem_empty U),
        fun hU => absurd hU.1 (TopologicalSpace.Opens.not_isConnected_of_isEmpty U)⟩,
      fun U hU => absurd hU (Finset.notMem_empty U), Finset.prod_empty.symm⟩

/-- Property. A category that gives a product of generalized Broda invariants is 4-conformed,
also on the empty manifold. -/
theorem IsComponentwiseInvariant.isFourConformed [IsManifold I 1 W]
    {o : Manifold.Orientation I W} (h : IsComponentwiseInvariant k θ x W o z) :
    IsFourConformed k θ :=
  h.1

/-- Property. A manifold with a product of generalized Broda invariants is compact: it has
finitely many components, and each is compact. -/
theorem IsComponentwiseInvariant.compactSpace [IsManifold I 1 W] [LocallyConnectedSpace W]
    {o : Manifold.Orientation I W} (h : IsComponentwiseInvariant k θ x W o z) :
    CompactSpace W := by
  obtain ⟨-, -, s, v, hs, hv, -⟩ := h
  have hc : IsCompact (⋃ U ∈ s, (U : Set W)) := s.isCompact_biUnion fun U hU => by
    have := (hv U hU).compactSpace
    exact isCompact_iff_compactSpace.2 this
  have hu : (⋃ U ∈ s, (U : Set W)) = Set.univ := Set.eq_univ_of_forall fun p => by
    obtain ⟨U, hpU, hU⟩ := TopologicalSpace.Opens.exists_isConnected_isClosed_mem p
    exact Set.mem_biUnion ((hs U).2 hU) hpU
  exact ⟨hu ▸ hc⟩

/-- Example. The 4-sphere is connected: its product of invariants is its generalized Broda
invariant `1`, for every 4-conformed category and every square root `x` of `b`. -/
theorem isComponentwiseInvariant_sphere (hθ : IsFourConformed k θ)
    (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsComponentwiseInvariant k θ x (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (Manifold.sphereOrientation 4) 1 := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    Manifold.connectedSpace_sphere 4
  exact isComponentwiseInvariant_iff_of_connectedSpace.2 (isInvariant_sphere k θ x hθ hx hS)

/-- Property. The invariant is multiplicative under disjoint union: the products of invariants
of the disjoint union of two connected oriented manifolds `W` and `W'`, which has the two
components `W` and `W'`, are the products `z * z'` of a generalized Broda invariant `z` of `W`
and a generalized Broda invariant `z'` of `W'`. -/
theorem isComponentwiseInvariant_sum_iff [IsManifold I ∞ W] [IsManifold I ∞ W']
    [ConnectedSpace W] [ConnectedSpace W'] {o : Manifold.Orientation I W}
    {o' : Manifold.Orientation I W'} {y : k} :
    IsComponentwiseInvariant k θ x (W ⊕ W') (o.sum o') y ↔
      ∃ z z' : k, IsInvariant k θ x W o z ∧ IsInvariant k θ x W' o' z' ∧ y = z * z' := by
  classical
  have hne : Manifold.opensRangeInl W W' ≠ Manifold.opensRangeInr W W' := fun he => by
    obtain ⟨p⟩ := (inferInstance : Nonempty W)
    have hp : (Sum.inl p : W ⊕ W') ∈ (Manifold.opensRangeInr W W' : Set (W ⊕ W')) :=
      he ▸ Set.mem_range_self p
    obtain ⟨q, hq⟩ := hp
    exact Sum.inr_ne_inl hq
  have hmem : ∀ U : TopologicalSpace.Opens (W ⊕ W'),
      U ∈ ({Manifold.opensRangeInl W W', Manifold.opensRangeInr W W'} :
          Finset (TopologicalSpace.Opens (W ⊕ W'))) ↔
        IsConnected (U : Set (W ⊕ W')) ∧ IsClosed (U : Set (W ⊕ W')) := fun U => by
    rw [Finset.mem_insert, Finset.mem_singleton,
      TopologicalSpace.Opens.isConnected_isClosed_sum_iff]
    exact or_congr SetLike.ext'_iff SetLike.ext'_iff
  constructor
  · rintro ⟨-, -, s, v, hs, hv, rfl⟩
    have hs' : s = {Manifold.opensRangeInl W W', Manifold.opensRangeInr W W'} :=
      Finset.ext fun U => (hs U).trans (hmem U).symm
    have hl : Manifold.opensRangeInl W W' ∈ s := by
      rw [hs']
      exact Finset.mem_insert_self _ _
    have hr : Manifold.opensRangeInr W W' ∈ s := by
      rw [hs']
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    refine ⟨v (Manifold.opensRangeInl W W'), v (Manifold.opensRangeInr W W'),
      (hv _ hl).of_diffeomorphic ((o.diffeomorphic_restrictOpens_opensRangeInl o').elim
        fun f hf => ⟨f.symm, hf.diffeomorph_symm⟩),
      (hv _ hr).of_diffeomorphic ((o.diffeomorphic_restrictOpens_opensRangeInr o').elim
        fun f hf => ⟨f.symm, hf.diffeomorph_symm⟩), ?_⟩
    rw [hs', Finset.prod_pair hne]
  · rintro ⟨z, z', h, h', rfl⟩
    refine ⟨h.1, h.2.1, {Manifold.opensRangeInl W W', Manifold.opensRangeInr W W'},
      fun U => if U = Manifold.opensRangeInl W W' then z else z',
      hmem, fun U hU => ?_, ?_⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl
      · beta_reduce
        rw [if_pos rfl]
        exact h.of_diffeomorphic (o.diffeomorphic_restrictOpens_opensRangeInl o')
      · beta_reduce
        rw [if_neg hne.symm]
        exact h'.of_diffeomorphic (o.diffeomorphic_restrictOpens_opensRangeInr o')
    · rw [Finset.prod_pair hne, if_pos rfl, if_neg hne.symm]

/-- Property. If the oriented manifolds `W` and `W'` have the generalized Broda invariants `z`
and `z'`, then their disjoint union has the product `z * z'`. -/
theorem IsInvariant.isComponentwiseInvariant_sum [IsManifold I ∞ W] [IsManifold I ∞ W']
    {o : Manifold.Orientation I W} {o' : Manifold.Orientation I W'}
    (h : IsInvariant k θ x W o z) (h' : IsInvariant k θ x W' o' z') :
    IsComponentwiseInvariant k θ x (W ⊕ W') (o.sum o') (z * z') := by
  have := h.connectedSpace
  have := h'.connectedSpace
  exact isComponentwiseInvariant_sum_iff.2 ⟨z, z', h, h', rfl⟩

/-- Value. If the unknot with framing `1` presents `(W, o)` and the unknot with framing `-1`
presents `(W', o')`, both without dots, as they present the complex projective plane with its
two orientations, then the disjoint union of `W` and `W'` has the product
`(a₊ / x) * (a₋ / x)` of the values of the two presentations, for a 4-conformed category whose
simple objects have only scalar endomorphisms. -/
theorem isComponentwiseInvariant_sum_of_kinks [IsManifold I ∞ W] [IsManifold I ∞ W']
    {o : Manifold.Orientation I W} {o' : Manifold.Orientation I W'}
    (hθ : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {e : Fin 1 → Component ([(0, true)] : List (Fin (2 - 1) × Bool))}
    {e' : Fin 1 → Component ([(0, false)] : List (Fin (2 - 1) × Bool))}
    (hw : Braid.IsFramedClosure [(0, true)] L e) (hL : Kirby.IsDottedPresentation L ∅ W o)
    (hw' : Braid.IsFramedClosure [(0, false)] L' e')
    (hL' : Kirby.IsDottedPresentation L' ∅ W' o') :
    IsComponentwiseInvariant k θ x (W ⊕ W') (o.sum o')
      (gaussSum k θ 1 / x * (gaussSum k θ (-1) / x)) :=
  (isInvariant_of_pos_kink hθ hx hsplit hw hL).isComponentwiseInvariant_sum
    (isInvariant_of_neg_kink hθ hx hsplit hw' hL')

/-- Example and value. The disjoint union of two complex projective planes, the first with its
complex orientation and the second with the opposite one, has the product
`(a₊ / x) * (a₋ / x)`, and with the complex orientation on both it has `(a₊ / x) ^ 2`: each
component counts with its own orientation, and equal components count twice. -/
theorem isComponentwiseInvariant_projectivePlane_sum (hθ : IsFourConformed k θ)
    (hx : x ^ 2 = hopfValue k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsComponentwiseInvariant k θ x (Kirby.ProjectivePlane ⊕ Kirby.ProjectivePlane)
        (Kirby.ProjectivePlane.orientation.sum (-Kirby.ProjectivePlane.orientation))
        (gaussSum k θ 1 / x * (gaussSum k θ (-1) / x)) ∧
      IsComponentwiseInvariant k θ x (Kirby.ProjectivePlane ⊕ Kirby.ProjectivePlane)
        (Kirby.ProjectivePlane.orientation.sum Kirby.ProjectivePlane.orientation)
        ((gaussSum k θ 1 / x) ^ 2) := by
  obtain ⟨h, h'⟩ := isInvariant_projectivePlane hθ hx hsplit
  exact ⟨h.isComponentwiseInvariant_sum h', pow_two (gaussSum k θ 1 / x) ▸
    h.isComponentwiseInvariant_sum h⟩

/-- Example. The disjoint union of two 4-spheres, a closed oriented 4-manifold with two
components, has the invariant `1 * 1 = 1`, for every 4-conformed category and every square
root `x` of `b`; it has no generalized Broda invariant in the sense of `Broda.IsInvariant`,
because it is not connected. -/
theorem isComponentwiseInvariant_sphere_sum_sphere (hθ : IsFourConformed k θ)
    (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsComponentwiseInvariant k θ x
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ⊕
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
        ((Manifold.sphereOrientation 4).sum (Manifold.sphereOrientation 4)) 1 ∧
      ∀ z : k, ¬ IsInvariant k θ x
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ⊕
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
        ((Manifold.sphereOrientation 4).sum (Manifold.sphereOrientation 4)) z := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    Manifold.connectedSpace_sphere 4
  refine ⟨?_, fun z hz => ?_⟩
  · have h := (isInvariant_sphere k θ x hθ hx hS).isComponentwiseInvariant_sum
      (isInvariant_sphere k θ x hθ hx hS)
    rwa [one_mul] at h
  · have hc := hz.connectedSpace
    obtain ⟨p⟩ := (inferInstance : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
    have h1 := (isClopen_range_inl (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).eq_univ ⟨_, Set.mem_range_self p⟩
    have h2 : (Sum.inr p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∈ Set.range Sum.inl := h1 ▸ Set.mem_univ _
    obtain ⟨q, hq⟩ := h2
    exact Sum.inl_ne_inr hq

/-- What fails. The space `ℝ⁴` is connected and not compact: no scalar is a product of
generalized Broda invariants of its components. -/
theorem not_isComponentwiseInvariant_euclideanSpace
    (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsComponentwiseInvariant k θ x (EuclideanSpace ℝ (Fin 4)) o z := fun h =>
  not_isInvariant_euclideanSpace k θ x z o (isComponentwiseInvariant_iff_of_connectedSpace.1 h)

/-- What fails. Over the field with two elements the category of vector spaces graded by the
group with two elements, with the trivial cocycle, is not 4-conformed: no scalar is a product
of generalized Broda invariants for it, on any manifold, the empty one included. -/
theorem not_isComponentwiseInvariant_vecG_charTwo [IsManifold I 1 W]
    (o : Manifold.Orientation I W) (x z : ZMod 2) :
    ¬ IsComponentwiseInvariant (ZMod 2)
      (VecG.twist (1 : groupCohomology.mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ))
      x W o z :=
  fun h => by
    have h0 : ((Fintype.card (Multiplicative (ZMod 2)) : ℕ) : ZMod 2) = 0 := by
      rw [Fintype.card_multiplicative, ZMod.card]
      decide
    exact (VecG.isFourConformed_twist_one_iff (ZMod 2) (Multiplicative (ZMod 2))).1
      h.isFourConformed h0

/-- Value. For finite-dimensional vector spaces with the trivial twist and the square root
`x = 1` every component has the invariant `1`, so the only product of invariants of an
oriented manifold is `1`. -/
theorem IsComponentwiseInvariant.eq_one_of_fgModuleCat {K : Type u} [Field K]
    [IsManifold I 1 W] {o : Manifold.Orientation I W} {z : K}
    (h : IsComponentwiseInvariant K (Iso.refl (𝟭 (FGModuleCat.{u} K))) 1 W o z) : z = 1 := by
  obtain ⟨-, -, s, v, -, hv, rfl⟩ := h
  exact Finset.prod_eq_one fun U hU => (hv U hU).eq_one_of_fgModuleCat

/-- Example. Finite-dimensional rational vector spaces with the trivial twist are 4-conformed,
with `b = 1`: for each of the two square roots `x = 1` and `x = -1` of `b` the 4-sphere has the
product `1`, and so has the disjoint union of two 4-spheres. -/
theorem isComponentwiseInvariant_sphere_sum_sphere_fgModuleCat {x : ℚ} (hx : x = 1 ∨ x = -1) :
    IsComponentwiseInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) x
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4) 1 ∧
      IsComponentwiseInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) x
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ⊕
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
        ((Manifold.sphereOrientation 4).sum (Manifold.sphereOrientation 4)) 1 := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    Manifold.connectedSpace_sphere 4
  have h := isInvariant_sphere_fgModuleCat hx
  refine ⟨isComponentwiseInvariant_iff_of_connectedSpace.2 h, ?_⟩
  have h2 := h.isComponentwiseInvariant_sum h
  rwa [one_mul] at h2

/-- Example. Rational super vector spaces are 4-conformed with `b = 4`: with the square root
`x = 2` of `b` the 4-sphere has the product `1`, and so has the disjoint union of two
4-spheres. -/
theorem isComponentwiseInvariant_sphere_sum_sphere_sVec :
    IsComponentwiseInvariant ℚ (VecG.twist (VecG.sVecCocycle ℚ)) 2
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4) 1 ∧
      IsComponentwiseInvariant ℚ (VecG.twist (VecG.sVecCocycle ℚ)) 2
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ⊕
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
        ((Manifold.sphereOrientation 4).sum (Manifold.sphereOrientation 4)) 1 := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    Manifold.connectedSpace_sphere 4
  have h := isInvariant_sphere_sVec
  refine ⟨isComponentwiseInvariant_iff_of_connectedSpace.2 h, ?_⟩
  have h2 := h.isComponentwiseInvariant_sum h
  rwa [one_mul] at h2

/-- Value. For finite-dimensional rational vector spaces with the trivial twist and `x = 1`
the disjoint union of two 4-spheres has exactly one product of invariants, `1 * 1 = 1`: the
sum `1 + 1` of the invariants of its two components is not one. -/
theorem isComponentwiseInvariant_sphere_sum_sphere_fgModuleCat_iff {z : ℚ} :
    IsComponentwiseInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ⊕
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
        ((Manifold.sphereOrientation 4).sum (Manifold.sphereOrientation 4)) z ↔ z = 1 :=
  ⟨fun h => h.eq_one_of_fgModuleCat, fun h =>
    h ▸ (isComponentwiseInvariant_sphere_sum_sphere_fgModuleCat (Or.inl rfl)).2⟩

end Componentwise

end Broda
