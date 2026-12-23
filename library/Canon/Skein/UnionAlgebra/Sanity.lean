/-
Tests for the skein module as an algebra under disjoint union.
-/
import Canon.Skein.UnionAlgebra
import Canon.Skein.Algebra
import Canon.Skein.Algebra.Sanity
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.RealLine
import Canon.Lemmas.Skein.Height
import Canon.Lemmas.Skein.ModuleBaseChange
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.BandLog
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.PlanarAnnuli
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for `Skein.SkeinModule.IsUnionAlgebra`

For a 3-manifold the existence of an algebra structure under disjoint union on the skein module
at `A = ±1` is a theorem of the sources.  It is proved here for `ℝ³` and for the 3-sphere at
`A = -1`, where Kauffman's theorem (`Skein.SkeinModule.span_mk_empty`) says that the class of the
empty link spans the skein module; the other tests are the facts about the notion that do not
depend on that theorem.

* The skein algebras of `ℝ³` and of the 3-sphere: for `A ^ 3 = -1`, as for `A = -1`, there is
  exactly one linear isomorphism of the skein module onto the ring of coefficients which makes
  it an algebra under disjoint union, and it sends every framed link with `k` components,
  knotted and linked in any way, to `(A + A⁻¹) ^ k`, which is `(-2) ^ k` at `A = -1`.

* Linear maps which respect disjoint union (`Skein.SkeinModule.IsUnionHom`), in manifolds with
  knots.  In every Hausdorff oriented manifold and for `A ^ 3 = -1`, as for `A = -1`, the count
  of components `[L] ↦ (A + A⁻¹) ^ k` is compatible with the skein relations and respects
  disjoint union.  In `ℝ³` at `A = -1` it sends a framed link with `k` components to `(-2) ^ k`
  and a trivial framed knot to `-2`, which is not its own square: the rule for unions holds for
  disjoint links only.  The zero map and the double of a map which respects disjoint union do
  not respect it.  A homomorphism of algebras after an isomorphism making the skein module an
  algebra under disjoint union respects disjoint union.
* The one case where the skein module is known by hand: on the real line there is no framed link
  but the empty one, the skein module is free on the class of the empty link, and the coefficient
  of the empty link makes it the ring of coefficients under disjoint union.  The same map doubled
  or negated does not.
* A failing case with knots: in the plane there are no skein relations, and two nested annuli
  and two annuli side by side are two different unions of the same two classes, so no injective
  linear map respects disjoint union and no isomorphism makes the skein module of the plane an
  algebra under disjoint union.
* When the empty link spans the skein module, as in `ℝ³` and in the 3-sphere, the count of
  components is an isomorphism onto the ring of coefficients and makes the skein module an
  algebra under disjoint union, and it is the only such isomorphism.
* The link with the skein algebra of a surface: on a thickened surface `F × ℝ`, the stack of two
  framed links is the union of two disjoint framed links isotopic to them, so a linear map which
  respects disjoint union is a homomorphism of algebras from the skein algebra of the surface,
  with its stacking product `Skein.SkeinAlgebra.mul`, and an isomorphism that makes the skein
  module an algebra under disjoint union is an isomorphism of algebras; there the product is
  unique, it forces the stacking product to be commutative, and no such isomorphism exists when
  two elements of the skein algebra do not commute.
* The product carried back to the skein module is commutative, associative, has the class of the
  empty link as unit and sends the classes of two disjoint links to the class of their union;
  conversely such a product on the skein module gives the notion back.
* The empty link is forced to be the unit of an isomorphism: the first clause follows from the
  second.
* Values and rules in any manifold: a trivial framed knot goes to `-(A² + A⁻²)`, which is `-2`
  at `A = ±1`; at `A = ±1` a crossing change of a factor does not change a product; a link goes to
  the product of its components, so that the algebra is determined by the values on knots.  In
  `ℝ³`, for a trivial framed knot and a framed knot with one more twist, the values are `-2` and
  `-2` at `A = -1`, and `-2` and `2` at `A = 1`.
* The count of components gives every algebra under disjoint union of a Hausdorff manifold, for
  `A ^ 3 = -1`, a linear form with the value `1` at `1` and `(-2) ^ k` at `A = -1` on a link with
  `k` components, multiplicative on disjoint links, so that the algebra is not zero; on a
  thickened surface this form is a homomorphism of algebras.
* The isomorphisms of the sources: a linear isomorphism which sends every framed link to the
  product, over its components, of a function of the elements of the fundamental group
  represented by the core curves, with or without the sign `-1` for each component, makes the
  skein module an algebra under disjoint union.
* The unit `A` matters: for the thickened torus at a primitive twelfth root of unity two skeins
  do not commute, so no isomorphism makes its skein module an algebra under disjoint union, and
  over the complex numbers this happens for some `A`; at the value `A = -1` of the sources,
  over the complex numbers, `ℝ³` has the algebra `ℂ` under disjoint union and no other product.
* Change of coefficients: for the skein module written as a tensor product `R' ⊗ S`, the notion
  says that `1 ⊗ [∅]` goes to `1` and `1 ⊗ [L ∪ L']` to the product of the images of `1 ⊗ [L]`
  and `1 ⊗ [L']`.
-/

namespace Skein.UnionAlgebraSanity

open scoped Manifold ContDiff

section Hom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {A : Rˣ}
  {V : Type*} [CommRing V] [Algebra R V]

omit [IsManifold I ∞ M] in
/-- The core curves of a disjoint union: if `c` are core curves of `L` and `c'` core curves of
`L'`, the framed links `L` and `L'` are disjoint and `L''` is their union, then the curves `c`
followed by the curves `c'` are core curves of `L''`. -/
theorem hasCores_append_of_disjoint {L L' L'' : FramedLink I M} {n n' : ℕ}
    {c : Fin n → C(Circle, M)} {c' : Fin n' → C(Circle, M)} (h : L.HasCores c)
    (h' : L'.HasCores c') (hd : Disjoint (L : Set M) (L' : Set M))
    (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M)) : L''.HasCores (Fin.append c c') := by
  obtain ⟨b, hb, hL, hc⟩ := h
  obtain ⟨b', hb', hL', hc'⟩ := h'
  refine ⟨Fin.append b b', hb.append hb' (by rw [← hL, ← hL']; exact hd), ?_, fun i s => ?_⟩
  · rw [hu, hL, hL', bandSet_append]
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]; exact hc i s
    | right j => rw [Fin.append_right, Fin.append_right]; exact hc' j s

/-- **The count of components respects disjoint union.**  In every Hausdorff oriented manifold
and for `A ^ 3 = -1`, as for `A = -1`, there is a linear form on the skein module which respects
disjoint union and sends the class of a framed link with `k` core curves to `(A + A⁻¹) ^ k`.
Indeed the number of components of a framed link is compatible with both skein relations, and
the components of the union of two disjoint framed links are those of the two links. -/
theorem exists_isUnionHom_of_pow_three_eq_neg_one [T2Space M] (hA : (A : R) ^ 3 = -1) :
    ∃ e : SkeinModule o R A →ₗ[R] R, SkeinModule.IsUnionHom e ∧
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        e (SkeinModule.mk o R A L) = ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ k := by
  have hval : ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
      SkeinModule.augmentation o R A hA (SkeinModule.mk o R A L) =
        ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ k := fun k L c hc => by
    rw [SkeinModule.augmentation_mk, hc.numComponents_eq]
  refine ⟨SkeinModule.augmentation o R A hA,
    ⟨SkeinModule.augmentation_mk_empty o R A hA, fun L L' L'' hd hu => ?_⟩, hval⟩
  obtain ⟨n, c, hc⟩ := FramedLink.exists_hasCores L
  obtain ⟨n', c', hc'⟩ := FramedLink.exists_hasCores L'
  rw [hval _ L'' _ (hasCores_append_of_disjoint hc hc' hd hu), hval n L c hc, hval n' L' c' hc',
    pow_add]

/-- **An example with knots: `ℝ³` at `A = -1`.**  Over the rationals there is a linear form `e`
on the skein module of `ℝ³` at `A = -1` which respects disjoint union and sends the class of
every framed link with `k` core curves to `(-2) ^ k`.  It sends a trivial framed knot `O` to
`-2`, whose square is `4`: the class of `O`, which is the union of `O` with itself, does not go
to the square of its image, and the rule for unions holds for disjoint links only. -/
theorem exists_isUnionHom_euclidean_neg_one :
    ∃ (e : SkeinModule (Manifold.Orientation.euclidean 3) ℚ (-1) →ₗ[ℚ] ℚ)
      (O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      SkeinModule.IsUnionHom e ∧ IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O ∧
      e (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ (-1) O) = -2 ∧
      ∀ (k : ℕ) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (c : Fin k → C(Circle, EuclideanSpace ℝ (Fin 3))), L.HasCores c →
        e (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ (-1) L) = (-2) ^ k := by
  obtain ⟨e, he, hval⟩ := exists_isUnionHom_of_pow_three_eq_neg_one
    (o := Manifold.Orientation.euclidean 3) (R := ℚ) (A := -1) (by norm_num)
  have hval' : ∀ (k : ℕ) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (c : Fin k → C(Circle, EuclideanSpace ℝ (Fin 3))), L.HasCores c →
      e (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ (-1) L) = (-2) ^ k := by
    intro k L c hc
    rw [hval k L c hc]
    norm_num
  refine ⟨e, Kink.roundRing, he, Kink.isTrivialUnion_roundRing, ?_, hval'⟩
  obtain ⟨n, c, hc⟩ := FramedLink.exists_hasCores Kink.roundRing
  have hn : n = 1 := by
    rw [← hc.numComponents_eq, Kink.isTrivialUnion_roundRing.numComponentsB,
      FramedLink.numComponents_empty]
  subst hn
  rw [hval' 1 _ c hc, pow_one]

/-- A failing case: the zero map to an algebra which is not the zero ring sends the empty link to
`0`, not to `1`, and does not respect disjoint union, although it sends unions to products. -/
theorem not_isUnionHom_zero [T2Space M] [Nontrivial V] :
    ¬ SkeinModule.IsUnionHom (0 : SkeinModule o R A →ₗ[R] V) := fun h =>
  zero_ne_one (α := V) (by simpa using h.1)

/-- A failing case: twice a linear form which respects disjoint union sends the empty link to
`2`, and does not respect disjoint union. -/
theorem not_isUnionHom_two_smul [T2Space M] {A : ℚˣ} {e : SkeinModule o ℚ A →ₗ[ℚ] ℚ}
    (he : SkeinModule.IsUnionHom e) : ¬ SkeinModule.IsUnionHom ((2 : ℚ) • e) := by
  intro h
  have h1 := h.1
  rw [LinearMap.smul_apply, he.1] at h1
  norm_num at h1

/-- Homomorphisms of algebras out of an algebra under disjoint union respect disjoint union: if
the isomorphism `e` makes the skein module the algebra `V` under disjoint union and `φ` is a
homomorphism of algebras from `V` to a commutative algebra `W`, then `φ ∘ e` respects disjoint
union. -/
theorem isUnionHom_comp_of_isUnionAlgebra [T2Space M] {W : Type*} [CommRing W] [Algebra R W]
    {e : SkeinModule o R A ≃ₗ[R] V} (he : SkeinModule.IsUnionAlgebra e) (φ : V →ₐ[R] W) :
    SkeinModule.IsUnionHom (φ.toLinearMap ∘ₗ (e : SkeinModule o R A →ₗ[R] V)) := by
  have he1 : e (SkeinModule.mk o R A ∅) = 1 := he.1
  have he2 : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
      e (SkeinModule.mk o R A L'') = e (SkeinModule.mk o R A L) * e (SkeinModule.mk o R A L') :=
    he.2
  refine ⟨?_, fun L L' L'' hd hu => ?_⟩
  · simp [he1]
  · simp [he2 L L' L'' hd hu]

end Hom

section Real

variable (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) (R : Type*) [CommRing R] (A : Rˣ)

/-- An example: the real line has no framed link but the empty one, its skein module is free on
the class of the empty link, and the coefficient of the empty link is a linear isomorphism onto
the ring of coefficients which makes the skein module an algebra under disjoint union, for every
ring of coefficients and every unit `A`. -/
theorem exists_isUnionAlgebra_real :
    ∃ e : SkeinModule o R A ≃ₗ[R] R, SkeinModule.IsUnionAlgebra e ∧
      ∀ L : FramedLink 𝓘(ℝ, ℝ) ℝ, e (SkeinModule.mk o R A L) = 1 := by
  have hmk : ∀ L : FramedLink 𝓘(ℝ, ℝ) ℝ,
      SkeinModule.realCoeff o R A (SkeinModule.mk o R A L) = 1 :=
    SkeinModule.realCoeff_mk o R A
  refine ⟨LinearEquiv.ofLinearMap (SkeinModule.realCoeff o R A)
    (LinearMap.toSpanSingleton R _ (SkeinModule.mk o R A ∅)) ?_ ?_, ⟨hmk ∅, fun L L' L'' _ _ => ?_⟩,
    hmk⟩
  · ext
    simp [hmk]
  · ext x
    simpa using (SkeinModule.eq_realCoeff_smul o R A x).symm
  · change SkeinModule.realCoeff o R A _ = SkeinModule.realCoeff o R A _ *
      SkeinModule.realCoeff o R A _
    rw [hmk, hmk, hmk, mul_one]

/-- On the real line the algebra under disjoint union is unique: two isomorphisms onto the ring
of coefficients which make the skein module an algebra under disjoint union are equal. -/
theorem eq_of_isUnionAlgebra_real {e e' : SkeinModule o R A ≃ₗ[R] R}
    (he : SkeinModule.IsUnionAlgebra e) (he' : SkeinModule.IsUnionAlgebra e') : e = e' := by
  apply LinearEquiv.toLinearMap_injective
  refine SkeinModule.hom_ext o R A fun L => ?_
  rw [FramedLink.eq_empty_of_real L]
  exact he.1.trans he'.1.symm

/-- A failing case: the opposite of an isomorphism which makes the skein module of the real line
over the rationals an algebra under disjoint union sends the empty link to `-1`, and does not
make it an algebra under disjoint union. -/
theorem not_isUnionAlgebra_neg_real (A : ℚˣ) {e : SkeinModule o ℚ A ≃ₗ[ℚ] ℚ}
    (he : SkeinModule.IsUnionAlgebra e) :
    ¬ SkeinModule.IsUnionAlgebra (e.trans (LinearEquiv.neg ℚ)) := by
  intro h
  have h1 : (e.trans (LinearEquiv.neg ℚ)) (SkeinModule.mk o ℚ A ∅) = 1 := h.1
  have he1 : e (SkeinModule.mk o ℚ A ∅) = 1 := he.1
  rw [LinearEquiv.trans_apply, he1] at h1
  norm_num at h1

/-- A failing case: twice an isomorphism which makes the skein module of the real line over the
rationals an algebra under disjoint union sends the empty link to `2`, and does not make it an
algebra under disjoint union. -/
theorem not_isUnionAlgebra_two_smul_real (A : ℚˣ) {e : SkeinModule o ℚ A ≃ₗ[ℚ] ℚ}
    (he : SkeinModule.IsUnionAlgebra e) :
    ¬ SkeinModule.IsUnionAlgebra
      (e.trans (LinearEquiv.smulOfNeZero ℚ ℚ (2 : ℚ) two_ne_zero)) := by
  intro h
  have h1 : (e.trans (LinearEquiv.smulOfNeZero ℚ ℚ (2 : ℚ) two_ne_zero))
      (SkeinModule.mk o ℚ A ∅) = 1 := h.1
  have he1 : e (SkeinModule.mk o ℚ A ∅) = 1 := he.1
  rw [LinearEquiv.trans_apply, he1] at h1
  norm_num [LinearEquiv.smulOfNeZero_apply] at h1

end Real

section Plane

open PlanarAnnuli

/-- In a manifold whose dimension is not three there are no skein relations: over a ring which
is not zero, framed links with the same class in the skein module are isotopic. -/
theorem isotopic_of_mk_eq_of_finrank_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) (hE : Module.finrank ℝ E ≠ 3)
    {L L' : FramedLink I M} (h : SkeinModule.mk o R A L = SkeinModule.mk o R A L') :
    L.IsotopicB L' := by
  classical
  let f : FramedLink I M → R := fun K => if K.IsotopicB L then 1 else 0
  have hf : ∀ K K' : FramedLink I M, K.IsotopicB K' → f K = f K' := by
    intro K K' hK
    have : K.IsotopicB L ↔ K'.IsotopicB L :=
      ⟨fun h1 => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hK) h1,
        fun h1 => Relation.EqvGen.trans _ _ _ hK h1⟩
    simp only [f, this]
  let g : SkeinModule o R A →ₗ[R] R := SkeinModule.lift o R A f hf
    (fun Lp L0 Li h => by
      obtain ⟨φ, hφ, -⟩ := h
      exact absurd hφ.finrank_eq hE)
    (fun K K' h => by
      obtain ⟨φ, hφ, -⟩ := h
      exact absurd hφ.finrank_eq hE)
  have h1 := congrArg g h
  simp only [g, SkeinModule.lift_mk, f] at h1
  have hLL : L.IsotopicB L := Relation.EqvGen.refl _
  rw [if_pos hLL] at h1
  by_contra hne
  have hL'L : ¬ L'.IsotopicB L := fun h2 => hne (Relation.EqvGen.symm _ _ h2)
  rw [if_neg hL'L] at h1
  exact one_ne_zero h1

/-- The round annulus `3 ≤ ‖z‖ ≤ 4` of the plane is moved to the round annulus
`1 ≤ ‖z - 10‖ ≤ 2` by an isotopy of bands, through the round annuli of centre `10 u` and radii
`3 - 2 u` and `4 - 2 u`. -/
theorem bandIsotopic_annulus {L L' : FramedLink 𝓘(ℝ, ℂ) ℂ}
    (hL : (L : Set ℂ) = {z | 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4})
    (hL' : (L' : Set ℂ) = {z | 1 ≤ ‖z - 10‖ ∧ ‖z - 10‖ ≤ 2}) : L.BandIsotopic L' := by
  have hset : ∀ (c : ℂ) (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → ρ₁ < ρ₂ →
      bandSet (fun _ : Fin 1 => annulusBand c ρ₁ ρ₂) = {z | ρ₁ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ₂} := by
    intro c ρ₁ ρ₂ h0 h12
    rw [← image_annulusBand c h0 h12]
    ext z
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨(s, t), ⟨Set.mem_univ _, abs_le.1 ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨0, s, t, abs_le.2 ht, rfl⟩
  refine ⟨1, fun u _ => annulusBand (10 * u) (3 - 2 * u) (4 - 2 * u), fun i => ?_, fun u hu => ?_,
    ?_, ?_⟩
  · refine contMDiff_iff_contDiff.2 ?_
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => radius (3 - 2 * p.1) (4 - 2 * p.1) p.2.2 := by
      unfold radius
      fun_prop
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (10 : ℂ) * ((p.1 : ℝ) : ℂ) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => CircleBand.curve p.2.1 :=
      CircleBand.contDiff_curve.comp (contDiff_fst.comp contDiff_snd)
    exact h2.add ((Complex.ofRealCLM.contDiff.comp h1).mul h3)
  · refine isBandFamily_annuli (c := fun _ : Fin 1 => (10 * u : ℂ)) (ρ₁ := fun _ => 3 - 2 * u)
      (ρ₂ := fun _ => 4 - 2 * u) (fun _ => by linarith [hu.2]) (fun _ => by linarith)
      (fun i j _ _ _ _ _ => Subsingleton.elim i j)
  · rw [hL]
    have h := hset 0 3 4 (by norm_num) (by norm_num)
    simp only [sub_zero] at h
    rw [← h]
    norm_num
  · rw [hL']
    have h := hset 10 1 2 (by norm_num) (by norm_num)
    rw [← h]
    norm_num

/-- **A failing case with knots: the plane.**  In the plane `ℂ` there are no skein relations, and
the union of two disjoint framed links is not determined by their isotopy classes: the round
annulus `1 ≤ ‖z‖ ≤ 2` together with the annulus `3 ≤ ‖z‖ ≤ 4` around it, and the same annulus
together with the annulus `1 ≤ ‖z - 10‖ ≤ 2` beside it, are unions of isotopic pairs, but two
nested annuli are not isotopic to two annuli side by side.  So, over a ring which is not zero
and for every `A`, no injective linear map from the skein module of the plane to a commutative
algebra respects disjoint union. -/
theorem not_isUnionHom_plane_of_injective (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) {R : Type*}
    [CommRing R] [Nontrivial R] (A : Rˣ) {V : Type*} [CommRing V] [Algebra R V]
    (e : SkeinModule o R A →ₗ[R] V) (hinj : Function.Injective e) :
    ¬ SkeinModule.IsUnionHom e := by
  intro he
  have hone : ∀ (c : ℂ) (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → ρ₁ < ρ₂ →
      ∃ K : FramedLink 𝓘(ℝ, ℂ) ℂ, (K : Set ℂ) = {z | ρ₁ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ₂} := by
    intro c ρ₁ ρ₂ h0 h12
    refine ⟨⟨_, 1, fun _ => annulusBand c ρ₁ ρ₂, isBandFamily_annuli (c := fun _ : Fin 1 => c)
      (ρ₁ := fun _ => ρ₁) (ρ₂ := fun _ => ρ₂) (fun _ => h0) (fun _ => h12)
      (fun i j _ _ _ _ _ => Subsingleton.elim i j), rfl⟩, ?_⟩
    change bandSet (fun _ : Fin 1 => annulusBand c ρ₁ ρ₂) = _
    rw [← image_annulusBand c h0 h12]
    ext z
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨(s, t), ⟨Set.mem_univ _, abs_le.1 ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨0, s, t, abs_le.2 ht, rfl⟩
  obtain ⟨a, ha⟩ := hone 0 1 2 (by norm_num) (by norm_num)
  obtain ⟨b, hb⟩ := hone 0 3 4 (by norm_num) (by norm_num)
  obtain ⟨c, hc⟩ := hone 10 1 2 (by norm_num) (by norm_num)
  simp only [sub_zero] at ha hb
  let N : FramedLink 𝓘(ℝ, ℂ) ℂ := ⟨_, 2, concentric, isBandFamily_concentric, rfl⟩
  let S : FramedLink 𝓘(ℝ, ℂ) ℂ := ⟨_, 2, sideBySide, isBandFamily_sideBySide, rfl⟩
  have hN : (N : Set ℂ) = (a : Set ℂ) ∪ (b : Set ℂ) := by
    rw [ha, hb]
    exact bandSet_concentric
  have hS : (S : Set ℂ) = (a : Set ℂ) ∪ (c : Set ℂ) := by
    rw [ha, hc]
    exact bandSet_sideBySide
  have hab : Disjoint (a : Set ℂ) (b : Set ℂ) := by
    rw [ha, hb, Set.disjoint_left]
    rintro z ⟨-, h2⟩ ⟨h3, -⟩
    linarith
  have hac : Disjoint (a : Set ℂ) (c : Set ℂ) := by
    rw [ha, hc, Set.disjoint_left]
    rintro z ⟨-, h2⟩ ⟨-, h4⟩
    have h5 : ‖(10 : ℂ)‖ ≤ ‖z‖ + ‖z - 10‖ :=
      calc ‖(10 : ℂ)‖ = ‖z - (z - 10)‖ := by
            congr 1
            ring
        _ ≤ ‖z‖ + ‖z - 10‖ := norm_sub_le _ _
    have h6 : ‖(10 : ℂ)‖ = 10 := by simp
    linarith
  have hbc : SkeinModule.mk o R A b = SkeinModule.mk o R A c :=
    SkeinModule.mk_eq_of_isotopic o R A (bandIsotopic_annulus hb hc).isotopic
  have hNS : SkeinModule.mk o R A N = SkeinModule.mk o R A S := by
    apply hinj
    rw [he.2 a b N hab hN, he.2 a c S hac hS, hbc]
  have hiso : N.IsotopicB S :=
    isotopic_of_mk_eq_of_finrank_ne o R A (by rw [Complex.finrank_real_complex]; norm_num) hNS
  exact not_isNested_sideBySide (hiso.isNested_iff.1 isNested_concentric)

/-- **The plane has no algebra under disjoint union.**  Over a ring which is not zero and for
every `A`, no linear isomorphism makes the skein module of the plane `ℂ` an algebra under
disjoint union: there two nested annuli and two annuli side by side are different unions of the
same two classes. -/
theorem not_isUnionAlgebra_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) {R : Type*} [CommRing R]
    [Nontrivial R] (A : Rˣ) {V : Type*} [CommRing V] [Algebra R V]
    (e : SkeinModule o R A ≃ₗ[R] V) : ¬ SkeinModule.IsUnionAlgebra e :=
  not_isUnionHom_plane_of_injective o A (e : SkeinModule o R A →ₗ[R] V) e.injective

end Plane

section General

universe uM uR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {R : Type uR} [CommRing R] {A : Rˣ}
  {V : Type*} [CommRing V] [Algebra R V]

/-- **The algebra of coefficients.**  Let `M` be a Hausdorff oriented manifold and `A ^ 3 = -1`,
as for `A = -1`.  If the class of the empty link spans the skein module, as Kauffman's theorem
says for `ℝ³` and for the 3-sphere, then the count of components is a linear isomorphism of the
skein module onto the ring of coefficients: it makes the skein module an algebra under disjoint
union, and it sends a framed link with `k` core curves to `(A + A⁻¹) ^ k`. -/
theorem exists_isUnionAlgebra_of_span_mk_empty [T2Space M] (hA : (A : R) ^ 3 = -1)
    (hspan : Submodule.span R {SkeinModule.mk o R A ∅} = ⊤) :
    ∃ e : SkeinModule o R A ≃ₗ[R] R, SkeinModule.IsUnionAlgebra e ∧
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        e (SkeinModule.mk o R A L) = ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ k := by
  obtain ⟨g, hg, hval⟩ := exists_isUnionHom_of_pow_three_eq_neg_one (o := o) hA
  refine ⟨LinearEquiv.ofLinearMap g (LinearMap.toSpanSingleton R _ (SkeinModule.mk o R A ∅))
    ?_ ?_, hg, hval⟩
  · ext
    simp [hg.1]
  · ext x
    have hx : x ∈ Submodule.span R {SkeinModule.mk o R A ∅} := hspan ▸ Submodule.mem_top
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp [hg.1]

/-- When the class of the empty link spans the skein module, the algebra under disjoint union
is unique: two isomorphisms onto the ring of coefficients which make the skein module an algebra
under disjoint union are equal. -/
theorem eq_of_isUnionAlgebra_of_span_mk_empty [T2Space M]
    (hspan : Submodule.span R {SkeinModule.mk o R A ∅} = ⊤) {e e' : SkeinModule o R A ≃ₗ[R] R}
    (he : SkeinModule.IsUnionAlgebra e) (he' : SkeinModule.IsUnionAlgebra e') : e' = e := by
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on hspan ?_
  rintro x rfl
  exact he'.1.trans he.1.symm

/-- The empty link is forced to be the unit: a linear isomorphism of the skein module onto a
commutative algebra which sends disjoint unions to products makes the skein module an algebra
under disjoint union. -/
theorem isUnionAlgebra_of_union [T2Space M] {e : SkeinModule o R A ≃ₗ[R] V}
    (h : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
      e (SkeinModule.mk o R A L'') = e (SkeinModule.mk o R A L) * e (SkeinModule.mk o R A L')) :
    SkeinModule.IsUnionAlgebra e := by
  refine ⟨?_, h⟩
  have hmk : ∀ L : FramedLink I M,
      e (SkeinModule.mk o R A L) * e (SkeinModule.mk o R A ∅) = e (SkeinModule.mk o R A L) :=
    fun L => (h L ∅ L (by simp) (by simp)).symm
  have hall : ∀ x : SkeinModule o R A, e x * e (SkeinModule.mk o R A ∅) = e x := by
    intro x
    refine SkeinModule.induction_on o R A (p := fun x => e x * e (SkeinModule.mk o R A ∅) = e x) x
      hmk (fun x y hx hy => ?_) (fun r x hx => ?_)
    · rw [map_add, add_mul, hx, hy]
    · rw [map_smul, smul_mul_assoc, hx]
  have h1 := hall (e.symm 1)
  rwa [e.apply_symm_apply, one_mul] at h1

/-- The product carried back to the skein module: it is bilinear, commutative and associative,
the class of the empty link is its unit, and the product of the classes of two disjoint framed
links is the class of their union. -/
theorem exists_mul_of_isUnionAlgebra [T2Space M] {e : SkeinModule o R A ≃ₗ[R] V}
    (he : SkeinModule.IsUnionAlgebra e) :
    ∃ μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A,
      (∀ x y, e (μ x y) = e x * e y) ∧ (∀ x y, μ x y = μ y x) ∧
      (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧ (∀ x, μ (SkeinModule.mk o R A ∅) x = x) ∧
      ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
        μ (SkeinModule.mk o R A L) (SkeinModule.mk o R A L') = SkeinModule.mk o R A L'' := by
  have he1 := he.1
  have he2 := he.2
  simp only [LinearEquiv.coe_coe] at he1 he2
  refine ⟨LinearMap.mk₂ R (fun x y => e.symm (e x * e y)) ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x x' y
    rw [map_add, add_mul, map_add]
  · intro r x y
    rw [map_smul, smul_mul_assoc, map_smul]
  · intro x y y'
    rw [map_add, mul_add, map_add]
  · intro r x y
    rw [map_smul, mul_smul_comm, map_smul]
  · intro x y
    simp
  · intro x y
    simp [mul_comm]
  · intro x y z
    simp [mul_assoc]
  · intro x
    simp [he1]
  · intro L L' L'' hd hu
    simp only [LinearMap.mk₂_apply]
    rw [← he2 L L' L'' hd hu, e.symm_apply_apply]

/-- Conversely a bilinear, commutative and associative product on the skein module with the class
of the empty link as unit, for which the product of the classes of two disjoint framed links is
the class of their union, is the product of a commutative algebra onto which the skein module is
isomorphic as an algebra under disjoint union. -/
theorem exists_isUnionAlgebra_of_mul [T2Space M]
    (μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A)
    (hcomm : ∀ x y, μ x y = μ y x) (hassoc : ∀ x y z, μ (μ x y) z = μ x (μ y z))
    (hone : ∀ x, μ (SkeinModule.mk o R A ∅) x = x)
    (hunion : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
      μ (SkeinModule.mk o R A L) (SkeinModule.mk o R A L') = SkeinModule.mk o R A L'') :
    ∃ (W : Type (max uM uR)) (_ : CommRing W) (_ : Algebra R W) (e : SkeinModule o R A ≃ₗ[R] W),
      SkeinModule.IsUnionAlgebra e ∧ ∀ x y, e (μ x y) = e x * e y := by
  let ring : CommRing (SkeinModule o R A) :=
    { (inferInstance : AddCommGroup (SkeinModule o R A)) with
      mul := fun x y => μ x y
      one := SkeinModule.mk o R A ∅
      left_distrib := fun x y z => map_add (μ x) y z
      right_distrib := fun x y z => LinearMap.map_add₂ μ x y z
      zero_mul := fun x => LinearMap.map_zero₂ μ x
      mul_zero := fun x => map_zero (μ x)
      mul_assoc := hassoc
      one_mul := hone
      mul_one := fun x => (hcomm x _).trans (hone x)
      mul_comm := hcomm }
  let alg : Algebra R (SkeinModule o R A) :=
    Algebra.ofModule (fun r x y => LinearMap.map_smul₂ μ r x y) (fun r x y => map_smul (μ x) r y)
  exact ⟨SkeinModule o R A, ring, alg, LinearEquiv.refl R (SkeinModule o R A),
    ⟨rfl, fun L L' L'' hd hu => (hunion L L' L'' hd hu).symm⟩, fun _ _ => rfl⟩

/-- Change of coefficients: for a homomorphism of commutative rings `R → R'`, the skein module
over `R'` at the image of `A` is `R' ⊗ S` for the skein module `S` over `R` at `A`, the class of
a framed link being `1 ⊗ [L]`.  A linear isomorphism `ψ` of `R' ⊗ S` onto a commutative algebra
makes the skein module over `R'` an algebra under disjoint union exactly when `ψ` sends
`1 ⊗ [∅]` to `1` and `1 ⊗ [L ∪ L']` to the product of the images of `1 ⊗ [L]` and `1 ⊗ [L']` for
disjoint framed links `L`, `L'`. -/
theorem isUnionAlgebra_baseChangeEquiv_symm_trans_iff [T2Space M] {R' : Type*} [CommRing R']
    [Algebra R R']
    {W : Type*} [CommRing W] [Algebra R' W]
    (ψ : TensorProduct R R' (SkeinModule o R A) ≃ₗ[R'] W) :
    SkeinModule.IsUnionAlgebra ((SkeinModule.baseChangeEquiv o R A R').symm.trans ψ) ↔
      ψ (TensorProduct.tmul R 1 (SkeinModule.mk o R A ∅)) = 1 ∧
        ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
          (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
          ψ (TensorProduct.tmul R 1 (SkeinModule.mk o R A L'')) =
            ψ (TensorProduct.tmul R 1 (SkeinModule.mk o R A L)) *
              ψ (TensorProduct.tmul R 1 (SkeinModule.mk o R A L')) := by
  simp only [SkeinModule.IsUnionAlgebra, SkeinModule.IsUnionHom, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, SkeinModule.baseChangeEquiv_symm_mk]

/-- **A product over the components is multiplicative under disjoint union.**  Let `M` be a
path-connected Hausdorff manifold and `f` a function on its fundamental group with values in the
commutative algebra `V`.  If the linear isomorphism `e` sends the class of every framed link to
the product of the values of `f` on elements represented by its core curves, for every family of
core curves and every choice of representing elements, then `e` makes the skein module an
algebra under disjoint union. -/
theorem isUnionAlgebra_of_forall_eq_prod [T2Space M] [PathConnectedSpace M] (x : M)
    {e : SkeinModule o R A ≃ₗ[R] V} (f : FundamentalGroup M x → V)
    (h : ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
      ∀ γ : Fin k → FundamentalGroup M x, (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
        e (SkeinModule.mk o R A L) = ∏ i, f (γ i)) :
    SkeinModule.IsUnionAlgebra e := by
  refine ⟨?_, fun L L' L'' hd hu => ?_⟩
  · have h0 := h 0 ∅ (fun i => i.elim0) (FramedLink.hasCores_empty _) (fun i => i.elim0)
      (fun i => i.elim0)
    simpa using h0
  · rw [LinearEquiv.coe_coe]
    obtain ⟨n, c, hc⟩ := FramedLink.exists_hasCores L
    obtain ⟨n', c', hc'⟩ := FramedLink.exists_hasCores L'
    choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x (c i)
    choose γ' hγ' using fun i => FundamentalGroup.exists_representsLoop x (c' i)
    have hγ'' : ∀ i, FundamentalGroup.RepresentsLoop (Fin.append γ γ' i) (Fin.append c c' i) := by
      intro i
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left, Fin.append_left]; exact hγ i
      | right j => rw [Fin.append_right, Fin.append_right]; exact hγ' j
    rw [h _ L'' _ (hasCores_append_of_disjoint hc hc' hd hu) _ hγ'', h _ L _ hc _ hγ,
      h _ L' _ hc' _ hγ', Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- **The trace formula of the sources makes the skein module an algebra under disjoint union.**
Let `M` be a path-connected Hausdorff manifold and `t` a function on its fundamental group with
values in the commutative algebra `V`, such as `γ ↦` the trace function of `γ`.  If the linear
isomorphism `e` sends the class of every framed link with `k` components to `(-1) ^ k` times the
product of the values of `t` on elements represented by its core curves, then `e` makes the
skein module an algebra under disjoint union. -/
theorem isUnionAlgebra_of_forall_eq_neg_one_pow_mul_prod [T2Space M] [PathConnectedSpace M]
    (x : M) {e : SkeinModule o R A ≃ₗ[R] V} (t : FundamentalGroup M x → V)
    (h : ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
      ∀ γ : Fin k → FundamentalGroup M x, (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
        e (SkeinModule.mk o R A L) = (-1) ^ k * ∏ i, t (γ i)) :
    SkeinModule.IsUnionAlgebra e :=
  isUnionAlgebra_of_forall_eq_prod x (fun g => -t g) fun k L c hc γ hγ => by
    rw [h k L c hc γ hγ, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

/-- **The trivial knot.**  An isomorphism making the skein module an algebra under disjoint union
sends a trivial framed knot, the union of the empty link and a standard flat annulus in an
oriented ball, to `-(A² + A⁻²)`. -/
theorem map_mk_of_isTrivialUnion_empty [T2Space M] {e : SkeinModule o R A ≃ₗ[R] V}
    (he : SkeinModule.IsUnionAlgebra e) {O : FramedLink I M} (h : IsTrivialUnion o ∅ O) :
    e (SkeinModule.mk o R A O) =
      algebraMap R V (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) := by
  have he1 := he.1
  simp only [LinearEquiv.coe_coe] at he1
  rw [SkeinModule.mk_trivialUnion o R A h, map_neg, map_smul, he1, Algebra.smul_def, mul_one,
    map_neg]

/-- At `A = ±1` the trivial framed knot is `-2` in the algebra under disjoint union. -/
theorem map_mk_of_isTrivialUnion_empty_of_mul_self_eq_one [T2Space M]
    {e : SkeinModule o R A ≃ₗ[R] V}
    (he : SkeinModule.IsUnionAlgebra e) (hA : (A : R) * (A : R) = 1) {O : FramedLink I M}
    (h : IsTrivialUnion o ∅ O) : e (SkeinModule.mk o R A O) = -2 := by
  have hinv : ((A⁻¹ : Rˣ) : R) = (A : R) := by
    rw [Units.inv_eq_of_mul_eq_one_right hA]
  rw [map_mk_of_isTrivialUnion_empty he h, hinv, hA, map_neg, map_add, map_one]
  norm_num

/-- **Crossing changes.**  At `A = ±1` a crossing change of one factor does not change a product.
Let `(L₊, L₀, L∞)` be a skein triple and let `L₋` be a framed link with the same two smoothings
in the other order, so that `(L₋, L∞, L₀)` is a skein triple.  If `A = A⁻¹`, an isomorphism
making the skein module an algebra under disjoint union sends the union of `L₊` and a framed link
`L'` disjoint from it to the product of the images of `L₋` and `L'`. -/
theorem map_mk_union_of_crossing_change [T2Space M] {e : SkeinModule o R A ≃ₗ[R] V}
    (he : SkeinModule.IsUnionAlgebra e) (hA : A = A⁻¹) {Lp Lm L0 Li L' L'' : FramedLink I M}
    (hp : IsSkeinTriple o Lp L0 Li) (hm : IsSkeinTriple o Lm Li L0)
    (hd : Disjoint (Lp : Set M) (L' : Set M)) (hu : (L'' : Set M) = (Lp : Set M) ∪ (L' : Set M)) :
    e (SkeinModule.mk o R A L'') = e (SkeinModule.mk o R A Lm) * e (SkeinModule.mk o R A L') := by
  have h : SkeinModule.mk o R A Lp = SkeinModule.mk o R A Lm := by
    rw [SkeinModule.mk_skeinTriple o R A hp, SkeinModule.mk_skeinTriple o R A hm, ← hA, add_comm]
  have he2 := he.2
  simp only [LinearEquiv.coe_coe] at he2
  rw [he2 Lp L' L'' hd hu, h]

omit [IsManifold I ∞ M] in
/-- Finitely many pairwise disjoint framed links form together a framed link. -/
theorem exists_coe_eq_iUnion [IsManifold I ∞ M] [T2Space M] {n : ℕ} (K : Fin n → FramedLink I M)
    (hd : Pairwise fun i j => Disjoint (K i : Set M) (K j : Set M)) :
    ∃ L : FramedLink I M, (L : Set M) = ⋃ i, (K i : Set M) := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨L₀, hL₀⟩ := ih (fun i => K i.castSucc)
      (fun i j hij => hd (fun h => hij (Fin.castSucc_injective n h)))
    obtain ⟨m, b, hb, hb'⟩ := L₀.exists_bands
    obtain ⟨m', b', hb₁, hb₁'⟩ := (K (Fin.last n)).exists_bands
    have hdisj : Disjoint (L₀ : Set M) (K (Fin.last n) : Set M) := by
      rw [hL₀, Set.disjoint_iUnion_left]
      exact fun i => hd (Fin.castSucc_lt_last i).ne
    have hL₀b : (L₀ : Set M) = bandSet b := hb'
    have hKb : (K (Fin.last n) : Set M) = bandSet b' := hb₁'
    refine ⟨⟨(L₀ : Set M) ∪ (K (Fin.last n) : Set M), m + m', Fin.append b b',
      hb.append hb₁ (by rw [← hL₀b, ← hKb]; exact hdisj), by rw [bandSet_append, hL₀b, hKb]⟩, ?_⟩
    change (L₀ : Set M) ∪ (K (Fin.last n) : Set M) = _
    rw [hL₀]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | h)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last n, h⟩
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact Or.inr hi
      | cast i => exact Or.inl ⟨i, hi⟩

/-- **A link is the product of its components.**  An isomorphism making the skein module an
algebra under disjoint union sends a framed link which is the union of pairwise disjoint framed
links `K 0, …, K (n-1)` to the product of their images. -/
theorem map_mk_eq_prod_of_coe_eq_iUnion [T2Space M] {e : SkeinModule o R A ≃ₗ[R] V}
    (he : SkeinModule.IsUnionAlgebra e) {n : ℕ} (K : Fin n → FramedLink I M)
    (hd : Pairwise fun i j => Disjoint (K i : Set M) (K j : Set M)) (L : FramedLink I M)
    (hL : (L : Set M) = ⋃ i, (K i : Set M)) :
    e (SkeinModule.mk o R A L) = ∏ i, e (SkeinModule.mk o R A (K i)) := by
  have he1 := he.1
  have he2 := he.2
  simp only [LinearEquiv.coe_coe] at he1 he2
  induction n generalizing L with
  | zero =>
    have : L = ∅ := FramedLink.ext (by simpa using hL)
    rw [this, he1, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    have hd' : Pairwise fun i j : Fin n =>
        Disjoint (K i.castSucc : Set M) (K j.castSucc : Set M) :=
      fun i j hij => hd (fun h => hij (Fin.castSucc_injective n h))
    obtain ⟨L₀, hL₀⟩ := exists_coe_eq_iUnion (fun i => K i.castSucc) hd'
    have hdisj : Disjoint (L₀ : Set M) (K (Fin.last n) : Set M) := by
      rw [hL₀, Set.disjoint_iUnion_left]
      exact fun i => hd (Fin.castSucc_lt_last i).ne
    have hu : (L : Set M) = (L₀ : Set M) ∪ (K (Fin.last n) : Set M) := by
      rw [hL, hL₀]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl ⟨i, hi⟩
      · rintro (⟨i, hi⟩ | h)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last n, h⟩
    rw [he2 L₀ (K (Fin.last n)) L hdisj hu, ih (fun i => K i.castSucc) hd' L₀ hL₀,
      Fin.prod_univ_castSucc]

omit [IsManifold I ∞ M] in
/-- Every framed link is the union of pairwise disjoint framed knots, its components: framed
links each of which has a single core curve. -/
theorem exists_knots_coe_eq_iUnion [T2Space M] [IsManifold I ∞ M] (L : FramedLink I M) :
    ∃ (n : ℕ) (K : Fin n → FramedLink I M),
      (∀ i, ∃ c : C(Circle, M), (K i).HasCores fun _ : Fin 1 => c) ∧
      (Pairwise fun i j => Disjoint (K i : Set M) (K j : Set M)) ∧
      (L : Set M) = ⋃ i, (K i : Set M) := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set M) = bandSet b := hL
  have hsub : ∀ i : Fin n, IsBandFamily I fun _ : Fin 1 => b i := fun i =>
    hb.reindex (σ := fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim _ _)
  refine ⟨n, fun i => ⟨bandSet fun _ : Fin 1 => b i, 1, fun _ => b i, hsub i, rfl⟩,
    fun i => ⟨(hsub i).coreLoop 0, ?_⟩, fun i j hij => ?_, ?_⟩
  · have h := FramedLink.hasCores_coreLoop (L := ⟨bandSet fun _ : Fin 1 => b i, 1, fun _ => b i,
      hsub i, rfl⟩) (hsub i) rfl
    have hfun : (fun j : Fin 1 => (hsub i).coreLoop j) = fun _ : Fin 1 => (hsub i).coreLoop 0 :=
      funext fun j => by rw [Subsingleton.elim j 0]
    rwa [hfun] at h
  · change Disjoint (bandSet fun _ : Fin 1 => b i) (bandSet fun _ : Fin 1 => b j)
    rw [Set.disjoint_left]
    rintro x ⟨_, s, t, ht, rfl⟩ ⟨_, s', t', ht', hx⟩
    exact hij (hb.2.2.2.1 i j s t s' t' ht ht' hx.symm).1
  · change (L : Set M) = ⋃ i, bandSet fun _ : Fin 1 => b i
    rw [hL']
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, 0, s, t, ht, rfl⟩
    · rintro ⟨i, _, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, rfl⟩

/-- **An algebra under disjoint union is determined by its values on knots.**  Two isomorphisms
onto the same algebra, each making the skein module an algebra under disjoint union, which agree
on the classes of the framed knots, the framed links with a single core curve, are equal. -/
theorem eq_of_forall_knot [T2Space M] {e e' : SkeinModule o R A ≃ₗ[R] V}
    (he : SkeinModule.IsUnionAlgebra e)
    (he' : SkeinModule.IsUnionAlgebra e')
    (h : ∀ (K : FramedLink I M) (c : C(Circle, M)), K.HasCores (fun _ : Fin 1 => c) →
      e (SkeinModule.mk o R A K) = e' (SkeinModule.mk o R A K)) : e = e' := by
  apply LinearEquiv.toLinearMap_injective
  refine SkeinModule.hom_ext o R A fun L => ?_
  obtain ⟨n, K, hK, hd, hL⟩ := exists_knots_coe_eq_iUnion L
  change e (SkeinModule.mk o R A L) = e' (SkeinModule.mk o R A L)
  rw [map_mk_eq_prod_of_coe_eq_iUnion he K hd L hL, map_mk_eq_prod_of_coe_eq_iUnion he' K hd L hL]
  exact Finset.prod_congr rfl fun i _ => by
    obtain ⟨c, hc⟩ := hK i
    exact h (K i) c hc

/-- **A point of the algebra.**  Let `M` be a Hausdorff manifold and `A ^ 3 = -1`, as for
`A = -1`.  An algebra `V` under disjoint union has a linear form `g` with `g 1 = 1`, whose value
on the image of a framed link with `k` core curves is `(A + A⁻¹) ^ k`, and which is
multiplicative on the images of two disjoint framed links: the count of the components of a
link, which is compatible with the skein relations of every manifold, passes to the algebra. -/
theorem exists_linearMap_of_isUnionAlgebra [T2Space M] (hA : (A : R) ^ 3 = -1)
    {e : SkeinModule o R A ≃ₗ[R] V} (he : SkeinModule.IsUnionAlgebra e) :
    ∃ g : V →ₗ[R] R, g 1 = 1 ∧
      (∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        g (e (SkeinModule.mk o R A L)) = ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ k) ∧
      ∀ L L' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
        g (e (SkeinModule.mk o R A L) * e (SkeinModule.mk o R A L')) =
          g (e (SkeinModule.mk o R A L)) * g (e (SkeinModule.mk o R A L')) := by
  have hval : ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
      SkeinModule.augmentation o R A hA (SkeinModule.mk o R A L) =
        ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ k := fun k L c hc => by
    rw [SkeinModule.augmentation_mk, hc.numComponents_eq]
  have he1 := he.1
  have he2 := he.2
  simp only [LinearEquiv.coe_coe] at he1 he2
  refine ⟨(SkeinModule.augmentation o R A hA).comp e.symm.toLinearMap, ?_, fun k L c hc => ?_,
    fun L L' hd => ?_⟩
  · rw [← he1, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      SkeinModule.augmentation_mk_empty]
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hval k L c hc]
  · obtain ⟨n, c, hc⟩ := FramedLink.exists_hasCores L
    obtain ⟨n', c', hc'⟩ := FramedLink.exists_hasCores L'
    obtain ⟨L'', hL''⟩ := exists_coe_eq_iUnion ![L, L'] (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd
      · exact hd.symm
      · exact absurd rfl hij)
    have hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M) := by
      rw [hL'']
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    rw [← he2 L L' L'' hd hu]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hval _ L'' _ (hasCores_append_of_disjoint hc hc' hd hu), hval n L c hc, hval n' L' c' hc',
      pow_add]

/-- At `A = -1` the linear form of an algebra under disjoint union takes the value `(-2) ^ k` on
the image of a framed link with `k` core curves, in every Hausdorff manifold; this is the value
at the trivial representation of the sources' map to the characters. -/
theorem exists_linearMap_of_isUnionAlgebra_neg_one [T2Space M]
    {e : SkeinModule o R (-1) ≃ₗ[R] V} (he : SkeinModule.IsUnionAlgebra e) :
    ∃ g : V →ₗ[R] R, g 1 = 1 ∧
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        g (e (SkeinModule.mk o R (-1) L)) = (-2) ^ k := by
  obtain ⟨g, h1, hg, -⟩ := exists_linearMap_of_isUnionAlgebra (A := (-1 : Rˣ))
    (by simp only [Units.val_neg, Units.val_one]; ring) he
  refine ⟨g, h1, fun k L c hc => ?_⟩
  rw [hg k L c hc]
  congr 1
  simp only [inv_neg, inv_one, Units.val_neg, Units.val_one]
  ring

/-- An algebra under disjoint union is not the zero ring: if `A ^ 3 = -1` and the ring of
coefficients is not trivial, then `1 ≠ 0` in an algebra under disjoint union of a Hausdorff
manifold. -/
theorem one_ne_zero_of_isUnionAlgebra [T2Space M] [Nontrivial R] (hA : (A : R) ^ 3 = -1)
    {e : SkeinModule o R A ≃ₗ[R] V} (he : SkeinModule.IsUnionAlgebra e) : (1 : V) ≠ 0 := by
  obtain ⟨g, h1, -⟩ := exists_linearMap_of_isUnionAlgebra hA he
  intro h
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end General

section Euclidean

universe u v

open Skein.Kink

/-- **The skein algebra of `ℝ³`.**  For `A ^ 3 = -1`, as for `A = -1`, the skein module of `ℝ³`,
with all its knots and links, is an algebra under disjoint union: there is a linear isomorphism
`e` of the skein module of `ℝ³` onto the ring of coefficients which sends the class of the empty
link to `1` and the class of the union of two disjoint framed links to the product of the images
of their classes.  It is the only such isomorphism onto the ring of coefficients, and it sends
the class of a framed link with `k` core curves to `(A + A⁻¹) ^ k`.  This rests on Kauffman's
theorem that the class of the empty link spans the skein module of `ℝ³`. -/
theorem exists_isUnionAlgebra_euclidean {R : Type u} [CommRing R] {A : Rˣ}
    (hA : (A : R) ^ 3 = -1) :
    ∃ e : SkeinModule (Manifold.Orientation.euclidean 3) R A ≃ₗ[R] R,
      SkeinModule.IsUnionAlgebra e ∧
      (∀ e' : SkeinModule (Manifold.Orientation.euclidean 3) R A ≃ₗ[R] R,
        SkeinModule.IsUnionAlgebra e' → e' = e) ∧
      ∀ (k : ℕ) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (c : Fin k → C(Circle, EuclideanSpace ℝ (Fin 3))), L.HasCores c →
        e (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L) =
          ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ k := by
  have hspan := SkeinModule.span_mk_empty (R := R) A
  obtain ⟨e, he, hval⟩ := exists_isUnionAlgebra_of_span_mk_empty hA hspan
  exact ⟨e, he, fun e' he' => eq_of_isUnionAlgebra_of_span_mk_empty hspan he he', hval⟩

/-- **The skein algebra of `ℝ³` at `A = -1`.**  Over the rationals and at `A = -1`, the skein
module of `ℝ³` is an algebra under disjoint union, isomorphic to `ℚ`: there is a linear
isomorphism `e` onto `ℚ` which makes it an algebra under disjoint union and sends the class of
every framed link with `k` core curves, knotted and linked in any way, to `(-2) ^ k`. -/
theorem exists_isUnionAlgebra_euclidean_neg_one :
    ∃ e : SkeinModule (Manifold.Orientation.euclidean 3) ℚ (-1) ≃ₗ[ℚ] ℚ,
      SkeinModule.IsUnionAlgebra e ∧
      ∀ (k : ℕ) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (c : Fin k → C(Circle, EuclideanSpace ℝ (Fin 3))), L.HasCores c →
        e (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ (-1) L) = (-2) ^ k := by
  obtain ⟨e, he, -, hval⟩ := exists_isUnionAlgebra_euclidean (R := ℚ) (A := -1) (by norm_num)
  refine ⟨e, he, fun k L c hc => ?_⟩
  rw [hval k L c hc]
  norm_num

/-- **The skein algebra of the 3-sphere.**  For every orientation of the 3-sphere, the unit
sphere of `ℝ⁴`, and for `A ^ 3 = -1`, as for `A = -1`, the skein module of the 3-sphere is an
algebra under disjoint union: there is a linear isomorphism `e` of it onto the ring of
coefficients which sends the class of the empty link to `1` and the class of the union of two
disjoint framed links to the product of the images of their classes.  It is the only such
isomorphism onto the ring of coefficients, and it sends the class of a framed link with `k` core
curves to `(A + A⁻¹) ^ k`. -/
theorem exists_isUnionAlgebra_sphere {R : Type u} [CommRing R] {A : Rˣ}
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hA : (A : R) ^ 3 = -1) :
    ∃ e : SkeinModule o R A ≃ₗ[R] R, SkeinModule.IsUnionAlgebra e ∧
      (∀ e' : SkeinModule o R A ≃ₗ[R] R, SkeinModule.IsUnionAlgebra e' → e' = e) ∧
      ∀ (k : ℕ) (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (c : Fin k → C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), L.HasCores c →
        e (SkeinModule.mk o R A L) = ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ k := by
  obtain ⟨f, -, -, hf, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) o A
  have hspan : Submodule.span R {SkeinModule.mk o R A ∅} = ⊤ :=
    top_unique fun x _ => by
      have hx : x = f x • SkeinModule.mk o R A ∅ := by
        apply f.injective
        rw [map_smul, hf, smul_eq_mul, mul_one]
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨e, he, hval⟩ := exists_isUnionAlgebra_of_span_mk_empty hA hspan
  exact ⟨e, he, fun e' he' => eq_of_isUnionAlgebra_of_span_mk_empty hspan he he', hval⟩

/-- **Values on framed knots of `ℝ³`.**  In `ℝ³` there are a trivial framed knot `O` and a framed
knot `K` with one more twist of its framing: `K` crosses itself once, and in the skein triple
`(K, K₀, K∞)` of this crossing the framed link `K∞` is isotopic to `O`.  Every isomorphism making
the skein module of `ℝ³` an algebra under disjoint union, over every ring and at every unit `A`,
sends `O` to `-(A² + A⁻²)` and `K` to `A³ (A² + A⁻²)`. -/
theorem exists_knot_euclidean_map_mk :
    ∃ K K0 Ki O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) K K0 Ki ∧ Ki.IsotopicB O ∧
      IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O ∧
      ∀ (R : Type u) [CommRing R] (A : Rˣ) (V : Type v) [CommRing V] [Algebra R V]
        (e : SkeinModule (Manifold.Orientation.euclidean 3) R A ≃ₗ[R] V),
        SkeinModule.IsUnionAlgebra e →
          e (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A O) =
              algebraMap R V (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) ∧
            e (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K) =
              algebraMap R V
                ((A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) :=
  ⟨kink, kinkZero, kinkInfty, roundRing, isSkeinTriple_kink, isotopic_kinkInfty,
    isTrivialUnion_roundRing, fun R _ A V _ _ e he =>
      ⟨map_mk_of_isTrivialUnion_empty he isTrivialUnion_roundRing, by
        have he1 := he.1
        simp only [LinearEquiv.coe_coe] at he1
        rw [mk_kink, map_smul, he1, Algebra.smul_def, mul_one]⟩⟩

/-- At `A = -1` the class of a framed knot does not depend on its framing: over the rationals,
every isomorphism making the skein module of `ℝ³` at `A = -1` an algebra under disjoint union
sends both the trivial framed knot `O` and the framed knot `K` with one more twist to `-2`. -/
theorem exists_knot_euclidean_map_mk_neg_one :
    ∃ K K0 Ki O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) K K0 Ki ∧ Ki.IsotopicB O ∧
      IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O ∧
      ∀ (V : Type v) [CommRing V] [Algebra ℚ V]
        (e : SkeinModule (Manifold.Orientation.euclidean 3) ℚ (-1) ≃ₗ[ℚ] V),
        SkeinModule.IsUnionAlgebra e →
          e (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ (-1) O) = -2 ∧
            e (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ (-1) K) = -2 := by
  obtain ⟨K, K0, Ki, O, h1, h2, h3, h⟩ := exists_knot_euclidean_map_mk.{0, v}
  refine ⟨K, K0, Ki, O, h1, h2, h3, fun V _ _ e he => ?_⟩
  obtain ⟨hO, hK⟩ := h ℚ (-1) V e he
  rw [hO, hK]
  constructor
  · simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, neg_mul_neg, mul_one]
    norm_num
    exact map_ofNat (algebraMap ℚ V) 2
  · simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, neg_mul_neg, mul_one]
    norm_num
    exact map_ofNat (algebraMap ℚ V) 2

/-- At `A = 1` the framing matters: over the rationals, every isomorphism making the skein module
of `ℝ³` at `A = 1` an algebra under disjoint union sends the trivial framed knot `O` to `-2` and
the framed knot `K` with one more twist to `2`. -/
theorem exists_knot_euclidean_map_mk_one :
    ∃ K K0 Ki O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) K K0 Ki ∧ Ki.IsotopicB O ∧
      IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O ∧
      ∀ (V : Type v) [CommRing V] [Algebra ℚ V]
        (e : SkeinModule (Manifold.Orientation.euclidean 3) ℚ 1 ≃ₗ[ℚ] V),
        SkeinModule.IsUnionAlgebra e →
          e (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ 1 O) = -2 ∧
            e (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ 1 K) = 2 := by
  obtain ⟨K, K0, Ki, O, h1, h2, h3, h⟩ := exists_knot_euclidean_map_mk.{0, v}
  refine ⟨K, K0, Ki, O, h1, h2, h3, fun V _ _ e he => ?_⟩
  obtain ⟨hO, hK⟩ := h ℚ 1 V e he
  rw [hO, hK]
  constructor
  · simp only [Units.val_one, inv_one, mul_one]
    norm_num
    exact map_ofNat (algebraMap ℚ V) 2
  · simp only [Units.val_one, inv_one, mul_one, one_pow]
    norm_num
    exact map_ofNat (algebraMap ℚ V) 2

end Euclidean

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {R : Type*} [CommRing R] {A : Rˣ}
  {V : Type*} [CommRing V] [Algebra R V]

omit [FiniteDimensional ℝ E] in
/-- In a thickened surface, a framed link stacked above the empty link is disjoint from the empty
link stacked above another framed link: the first lies at positive heights and the second at
negative heights. -/
theorem disjoint_stack_empty_empty_stack [T2Space F] (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    Disjoint ((L₁.stack ∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ))
      (((∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).stack L₂ :
        FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) := by
  rw [FramedLink.coe_stack, FramedLink.coe_stack, FramedLink.coe_empty, Set.image_empty,
    Set.image_empty, Set.union_empty, Set.empty_union, Set.disjoint_left]
  rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
  exact Height.up_ne_down p.2 q.2 (congrArg Prod.snd hq).symm

/-- In a thickened surface `F × ℝ`, stacking is a disjoint union.  Let the underlying set of the
framed link `L` be the framed link `L₁` pushed to the positive heights by `(x, t) ↦ (x, exp t)`
together with the framed link `L₂` pushed to the negative heights by `(x, t) ↦ (x, -exp (-t))`.
A linear map which respects disjoint union sends the class of `L` to the product of the images
of the classes of `L₁` and `L₂`. -/
theorem map_mk_of_coe_eq_up_union_down [T2Space F]
    {e : SkeinModule (thickenedOrientation o) R A →ₗ[R] V} (he : SkeinModule.IsUnionHom e)
    (L₁ L₂ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L : Set (F × ℝ)) = Prod.map id Real.exp '' (L₁ : Set (F × ℝ)) ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' (L₂ : Set (F × ℝ))) :
    e (SkeinModule.mk (thickenedOrientation o) R A L) =
      e (SkeinModule.mk (thickenedOrientation o) R A L₁) *
        e (SkeinModule.mk (thickenedOrientation o) R A L₂) := by
  have hunion : (L : Set (F × ℝ)) =
      ((L₁.stack ∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) ∪
        (((∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).stack L₂ :
          FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) := by
    rw [FramedLink.coe_stack, FramedLink.coe_stack, FramedLink.coe_empty, Set.image_empty,
      Set.image_empty, Set.union_empty, Set.empty_union, hL]
    rfl
  rw [he.2 _ _ _ (disjoint_stack_empty_empty_stack L₁ L₂) hunion,
    SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.stack_empty_isotopic L₁),
    SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.empty_stack_isotopic L₂)]

/-- The link with the skein algebra of a surface: on a thickened surface `F × ℝ` a linear map
which respects disjoint union sends the stacking product `Skein.SkeinAlgebra.mul` of two skeins
to the product of their images. -/
theorem map_mul_of_isUnionHom [T2Space F] {e : SkeinModule (thickenedOrientation o) R A →ₗ[R] V}
    (he : SkeinModule.IsUnionHom e) (x y : SkeinModule (thickenedOrientation o) R A) :
    e (SkeinAlgebra.mul o R A x y) = e x * e y := by
  refine SkeinModule.induction_on (thickenedOrientation o) R A
    (p := fun x => e (SkeinAlgebra.mul o R A x y) = e x * e y) x (fun L₁ => ?_)
    (fun a b ha hb => ?_) (fun r a ha => ?_)
  · refine SkeinModule.induction_on (thickenedOrientation o) R A
      (p := fun y => e (SkeinAlgebra.mul o R A (SkeinModule.mk (thickenedOrientation o) R A L₁) y) =
          e (SkeinModule.mk (thickenedOrientation o) R A L₁) * e y) y (fun L₂ => ?_)
      (fun a b ha hb => ?_) (fun r a ha => ?_)
    · rw [SkeinAlgebra.mul_apply, SkeinAlgebra.mk_mul_mk]
      exact map_mk_of_coe_eq_up_union_down he L₁ L₂ _ rfl
    · rw [map_add, map_add, map_add, ha, hb, mul_add]
    · rw [map_smul, map_smul, map_smul, ha, mul_smul_comm]
  · rw [LinearMap.map_add₂, map_add, map_add, ha, hb, add_mul]
  · rw [LinearMap.map_smul₂, map_smul, map_smul, ha, smul_mul_assoc]

/-- On a thickened surface a linear map which respects disjoint union is a homomorphism of
algebras from the skein algebra of the surface, the skein module of `F × ℝ` with its stacking
product, for which the class of the empty link is the unit. -/
theorem exists_algHom_of_isUnionHom [T2Space F]
    {e : SkeinModule (thickenedOrientation o) R A →ₗ[R] V}
    (he : SkeinModule.IsUnionHom e) :
    ∃ φ : SkeinModule (thickenedOrientation o) R A →ₐ[R] V, ∀ x, φ x = e x :=
  ⟨AlgHom.ofLinearMap e he.1 (map_mul_of_isUnionHom he), fun _ => rfl⟩

/-- An isomorphism making the skein module of `F × ℝ` an algebra under disjoint union sends the
stacking product `Skein.SkeinAlgebra.mul` of two skeins to the product of their images: on a
thickened surface the product under disjoint union is the stacking product. -/
theorem map_mul_of_isUnionAlgebra [T2Space F] {e : SkeinModule (thickenedOrientation o) R A ≃ₗ[R] V}
    (he : SkeinModule.IsUnionAlgebra e) (x y : SkeinModule (thickenedOrientation o) R A) :
    e (SkeinAlgebra.mul o R A x y) = e x * e y :=
  map_mul_of_isUnionHom he x y

/-- An isomorphism making the skein module of a thickened surface an algebra under disjoint union
is an isomorphism of algebras from the skein algebra of the surface, the skein module of `F × ℝ`
with its stacking product, for which the class of the empty link is the unit. -/
theorem exists_algEquiv_of_isUnionAlgebra [T2Space F]
    {e : SkeinModule (thickenedOrientation o) R A ≃ₗ[R] V}
    (he : SkeinModule.IsUnionAlgebra e) :
    ∃ φ : SkeinModule (thickenedOrientation o) R A ≃ₐ[R] V, ∀ x, φ x = e x :=
  ⟨AlgEquiv.ofLinearEquiv e he.1 (map_mul_of_isUnionAlgebra he), fun _ => rfl⟩

/-- On a thickened surface the algebra under disjoint union is unique: two isomorphisms making
the skein module an algebra under disjoint union differ by an isomorphism of algebras. -/
theorem exists_algEquiv_of_isUnionAlgebra_of_isUnionAlgebra [T2Space F] {V' : Type*} [CommRing V']
    [Algebra R V'] {e : SkeinModule (thickenedOrientation o) R A ≃ₗ[R] V}
    {e' : SkeinModule (thickenedOrientation o) R A ≃ₗ[R] V'}
    (he : SkeinModule.IsUnionAlgebra e) (he' : SkeinModule.IsUnionAlgebra e') :
    ∃ φ : V ≃ₐ[R] V', ∀ x, φ (e x) = e' x := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_of_isUnionAlgebra he
  obtain ⟨φ', hφ'⟩ := exists_algEquiv_of_isUnionAlgebra he'
  refine ⟨φ.symm.trans φ', fun x => ?_⟩
  rw [← hφ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hφ']

/-- If the skein module of a thickened surface is an algebra under disjoint union, then the
stacking product `Skein.SkeinAlgebra.mul` is commutative. -/
theorem mul_comm_of_isUnionAlgebra [T2Space F]
    {e : SkeinModule (thickenedOrientation o) R A ≃ₗ[R] V}
    (he : SkeinModule.IsUnionAlgebra e) (x y : SkeinModule (thickenedOrientation o) R A) :
    SkeinAlgebra.mul o R A x y = SkeinAlgebra.mul o R A y x :=
  e.injective (by
    rw [map_mul_of_isUnionAlgebra he, map_mul_of_isUnionAlgebra he, mul_comm])

/-- A failing case: when the stacking products of two skeins of a thickened surface in the two
orders differ, no isomorphism makes the skein module an algebra under disjoint union. -/
theorem not_isUnionAlgebra_of_mul_ne [T2Space F] {x y : SkeinModule (thickenedOrientation o) R A}
    (hxy : SkeinAlgebra.mul o R A x y ≠ SkeinAlgebra.mul o R A y x)
    (e : SkeinModule (thickenedOrientation o) R A ≃ₗ[R] V) : ¬ SkeinModule.IsUnionAlgebra e :=
  fun he => hxy (mul_comm_of_isUnionAlgebra he x y)

/-- **A character of the skein algebra.**  On a thickened surface `F × ℝ`, with `F` Hausdorff
and `A ^ 3 = -1`, as for `A = -1`, an algebra `V` under disjoint union has a homomorphism of
algebras to the ring of coefficients which sends the image of a framed link with `k` core curves
to `(A + A⁻¹) ^ k`, that is to `(-2) ^ k` at `A = -1`. -/
theorem exists_algHom_of_isUnionAlgebra [T2Space F] (hA : (A : R) ^ 3 = -1)
    {e : SkeinModule (thickenedOrientation o) R A ≃ₗ[R] V} (he : SkeinModule.IsUnionAlgebra e) :
    ∃ g : V →ₐ[R] R, ∀ (k : ℕ) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (c : Fin k → C(Circle, F × ℝ)), L.HasCores c →
        g (e (SkeinModule.mk (thickenedOrientation o) R A L)) =
          ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ k := by
  obtain ⟨g, h1, hg, hmul⟩ := exists_linearMap_of_isUnionAlgebra hA he
  have key : ∀ x y : SkeinModule (thickenedOrientation o) R A,
      g (e x * e y) = g (e x) * g (e y) := by
    intro x y
    refine SkeinModule.induction_on (thickenedOrientation o) R A
      (p := fun x => g (e x * e y) = g (e x) * g (e y)) x (fun L₁ => ?_)
      (fun a b ha hb => ?_) (fun r a ha => ?_)
    · refine SkeinModule.induction_on (thickenedOrientation o) R A
        (p := fun y => g (e (SkeinModule.mk (thickenedOrientation o) R A L₁) * e y) =
          g (e (SkeinModule.mk (thickenedOrientation o) R A L₁)) * g (e y)) y (fun L₂ => ?_)
        (fun a b ha hb => ?_) (fun r a ha => ?_)
      · rw [← SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.stack_empty_isotopic L₁),
          ← SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.empty_stack_isotopic L₂)]
        exact hmul _ _ (disjoint_stack_empty_empty_stack L₁ L₂)
      · rw [map_add, mul_add, map_add, ha, hb, map_add, mul_add]
      · rw [map_smul, mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
    · rw [map_add, add_mul, map_add, ha, hb, map_add, add_mul]
    · rw [map_smul, smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]
  refine ⟨AlgHom.ofLinearMap g h1 fun v w => ?_, hg⟩
  obtain ⟨x, rfl⟩ := e.surjective v
  obtain ⟨y, rfl⟩ := e.surjective w
  exact key x y

end Surface

section Parameter

universe u v

/-- **A failing case at a parameter other than `±1`.**  Over a domain and at a primitive twelfth
root of unity `A`, the skein module of the thickened torus `S¹ × S¹ × ℝ` is no algebra under
disjoint union: the vertical annuli over a meridian and a longitude, stacked in the two orders,
are two unions of the same two classes with different classes. -/
theorem not_isUnionAlgebra_torus {R : Type u} [CommRing R] [IsDomain R] {A : Rˣ}
    (hA : IsPrimitiveRoot A 12) {V : Type v} [CommRing V] [Algebra R V]
    (e : SkeinModule (thickenedOrientation Surface.torusOrientation) R A ≃ₗ[R] V) :
    ¬ SkeinModule.IsUnionAlgebra e := by
  obtain ⟨L₁, L₂, -, -, h₁, h₂, -⟩ := AlgebraSanity.exists_mul_mk_mk_torus R A
  exact not_isUnionAlgebra_of_mul_ne (AlgebraSanity.mul_mk_mk_torus_ne_swap hA h₁ h₂) e

/-- Over the complex numbers there is a value of `A` at which the skein module of the thickened
torus is isomorphic to no commutative algebra in such a way that disjoint unions become
products: the notion does not hold at every `A`. -/
theorem exists_unit_forall_not_isUnionAlgebra_torus :
    ∃ A : ℂˣ, ∀ (V : Type v) [CommRing V] [Algebra ℂ V]
      (e : SkeinModule (thickenedOrientation Surface.torusOrientation) ℂ A ≃ₗ[ℂ] V),
        ¬ SkeinModule.IsUnionAlgebra e := by
  obtain ⟨A, L₁, L₂, -, -, hne⟩ := AlgebraSanity.exists_mul_mk_mk_torus_ne_swap
  exact ⟨A, fun V _ _ e => not_isUnionAlgebra_of_mul_ne hne e⟩

/-- **The algebra of the sources in `ℝ³`.**  Over the complex numbers and at `A = -1` there is
one and only one isomorphism of the skein module of `ℝ³` onto `ℂ` which makes it an algebra
under disjoint union; every bilinear product on this skein module for which the classes of two
disjoint links multiply to the class of their union is carried by it to the product of `ℂ`. -/
theorem exists_isUnionAlgebra_complex_neg_one :
    ∃ e : SkeinModule (Manifold.Orientation.euclidean 3) ℂ (-1) ≃ₗ[ℂ] ℂ,
      SkeinModule.IsUnionAlgebra e ∧ (∀ e', SkeinModule.IsUnionAlgebra e' → e' = e) ∧
      ∀ μ : SkeinModule (Manifold.Orientation.euclidean 3) ℂ (-1) →ₗ[ℂ]
          SkeinModule (Manifold.Orientation.euclidean 3) ℂ (-1) →ₗ[ℂ]
            SkeinModule (Manifold.Orientation.euclidean 3) ℂ (-1),
        (∀ L L' L'' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
          Disjoint (L : Set (EuclideanSpace ℝ (Fin 3))) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
          (L'' : Set (EuclideanSpace ℝ (Fin 3))) = (L : Set _) ∪ (L' : Set _) →
          μ (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) L)
              (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) L') =
            SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) L'') →
        ∀ x y, e (μ x y) = e x * e y := by
  obtain ⟨e, he, huniq, -⟩ := exists_isUnionAlgebra_euclidean (R := ℂ) (A := -1) (by norm_num)
  refine ⟨e, he, huniq, fun μ hμ x y => ?_⟩
  have h0 : e (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅) = 1 := he.1
  have key : ∀ z, z = e z • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅ := fun z =>
    e.injective (by rw [map_smul, h0, smul_eq_mul, mul_one])
  have h00 : μ (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅)
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅) =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅ :=
    hμ ∅ ∅ ∅ (by simp) (by simp)
  conv_lhs => rw [key x, key y]
  simp only [map_smul, LinearMap.smul_apply, h00, h0, smul_eq_mul, mul_one]
  exact mul_comm _ _

end Parameter

end Skein.UnionAlgebraSanity
