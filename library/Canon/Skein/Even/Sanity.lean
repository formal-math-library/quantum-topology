/-
Tests for `Skein.evenSubmodule`.
-/
import Canon.Skein.Even
import Canon.Surface.Even.Sanity
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CircleClass
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.PuncturedPlaneScalar
import Canon.Lemmas.Skein.TorusEvenProduct
import Canon.Lemmas.Skein.TorusEvenSign
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.LevelLink

/-!
# Tests for the even skein subspace

The unit and the scalars are even skeins, and every even skein is a combination of simple
diagrams.  Three surfaces: on the plane, where every simple closed curve bounds a disc, the even
skeins are the scalars; on the punctured plane every simple diagram is even, so the even skeins
are all the combinations of simple diagrams, and the class of the unit circle is an even skein
which is not a scalar when `A + A⁻¹ = 1` and `2 ≠ 0`; on the torus the framed link standing
over two parallel meridians is an even skein, while the class of the longitude, a simple
diagram, is not an even skein: when `A + A⁻¹ = 1` and `2 ≠ 0`, and over Laurent polynomials at
`A = T`.  Also on the torus, a product of two even skeins is computed and is an even skein, as
the source's Proposition 3.3 (a) says of all products: the class of two parallel meridians
times the class of two parallel longitudes, which cross them four times, is a combination of
the classes of five even diagrams, and at the parameter `-A` the same product has the same
coefficients on the same diagrams, as Proposition 3.3 (b) says of all products of even diagrams.
The circle is a manifold of dimension one, where the definition is a default: there the circle
is a simple diagram of itself whose class is not an even skein.
-/

namespace Skein.EvenSanity

open scoped Manifold ContDiff

open Set Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-! ### Membership -/

/-- The class of an even diagram is an even skein. -/
theorem curveClass_mem_evenSubmodule [T2Space F] {α : Set F} (h : IsEvenDiagram α) :
    curveClass o R A α ∈ evenSubmodule o R A :=
  Submodule.subset_span ⟨α, h, rfl⟩

/-- The class of the empty diagram is the unit of the skein algebra. -/
theorem curveClass_empty [T2Space F] : curveClass o R A (∅ : Set F) = 1 := by
  rw [curveClass_of_forall_isInteriorPoint o R A (C := (∅ : Set F)) (fun _ h => h.elim),
    empty_prod, FramedLink.ofSet_empty]
  rfl

/-- The unit of the skein algebra, the class of the empty diagram, is an even skein. -/
theorem one_mem_evenSubmodule [T2Space F] : (1 : SkeinAlgebra o R A) ∈ evenSubmodule o R A := by
  have h := curveClass_mem_evenSubmodule o R A (EvenSanity.isEvenDiagram_empty (X := F))
  rwa [curveClass_empty] at h

/-- The scalars are even skeins. -/
theorem algebraMap_mem_evenSubmodule [T2Space F] (r : R) :
    algebraMap R (SkeinAlgebra o R A) r ∈ evenSubmodule o R A := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_evenSubmodule o R A)

/-- The even skein subspace is the least submodule containing the classes of the even
diagrams. -/
theorem evenSubmodule_le_iff [T2Space F] (N : Submodule R (SkeinAlgebra o R A)) :
    evenSubmodule o R A ≤ N ↔ ∀ α : Set F, IsEvenDiagram α → curveClass o R A α ∈ N := by
  unfold evenSubmodule
  rw [Submodule.span_le]
  constructor
  · intro h α hα
    exact h ⟨α, hα, rfl⟩
  · rintro h _ ⟨α, hα, rfl⟩
    exact h α hα

/-- Every even skein is a linear combination of classes of simple diagrams. -/
theorem evenSubmodule_le_span_isMulticurve [T2Space F] :
    evenSubmodule o R A ≤ Submodule.span R (curveClass o R A '' {α | IsMulticurve α}) :=
  Submodule.span_mono (image_mono fun _ h => h.1)

/-- On a surface without boundary, the even skeins are the linear combinations of the classes
of the framed links standing vertically over the even diagrams: a diagram over which no framed
link stands adds nothing. -/
theorem evenSubmodule_eq_span_mk [T2Space F] [BoundarylessManifold I F] :
    evenSubmodule o R A = Submodule.span R (SkeinModule.mk (thickenedOrientation o) R A ''
      {L | ∃ α : Set F, IsEvenDiagram α ∧ (L : Set (F × ℝ)) = α ×ˢ Icc (-1 : ℝ) 1}) := by
  apply le_antisymm
  · rw [evenSubmodule_le_iff]
    intro α hα
    rw [curveClass_of_boundaryless]
    by_cases h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ),
        IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧ α ×ˢ Icc (-1 : ℝ) 1 = bandSet b
    · exact Submodule.subset_span ⟨_, ⟨α, hα, FramedLink.coe_ofSet h⟩, rfl⟩
    · refine Submodule.subset_span ⟨∅, ⟨∅, EvenSanity.isEvenDiagram_empty, ?_⟩, ?_⟩
      · rw [empty_prod]
        rfl
      · unfold FramedLink.ofSet
        rw [dif_neg h]
  · rw [Submodule.span_le]
    rintro _ ⟨L, ⟨α, hα, hL⟩, rfl⟩
    rw [← curveClass_eq_mk_of_coe_eq o R A hL]
    exact curveClass_mem_evenSubmodule o R A hα

/-! ### Values -/

/-- On a surface all of whose simple diagrams are even, the even skeins are all the linear
combinations of simple diagrams. -/
theorem evenSubmodule_eq_span_of_forall [T2Space F]
    (h : ∀ α : Set F, IsMulticurve α → IsEvenDiagram α) :
    evenSubmodule o R A = Submodule.span R (curveClass o R A '' {α | IsMulticurve α}) := by
  have : {α : Set F | IsEvenDiagram α} = {α | IsMulticurve α} :=
    Set.ext fun α => ⟨fun hα => hα.1, h α⟩
  unfold evenSubmodule
  rw [this]

/-- On the punctured plane, an open annulus, the even skeins are all the linear combinations of
simple diagrams: every simple diagram can be pushed off every simple closed curve. -/
theorem evenSubmodule_puncturedPlane
    (o : Manifold.Orientation 𝓘(ℝ, ℂ)
      (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) :
    evenSubmodule o R A = Submodule.span R (curveClass o R A '' {α | IsMulticurve α}) := by
  refine evenSubmodule_eq_span_of_forall o R A fun α hα => ?_
  let e : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) ≃ₜ {z : ℂ // z ≠ 0} :=
    Homeomorph.subtype (Homeomorph.refl ℂ) fun _ => Iff.rfl
  have h := EvenSanity.isEvenDiagram_image_homeomorph e.symm
    (EvenSanity.isEvenDiagram_punctured_plane_of_isMulticurve (hα.image_homeomorph e))
  have key : e.symm '' (e '' α) = α := by
    rw [← image_comp]
    simp
  rwa [key] at h

/-- On the punctured plane the class of the unit circle is an even skein which is not a scalar,
when `A + A⁻¹ = 1` and `2 ≠ 0`. -/
theorem curveClass_puncturedPlane_unitCircle
    (o : Manifold.Orientation 𝓘(ℝ, ℂ)
      (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ))
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass o R A
        {z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) | ‖(z : ℂ)‖ = 1} ∈
          evenSubmodule o R A ∧
      curveClass o R A
        {z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) | ‖(z : ℂ)‖ = 1} ∉
          Submodule.span R {(1 : SkeinAlgebra o R A)} := by
  refine ⟨curveClass_mem_evenSubmodule o R A ?_,
    Surface.PuncturedPlane.curveClass_unitCircle_notMem_span_one A o hA h2⟩
  let e : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) ≃ₜ {z : ℂ // z ≠ 0} :=
    Homeomorph.subtype (Homeomorph.refl ℂ) fun _ => Iff.rfl
  have h := EvenSanity.isEvenDiagram_image_homeomorph e.symm
    EvenSanity.isEvenDiagram_punctured_plane_unit_circle
  have key : e.symm '' {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} =
      {z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) | ‖(z : ℂ)‖ = 1} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨e z, hz, e.symm_apply_apply z⟩
  rwa [key] at h

/-- On the punctured plane the even skeins are more than the scalars, when `A + A⁻¹ = 1` and
`2 ≠ 0`. -/
theorem evenSubmodule_puncturedPlane_ne_span_one
    (o : Manifold.Orientation 𝓘(ℝ, ℂ)
      (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ))
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    evenSubmodule o R A ≠ Submodule.span R {(1 : SkeinAlgebra o R A)} := fun h =>
  (curveClass_puncturedPlane_unitCircle R A o hA h2).2
    (h ▸ (curveClass_puncturedPlane_unitCircle R A o hA h2).1)

/-- The plane has no simple diagram but the empty one, every simple closed curve of the plane
bounding a disc; so the even skeins of the plane are the scalars. -/
theorem evenSubmodule_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    evenSubmodule o R A = Submodule.span R {(1 : SkeinAlgebra o R A)} := by
  have : {α : Set ℂ | IsEvenDiagram α} = {∅} := by
    ext α
    constructor
    · intro h
      exact isMulticurve_complex_iff.1 h.1
    · rintro rfl
      exact EvenSanity.isEvenDiagram_empty
  unfold evenSubmodule
  rw [this, image_singleton, curveClass_empty]

/-- On the torus the framed link standing vertically over two parallel meridians is an even
skein: the two meridians form an even diagram, which meets the longitude twice. -/
theorem exists_mk_mem_evenSubmodule_torus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) =
        {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ×ˢ Icc (-1 : ℝ) 1 ∧
      SkeinModule.mk (thickenedOrientation o) R A L ∈ evenSubmodule o R A := by
  have hne : (1 : Circle) ≠ -1 := (Circle.neg_ne_self 1).symm
  obtain ⟨L, hL⟩ := exists_framedLink_carrier_prod_Icc
    (LevelLink.levelLink (𝓡 1) ![(1 : Circle), -1] (LevelLink.injective_pair hne))
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (a := -1) (b := 1) (by norm_num)
  have hset : {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} =
      (LevelLink.levelLink (𝓡 1) ![(1 : Circle), -1] (LevelLink.injective_pair hne)).carrier := by
    rw [LevelLink.carrier_levelLink_two (𝓡 1) hne]
    rfl
  rw [← hset] at hL
  refine ⟨L, hL, ?_⟩
  rw [← curveClass_eq_mk_of_coe_eq o R A hL]
  exact curveClass_mem_evenSubmodule o R A EvenSanity.isEvenDiagram_torus_two_meridians.1

/-- The class of a simple diagram of a surface need not be an even skein: on the torus the
longitude `{1} × Circle` is a simple diagram, and when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients its class is not an even skein. -/
theorem curveClass_torus_longitude_notMem_evenSubmodule
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    IsMulticurve {p : Circle × Circle | p.1 = 1} ∧
      curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1} ∉
        evenSubmodule Surface.torusOrientation R A :=
  ⟨isMulticurve_torus_longitude, TorusEven.curveClass_longitude_notMem_evenSubmodule A hA h2⟩

/-- Over Laurent polynomials with integer coefficients, at `A = T`, the class of the longitude
of the torus is not an even skein: the even skeins of the torus form a proper subspace of the
skein algebra. -/
theorem evenSubmodule_torus_ne_top (A : (LaurentPolynomial ℤ)ˣ)
    (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    curveClass Surface.torusOrientation (LaurentPolynomial ℤ) A
        {p : Circle × Circle | p.1 = 1} ∉
          evenSubmodule Surface.torusOrientation (LaurentPolynomial ℤ) A ∧
      evenSubmodule Surface.torusOrientation (LaurentPolynomial ℤ) A ≠ ⊤ := by
  have h := TorusEven.curveClass_longitude_notMem_evenSubmodule_laurent A hA
  exact ⟨h, fun htop => h (htop ▸ Submodule.mem_top)⟩

/-- An instance of the source's Proposition 3.3 (a), by which the product of two even skeins is
an even skein, with its value.  On the torus the two meridians `Circle × {±1}` and the two
longitudes `{±1} × Circle` are even diagrams that cross four times; the product of their classes
is `A⁴ [two diagonals] + A⁻⁴ [two antidiagonals] + 2 [two meridians] + 2 [two longitudes]
- (2 A⁴ + 2 A⁻⁴ + 4)`, where the diagonals `{(z, ±z)}` and the antidiagonals `{(z, ±z⁻¹)}` are
even diagrams as well; so the product is an even skein. -/
theorem curveClass_torus_two_meridians_mul_two_longitudes_mem_evenSubmodule :
    (IsEvenDiagram {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∧
      IsEvenDiagram {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} ∧
      IsEvenDiagram {p : Circle × Circle | p.2 = p.1 ∨ p.2 = -p.1} ∧
      IsEvenDiagram {p : Circle × Circle | p.2 = p.1⁻¹ ∨ p.2 = -p.1⁻¹}) ∧
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} *
        curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} =
      ((A : R) ^ 4) •
          curveClass Surface.torusOrientation R A
            {p : Circle × Circle | p.2 = p.1 ∨ p.2 = -p.1} +
        (((A⁻¹ : Rˣ) : R) ^ 4) •
          curveClass Surface.torusOrientation R A
            {p : Circle × Circle | p.2 = p.1⁻¹ ∨ p.2 = -p.1⁻¹} +
        (2 : R) • curveClass Surface.torusOrientation R A
          {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} +
        (2 : R) • curveClass Surface.torusOrientation R A
          {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} -
        (2 * (A : R) ^ 4 + 2 * ((A⁻¹ : Rˣ) : R) ^ 4 + 4) •
          (1 : SkeinAlgebra Surface.torusOrientation R A) ∧
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} *
        curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} ∈
      evenSubmodule Surface.torusOrientation R A := by
  have hm := EvenSanity.isEvenDiagram_torus_two_meridians.1
  have hl := EvenSanity.isEvenDiagram_torus_two_longitudes.1
  have hd := EvenSanity.isEvenDiagram_torus_two_diagonals.1
  have hd' := EvenSanity.isEvenDiagram_torus_two_antidiagonals.1
  have h := curveClass_two_meridians_mul_two_longitudes R A
  refine ⟨⟨hm, hl, hd, hd'⟩, h, ?_⟩
  rw [h]
  exact sub_mem
    (add_mem
      (add_mem
        (add_mem (Submodule.smul_mem _ _ (curveClass_mem_evenSubmodule _ R A hd))
          (Submodule.smul_mem _ _ (curveClass_mem_evenSubmodule _ R A hd')))
        (Submodule.smul_mem _ _ (curveClass_mem_evenSubmodule _ R A hm)))
      (Submodule.smul_mem _ _ (curveClass_mem_evenSubmodule _ R A hl)))
    (Submodule.smul_mem _ _ (one_mem_evenSubmodule _ R A))

/-- An instance of the source's Proposition 3.3 (b), by which the classes of the even diagrams
multiply in the same way at `A` and at `-A`: at the parameter `-A` the product of the classes of
the two meridians and of the two longitudes of the torus is the combination of the classes of
the same five even diagrams with the same coefficients `A⁴`, `A⁻⁴`, `2`, `2` and
`-(2 A⁴ + 2 A⁻⁴ + 4)` as at `A`, and it is an even skein at `-A`. -/
theorem curveClass_torus_two_meridians_mul_two_longitudes_neg_mem_evenSubmodule :
    curveClass Surface.torusOrientation R (-A) {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} *
        curveClass Surface.torusOrientation R (-A)
          {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} =
      ((A : R) ^ 4) •
          curveClass Surface.torusOrientation R (-A)
            {p : Circle × Circle | p.2 = p.1 ∨ p.2 = -p.1} +
        (((A⁻¹ : Rˣ) : R) ^ 4) •
          curveClass Surface.torusOrientation R (-A)
            {p : Circle × Circle | p.2 = p.1⁻¹ ∨ p.2 = -p.1⁻¹} +
        (2 : R) • curveClass Surface.torusOrientation R (-A)
          {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} +
        (2 : R) • curveClass Surface.torusOrientation R (-A)
          {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} -
        (2 * (A : R) ^ 4 + 2 * ((A⁻¹ : Rˣ) : R) ^ 4 + 4) •
          (1 : SkeinAlgebra Surface.torusOrientation R (-A)) ∧
    curveClass Surface.torusOrientation R (-A) {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} *
        curveClass Surface.torusOrientation R (-A)
          {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} ∈
      evenSubmodule Surface.torusOrientation R (-A) := by
  obtain ⟨-, h, hmem⟩ := curveClass_torus_two_meridians_mul_two_longitudes_mem_evenSubmodule R (-A)
  refine ⟨?_, hmem⟩
  have e1 : ((-A : Rˣ) : R) ^ 4 = (A : R) ^ 4 := by
    rw [Units.val_neg]
    ring
  have e2 : (((-A)⁻¹ : Rˣ) : R) ^ 4 = ((A⁻¹ : Rˣ) : R) ^ 4 := by
    rw [inv_neg, Units.val_neg]
    ring
  rw [e1, e2] at h
  exact h

/-- The circle, a manifold of dimension one, is a simple diagram of itself, but not an even
one: it meets itself infinitely often.  So the even skeins of the circle are the scalars. -/
theorem evenSubmodule_circle (o : Manifold.Orientation (𝓡 1) Circle) :
    evenSubmodule o R A = Submodule.span R {(1 : SkeinAlgebra o R A)} := by
  have : {α : Set Circle | IsEvenDiagram α} = {∅} := by
    ext α
    exact EvenSanity.isEvenDiagram_circle_iff α
  unfold evenSubmodule
  rw [this, image_singleton, curveClass_empty]

/-- The class of a simple diagram need not be an even skein: over a nontrivial ring the class of
the circle, a simple diagram of the circle, is not an even skein of the circle. -/
theorem curveClass_circle_notMem_evenSubmodule [Nontrivial R]
    (o : Manifold.Orientation (𝓡 1) Circle) :
    IsMulticurve (univ : Set Circle) ∧
      curveClass o R A (univ : Set Circle) ∉ evenSubmodule o R A := by
  refine ⟨EvenSanity.isMulticurve_circle_univ, ?_⟩
  rw [evenSubmodule_circle]
  exact curveClass_circle_notMem_span_one R A o

/-- When `A ^ 4 = -1` over a nontrivial ring, the even skein subspace is not zero. -/
theorem evenSubmodule_ne_bot [T2Space F] [Nontrivial R] (hA : (A : R) ^ 4 = -1) :
    evenSubmodule o R A ≠ ⊥ := by
  intro h
  have h1 := one_mem_evenSubmodule o R A
  rw [h, Submodule.mem_bot] at h1
  exact SkeinModule.mk_empty_ne_zero (thickenedOrientation o) R A hA h1

end Skein.EvenSanity
