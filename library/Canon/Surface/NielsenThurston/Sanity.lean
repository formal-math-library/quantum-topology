/-
Tests for the Nielsen–Thurston types of mapping classes: periodic, reducible and pseudo-Anosov.
-/
import Canon.Surface.NielsenThurston
import Canon.Lemmas.Surface.NielsenThurston
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.Disc
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.PeripheralLoop
import Canon.Lemmas.Surface.ThreePointPlane.Twist
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Manifold.Models.ClosedBallTwist
import Mathlib.Analysis.Complex.Isometry

/-!
# Tests for pseudo-Anosov mapping classes

* General properties: the identity and the classes of finite order are periodic, hence not
  pseudo-Anosov; the type of a class is read on any representative; on a manifold without
  boundary a class is periodic exactly when a positive power of it is trivial; the types are
  invariant under conjugation and inversion; a class with a pseudo-Anosov power is
  pseudo-Anosov.
* The regime: a pseudo-Anosov class lives on a surface of finite type with finitely many marked
  points, all off the boundary; with infinitely many marked points no class is pseudo-Anosov,
  for instance the class of the cat map of the torus with every point marked, which is neither
  reducible nor periodic; nor is any class pseudo-Anosov when a boundary point is marked.
* Systems of essential curves: the meridian of the torus, two parallel meridians; the empty
  set, the unit circle around the marked point of the plane, and every subset of the plane
  without marked points are not such systems.
* The plane: no mapping class is reducible, and the identity is not pseudo-Anosov.
* Marked points: with the integers marked, the translation by `1` of the plane is not periodic,
  since isotopies must preserve the marked points; without marked points it is.
* Boundary: the twist of the annulus `Circle × [0, 1]` by one full turn is periodic, since
  isotopies may rotate the boundary, although its class has infinite order; it is not
  pseudo-Anosov.  It maps the core circle onto itself, but the core is parallel to the boundary
  and is not a system of essential curves.  With `n` marked points on the middle circle, the
  spin of the middle band by one `n`-th of a turn, which permutes the marked points as the braid
  `σ₁ ⋯ σₙ₋₁` does, is periodic of infinite order: its `n`-th power is a product of boundary
  twists.  With a point marked on each boundary circle the twist by one full turn is no longer
  periodic, since isotopies must fix the marked points; it is not pseudo-Anosov, the marked
  points being on the boundary.
* The disc with finitely many marked points off the boundary circle, the setting of braids: a
  class is pseudo-Anosov exactly when it is neither reducible nor periodic; with a marked point
  on the boundary circle no class is.  With `n` marked points evenly spaced on a circle, the
  twist whose inner part is the rotation by one `n`-th of a turn, the picture of the braid
  `σ₁ ⋯ σₙ₋₁`, is periodic: its `n`-th power is the full twist along the boundary.  With the
  centre marked as well, the class of that twist is periodic of infinite order.
  With the three marked points `0`, `(1 / 2, 0)` and `(9 / 10, 0)`, the full twist along the
  circle of radius `7 / 10`, which surrounds the first two, is reducible by that circle and is
  not periodic.
* The plane with the four marked points `±1`, `±3`: a diffeomorphism that exchanges two disjoint
  essential curves has a reducible class, though no representative of the class maps a single
  essential curve onto itself.
* The torus: a diffeomorphism that preserves the meridian, or the union of two parallel
  meridians, has a reducible class, for instance the identity; the quarter turn preserves a
  small circle, which is contractible, and the union of the meridian and the longitude, which
  meet, and neither is a system of essential curves; the class of Arnold's cat map is
  pseudo-Anosov; the class of a Dehn twist is reducible and not periodic; for a matrix `A` of
  `SL(2, ℤ)` the class of its linear diffeomorphism is periodic exactly when `A` has finite order,
  reducible exactly when `|tr A| = 2`, and pseudo-Anosov exactly when `|tr A| > 2`.
* The torus with the point `(1, 1)` marked: the class of the Dehn twist is reducible, by a
  meridian off the marked point, and not periodic; the small circle about the marked point,
  which the quarter turn preserves, is peripheral and is not a system of essential curves.
-/

namespace Surface.NielsenThurstonSanity

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- The identity mapping class is periodic, hence not pseudo-Anosov. -/
theorem isPeriodic_one :
    Mod.IsPeriodic (1 : Mod o P) ∧ ¬ Mod.IsPseudoAnosov (1 : Mod o P) :=
  ⟨Mod.isPeriodic_one, Mod.not_isPseudoAnosov_one⟩

/-- The type of the class of `f` is read on `f` itself: the class is pseudo-Anosov exactly when
the manifold is a surface of finite type with finitely many marked points, all off the boundary,
no diffeomorphism isotopic to `f` maps a system of essential curves onto itself, and no positive
power of `f` is isotopic to the identity, even when the boundary is free to move. -/
theorem isPseudoAnosov_mk_iff (f : diffeoGroup o P) :
    Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o P) ↔
      (∃ g n p : ℕ, IsOfType S g n p) ∧ P.Finite ∧ P ⊆ I.interior S ∧
      (∀ g : diffeoGroup o P, SmoothIsotopicThrough I (diffeoGroup o P) (g : S ≃ₜ S) f →
        ∀ C : Set S, IsEssentialCurveSystem I P C → (g : S ≃ₜ S) '' C ≠ C) ∧
      ∀ k : ℕ, k ≠ 0 →
        ¬ SmoothIsotopicThrough I (orientationPreserving o ⊓ Homeomorph.preserving P)
          ((f : S ≃ₜ S) ^ k) 1 := by
  constructor
  · intro h
    refine ⟨h.isOfType, h.finite, h.subset_interior, fun g hg C hC hgC => h.not_isReducible
      ⟨g, Mod.mk_eq_mk_iff.2 hg, C, hC, hgC⟩, fun k hk hiso => h.not_isPeriodic ?_⟩
    rw [Mod.isPeriodic_mk_iff]
    exact ⟨k, hk, hiso⟩
  · rintro ⟨hS, hP, hPi, h1, h2⟩
    refine ⟨hS, hP, hPi, ?_, ?_⟩
    · rintro ⟨g, hg, C, hC, hgC⟩
      exact h1 g (Mod.mk_eq_mk_iff.1 hg) C hC hgC
    · rw [Mod.isPeriodic_mk_iff]
      rintro ⟨k, hk, hiso⟩
      exact h2 k hk hiso

/-- Periodicity does not depend on the representative: the class of `f` is periodic exactly when
a positive power of `f` itself is isotopic to the identity, the boundary being free to move. -/
theorem isPeriodic_mk_iff (f : diffeoGroup o P) :
    Mod.IsPeriodic (QuotientGroup.mk f : Mod o P) ↔ ∃ k : ℕ, k ≠ 0 ∧
      SmoothIsotopicThrough I (orientationPreserving o ⊓ Homeomorph.preserving P)
        ((f : S ≃ₜ S) ^ k) 1 :=
  Mod.isPeriodic_mk_iff f

/-- A mapping class of finite order is periodic. -/
theorem isPeriodic_of_isOfFinOrder (φ : Mod o P) (h : IsOfFinOrder φ) : Mod.IsPeriodic φ :=
  Mod.isPeriodic_of_isOfFinOrder h

/-- On a manifold without boundary a mapping class is periodic exactly when some positive power
of it is the identity class, which is the definition of Birman and Brendle for closed
surfaces. -/
theorem isPeriodic_iff_exists_pow_eq_one [BoundarylessManifold I S] (φ : Mod o P) :
    Mod.IsPeriodic φ ↔ ∃ k : ℕ, 0 < k ∧ φ ^ k = 1 := by
  rw [Mod.isPeriodic_iff_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]

/-- On a surface of finite type without boundary, with finitely many marked points, a mapping
class is pseudo-Anosov exactly when it is not reducible and no positive power of it is the
identity class. -/
theorem isPseudoAnosov_iff_of_boundaryless [BoundarylessManifold I S]
    (hS : ∃ g n p : ℕ, IsOfType S g n p) (hP : P.Finite) (φ : Mod o P) :
    Mod.IsPseudoAnosov φ ↔ ¬ Mod.IsReducible φ ∧ ∀ k : ℕ, 0 < k → φ ^ k ≠ 1 := by
  constructor
  · intro h
    refine ⟨h.not_isReducible, fun k hk hφ => h.not_isPeriodic ?_⟩
    rw [isPeriodic_iff_exists_pow_eq_one]
    exact ⟨k, hk, hφ⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hS, hP, (I.interior_eq_univ (M := S)).symm ▸ subset_univ P, h1, fun h => ?_⟩
    rw [isPeriodic_iff_exists_pow_eq_one] at h
    obtain ⟨k, hk, hφ⟩ := h
    exact h2 k hk hφ

/-- Pseudo-Anosov classes only exist on surfaces of finite type with finitely many marked
points off the boundary: the manifold of a pseudo-Anosov class is a connected orientable surface
of some genus with finitely many boundary circles and punctures, and its marked points are
finite in number and lie in the interior. -/
theorem isOfType_and_finite_of_isPseudoAnosov (φ : Mod o P) (h : Mod.IsPseudoAnosov φ) :
    (∃ g n p : ℕ, IsOfType S g n p) ∧ P.Finite ∧ P ⊆ I.interior S :=
  ⟨h.isOfType, h.finite, h.subset_interior⟩

/-- With infinitely many marked points no mapping class is pseudo-Anosov. -/
theorem not_isPseudoAnosov_of_infinite (hP : P.Infinite) (φ : Mod o P) :
    ¬ Mod.IsPseudoAnosov φ :=
  Mod.not_isPseudoAnosov_of_infinite hP φ

/-- With a marked point on the boundary no mapping class is pseudo-Anosov: the marked points of
a pseudo-Anosov class are punctures of the interior. -/
theorem not_isPseudoAnosov_of_mem_boundary (x : S) (hx : x ∈ P) (hb : x ∈ I.boundary S)
    (φ : Mod o P) : ¬ Mod.IsPseudoAnosov φ := by
  intro h
  rw [← I.compl_interior] at hb
  exact hb (h.subset_interior hx)

/-- A pseudo-Anosov class is neither reducible nor periodic. -/
theorem not_isReducible_and_not_isPeriodic_of_isPseudoAnosov (φ : Mod o P)
    (h : Mod.IsPseudoAnosov φ) : ¬ Mod.IsReducible φ ∧ ¬ Mod.IsPeriodic φ :=
  ⟨h.not_isReducible, h.not_isPeriodic⟩

/-- A pseudo-Anosov mapping class has infinite order. -/
theorem not_isOfFinOrder_of_isPseudoAnosov (φ : Mod o P) (h : Mod.IsPseudoAnosov φ) :
    ¬ IsOfFinOrder φ :=
  h.not_isOfFinOrder

/-- A conjugate of a mapping class is pseudo-Anosov exactly when the class is. -/
theorem isPseudoAnosov_conj_iff (φ ψ : Mod o P) :
    Mod.IsPseudoAnosov (ψ * φ * ψ⁻¹) ↔ Mod.IsPseudoAnosov φ :=
  Mod.isPseudoAnosov_conj_iff φ ψ

/-- The inverse of a mapping class is pseudo-Anosov exactly when the class is. -/
theorem isPseudoAnosov_inv_iff (φ : Mod o P) :
    Mod.IsPseudoAnosov φ⁻¹ ↔ Mod.IsPseudoAnosov φ :=
  Mod.isPseudoAnosov_inv_iff φ

/-- A mapping class with a pseudo-Anosov power is pseudo-Anosov. -/
theorem isPseudoAnosov_of_pow (φ : Mod o P) (m : ℕ) (h : Mod.IsPseudoAnosov (φ ^ m)) :
    Mod.IsPseudoAnosov φ :=
  h.of_pow

/-- Reducible classes are stable under conjugation and under powers. -/
theorem isReducible_conj_and_pow (φ ψ : Mod o P) (m : ℕ) (h : Mod.IsReducible φ) :
    Mod.IsReducible (ψ * φ * ψ⁻¹) ∧ Mod.IsReducible (φ ^ m) :=
  ⟨h.conj ψ, h.pow m⟩

/-- Periodic classes are stable under conjugation and under powers. -/
theorem isPeriodic_conj_and_pow (φ ψ : Mod o P) (m : ℕ) (h : Mod.IsPeriodic φ) :
    Mod.IsPeriodic (ψ * φ * ψ⁻¹) ∧ Mod.IsPeriodic (φ ^ m) :=
  ⟨h.conj ψ, h.pow m⟩

/-- The class of `f` is reducible exactly when some diffeomorphism isotopic to `f`, through
diffeomorphisms fixing the boundary and preserving the marked points, maps a system of essential
curves onto itself: `f` preserves the system up to isotopy. -/
theorem isReducible_mk_iff (f : diffeoGroup o P) :
    Mod.IsReducible (QuotientGroup.mk f : Mod o P) ↔ ∃ g : diffeoGroup o P,
      SmoothIsotopicThrough I (diffeoGroup o P) (g : S ≃ₜ S) f ∧
        ∃ C : Set S, IsEssentialCurveSystem I P C ∧ (g : S ≃ₜ S) '' C = C := by
  constructor
  · rintro ⟨g, hg, C, hC, hgC⟩
    exact ⟨g, Mod.mk_eq_mk_iff.1 hg, C, hC, hgC⟩
  · rintro ⟨g, hg, C, hC, hgC⟩
    exact ⟨g, Mod.mk_eq_mk_iff.2 hg, C, hC, hgC⟩

end General

section CurveSystems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {P : Set S}

/-- The empty set is not a system of essential curves. -/
theorem not_isEssentialCurveSystem_empty : ¬ IsEssentialCurveSystem I P (∅ : Set S) :=
  Surface.not_isEssentialCurveSystem_empty

/-- A system of essential curves avoids the boundary and the marked points. -/
theorem subset_of_isEssentialCurveSystem (C : Set S) (h : IsEssentialCurveSystem I P C) :
    C ⊆ I.interior S \ P :=
  h.subset

/-- The meridian `Circle × {1}` of the torus is a system of essential curves. -/
theorem isEssentialCurveSystem_torus_meridian :
    IsEssentialCurveSystem ((𝓡 1).prod (𝓡 1)) (∅ : Set (Circle × Circle))
      {x : Circle × Circle | x.2 = 1} :=
  isEssentialCurveSystem_of_essential (EssentialCurve.torus_subset_interior_diff_empty _)
    (EssentialCurve.torus_essential (CurveSystem.isSimpleClosedCurve_torus_snd_eq 1)
      (CurveSystem.not_isContractibleCurve_torus_snd_eq 1))

/-- Two parallel meridians of the torus form a system of essential curves. -/
theorem isEssentialCurveSystem_torus_two_meridians :
    IsEssentialCurveSystem ((𝓡 1).prod (𝓡 1)) (∅ : Set (Circle × Circle))
      ({x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.2 = -1}) := by
  have h := isEssentialCurveSystem_iUnion (I := (𝓡 1).prod (𝓡 1))
    (P := (∅ : Set (Circle × Circle))) (n := 2) two_ne_zero
    (fun i : Fin 2 => {x : Circle × Circle | x.2 = if i = 0 then 1 else -1})
    (fun i => EssentialCurve.torus_essential (CurveSystem.isSimpleClosedCurve_torus_snd_eq _)
      (CurveSystem.not_isContractibleCurve_torus_snd_eq _))
    (fun i => EssentialCurve.torus_subset_interior_diff_empty _) ?_
  · have e : (⋃ i : Fin 2, {x : Circle × Circle | x.2 = if i = 0 then 1 else -1}) =
        {x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.2 = -1} := by
      ext x
      simp [Fin.exists_fin_two]
    rwa [e] at h
  · intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have hx1 : x.2 = if i = 0 then 1 else -1 := hx
    have hx2 : x.2 = if j = 0 then 1 else -1 := hx'
    fin_cases i <;> fin_cases j <;> simp at hij hx1 hx2
    · exact Circle.neg_ne_self 1 (hx2.symm.trans hx1)
    · exact Circle.neg_ne_self 1 (hx1.symm.trans hx2)

/-- In the plane with the origin marked, the unit circle is not a system of essential curves: it
is peripheral, bounding a disc with one marked point. -/
theorem not_isEssentialCurveSystem_puncturedPlane_unit_circle :
    ¬ IsEssentialCurveSystem 𝓘(ℝ, ℂ) ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) := by
  intro h
  have h1 := (h.essential_of_isSimpleClosedCurve
    ⟨_, Circle.isEmbedding_coe, Circle.range_coe⟩).2
  apply h1
  have e : (Subtype.val ⁻¹' Metric.sphere (0 : ℂ) 1 :
      Set ↥(𝓘(ℝ, ℂ).interior ℂ \ ({0} : Set ℂ))) =
      {z : ↥(𝓘(ℝ, ℂ).interior ℂ \ ({0} : Set ℂ)) | ‖(z : ℂ)‖ = 1} := by
    ext z
    simp
  rw [e]
  exact EssentialCurve.isPeripheralLoop_unit_circle EssentialCurve.plane_interior_diff_zero

/-- The plane without marked points has no system of essential curves: all its simple closed
curves are contractible. -/
theorem not_isEssentialCurveSystem_plane (C : Set ℂ) :
    ¬ IsEssentialCurveSystem 𝓘(ℝ, ℂ) (∅ : Set ℂ) C := by
  rintro ⟨n, c, hc, -, rfl, hne⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  have := EssentialCurve.contractibleSpace_of_eq_univ EssentialCurve.plane_interior_diff_empty
  exact (hc i).2.1 (EssentialCurve.isContractibleCurve_of_contractibleSpace (hc i).1)

end CurveSystems

section Plane

/-- No mapping class of the plane is reducible. -/
theorem not_isReducible_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (φ : Mod o (∅ : Set ℂ)) :
    ¬ Mod.IsReducible φ := by
  rintro ⟨f, -, C, hC, -⟩
  exact not_isEssentialCurveSystem_plane C hC

/-- The identity class of the plane is not reducible, the plane having no essential curve; it
is not pseudo-Anosov either, being periodic. -/
theorem not_isPseudoAnosov_one_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    ¬ Mod.IsReducible (1 : Mod o (∅ : Set ℂ)) ∧ ¬ Mod.IsPseudoAnosov (1 : Mod o (∅ : Set ℂ)) :=
  ⟨not_isReducible_plane o 1, Mod.not_isPseudoAnosov_one⟩

end Plane

section Translation

/-- With the integers marked, the class of the translation by `1` of the plane is not periodic:
every non-trivial power moves the marked points, and an isotopy to the identity would have to
preserve them.  It is not pseudo-Anosov either, the marked points being infinite in number. -/
theorem not_isPeriodic_translation :
    ∃ f : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
        (range ((↑) : ℤ → ℂ)),
      (∀ z : ℂ, (f : ℂ ≃ₜ ℂ) z = z + 1) ∧
        ¬ Mod.IsPeriodic (QuotientGroup.mk f :
          Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
            (range ((↑) : ℤ → ℂ))) ∧
        ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f :
          Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
            (range ((↑) : ℤ → ℂ))) := by
  refine ⟨⟨Homeomorph.addRight 1, PlaneTranslation.addRight_mem_diffeoGroup _ 1
    PlaneTranslation.image_add_one_range_intCast⟩, fun z => rfl, ?_,
    Mod.not_isPseudoAnosov_of_infinite (infinite_range_of_injective Int.cast_injective) _⟩
  rw [Mod.isPeriodic_mk_iff]
  rintro ⟨k, hk, h⟩
  exact PlaneTranslation.not_smoothIsotopicThrough_addRight_pow inf_le_right hk h

/-- Without marked points, the class of the translation by `1` of the plane is periodic: the
translation is isotopic to the identity through translations.  So it is not pseudo-Anosov. -/
theorem isPeriodic_translation_unmarked :
    ∃ f : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
        (∅ : Set ℂ),
      (∀ z : ℂ, (f : ℂ ≃ₜ ℂ) z = z + 1) ∧
        Mod.IsPeriodic (QuotientGroup.mk f :
          Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
            (∅ : Set ℂ)) ∧
        ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f :
          Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
            (∅ : Set ℂ)) := by
  have h : Mod.IsPeriodic (QuotientGroup.mk (⟨Homeomorph.addRight 1,
      PlaneTranslation.addRight_mem_diffeoGroup _ 1 (image_empty _)⟩ :
        diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
          (∅ : Set ℂ)) : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
            (Module.finBasis ℝ ℂ).orientation) (∅ : Set ℂ)) := by
    rw [Mod.isPeriodic_mk_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [pow_one]
    exact PlaneTranslation.smoothIsotopicThrough_addRight _ 1
      (fun g hg => ⟨hg, image_empty _⟩)
  exact ⟨_, fun z => rfl, h, h.not_isPseudoAnosov⟩

end Translation

section Annulus

/-- On the closed annulus `Circle × [0, 1]` the twist by one full turn, which rotates the circle
at height `t` by the angle `2π ρ(3t - 1)` for a smooth step `ρ` from `0` to `1`, fixes both
boundary circles pointwise.  It maps the core circle at height `1 / 2` onto itself, but the
core, which is parallel to the boundary, is peripheral in the open annulus and so is not a
system of essential curves.  The class of the twist is periodic, because untwisting is an
isotopy to the identity that rotates the top circle; but it has infinite order in the mapping
class group, whose isotopies fix the boundary.  So on a surface with boundary the periodic
classes are those with a power that is a product of boundary twists, as for braids, and a class
of infinite order such as this one need not be pseudo-Anosov. -/
theorem isPeriodic_annulus_twist
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) :
    ∃ f : diffeoGroup o (∅ : Set (Circle × Icc (0 : ℝ) 1)),
      (∀ p : Circle × Icc (0 : ℝ) 1, (f : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) p =
        (p.1 * Circle.exp (2 * Real.pi * Real.smoothTransition (3 * (p.2 : ℝ) - 1)), p.2)) ∧
      (f : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) ''
          {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} =
        {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} ∧
      ¬ IsEssentialCurveSystem ((𝓡 1).prod (𝓡∂ 1)) (∅ : Set (Circle × Icc (0 : ℝ) 1))
        {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} ∧
      Mod.IsPeriodic (QuotientGroup.mk f : Mod o ∅) ∧
        ¬ IsOfFinOrder (QuotientGroup.mk f : Mod o ∅) ∧
        ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o ∅) := by
  have h : Mod.IsPeriodic (QuotientGroup.mk (⟨AnnulusTwist.twist 1,
      AnnulusTwist.twist_one_mem_diffeoGroup o⟩ : diffeoGroup o ∅) : Mod o ∅) := by
    rw [Mod.isPeriodic_mk_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [pow_one]
    exact AnnulusTwist.smoothIsotopicThrough_twist o 1
  have hf : ∀ p : Circle × Icc (0 : ℝ) 1, AnnulusTwist.twist 1 p =
      (p.1 * Circle.exp (2 * Real.pi * Real.smoothTransition (3 * (p.2 : ℝ) - 1)), p.2) := by
    intro p
    rw [AnnulusTwist.twist_apply, mul_one]
    rfl
  have hsnd : ∀ p : Circle × Icc (0 : ℝ) 1, (AnnulusTwist.twist 1 p).2 = p.2 := fun p => by
    rw [hf]
  refine ⟨_, hf, ?_, fun hC => ?_, h, AnnulusTwist.not_isOfFinOrder_mk_twist o,
    h.not_isPseudoAnosov⟩
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change ((AnnulusTwist.twist 1 p).2 : ℝ) = 1 / 2
      rw [hsnd]
      exact hp
    · intro hq
      refine ⟨(AnnulusTwist.twist 1).symm q, ?_, Homeomorph.apply_symm_apply _ q⟩
      change ((((AnnulusTwist.twist 1).symm q).2 : Icc (0 : ℝ) 1) : ℝ) = 1 / 2
      rw [← hsnd, Homeomorph.apply_symm_apply]
      exact hq
  · exact (hC.essential_of_isSimpleClosedCurve EssentialCurve.isSimpleClosedCurve_annulus_core).2
      (EssentialCurve.isPeripheralLoop_annulus_core
        EssentialCurve.annulus_mem_interior_diff_empty_iff)

/-- The analogue for the annulus of the braid `σ₁ ⋯ σₙ₋₁`, which rotates the punctures of the
disc.  Mark the `n`-th roots of unity on the middle circle of the annulus `Circle × [0, 1]` and
spin a band around that circle by one `n`-th of a turn, the angle at height `t` being
`2π / n` times `ρ(6t - 1) ρ(5 - 6t)` for a smooth step `ρ` from `0` to `1`.  The spin fixes both
boundary circles and permutes the marked points cyclically.  Its class is periodic: the `n`-th
power, the spin by a full turn, is undone by an isotopy that preserves the marked points and
rotates the boundary circles.  But that power is a product of twists along the two boundary
circles, and the class has infinite order in the mapping class group.  It is not
pseudo-Anosov. -/
theorem isPeriodic_annulus_spin (n : ℕ) (hn : n ≠ 0)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) :
    ∃ f : diffeoGroup o {p : Circle × Icc (0 : ℝ) 1 | p.1 ^ n = 1 ∧ (p.2 : ℝ) = 1 / 2},
      (∀ p : Circle × Icc (0 : ℝ) 1, (f : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) p =
        (p.1 * Circle.exp (2 * Real.pi / n * (Real.smoothTransition (6 * (p.2 : ℝ) - 1) *
          Real.smoothTransition (5 - 6 * (p.2 : ℝ)))), p.2)) ∧
      Mod.IsPeriodic (QuotientGroup.mk f :
        Mod o {p : Circle × Icc (0 : ℝ) 1 | p.1 ^ n = 1 ∧ (p.2 : ℝ) = 1 / 2}) ∧
      ¬ IsOfFinOrder (QuotientGroup.mk f :
        Mod o {p : Circle × Icc (0 : ℝ) 1 | p.1 ^ n = 1 ∧ (p.2 : ℝ) = 1 / 2}) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f :
        Mod o {p : Circle × Icc (0 : ℝ) 1 | p.1 ^ n = 1 ∧ (p.2 : ℝ) = 1 / 2}) := by
  have h : Mod.IsPeriodic (QuotientGroup.mk (⟨AnnulusSpin.spin (1 / n),
      AnnulusSpin.spin_one_div_mem_diffeoGroup o hn⟩ : diffeoGroup o (AnnulusSpin.marked n)) :
        Mod o (AnnulusSpin.marked n)) := by
    rw [Mod.isPeriodic_mk_iff]
    exact ⟨n, hn, AnnulusSpin.smoothIsotopicThrough_spin_one_div_pow o hn⟩
  refine ⟨⟨AnnulusSpin.spin (1 / n), AnnulusSpin.spin_one_div_mem_diffeoGroup o hn⟩,
    fun p => ?_, h, AnnulusSpin.not_isOfFinOrder_mk_spin o hn, h.not_isPseudoAnosov⟩
  change AnnulusSpin.spin (1 / n) p = _
  rw [AnnulusSpin.spin_apply]
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp _ = p.1 * Circle.exp _
  congr 2
  rw [AnnulusSpin.bump]
  ring

/-- Marked points on the boundary are outside the regime.  Mark the points `(1, 0)` and `(1, 1)`
of the two boundary circles of the annulus `Circle × [0, 1]`.  The twist by one full turn fixes
them, and now no positive power of it is isotopic to the identity through diffeomorphisms
preserving the marked points: such an isotopy fixes both marked points, so it cannot rotate a
boundary circle.  So the class of the twist is not periodic, although the twist is a twist along
the boundary.  It is not pseudo-Anosov, because the marked points of a pseudo-Anosov class lie
off the boundary. -/
theorem not_isPeriodic_annulus_twist_boundary_marked
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) :
    ∃ f : diffeoGroup o ({(1, ⊥), (1, ⊤)} : Set (Circle × Icc (0 : ℝ) 1)),
      (∀ p : Circle × Icc (0 : ℝ) 1, (f : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) p =
        (p.1 * Circle.exp (2 * Real.pi * Real.smoothTransition (3 * (p.2 : ℝ) - 1)), p.2)) ∧
      ¬ Mod.IsPeriodic (QuotientGroup.mk f :
        Mod o ({(1, ⊥), (1, ⊤)} : Set (Circle × Icc (0 : ℝ) 1))) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f :
        Mod o ({(1, ⊥), (1, ⊤)} : Set (Circle × Icc (0 : ℝ) 1))) := by
  have hbot : ((1 : Circle), (⊥ : Icc (0 : ℝ) 1)) ∈
      ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) := by
    rw [boundary_product]; exact ⟨mem_univ _, Or.inl rfl⟩
  have htop : ((1 : Circle), (⊤ : Icc (0 : ℝ) 1)) ∈
      ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) := by
    rw [boundary_product]; exact ⟨mem_univ _, Or.inr rfl⟩
  have hfix : ∀ p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1),
      AnnulusTwist.twist 1 p = p := fun p hp => by
    have h := AnnulusTwist.twist_intCast_apply_of_mem_boundary 1 hp
    rwa [Int.cast_one] at h
  have hmem : AnnulusTwist.twist 1 ∈
      diffeoGroup o ({(1, ⊥), (1, ⊤)} : Set (Circle × Icc (0 : ℝ) 1)) := by
    refine ⟨⟨AnnulusTwist.twist_mem_orientationPreserving o 1, hfix⟩, ?_⟩
    change (AnnulusTwist.twist 1 : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1) ''
      {(1, ⊥), (1, ⊤)} = {(1, ⊥), (1, ⊤)}
    rw [image_pair, hfix _ hbot, hfix _ htop]
  refine ⟨⟨AnnulusTwist.twist 1, hmem⟩, fun p => ?_, ?_,
    not_isPseudoAnosov_of_mem_boundary _ (mem_insert _ _) hbot _⟩
  · change AnnulusTwist.twist 1 p = _
    rw [AnnulusTwist.twist_apply, mul_one]
    rfl
  · rw [Mod.isPeriodic_mk_iff]
    rintro ⟨k, hk, F, hF, hsm, h0, h1⟩
    have hc : Continuous fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => F p.1 p.2 := hsm.continuous
    have hfin : ({(1, ⊥), (1, ⊤)} : Set (Circle × Icc (0 : ℝ) 1)).Finite := by simp
    have hstay : ∀ q ∈ ({(1, ⊥), (1, ⊤)} : Set (Circle × Icc (0 : ℝ) 1)), ∀ r : ℝ,
        F r q = q := by
      intro q hq r
      have hcr : Continuous fun r : ℝ => F r q := hc.comp (continuous_id.prodMk continuous_const)
      have hsub : range (fun r : ℝ => F r q) ⊆
          ({(1, ⊥), (1, ⊤)} : Set (Circle × Icc (0 : ℝ) 1)) := by
        rintro _ ⟨r, rfl⟩
        have h2 : (F r : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1) ''
            {(1, ⊥), (1, ⊤)} = {(1, ⊥), (1, ⊤)} := (hF r).2
        rw [← h2]
        exact mem_image_of_mem _ hq
      have h3 := hfin.countable.isTotallyDisconnected _ hsub
        (isPreconnected_range hcr) (mem_range_self r) (mem_range_self 1)
      rw [h3, h1, Homeomorph.one_apply]
    let φ : C(ℝ, ℝ) := ⟨fun t => 2 * Real.pi * (k : ℝ) * AnnulusTwist.profile t,
      continuous_const.mul AnnulusTwist.contDiff_profile.continuous⟩
    have h0' : F 0 = AnnulusSpin.rotation φ := by
      rw [h0, AnnulusTwist.twist_one_pow]
      exact Homeomorph.ext fun p => rfl
    have h := AnnulusSpin.angle_eq_of_isotopy hc h0' h1
      (hstay _ (mem_insert _ _)) (hstay _ (mem_insert_of_mem _ rfl))
    change 2 * Real.pi * (k : ℝ) * AnnulusTwist.profile ((⊤ : Icc (0 : ℝ) 1) : ℝ) =
      2 * Real.pi * (k : ℝ) * AnnulusTwist.profile ((⊥ : Icc (0 : ℝ) 1) : ℝ) at h
    rw [Set.Icc.coe_top, Set.Icc.coe_bot, AnnulusTwist.profile_of_ge (by norm_num),
      AnnulusTwist.profile_of_le (by norm_num), mul_one, mul_zero] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (by positivity)
    · exact hk (Nat.cast_eq_zero.1 h)

end Annulus

section Disc

/-! ### The closed disc with marked points

The twist of the closed unit disc by `s` turns, from `Canon.Manifold.Models.ClosedBallTwist`,
rotates the inner disc `‖x‖² ≤ 1 / 3` rigidly by `s` turns and fixes a collar of the boundary
circle.  The lemmas below prepare the tests on braids: the twist by a full turn is isotopic to
the identity when the boundary is free to rotate, and an isotopy that fixes the centre and two
points of a radius cannot change the angle swept between them. -/

namespace DiscBraid

open Manifold Manifold.ClosedBallTwist Metric Topology

/-- The rotation of the plane is smooth in the angle and the point together. -/
theorem contDiff_rot :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => rot p.1 p.2 := by
  rw [contDiff_euclidean]
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Real.cos p.1 :=
    Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Real.sin p.1 :=
    Real.contDiff_sin.comp contDiff_fst
  intro i
  fin_cases i
  · simpa [rot] using (hc.mul h0).sub (hs.mul h1)
  · simpa [rot] using (hs.mul h0).add (hc.mul h1)

/-- The rotation by a whole number of turns is the identity. -/
theorem rot_int_mul_two_pi (m : ℤ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot (m * (2 * Real.pi)) v = v := by
  have hs : Real.sin (m * (2 * Real.pi)) = 0 := by
    have h := Real.sin_periodic.int_mul_eq m
    rwa [Real.sin_zero] at h
  ext i
  fin_cases i <;> simp [rot, Real.cos_int_mul_two_pi, hs]

/-- The rotation by a full turn is the identity. -/
theorem rot_two_pi (v : EuclideanSpace ℝ (Fin 2)) : rot (2 * Real.pi) v = v := by
  have h := rot_int_mul_two_pi 1 v
  rwa [Int.cast_one, one_mul] at h

/-- Every rotation fixes the origin. -/
theorem rot_zero_right (θ : ℝ) : rot θ (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i
  fin_cases i <;> simp [rot]

/-- The rigid rotation of the closed unit disc by the angle `θ` about its centre. -/
noncomputable def rigid (θ : ℝ) : ClosedBall 2 ≃ₜ ClosedBall 2 where
  toFun x := ClosedBall.mk (rot θ x.val) (by rw [norm_rot]; exact x.norm_val_le)
  invFun x := ClosedBall.mk (rot (-θ) x.val) (by rw [norm_rot]; exact x.norm_val_le)
  left_inv x := ClosedBall.ext (by
    rw [ClosedBall.val_mk, ClosedBall.val_mk, ← rot_add, neg_add_cancel, rot_zero])
  right_inv x := ClosedBall.ext (by
    rw [ClosedBall.val_mk, ClosedBall.val_mk, ← rot_add, add_neg_cancel, rot_zero])
  continuous_toFun := Continuous.subtype_mk
    (contDiff_rot.continuous.comp (continuous_const.prodMk ClosedBall.continuous_val)) _
  continuous_invFun := Continuous.subtype_mk
    (contDiff_rot.continuous.comp (continuous_const.prodMk ClosedBall.continuous_val)) _

/-- The formula for the rigid rotation. -/
theorem rigid_val (θ : ℝ) (x : ClosedBall 2) : (rigid θ x).val = rot θ x.val := rfl

/-- The inverse of a rigid rotation is the opposite rotation. -/
theorem rigid_symm (θ : ℝ) : (rigid θ).symm = rigid (-θ) :=
  Homeomorph.ext fun _ => rfl

/-- The rigid rotation is smooth in the angle and the point together. -/
theorem contMDiff_rigid_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × ClosedBall 2 => rigid p.1 p.2) := by
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
      fun p : ℝ × ClosedBall 2 => (p.1, p.2.val) :=
    contMDiff_fst.prodMk_space (ClosedBall.contMDiff_val.comp contMDiff_snd)
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : ℝ × ClosedBall 2 => rot p.1 p.2.val := by
    have h := contDiff_rot.comp_contMDiff h2
    exact h
  have h4 : ∀ p : ℝ × ClosedBall 2, ‖rot p.1 p.2.val‖ ≤ 1 := fun p => by
    rw [norm_rot]
    exact p.2.norm_val_le
  exact ClosedBall.contMDiff_mk (m := ⊤) h3 h4

/-- Each rigid rotation is a smooth map. -/
theorem contMDiff_rigid (θ : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (rigid θ) := by
  have h : ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (fun p : ClosedBall 2 => (θ, p)) :=
    contMDiff_const.prodMk contMDiff_id
  have h2 := contMDiff_rigid_joint.comp h
  exact h2

/-- A twist followed by a rigid rotation is a smooth map. -/
theorem contMDiff_rigid_mul_twist (θ s : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (rigid θ * twist s) := by
  have h := (contMDiff_rigid θ).comp (contMDiff_twist s)
  exact h

/-- The inverse of a twist followed by a rigid rotation is the opposite rotation followed by the
opposite twist. -/
theorem symm_rigid_mul_twist (θ s : ℝ) : (rigid θ * twist s).symm = twist (-s) * rigid (-θ) := by
  refine Homeomorph.ext fun x => ?_
  rw [Homeomorph.symm_apply_eq, Homeomorph.mul_apply, Homeomorph.mul_apply]
  refine ClosedBall.ext ?_
  rw [rigid_val, twist_val, twist_val, rigid_val, ← planeTwist_add, add_neg_cancel,
    planeTwist_zero, ← rot_add, add_neg_cancel, rot_zero]

/-- The inverse of a twist followed by a rigid rotation is a smooth map. -/
theorem contMDiff_symm_rigid_mul_twist (θ s : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (rigid θ * twist s).symm := by
  rw [symm_rigid_mul_twist]
  have h := (contMDiff_twist (-s)).comp (contMDiff_rigid (-θ))
  exact h

/-- A diffeomorphism of the closed disc that is the identity near some point preserves every
orientation: the disc is connected. -/
theorem preserves_of_eventuallyEq_id (o : Orientation (𝓡∂ 2) (ClosedBall 2))
    {f : ClosedBall 2 ≃ₜ ClosedBall 2} (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hf' : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f.symm) {x₀ : ClosedBall 2} (h : f =ᶠ[nhds x₀] id) :
    o.Preserves o f := by
  intro x
  have hbij : ∀ y, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f y) := fun y =>
    Manifold.bijective_mfderiv_of_inverse (g := f.symm) (hf.mdifferentiableAt (by simp))
      (hf'.mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun y => f.symm_apply_apply y)
      (Filter.Eventually.of_forall fun y => f.apply_symm_apply y)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected (U := Set.univ) isPreconnected_univ
    (fun y _ => hf.contMDiffAt.of_le (by simp)) (fun y _ => hbij y)
    (Set.mem_univ x₀) ?_ (Set.mem_univ x)
  exact (Manifold.Orientation.preservesAt_id o _).congr_of_eventuallyEq h.symm

/-- The `k`-th power of the twist by `s` turns is the twist by `k * s` turns. -/
theorem twist_pow (s : ℝ) (k : ℕ) : twist s ^ k = twist (k * s) := by
  induction k with
  | zero => simp [twist_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← twist_add]
    congr 1
    push_cast
    ring

/-- A twist of the disc that maps the set `P` of marked points onto itself belongs to the
diffeomorphism group of the disc with these marked points. -/
theorem twist_mem_diffeoGroup (o : Orientation (𝓡∂ 2) (ClosedBall 2)) {P : Set (ClosedBall 2)}
    {s : ℝ} (hP : twist s '' P = P) : twist s ∈ diffeoGroup o P :=
  ⟨⟨⟨contMDiff_twist s, contMDiff_twist_symm s, twist_preserves o s⟩,
    fun _ hx => twist_apply_of_mem_boundary s hx⟩, hP⟩

/-- The twist by one full turn is smoothly isotopic to the identity through
orientation-preserving diffeomorphisms that fix every marked point, when the marked points lie
in the inner disc `‖x‖² ≤ 1 / 3` that the twists rotate rigidly: the stages turn the disc back
rigidly while untwisting, so they rotate the boundary circle. -/
theorem smoothIsotopicThrough_twist_one (o : Orientation (𝓡∂ 2) (ClosedBall 2))
    {P : Set (ClosedBall 2)} (hP : ∀ x ∈ P, ‖x.val‖ ^ 2 ≤ 1 / 3) :
    SmoothIsotopicThrough (𝓡∂ 2) (orientationPreserving o ⊓ Homeomorph.preserving P)
      (twist 1) 1 := by
  have hfix : ∀ (t : ℝ) (x : ClosedBall 2), ‖x.val‖ ^ 2 ≤ 1 / 3 →
      (rigid (2 * Real.pi * t) * twist (1 - t)) x = x := by
    intro t x hx
    refine ClosedBall.ext ?_
    rw [Homeomorph.mul_apply, rigid_val, twist_val, planeTwist_of_le _ hx, ← rot_add]
    have e : 2 * Real.pi * t + 2 * Real.pi * (1 - t) = 2 * Real.pi := by ring
    rw [e, rot_two_pi]
  have hsm : ∀ t : ℝ, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (rigid (2 * Real.pi * t) * twist (1 - t)) :=
    fun t => contMDiff_rigid_mul_twist _ _
  have hsm' : ∀ t : ℝ, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞
      (rigid (2 * Real.pi * t) * twist (1 - t)).symm :=
    fun t => contMDiff_symm_rigid_mul_twist _ _
  let c : ClosedBall 2 := ClosedBall.mk 0 (by simp)
  have hc : ∀ t : ℝ, ⇑(rigid (2 * Real.pi * t) * twist (1 - t)) =ᶠ[nhds c] id := by
    intro t
    have hopen : IsOpen {y : ClosedBall 2 | ‖y.val‖ ^ 2 < 1 / 3} :=
      isOpen_lt ((continuous_norm.comp ClosedBall.continuous_val).pow 2) continuous_const
    have hmem : c ∈ {y : ClosedBall 2 | ‖y.val‖ ^ 2 < 1 / 3} := by
      change ‖c.val‖ ^ 2 < 1 / 3
      simp [c, ClosedBall.val_mk]
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact hfix t y (le_of_lt hy)
  refine ⟨fun t => rigid (2 * Real.pi * t) * twist (1 - t), fun t =>
    ⟨⟨hsm t, hsm' t, preserves_of_eventuallyEq_id o (hsm t) (hsm' t) (hc t)⟩, ?_⟩, ?_, ?_, ?_⟩
  · change (rigid (2 * Real.pi * t) * twist (1 - t) : ClosedBall 2 → ClosedBall 2) '' P = P
    refine Subset.antisymm ?_ fun x hx => ⟨x, hx, hfix t x (hP x hx)⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hfix t x (hP x hx)]
    exact hx
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × ClosedBall 2 => 1 - p.1) :=
      ((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : ℝ × ClosedBall 2 => twist (1 - p.1) p.2) := by
      have h := contMDiff_twist_joint.comp (h1.prodMk contMDiff_snd)
      exact h
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × ClosedBall 2 => 2 * Real.pi * p.1) :=
      ((contDiff_const.mul contDiff_id).contMDiff).comp contMDiff_fst
    have h4 := contMDiff_rigid_joint.comp (h3.prodMk h2)
    exact h4
  · refine Homeomorph.ext fun x => ClosedBall.ext ?_
    rw [Homeomorph.mul_apply, rigid_val, mul_zero, rot_zero, sub_zero]
  · refine Homeomorph.ext fun x => ClosedBall.ext ?_
    rw [Homeomorph.mul_apply, rigid_val, mul_one, rot_two_pi, sub_self, twist_zero]

/-- The closed unit disc is a surface of genus zero with one boundary circle. -/
theorem isOfType_closedBall : IsOfType (ClosedBall 2) 0 1 0 :=
  isOfType_closedBall_euclidean

/-- The centre of the disc, as a set of marked points. -/
def centre : Set (ClosedBall 2) := {x | x.val = 0}

/-- The `n` marked points of the disc on the circle of radius `1 / 2`: the images of the point
`(1 / 2, 0)` under the rotations by the multiples of one `n`-th of a turn. -/
def marked (n : ℕ) : Set (ClosedBall 2) :=
  {x | ∃ k : ℤ, x.val = rot (2 * Real.pi * k / n) !₂[1 / 2, 0]}

/-- The point `(1 / 2, 0)` lies at distance `1 / 2` from the origin. -/
theorem norm_base : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have e : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
      ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 = (1 / 2) ^ 2 := by
    simp
  rw [e, Real.sqrt_sq (by norm_num)]

/-- The marked points on the circle of radius `1 / 2` lie in the inner disc `‖x‖² ≤ 1 / 3`. -/
theorem norm_sq_le_of_mem_marked {n : ℕ} {x : ClosedBall 2} (hx : x ∈ marked n) :
    ‖x.val‖ ^ 2 ≤ 1 / 3 := by
  obtain ⟨k, hk⟩ := hx
  rw [hk, norm_rot, norm_base]
  norm_num

/-- The centre lies in the inner disc `‖x‖² ≤ 1 / 3`. -/
theorem norm_sq_le_of_mem_centre {x : ClosedBall 2} (hx : x ∈ centre) : ‖x.val‖ ^ 2 ≤ 1 / 3 := by
  have h : x.val = 0 := hx
  rw [h, norm_zero]
  norm_num

/-- For `n ≠ 0` the set of marked points on the circle of radius `1 / 2` is finite. -/
theorem finite_marked {n : ℕ} (hn : n ≠ 0) : (marked n).Finite := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine (Set.finite_range fun i : Fin n => ClosedBall.mk
    (rot (2 * Real.pi * ((i : ℕ) : ℤ) / n) !₂[1 / 2, 0])
    (by rw [norm_rot, norm_base]; norm_num)).subset ?_
  rintro x ⟨k, hk⟩
  have hpos : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨⟨(k % n).toNat, ?_⟩, ClosedBall.ext ?_⟩
  · have h1 := Int.emod_lt_of_pos k hpos
    have h2 := Int.emod_nonneg k hpos.ne'
    omega
  · rw [ClosedBall.val_mk, hk]
    have h2 := Int.emod_nonneg k hpos.ne'
    have e : ((((k % n).toNat : ℕ) : ℤ) : ℝ) = ((k % n : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h2]
    have e2 : (k : ℝ) = ((k % n : ℤ) : ℝ) + (n : ℝ) * ((k / n : ℤ) : ℝ) := by
      have h := Int.emod_add_mul_ediv k n
      exact_mod_cast h.symm
    have e3 : 2 * Real.pi * (k : ℝ) / n =
        ((k / n : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi * ((k % n : ℤ) : ℝ) / n := by
      rw [e2]
      field_simp
      ring
    change rot (2 * Real.pi * ((((k % n).toNat : ℕ) : ℤ) : ℝ) / n) !₂[1 / 2, 0] = _
    rw [e, e3, rot_add, rot_int_mul_two_pi]

/-- The twist by `s` turns maps the marked points on the circle of radius `1 / 2` into
themselves when `s * n` is a whole number. -/
theorem twist_mem_marked {n : ℕ} (hn : n ≠ 0) {s : ℝ} {m : ℤ} (hs : s * n = m)
    {x : ClosedBall 2} (hx : x ∈ marked n) : twist s x ∈ marked n := by
  have hx' := norm_sq_le_of_mem_marked hx
  obtain ⟨k, hk⟩ := hx
  refine ⟨m + k, ?_⟩
  rw [twist_val, planeTwist_of_le s hx', hk, ← rot_add]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [Int.cast_add, ← hs]
  field_simp

/-- The twist by `s` turns maps the set of marked points on the circle of radius `1 / 2` onto
itself when `s * n` is a whole number. -/
theorem twist_image_marked {n : ℕ} (hn : n ≠ 0) {s : ℝ} {m : ℤ} (hs : s * n = m) :
    twist s '' marked n = marked n := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact twist_mem_marked hn hs hx
  · have hs' : -s * n = (-m : ℤ) := by
      rw [neg_mul, hs, Int.cast_neg]
    refine ⟨twist (-s) x, twist_mem_marked hn hs' hx, ?_⟩
    rw [← Homeomorph.mul_apply, ← twist_add, add_neg_cancel, twist_zero, Homeomorph.one_apply]

/-- Every twist fixes the centre of the disc. -/
theorem twist_image_centre (s : ℝ) : twist s '' centre = centre := by
  have h : ∀ (r : ℝ) (x : ClosedBall 2), x ∈ centre → twist r x ∈ centre := by
    intro r x hx
    have hx' : x.val = 0 := hx
    change (twist r x).val = 0
    rw [twist_val, hx', planeTwist, rot_zero_right]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact h s x hx
  · refine ⟨twist (-s) x, h (-s) x hx, ?_⟩
    rw [← Homeomorph.mul_apply, ← twist_add, add_neg_cancel, twist_zero, Homeomorph.one_apply]

/-- Let `H` be a continuous family of maps from the line to the circle, with parameter `r`,
whose values at the two points `a` and `b` do not depend on `r`.  If the map at `r = 0` is
`u ↦ exp (θ u)` for a continuous angle function `θ` and the map at `r = 1` is constant, then
`θ b = θ a`: the total angle swept from `a` to `b` does not change along the family. -/
theorem angle_eq_of_family (H : C(ℝ × ℝ, Circle)) {a b : ℝ} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (ha : ∀ r, H (r, a) = H (0, a)) (hb : ∀ r, H (r, b) = H (0, b))
    (h0 : ∀ u, H (0, u) = Circle.exp (θ u)) (h1 : ∀ u, H (1, u) = H (1, a)) : θ b = θ a := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (H (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    H (0 : ℝ × ℝ) e₀ he₀
  have hL' : ∀ q, Circle.exp (L q) = H q := fun q => congrFun hL q
  have hLc : Continuous L := L.continuous
  have hra : (fun r : ℝ => L (r, a)) = fun _ => L (0, a) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun r => by rw [hL', hL', ha]) 0 rfl
  have hrb : (fun r : ℝ => L (r, b)) = fun _ => L (0, b) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun r => by rw [hL', hL', hb]) 0 rfl
  have h0' : (fun u : ℝ => L (0, u)) = fun u => L (0, a) - θ a + θ u := by
    refine Circle.eq_of_exp_eq (by fun_prop) (by fun_prop) (fun u => ?_) a (by ring)
    rw [hL', Circle.exp_add, Circle.exp_sub, hL', h0, h0, div_self', one_mul]
  have h1' : (fun u : ℝ => L (1, u)) = fun _ => L (1, a) := by
    refine Circle.eq_of_exp_eq (by fun_prop) continuous_const (fun u => ?_) a rfl
    rw [hL', hL', h1]
  have e1 : L (0, b) = L (0, a) - θ a + θ b := congrFun h0' b
  have e2 : L (1, b) = L (1, a) := congrFun h1' b
  have e3 : L (1, a) = L (0, a) := congrFun hra 1
  have e4 : L (1, b) = L (0, b) := congrFun hrb 1
  linarith

/-- The point `(u, 0)` of the plane lies at distance `|u|` from the origin. -/
theorem norm_axis (u : ℝ) : ‖(!₂[u, 0] : EuclideanSpace ℝ (Fin 2))‖ = |u| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have e : ‖(!₂[u, 0] : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
      ‖(!₂[u, 0] : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 = u ^ 2 := by
    simp
  rw [e, Real.sqrt_sq_eq_abs]

/-- The point `(u, 0)` of the plane depends continuously on `u`. -/
theorem continuous_axis : Continuous fun u : ℝ => (!₂[u, 0] : EuclideanSpace ℝ (Fin 2)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_id
  · exact continuous_const

/-- The complex number `x + i y` of the point `(x, y)` of the plane. -/
noncomputable def toComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

/-- The complex coordinate is continuous. -/
theorem continuous_toComplex : Continuous toComplex := by
  unfold toComplex
  fun_prop

/-- The complex coordinate of a non-zero point is not zero. -/
theorem toComplex_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : toComplex v ≠ 0 := by
  intro h
  apply hv
  have h0 : v 0 = 0 := by simpa [toComplex] using congrArg Complex.re h
  have h1 : v 1 = 0 := by simpa [toComplex] using congrArg Complex.im h
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The rotation by the angle `θ` moves the point `(u, 0)` to the point of complex coordinate
`u exp (i θ)`. -/
theorem toComplex_rot_axis (θ u : ℝ) :
    toComplex (rot θ !₂[u, 0]) = (u : ℂ) * Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [toComplex, rot]
  ring

/-- Along an isotopy from a twist of the disc to the identity whose stages all fix the centre
and the two points `(a, 0)` and `(b, 0)`, with `0 < a ≤ b ≤ 1`, the total angle swept around
the centre along the segment joining these points cannot change.  So the twist rotates the two
circles through these points by the same angle. -/
theorem twist_angle_eq_of_isotopy {F : ℝ → ClosedBall 2 ≃ₜ ClosedBall 2}
    (hc : Continuous fun p : ℝ × ClosedBall 2 => F p.1 p.2) {s : ℝ}
    (h0 : F 0 = twist s) (h1 : F 1 = 1)
    (hz : ∀ (r : ℝ) (x : ClosedBall 2), x.val = 0 → (F r x).val = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hfa : ∀ (r : ℝ) (x : ClosedBall 2), x.val = !₂[a, 0] → F r x = x)
    (hfb : ∀ (r : ℝ) (x : ClosedBall 2), x.val = !₂[b, 0] → F r x = x) :
    s * profile !₂[b, 0] = s * profile !₂[a, 0] := by
  have hclamp : ∀ u : ℝ, 0 < (projIcc a b hab u : ℝ) ∧ (projIcc a b hab u : ℝ) ≤ 1 := fun u =>
    ⟨lt_of_lt_of_le ha (projIcc a b hab u).2.1, le_trans (projIcc a b hab u).2.2 hb⟩
  let γ : ℝ → ClosedBall 2 := fun u => ClosedBall.mk !₂[(projIcc a b hab u : ℝ), 0] (by
    rw [norm_axis, abs_of_pos (hclamp u).1]
    exact (hclamp u).2)
  have hγ : ∀ u, (γ u).val = !₂[(projIcc a b hab u : ℝ), 0] := fun u => rfl
  have hγc : Continuous γ := Continuous.subtype_mk
    (continuous_axis.comp (continuous_subtype_val.comp continuous_projIcc)) _
  have hγ0 : ∀ u, (γ u).val ≠ 0 := by
    intro u h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [hγ] at h2
    exact (hclamp u).1.ne' h2
  have hne : ∀ q : ℝ × ℝ, toComplex (F q.1 (γ q.2)).val ≠ 0 := by
    intro q
    refine toComplex_ne_zero fun h => hγ0 q.2 ?_
    let c : ClosedBall 2 := ClosedBall.mk 0 (by simp)
    have h2 : F q.1 (γ q.2) = F q.1 c := ClosedBall.ext (by rw [h, hz q.1 c rfl])
    rw [(F q.1).injective h2]
    rfl
  let H : C(ℝ × ℝ, Circle) := ⟨fun q => Disc.direction ⟨toComplex (F q.1 (γ q.2)).val, hne q⟩,
    Disc.continuous_direction.comp (Continuous.subtype_mk (continuous_toComplex.comp
      (ClosedBall.continuous_val.comp (hc.comp (continuous_fst.prodMk
        (hγc.comp continuous_snd))))) _)⟩
  have hH : ∀ q : ℝ × ℝ, ((H q : Circle) : ℂ) =
      toComplex (F q.1 (γ q.2)).val / ‖toComplex (F q.1 (γ q.2)).val‖ := fun _ => rfl
  have hpa : (projIcc a b hab a : ℝ) = a := by
    rw [projIcc_of_mem hab ⟨le_refl a, hab⟩]
  have hpb : (projIcc a b hab b : ℝ) = b := by
    rw [projIcc_of_mem hab ⟨hab, le_refl b⟩]
  have hdir : ∀ (θ u : ℝ), 0 < u → toComplex (rot θ !₂[u, 0]) / ‖toComplex (rot θ !₂[u, 0])‖ =
      Complex.exp (θ * Complex.I) := by
    intro θ u hu
    rw [toComplex_rot_axis, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hu.le]
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
    field_simp
  have hθc : Continuous fun u : ℝ =>
      2 * Real.pi * s * profile !₂[(projIcc a b hab u : ℝ), 0] :=
    continuous_const.mul (contDiff_profile.continuous.comp
      (continuous_axis.comp (continuous_subtype_val.comp continuous_projIcc)))
  have key := angle_eq_of_family H (a := a) (b := b) hθc ?_ ?_ ?_ ?_
  · rw [hpa, hpb] at key
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have key' : 2 * Real.pi * (s * profile !₂[b, 0]) = 2 * Real.pi * (s * profile !₂[a, 0]) := by
      linarith
    exact mul_left_cancel₀ hpi key'
  · intro r
    refine Circle.ext ?_
    rw [hH, hH]
    change toComplex (F r (γ a)).val / _ = toComplex (F 0 (γ a)).val / _
    rw [hfa r (γ a) (by rw [hγ, hpa]), hfa 0 (γ a) (by rw [hγ, hpa])]
  · intro r
    refine Circle.ext ?_
    rw [hH, hH]
    change toComplex (F r (γ b)).val / _ = toComplex (F 0 (γ b)).val / _
    rw [hfb r (γ b) (by rw [hγ, hpb]), hfb 0 (γ b) (by rw [hγ, hpb])]
  · intro u
    refine Circle.ext ?_
    rw [hH, Circle.coe_exp]
    change toComplex (F 0 (γ u)).val / _ = _
    rw [h0, twist_val, hγ, planeTwist, hdir _ _ (hclamp u).1]
  · intro u
    refine Circle.ext ?_
    rw [hH, hH]
    change toComplex (F 1 (γ u)).val / _ = toComplex (F 1 (γ a)).val / _
    rw [h1, Homeomorph.one_apply, Homeomorph.one_apply, hγ, hγ]
    have e : ∀ v : ℝ, 0 < v → toComplex !₂[v, 0] / ‖toComplex !₂[v, 0]‖ = 1 := by
      intro v hv
      have h := hdir 0 v hv
      rwa [rot_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
    rw [e _ (hclamp u).1, e _ (hclamp a).1]

/-- With the centre and the point `(a, 0)` marked, a twist of the disc by a non-zero number of
turns is not isotopic to the identity through homeomorphisms that preserve the countable set
`P` of marked points and do not move the point `(b, 0)`, when the twist rotates the circles
through `(a, 0)` and `(b, 0)` by different angles.  The point `(b, 0)` stays in place when it is
marked, or when every homeomorphism of the group fixes it. -/
theorem not_smoothIsotopicThrough_twist {P : Set (ClosedBall 2)} (hP : P.Countable)
    {G : Subgroup (ClosedBall 2 ≃ₜ ClosedBall 2)} (hG : G ≤ Homeomorph.preserving P)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hcP : ∀ x : ClosedBall 2, x.val = 0 → x ∈ P)
    (haP : ∀ x : ClosedBall 2, x.val = !₂[a, 0] → x ∈ P)
    (hbP : ∀ x : ClosedBall 2, x.val = !₂[b, 0] → x ∈ P ∨ ∀ f ∈ G, f x = x)
    (hprof : profile !₂[b, 0] ≠ profile !₂[a, 0]) {s : ℝ} (hs : s ≠ 0) :
    ¬ SmoothIsotopicThrough (𝓡∂ 2) G (twist s) 1 := by
  rintro ⟨F, hF, hsm, h0, h1⟩
  have hc : Continuous fun p : ℝ × ClosedBall 2 => F p.1 p.2 := hsm.continuous
  have hfix : ∀ x ∈ P, ∀ r : ℝ, F r x = x := by
    intro x hx r
    have hcr : Continuous fun r : ℝ => F r x := hc.comp (continuous_id.prodMk continuous_const)
    have hsub : range (fun r : ℝ => F r x) ⊆ P := by
      rintro _ ⟨r, rfl⟩
      have h2 : (F r : ClosedBall 2 → ClosedBall 2) '' P = P := hG (hF r)
      rw [← h2]
      exact mem_image_of_mem _ hx
    have hPd : IsTotallyDisconnected P :=
      ClosedBall.isEmbedding_val.isTotallyDisconnected (hP.image _).isTotallyDisconnected
    have h3 := hPd _ hsub (isPreconnected_range hcr) (mem_range_self r) (mem_range_self 1)
    rw [h3, h1, Homeomorph.one_apply]
  have h := twist_angle_eq_of_isotopy hc h0 h1
    (fun r x hx => by rw [hfix x (hcP x hx) r, hx]) ha hab hb
    (fun r x hx => hfix x (haP x hx) r)
    (fun r x hx => by
      rcases hbP x hx with h | h
      · exact hfix x h r
      · exact h _ (hF r))
  exact hprof (mul_left_cancel₀ hs h)

/-- The profile of the twist is `1` at the point `(1 / 2, 0)`. -/
theorem profile_base : profile !₂[1 / 2, 0] = 1 :=
  profile_of_le (by rw [norm_base]; norm_num)

/-- The point `(1 / 2, 0)` is one of the `n` marked points on the circle of radius `1 / 2`. -/
theorem mem_marked_of_val_eq (n : ℕ) {x : ClosedBall 2} (hx : x.val = !₂[1 / 2, 0]) :
    x ∈ marked n :=
  ⟨0, by rw [hx, Int.cast_zero, mul_zero, zero_div, rot_zero]⟩

/-- With the centre and `n ≥ 1` points of the circle of radius `1 / 2` marked, a twist of the
disc by a non-zero number of turns is not isotopic to the identity through homeomorphisms that
fix the boundary pointwise and preserve the marked points: such an isotopy moves neither the
centre, nor the marked point `(1 / 2, 0)`, nor the boundary point `(1, 0)`. -/
theorem not_smoothIsotopicThrough_twist_centre {n : ℕ} (hn : n ≠ 0)
    {G : Subgroup (ClosedBall 2 ≃ₜ ClosedBall 2)}
    (hG : G ≤ Homeomorph.fixing ((𝓡∂ 2).boundary (ClosedBall 2)) ⊓
      Homeomorph.preserving (centre ∪ marked n)) {s : ℝ} (hs : s ≠ 0) :
    ¬ SmoothIsotopicThrough (𝓡∂ 2) G (twist s) 1 := by
  have hfin : (centre ∪ marked n).Finite := by
    refine Set.Finite.union ?_ (finite_marked hn)
    refine (Set.finite_singleton (ClosedBall.mk 0 (by simp))).subset fun x hx => ?_
    exact ClosedBall.ext hx
  refine not_smoothIsotopicThrough_twist hfin.countable (hG.trans inf_le_right)
    (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl (fun x hx => Or.inl hx)
    (fun x hx => Or.inr (mem_marked_of_val_eq n hx)) (fun x hx => Or.inr fun f hf => ?_) ?_ hs
  · refine (hG hf).1 x ?_
    rw [ClosedBall.boundary_eq]
    change ‖x.val‖ = 1
    rw [hx, norm_axis, abs_one]
  · rw [profile_base, profile_of_ge (by rw [norm_axis, abs_one]; norm_num)]
    exact zero_ne_one

/-- The twist by one `n`-th of a turn belongs to the diffeomorphism group of the disc with `n`
marked points on the circle of radius `1 / 2`, which it permutes cyclically. -/
theorem twist_one_div_mem_diffeoGroup (o : Orientation (𝓡∂ 2) (ClosedBall 2)) {n : ℕ}
    (hn : n ≠ 0) : twist (1 / n) ∈ diffeoGroup o (marked n) :=
  twist_mem_diffeoGroup o (twist_image_marked hn (m := 1) (by
    rw [Int.cast_one, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn)]))

/-- The twist by one `n`-th of a turn belongs to the diffeomorphism group of the disc with the
centre and `n` points on the circle of radius `1 / 2` marked. -/
theorem twist_one_div_mem_diffeoGroup_centre (o : Orientation (𝓡∂ 2) (ClosedBall 2)) {n : ℕ}
    (hn : n ≠ 0) : twist (1 / n) ∈ diffeoGroup o (centre ∪ marked n) :=
  twist_mem_diffeoGroup o (by
    rw [image_union, twist_image_centre, twist_image_marked hn (m := 1) (by
      rw [Int.cast_one, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn)])])

/-- The `n`-th power of the twist by one `n`-th of a turn, the twist by a full turn, is isotopic
to the identity through orientation-preserving diffeomorphisms that preserve the marked points,
when these lie in the inner disc `‖x‖² ≤ 1 / 3`; the boundary is free to rotate. -/
theorem smoothIsotopicThrough_twist_one_div_pow (o : Orientation (𝓡∂ 2) (ClosedBall 2)) {n : ℕ}
    (hn : n ≠ 0) {P : Set (ClosedBall 2)} (hP : ∀ x ∈ P, ‖x.val‖ ^ 2 ≤ 1 / 3) :
    SmoothIsotopicThrough (𝓡∂ 2) (orientationPreserving o ⊓ Homeomorph.preserving P)
      (twist (1 / n) ^ n) 1 := by
  rw [twist_pow, mul_one_div, div_self (Nat.cast_ne_zero.2 hn)]
  exact smoothIsotopicThrough_twist_one o hP

/-- The class of the twist by one `n`-th of a turn has infinite order in the mapping class group
of the disc with the centre and `n ≥ 1` points of the circle of radius `1 / 2` marked: its
`n`-th power is the twist by a full turn along the boundary. -/
theorem not_isOfFinOrder_mk_twist_centre (o : Orientation (𝓡∂ 2) (ClosedBall 2)) {n : ℕ}
    (hn : n ≠ 0) :
    ¬ IsOfFinOrder (QuotientGroup.mk ⟨twist (1 / n), twist_one_div_mem_diffeoGroup_centre o hn⟩ :
      Mod o (centre ∪ marked n)) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, h⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_smoothIsotopicToOne] at h
  have e : ((⟨twist (1 / n), twist_one_div_mem_diffeoGroup_centre o hn⟩ ^ k :
      diffeoGroup o (centre ∪ marked n)) : ClosedBall 2 ≃ₜ ClosedBall 2) =
      twist (k * (1 / n)) := by
    rw [SubgroupClass.coe_pow, twist_pow]
  rw [e] at h
  refine not_smoothIsotopicThrough_twist_centre hn
    (le_inf (inf_le_left.trans inf_le_right) inf_le_right) ?_ h
  exact mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') (one_div_ne_zero (Nat.cast_ne_zero.2 hn))

section Coordinate

variable {X : Type*} [TopologicalSpace X]

/-- A simple closed curve that a continuous injective map to the plane missing the origin sends
onto a circle around the origin is not contractible. -/
theorem not_isContractibleCurve_of_coordinate (ι : C(X, ℂ)) (hinj : Function.Injective ι)
    (h0 : ∀ x, ι x ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) {c : Set X} (hc : ι '' c = sphere (0 : ℂ) ρ) :
    ¬ IsContractibleCurve c := by
  rintro ⟨γ, hγ, hr, hn⟩
  have hrange : range (ι.comp γ) = sphere (0 : ℂ) ρ := by
    rw [ContinuousMap.coe_comp, range_comp, hr, hc]
  exact Disc.not_nullhomotopic_directionFrom_center (ι.comp γ) (hinj.comp hγ.injective) hρ hrange
    (fun w => h0 _) (hn.comp_right (Disc.directionFrom 0 ι h0))

/-- Homotopic loops have direction maps, seen from a point that the coordinate misses, that are
null-homotopic together. -/
theorem nullhomotopic_directionFrom_of_homotopic (ι : C(X, ℂ)) {q : ℂ} (hq : ∀ x, ι x ≠ q)
    {l₀ l₁ : C(Circle, X)} (h : l₀.Homotopic l₁)
    (h₁ : (Disc.directionFrom q (ι.comp l₁) fun _ => hq _).Nullhomotopic) :
    (Disc.directionFrom q (ι.comp l₀) fun _ => hq _).Nullhomotopic := by
  obtain ⟨y, hy⟩ := h₁
  have h2 : ((Disc.directionFrom q ι hq).comp l₀).Homotopic ((Disc.directionFrom q ι hq).comp l₁) :=
    (ContinuousMap.Homotopic.refl _).comp h
  exact ⟨y, h2.trans hy⟩

/-- The complex number `1 / 2` has norm `1 / 2`. -/
theorem norm_one_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  norm_num

/-- The complex number `9 / 10` has norm `9 / 10`. -/
theorem norm_nine_tenths : ‖(9 / 10 : ℂ)‖ = 9 / 10 := by
  rw [show (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  norm_num

/-- Distances from a point of the plane to the points `0`, `1 / 2` and `9 / 10` of the real
axis obey the triangle inequalities. -/
theorem norm_sub_axis (z : ℂ) :
    1 / 2 ≤ ‖z‖ + ‖z - 1 / 2‖ ∧ ‖z‖ ≤ 1 / 2 + ‖z - 1 / 2‖ ∧ 9 / 10 ≤ ‖z‖ + ‖z - 9 / 10‖ ∧
      ‖z‖ ≤ 9 / 10 + ‖z - 9 / 10‖ ∧ 2 / 5 ≤ ‖z - 1 / 2‖ + ‖z - 9 / 10‖ := by
  have e3 : ‖(2 / 5 : ℂ)‖ = 2 / 5 := by
    rw [show (2 / 5 : ℂ) = ((2 / 5 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  have h1 := norm_sub_le z (z - 1 / 2)
  rw [sub_sub_cancel, norm_one_half] at h1
  have h2 := norm_le_insert' z (1 / 2)
  rw [norm_one_half] at h2
  have h3 := norm_sub_le z (z - 9 / 10)
  rw [sub_sub_cancel, norm_nine_tenths] at h3
  have h4 := norm_le_insert' z (9 / 10)
  rw [norm_nine_tenths] at h4
  have h5 := norm_sub_le (z - 1 / 2) (z - 9 / 10)
  rw [show z - 1 / 2 - (z - 9 / 10) = (2 / 5 : ℂ) by ring, e3] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Let `ι` be a continuous injective coordinate on `X` with values in the unit disc of the
plane without the points `0`, `1 / 2` and `9 / 10`, such that the part of `X` away from these
points and from the unit circle is compact.  Then the curve that `ι` sends onto the circle of
radius `7 / 10` about the origin is not a peripheral loop of `X`: a punctured disc bounded by
it would run to one of the three points or to the unit circle, but the curve winds around `0`
and `1 / 2` and not around `9 / 10`. -/
theorem not_isPeripheralLoop_of_coordinate (ι : C(X, ℂ)) (hinj : Function.Injective ι)
    (h0 : ∀ x, ι x ≠ 0) (ha : ∀ x, ι x ≠ 1 / 2) (hb : ∀ x, ι x ≠ 9 / 10)
    (hK : IsCompact {x : X | 1 / 20 ≤ ‖ι x‖ ∧ 1 / 20 ≤ ‖ι x - 1 / 2‖ ∧
      1 / 20 ≤ ‖ι x - 9 / 10‖ ∧ ‖ι x‖ ≤ 19 / 20})
    {c : Set X} (hc : ι '' c = sphere (0 : ℂ) (7 / 10)) : ¬ IsPeripheralLoop c := by
  rintro ⟨f, hf, rfl⟩
  have hmem : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w : Circle,
      (t : ℂ) * (w : ℂ) ∈ closedBall (0 : ℂ) 1 \ {0} := by
    intro t ht ht1 w
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg ht.le]
      exact ht1
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') w.coe_ne_zero
  let loop : ∀ t : ℝ, 0 < t → t ≤ 1 → C(Circle, X) := fun t ht ht1 =>
    ⟨fun w => f ⟨(t : ℂ) * (w : ℂ), hmem t ht ht1 w⟩,
      hf.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hloop : ∀ (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (w : Circle),
      loop t ht ht1 w = f ⟨(t : ℂ) * (w : ℂ), hmem t ht ht1 w⟩ := fun _ _ _ _ => rfl
  have hhom : ∀ (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1),
      (loop 1 one_pos le_rfl).Homotopic (loop t ht ht1) := by
    intro t ht ht1
    have hr : ∀ s : unitInterval, 0 < 1 - (s : ℝ) * (1 - t) ∧ 1 - (s : ℝ) * (1 - t) ≤ 1 := by
      intro s
      have h1 := s.2.1
      have h2 := s.2.2
      constructor <;> nlinarith
    refine ⟨⟨⟨fun p => f ⟨((1 - (p.1 : ℝ) * (1 - t) : ℝ) : ℂ) * (p.2 : ℂ),
      hmem _ (hr p.1).1 (hr p.1).2 p.2⟩, ?_⟩, ?_, ?_⟩⟩
    · exact hf.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    · intro w
      rw [hloop 1 one_pos le_rfl w]
      exact congrArg f (Subtype.ext (by simp))
    · intro w
      rw [hloop t ht ht1 w]
      exact congrArg f (Subtype.ext (by simp))
  have hinj1 : Function.Injective (ι.comp (loop 1 one_pos le_rfl)) := by
    intro w w' h
    have h2 := hf.injective (hinj h)
    have h3 : ((1 : ℝ) : ℂ) * (w : ℂ) = ((1 : ℝ) : ℂ) * (w' : ℂ) := congrArg Subtype.val h2
    rw [Complex.ofReal_one, one_mul, one_mul] at h3
    exact Circle.ext h3
  have hrange1 : range (ι.comp (loop 1 one_pos le_rfl)) = sphere (0 : ℂ) (7 / 10) := by
    rw [← hc]
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨_, ⟨⟨((1 : ℝ) : ℂ) * (w : ℂ), hmem 1 one_pos le_rfl w⟩, ?_, rfl⟩, rfl⟩
      change ‖((1 : ℝ) : ℂ) * (w : ℂ)‖ = 1
      rw [Complex.ofReal_one, one_mul, Circle.norm_coe]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu' : ‖(u : ℂ)‖ = 1 := hu
      refine ⟨⟨(u : ℂ), mem_sphere_zero_iff_norm.2 hu'⟩, ?_⟩
      change ι (f ⟨((1 : ℝ) : ℂ) * (u : ℂ), _⟩) = ι (f u)
      exact congrArg (fun v => ι (f v)) (Subtype.ext (by simp))
  have hA0 := Disc.not_nullhomotopic_directionFrom_of_mem_ball _ hinj1 hrange1
    (p := 0) (by rw [mem_ball, dist_self]; norm_num) (fun w => h0 _)
  have hAa := Disc.not_nullhomotopic_directionFrom_of_mem_ball _ hinj1 hrange1
    (p := 1 / 2) (by rw [mem_ball, dist_zero_right, norm_one_half]; norm_num) (fun w => ha _)
  have hBb := Disc.nullhomotopic_directionFrom_of_mem_closedBall
    (ι.comp (loop 1 one_pos le_rfl)) (c := 0) (r := 7 / 10) (by norm_num)
    (fun y => sphere_subset_closedBall (hrange1 ▸ mem_range_self y)) (p := 9 / 10)
    (by rw [mem_closedBall, dist_zero_right, norm_nine_tenths]; norm_num)
  -- a small loop leaves the compact part
  have hT : IsCompact (Subtype.val '' (f ⁻¹' {x : X | 1 / 20 ≤ ‖ι x‖ ∧ 1 / 20 ≤ ‖ι x - 1 / 2‖ ∧
      1 / 20 ≤ ‖ι x - 9 / 10‖ ∧ ‖ι x‖ ≤ 19 / 20}) : Set ℂ) :=
    (hf.isCompact_preimage hK).image continuous_subtype_val
  have h0T : (0 : ℂ) ∉ Subtype.val '' (f ⁻¹' {x : X | 1 / 20 ≤ ‖ι x‖ ∧
      1 / 20 ≤ ‖ι x - 1 / 2‖ ∧ 1 / 20 ≤ ‖ι x - 9 / 10‖ ∧ ‖ι x‖ ≤ 19 / 20}) := by
    rintro ⟨w, -, hw⟩
    exact w.2.2 hw
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl 0 h0T
  have hτ0 : 0 < min (δ / 2) 1 := lt_min (by linarith) one_pos
  have hτ1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
  have hout : ∀ w : Circle, ¬ (1 / 20 ≤ ‖ι (loop _ hτ0 hτ1 w)‖ ∧
      1 / 20 ≤ ‖ι (loop _ hτ0 hτ1 w) - 1 / 2‖ ∧ 1 / 20 ≤ ‖ι (loop _ hτ0 hτ1 w) - 9 / 10‖ ∧
      ‖ι (loop _ hτ0 hτ1 w)‖ ≤ 19 / 20) := by
    intro w hw
    have h2 : ((min (δ / 2) 1 : ℝ) : ℂ) * (w : ℂ) ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg hτ0.le]
      have := min_le_left (δ / 2) 1
      linarith
    exact hball h2 ⟨⟨_, hmem _ hτ0 hτ1 w⟩, hw, rfl⟩
  have hconn : IsPreconnected (range (ι.comp (loop _ hτ0 hτ1))) :=
    isPreconnected_range (ι.comp (loop _ hτ0 hτ1)).continuous
  have hopen : ∀ (q : ℂ), IsOpen (ball q (1 / 20)) := fun q => isOpen_ball
  have hopen' : IsOpen {z : ℂ | 19 / 20 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hcover : range (ι.comp (loop _ hτ0 hτ1)) ⊆ ball (0 : ℂ) (1 / 20) ∪
      (ball (1 / 2 : ℂ) (1 / 20) ∪ (ball (9 / 10 : ℂ) (1 / 20) ∪ {z : ℂ | 19 / 20 < ‖z‖})) := by
    rintro _ ⟨w, rfl⟩
    by_contra hnot
    simp only [mem_union, mem_ball, dist_eq_norm, sub_zero, mem_ofPred_eq, not_or,
      not_lt] at hnot
    exact hout w ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
  -- the loop lies near one of the three points or near the unit circle
  have hd1 : Disjoint (ball (0 : ℂ) (1 / 20))
      (ball (1 / 2 : ℂ) (1 / 20) ∪ (ball (9 / 10 : ℂ) (1 / 20) ∪ {z : ℂ | 19 / 20 < ‖z‖})) := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    rw [mem_ball, dist_zero_right] at hz
    rcases hz' with hz' | hz' | hz'
    · rw [mem_ball, dist_eq_norm] at hz'
      linarith [(norm_sub_axis z).1]
    · rw [mem_ball, dist_eq_norm] at hz'
      linarith [(norm_sub_axis z).2.2.1]
    · have hz2 : 19 / 20 < ‖z‖ := hz'
      linarith
  have hd2 : Disjoint (ball (1 / 2 : ℂ) (1 / 20))
      (ball (9 / 10 : ℂ) (1 / 20) ∪ {z : ℂ | 19 / 20 < ‖z‖}) := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    rw [mem_ball, dist_eq_norm] at hz
    rcases hz' with hz' | hz'
    · rw [mem_ball, dist_eq_norm] at hz'
      linarith [(norm_sub_axis z).2.2.2.2]
    · have hz2 : 19 / 20 < ‖z‖ := hz'
      linarith [(norm_sub_axis z).2.1]
  have hd3 : Disjoint (ball (9 / 10 : ℂ) (1 / 20)) {z : ℂ | 19 / 20 < ‖z‖} := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    rw [mem_ball, dist_eq_norm] at hz
    have hz2 : 19 / 20 < ‖z‖ := hz'
    linarith [(norm_sub_axis z).2.2.2.1]
  rcases hconn.subset_or_subset (hopen 0) ((hopen _).union ((hopen _).union hopen')) hd1 hcover
    with h | h
  · -- near the origin: seen from `1 / 2` the loop does not turn
    have hn := Disc.nullhomotopic_directionFrom_of_mem_closedBall (ι.comp (loop _ hτ0 hτ1))
      (c := 0) (r := 1 / 20) (by norm_num)
      (fun y => ball_subset_closedBall (h (mem_range_self y))) (p := 1 / 2)
      (by rw [mem_closedBall, dist_zero_right, norm_one_half]; norm_num)
    exact hAa (nullhomotopic_directionFrom_of_homotopic ι ha (hhom _ hτ0 hτ1) hn)
  rcases hconn.subset_or_subset (hopen _) ((hopen _).union hopen') hd2 h with h | h
  · -- near `1 / 2`: seen from the origin the loop does not turn
    have hn := Disc.nullhomotopic_directionFrom_of_mem_closedBall (ι.comp (loop _ hτ0 hτ1))
      (c := 1 / 2) (r := 1 / 20) (by norm_num)
      (fun y => ball_subset_closedBall (h (mem_range_self y))) (p := 0)
      (by rw [mem_closedBall, dist_comm, dist_zero_right, norm_one_half]; norm_num)
    exact hA0 (nullhomotopic_directionFrom_of_homotopic ι h0 (hhom _ hτ0 hτ1) hn)
  rcases hconn.subset_or_subset (hopen _) hopen' hd3 h with h | h
  · -- near `9 / 10`: seen from the origin the loop does not turn
    have hn := Disc.nullhomotopic_directionFrom_of_mem_closedBall
      (ι.comp (loop _ hτ0 hτ1)) (c := 9 / 10) (r := 1 / 20) (by norm_num)
      (fun y => ball_subset_closedBall (h (mem_range_self y))) (p := 0)
      (by rw [mem_closedBall, dist_comm, dist_zero_right, norm_nine_tenths]; norm_num)
    exact hA0 (nullhomotopic_directionFrom_of_homotopic ι h0 (hhom _ hτ0 hτ1) hn)
  · -- near the unit circle: the loop turns as often around `0` as around `9 / 10`
    have hseg : ∀ (s : unitInterval) (y : Circle),
        (ι.comp (loop _ hτ0 hτ1)) y ≠ 0 + (s : ℝ) * ((9 / 10 : ℂ) - 0) := by
      intro s y hy
      have h1 : 19 / 20 < ‖(ι.comp (loop _ hτ0 hτ1)) y‖ := h (mem_range_self y)
      rw [hy, zero_add, sub_zero, norm_mul, Complex.norm_real, norm_nine_tenths,
        Real.norm_of_nonneg s.2.1] at h1
      nlinarith [s.2.2]
    have h1 := Disc.homotopic_directionFrom (ι.comp (loop _ hτ0 hτ1)) 0 (9 / 10) hseg
    obtain ⟨y, hy⟩ := nullhomotopic_directionFrom_of_homotopic ι hb
      (hhom _ hτ0 hτ1).symm hBb
    exact hA0 (nullhomotopic_directionFrom_of_homotopic ι h0 (hhom _ hτ0 hτ1)
      ⟨y, h1.trans hy⟩)

end Coordinate

/-- The complex coordinate preserves the norm. -/
theorem norm_toComplex (v : EuclideanSpace ℝ (Fin 2)) : ‖toComplex v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, toComplex, ← Complex.mk_eq_add_mul_I, Complex.norm_eq_sqrt_sq_add_sq]

/-- The point of the plane with complex coordinate `z`. -/
noncomputable def ofComplex (z : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[z.re, z.im]

/-- The complex coordinate of the point with complex coordinate `z` is `z`. -/
theorem toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z := by
  simp [toComplex, ofComplex, Complex.re_add_im]

/-- A point of the plane is the point with its complex coordinate. -/
theorem ofComplex_toComplex (v : EuclideanSpace ℝ (Fin 2)) : ofComplex (toComplex v) = v := by
  ext i
  fin_cases i <;> simp [toComplex, ofComplex]

/-- The complex coordinate is injective. -/
theorem toComplex_injective : Function.Injective toComplex := fun v w h => by
  rw [← ofComplex_toComplex v, h, ofComplex_toComplex]

/-- The point of the plane with complex coordinate `z` depends continuously on `z`. -/
theorem continuous_ofComplex : Continuous ofComplex := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

/-- The complex coordinate of the point `(u, 0)` is `u`. -/
theorem toComplex_axis (u : ℝ) : toComplex !₂[u, 0] = u := by
  simp [toComplex]

/-- Three marked points of the disc on the real axis: the centre, `(1 / 2, 0)` and
`(9 / 10, 0)`. -/
def three : Set (ClosedBall 2) :=
  {x | x.val = 0 ∨ x.val = !₂[1 / 2, 0] ∨ x.val = !₂[9 / 10, 0]}

/-- The circle of radius `7 / 10` about the centre of the disc: it surrounds the marked points
`0` and `(1 / 2, 0)` and leaves `(9 / 10, 0)` outside. -/
def midCircle : Set (ClosedBall 2) := {x | ‖x.val‖ = 7 / 10}

/-- The open part of the disc with the three marked points removed. -/
theorem mem_interior_diff_three_iff (x : ClosedBall 2) :
    x ∈ (𝓡∂ 2).interior (ClosedBall 2) \ three ↔ ‖x.val‖ < 1 ∧ x.val ≠ 0 ∧
      x.val ≠ !₂[1 / 2, 0] ∧ x.val ≠ !₂[9 / 10, 0] := by
  rw [ClosedBall.interior_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 (Or.inl h), fun h => h2 (Or.inr (Or.inl h)),
      fun h => h2 (Or.inr (Or.inr h))⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_⟩
    rintro (h | h | h)
    · exact h2 h
    · exact h3 h
    · exact h4 h

/-- The set of the three marked points is finite. -/
theorem finite_three : three.Finite := by
  have h : ({0, !₂[1 / 2, 0], !₂[9 / 10, 0]} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by
    simp
  refine (h.preimage (f := ClosedBall.val) (fun x _ y _ hxy => ClosedBall.ext hxy)).subset ?_
  rintro x (hx | hx | hx) <;> simp [hx]

/-- The circle of radius `7 / 10` lies in the open part of the disc, off the marked points. -/
theorem midCircle_subset : midCircle ⊆ (𝓡∂ 2).interior (ClosedBall 2) \ three := by
  intro x hx
  have hx' : ‖x.val‖ = 7 / 10 := hx
  rw [mem_interior_diff_three_iff]
  refine ⟨by rw [hx']; norm_num, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, norm_zero] at hx'
    norm_num at hx'
  · rw [h, norm_axis] at hx'
    norm_num at hx'
  · rw [h, norm_axis] at hx'
    norm_num at hx'

/-- The complex coordinate on the open part of the disc with the three marked points
removed. -/
noncomputable def coordinate : C(↥((𝓡∂ 2).interior (ClosedBall 2) \ three), ℂ) :=
  ⟨fun x => toComplex x.1.val,
    continuous_toComplex.comp (ClosedBall.continuous_val.comp continuous_subtype_val)⟩

/-- The circle of radius `7 / 10` is a simple closed curve of the disc. -/
theorem isSimpleClosedCurve_midCircle : IsSimpleClosedCurve midCircle := by
  have hn : ∀ w : Circle, ‖ofComplex (((7 / 10 : ℝ) : ℂ) * (w : ℂ))‖ = 7 / 10 := by
    intro w
    rw [← norm_toComplex, toComplex_ofComplex, norm_mul, Complex.norm_real, Circle.norm_coe,
      mul_one]
    norm_num
  refine ⟨fun w => ClosedBall.mk (ofComplex (((7 / 10 : ℝ) : ℂ) * (w : ℂ)))
    (by rw [hn]; norm_num), ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact Continuous.subtype_mk (continuous_ofComplex.comp (by fun_prop)) _
    · intro w w' h
      have h2 := congrArg (fun x : ClosedBall 2 => toComplex x.val) h
      simp only [ClosedBall.val_mk, toComplex_ofComplex] at h2
      have h3 : ((7 / 10 : ℝ) : ℂ) ≠ 0 := by norm_num
      exact Circle.ext (mul_left_cancel₀ h3 h2)
  · ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact hn w
    · intro hx
      have hx' : ‖x.val‖ = 7 / 10 := hx
      have hz : ‖toComplex x.val / ((7 / 10 : ℝ) : ℂ)‖ = 1 := by
        rw [norm_div, norm_toComplex, hx', Complex.norm_real]
        norm_num
      refine ⟨⟨toComplex x.val / ((7 / 10 : ℝ) : ℂ), mem_sphere_zero_iff_norm.2 hz⟩,
        ClosedBall.ext ?_⟩
      rw [ClosedBall.val_mk]
      have h3 : ((7 / 10 : ℝ) : ℂ) ≠ 0 := by norm_num
      change ofComplex (((7 / 10 : ℝ) : ℂ) * (toComplex x.val / ((7 / 10 : ℝ) : ℂ))) = x.val
      rw [mul_div_cancel₀ _ h3, ofComplex_toComplex]

/-- The complex coordinate sends the circle of radius `7 / 10` of the open part of the disc
onto the circle of radius `7 / 10` of the plane. -/
theorem coordinate_image_midCircle :
    coordinate '' (Subtype.val ⁻¹' midCircle) = sphere (0 : ℂ) (7 / 10) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x.1.val‖ = 7 / 10 := hx
    rw [mem_sphere_zero_iff_norm]
    change ‖toComplex x.1.val‖ = 7 / 10
    rw [norm_toComplex, hx']
  · intro hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hn : ‖ofComplex z‖ = 7 / 10 := by
      rw [← norm_toComplex, toComplex_ofComplex, hz]
    have hm : ClosedBall.mk (ofComplex z) (by rw [hn]; norm_num) ∈ midCircle := hn
    exact ⟨⟨_, midCircle_subset hm⟩, hm, toComplex_ofComplex z⟩

/-- The circle of radius `7 / 10` is a system of essential curves of the disc with the three
marked points `0`, `(1 / 2, 0)` and `(9 / 10, 0)`: it is not contractible, since it winds around
the centre, and it is not peripheral, since two marked points lie inside it and the third
outside. -/
theorem isEssentialCurveSystem_midCircle :
    IsEssentialCurveSystem (𝓡∂ 2) three midCircle := by
  have h0 : ∀ x : ↥((𝓡∂ 2).interior (ClosedBall 2) \ three), coordinate x ≠ 0 := fun x =>
    toComplex_ne_zero ((mem_interior_diff_three_iff x.1).1 x.2).2.1
  have ha : ∀ x : ↥((𝓡∂ 2).interior (ClosedBall 2) \ three), coordinate x ≠ 1 / 2 := by
    intro x h
    refine ((mem_interior_diff_three_iff x.1).1 x.2).2.2.1 (toComplex_injective ?_)
    rw [toComplex_axis]
    rw [show coordinate x = toComplex x.1.val from rfl] at h
    rw [h]
    push_cast
    ring
  have hb : ∀ x : ↥((𝓡∂ 2).interior (ClosedBall 2) \ three), coordinate x ≠ 9 / 10 := by
    intro x h
    refine ((mem_interior_diff_three_iff x.1).1 x.2).2.2.2 (toComplex_injective ?_)
    rw [toComplex_axis]
    rw [show coordinate x = toComplex x.1.val from rfl] at h
    rw [h]
    push_cast
    ring
  have hinj : Function.Injective coordinate := fun x y h =>
    Subtype.ext (ClosedBall.ext (toComplex_injective h))
  have hK : IsCompact {x : ↥((𝓡∂ 2).interior (ClosedBall 2) \ three) |
      1 / 20 ≤ ‖coordinate x‖ ∧ 1 / 20 ≤ ‖coordinate x - 1 / 2‖ ∧
        1 / 20 ≤ ‖coordinate x - 9 / 10‖ ∧ ‖coordinate x‖ ≤ 19 / 20} := by
    have hc : Continuous fun x : ClosedBall 2 => toComplex x.val :=
      continuous_toComplex.comp ClosedBall.continuous_val
    have hclosed : IsClosed {x : ClosedBall 2 | 1 / 20 ≤ ‖toComplex x.val‖ ∧
        1 / 20 ≤ ‖toComplex x.val - 1 / 2‖ ∧ 1 / 20 ≤ ‖toComplex x.val - 9 / 10‖ ∧
          ‖toComplex x.val‖ ≤ 19 / 20} :=
      (isClosed_le continuous_const hc.norm).inter
        ((isClosed_le continuous_const (hc.sub continuous_const).norm).inter
          ((isClosed_le continuous_const (hc.sub continuous_const).norm).inter
            (isClosed_le hc.norm continuous_const)))
    rw [Subtype.isCompact_iff]
    convert hclosed.isCompact using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hx1 : 1 / 20 ≤ ‖toComplex x.val‖ := hx.1
      have hx2 : 1 / 20 ≤ ‖toComplex x.val - 1 / 2‖ := hx.2.1
      have hx3 : 1 / 20 ≤ ‖toComplex x.val - 9 / 10‖ := hx.2.2.1
      have hx4 : ‖toComplex x.val‖ ≤ 19 / 20 := hx.2.2.2
      refine ⟨⟨x, (mem_interior_diff_three_iff x).2 ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩,
        hx, rfl⟩
      · rw [← norm_toComplex]
        linarith
      · rw [norm_toComplex, h, norm_zero] at hx1
        norm_num at hx1
      · rw [h, toComplex_axis] at hx2
        norm_num at hx2
      · rw [h, toComplex_axis] at hx3
        norm_num at hx3
  refine isEssentialCurveSystem_of_essential midCircle_subset ⟨?_, ?_, ?_⟩
  · rw [← EssentialCurve.isSimpleClosedCurve_image_val_iff,
      EssentialCurve.image_val_preimage midCircle_subset]
    exact isSimpleClosedCurve_midCircle
  · exact not_isContractibleCurve_of_coordinate coordinate hinj h0 (by norm_num)
      coordinate_image_midCircle
  · exact not_isPeripheralLoop_of_coordinate coordinate hinj h0 ha hb hK
      coordinate_image_midCircle

/-- The twist by a whole number of turns fixes the three marked points. -/
theorem twist_apply_of_mem_three (m : ℤ) {x : ClosedBall 2} (hx : x ∈ three) :
    twist m x = x := by
  refine ClosedBall.ext ?_
  rw [twist_val]
  rcases hx with hx | hx | hx
  · rw [hx, planeTwist, rot_zero_right]
  · rw [planeTwist_of_le _ (by rw [hx, norm_base]; norm_num), mul_comm, rot_int_mul_two_pi]
  · exact planeTwist_of_ge _ (by rw [hx, norm_axis]; norm_num)

/-- The twist by a whole number of turns maps the set of the three marked points onto
itself. -/
theorem twist_image_three (m : ℤ) : twist m '' three = three := by
  refine Subset.antisymm ?_ fun x hx => ⟨x, hx, twist_apply_of_mem_three m hx⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [twist_apply_of_mem_three m hx]
  exact hx

/-- Every twist maps the circle of radius `7 / 10` onto itself. -/
theorem twist_image_midCircle (s : ℝ) : twist s '' midCircle = midCircle := by
  have h : ∀ (r : ℝ) (x : ClosedBall 2), x ∈ midCircle → twist r x ∈ midCircle := by
    intro r x hx
    change ‖(twist r x).val‖ = 7 / 10
    rw [twist_val, norm_planeTwist]
    exact hx
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact h s x hx
  · refine ⟨twist (-s) x, h (-s) x hx, ?_⟩
    rw [← Homeomorph.mul_apply, ← twist_add, add_neg_cancel, twist_zero, Homeomorph.one_apply]

/-- The twist by one full turn belongs to the diffeomorphism group of the disc with the three
marked points. -/
theorem twist_one_mem_diffeoGroup_three (o : Orientation (𝓡∂ 2) (ClosedBall 2)) :
    twist 1 ∈ diffeoGroup o three :=
  twist_mem_diffeoGroup o (by
    have h := twist_image_three 1
    rwa [Int.cast_one] at h)

/-- With the three marked points, no non-trivial power of the twist by one full turn is
isotopic to the identity through homeomorphisms preserving the marked points, even when the
boundary is free to move: the twist turns the marked point `(1 / 2, 0)` once around the centre
and leaves `(9 / 10, 0)` in place. -/
theorem not_smoothIsotopicThrough_twist_one_pow_three
    {G : Subgroup (ClosedBall 2 ≃ₜ ClosedBall 2)} (hG : G ≤ Homeomorph.preserving three) {k : ℕ}
    (hk : k ≠ 0) : ¬ SmoothIsotopicThrough (𝓡∂ 2) G (twist 1 ^ k) 1 := by
  rw [twist_pow, mul_one]
  refine not_smoothIsotopicThrough_twist finite_three.countable hG (a := 1 / 2) (b := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (fun x hx => Or.inl hx)
    (fun x hx => Or.inr (Or.inl hx)) (fun x hx => Or.inl (Or.inr (Or.inr hx))) ?_
    (Nat.cast_ne_zero.2 hk)
  rw [profile_base, profile_of_ge (by rw [norm_axis]; norm_num)]
  exact zero_ne_one

end DiscBraid

open Manifold.ClosedBallTwist

/-- The setting of braids: on the closed unit disc with finitely many marked points, none of
them on the boundary circle, a mapping class is pseudo-Anosov exactly when it is neither
reducible nor periodic.  The disc is a surface of finite type, of genus zero with one boundary
circle. -/
theorem isPseudoAnosov_disc_iff (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2))
    (P : Set (Manifold.ClosedBall 2)) (hP : P.Finite) (hP1 : ∀ x ∈ P, ‖x.val‖ < 1)
    (φ : Mod o P) :
    Mod.IsPseudoAnosov φ ↔ ¬ Mod.IsReducible φ ∧ ¬ Mod.IsPeriodic φ :=
  ⟨fun h => ⟨h.not_isReducible, h.not_isPeriodic⟩,
    fun h => ⟨⟨0, 1, 0, DiscBraid.isOfType_closedBall⟩, hP,
      fun x hx => Manifold.ClosedBall.interior_eq (n := 2) ▸ hP1 x hx, h.1, h.2⟩⟩

/-- On the closed unit disc with a marked point on the boundary circle no mapping class is
pseudo-Anosov: the marked points of a braid are punctures of the open disc. -/
theorem not_isPseudoAnosov_disc_of_boundary_marked
    (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) (P : Set (Manifold.ClosedBall 2))
    (x : Manifold.ClosedBall 2) (hx : x ∈ P) (hx1 : ‖x.val‖ = 1) (φ : Mod o P) :
    ¬ Mod.IsPseudoAnosov φ := by
  intro h
  have h1 : x ∈ (𝓡∂ 2).interior (Manifold.ClosedBall 2) := h.subset_interior hx
  rw [Manifold.ClosedBall.interior_eq] at h1
  exact absurd hx1 (ne_of_lt h1)

/-- The rotation of the punctures of the disc, which is the picture of the braid `σ₁ ⋯ σₙ₋₁`.
Mark `n` points evenly spaced on the circle of radius `1 / 2` of the closed unit disc and turn
the circle of radius `r` by the angle `2π / n` times `ρ(2 - 3r²)`, for a smooth step `ρ` from
`0` to `1`.  The inner disc `r² ≤ 1 / 3` is rotated rigidly by one `n`-th of a turn, which
permutes the marked points cyclically, and the collar `r² ≥ 2 / 3` of the boundary circle stays
fixed.  The `n`-th power is the full twist along the boundary, and an isotopy that fixes the
marked points and rotates the boundary circle undoes it.  So the class is periodic, as a root
of the full twist should be, and it is not pseudo-Anosov. -/
theorem isPeriodic_disc_rotation (n : ℕ) (hn : n ≠ 0)
    (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) :
    ∃ f : diffeoGroup o {x : Manifold.ClosedBall 2 |
        ∃ k : ℤ, x.val = rot (2 * Real.pi * k / n) !₂[1 / 2, 0]},
      (∀ x : Manifold.ClosedBall 2, ((f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) x).val =
        rot (2 * Real.pi / n * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) x.val) ∧
      (∀ x : Manifold.ClosedBall 2,
        (((f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) ^ n) x).val =
          rot (2 * Real.pi * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) x.val) ∧
      Mod.IsPeriodic (QuotientGroup.mk f : Mod o _) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o _) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h : Mod.IsPeriodic (QuotientGroup.mk (⟨twist (1 / n),
      DiscBraid.twist_one_div_mem_diffeoGroup o hn⟩ : diffeoGroup o (DiscBraid.marked n)) :
        Mod o (DiscBraid.marked n)) := by
    rw [Mod.isPeriodic_mk_iff]
    exact ⟨n, hn, DiscBraid.smoothIsotopicThrough_twist_one_div_pow o hn
      fun x hx => DiscBraid.norm_sq_le_of_mem_marked hx⟩
  refine ⟨⟨twist (1 / n), DiscBraid.twist_one_div_mem_diffeoGroup o hn⟩, fun x => ?_,
    fun x => ?_, h, h.not_isPseudoAnosov⟩
  · change rot (2 * Real.pi * (1 / n) * profile x.val) x.val = rot _ x.val
    congr 1
    rw [profile]
    ring
  · change ((twist (1 / n) ^ n) x).val = rot _ x.val
    rw [DiscBraid.twist_pow, mul_one_div, div_self hn']
    change rot (2 * Real.pi * 1 * profile x.val) x.val = rot _ x.val
    congr 1
    rw [profile]
    ring

/-- The rotation of `n` punctures of the disc about a further puncture at the centre, which is
the picture of the braid `σ₁ ⋯ σₙ σ₁` on `n + 1` strands.  Mark the centre of the closed unit
disc and `n` points evenly spaced on the circle of radius `1 / 2`, and turn the circle of radius
`r` by the angle `2π / n` times `ρ(2 - 3r²)` as before.  The class is periodic, its `n`-th power
being the full twist along the boundary; it has infinite order in the mapping class group,
whose isotopies fix the boundary; and it is not pseudo-Anosov. -/
theorem isPeriodic_disc_rotation_centre (n : ℕ) (hn : n ≠ 0)
    (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) :
    ∃ f : diffeoGroup o {x : Manifold.ClosedBall 2 |
        x.val = 0 ∨ ∃ k : ℤ, x.val = rot (2 * Real.pi * k / n) !₂[1 / 2, 0]},
      (∀ x : Manifold.ClosedBall 2, ((f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) x).val =
        rot (2 * Real.pi / n * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) x.val) ∧
      Mod.IsPeriodic (QuotientGroup.mk f : Mod o _) ∧
      ¬ IsOfFinOrder (QuotientGroup.mk f : Mod o _) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o _) := by
  have h : Mod.IsPeriodic (QuotientGroup.mk (⟨twist (1 / n),
      DiscBraid.twist_one_div_mem_diffeoGroup_centre o hn⟩ :
        diffeoGroup o (DiscBraid.centre ∪ DiscBraid.marked n)) :
          Mod o (DiscBraid.centre ∪ DiscBraid.marked n)) := by
    rw [Mod.isPeriodic_mk_iff]
    refine ⟨n, hn, DiscBraid.smoothIsotopicThrough_twist_one_div_pow o hn fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact DiscBraid.norm_sq_le_of_mem_centre hx
    · exact DiscBraid.norm_sq_le_of_mem_marked hx
  refine ⟨⟨twist (1 / n), DiscBraid.twist_one_div_mem_diffeoGroup_centre o hn⟩, fun x => ?_, h,
    DiscBraid.not_isOfFinOrder_mk_twist_centre o hn, h.not_isPseudoAnosov⟩
  change rot (2 * Real.pi * (1 / n) * profile x.val) x.val = rot _ x.val
  congr 1
  rw [profile]
  ring

/-- A reducible braid on three strands: the full twist of two of them.  Let `P` consist of the
centre and the points `(1 / 2, 0)` and `(9 / 10, 0)` of the closed unit disc, three punctures
on the real axis, and let `C` be the circle of radius `7 / 10`, which surrounds the first two
and leaves the third outside.  Turn the circle of radius `r` by the angle `2π ρ(2 - 3r²)`, for
a smooth step `ρ` from `0` to `1`: this is the Dehn twist along `C`.  It fixes the marked
points and maps `C` onto itself.  The circle `C` is a system of essential curves: it is not
contractible, because it winds around the centre, and not peripheral, because a punctured disc
bounded by it would have to run to a single marked point or to the boundary, while two marked
points lie inside it and one outside.  So the class is reducible.  It is not periodic, even
though isotopies may move the boundary: every power turns the marked point `(1 / 2, 0)` around
the centre and leaves `(9 / 10, 0)` in place.  It is not pseudo-Anosov. -/
theorem isReducible_disc_twist (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2))
    (P C : Set (Manifold.ClosedBall 2))
    (hP : P = {x | x.val = 0 ∨ x.val = !₂[1 / 2, 0] ∨ x.val = !₂[9 / 10, 0]})
    (hC : C = {x | ‖x.val‖ = 7 / 10}) :
    ∃ f : diffeoGroup o P,
      (∀ x : Manifold.ClosedBall 2, ((f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) x).val =
        rot (2 * Real.pi * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) x.val) ∧
      (f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) '' C = C ∧
      IsEssentialCurveSystem (𝓡∂ 2) P C ∧
      Mod.IsReducible (QuotientGroup.mk f : Mod o P) ∧
      ¬ Mod.IsPeriodic (QuotientGroup.mk f : Mod o P) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o P) := by
  subst hP hC
  have h : Mod.IsReducible (QuotientGroup.mk (⟨twist 1,
      DiscBraid.twist_one_mem_diffeoGroup_three o⟩ : diffeoGroup o DiscBraid.three) :
        Mod o DiscBraid.three) :=
    ⟨_, rfl, DiscBraid.midCircle, DiscBraid.isEssentialCurveSystem_midCircle,
      DiscBraid.twist_image_midCircle 1⟩
  refine ⟨⟨twist 1, DiscBraid.twist_one_mem_diffeoGroup_three o⟩, fun x => ?_,
    DiscBraid.twist_image_midCircle 1, DiscBraid.isEssentialCurveSystem_midCircle, h, ?_,
    h.not_isPseudoAnosov⟩
  · change rot (2 * Real.pi * 1 * profile x.val) x.val = rot _ x.val
    congr 1
    rw [profile]
    ring
  · rw [Mod.isPeriodic_mk_iff]
    rintro ⟨k, hk, hiso⟩
    exact DiscBraid.not_smoothIsotopicThrough_twist_one_pow_three inf_le_right hk hiso

end Disc

section FourMarked

open Metric Surface.ThreePointPlane

/-- A homeomorphism of the plane under which no part of the finite set `P` but the empty one and
`P` itself is invariant maps no essential simple closed curve of the plane with marked points `P`
onto itself: the marked points inside the curve form an invariant part. -/
theorem isContractibleCurve_or_isPeripheralLoop_of_image_eq {P : Set ℂ} {g : ℂ ≃ₜ ℂ}
    (hP : P.Finite) (hgP : g '' P = P) (hg : ∀ A ⊆ P, g '' A = A → A = ∅ ∨ A = P)
    {c : Set ↥(𝓘(ℝ, ℂ).interior ℂ \ P)} (hc : IsSimpleClosedCurve c)
    (hgc : g '' (Subtype.val '' c) = Subtype.val '' c) :
    IsContractibleCurve c ∨ IsPeripheralLoop c := by
  obtain ⟨γ, hγ, rfl⟩ := hc
  have hJ : Jordan.IsJordanCurve (Subtype.val '' range γ) :=
    ⟨fun z => (γ z : ℂ), continuous_subtype_val.comp hγ.continuous,
      Subtype.val_injective.comp hγ.injective, by rw [← range_comp]; rfl⟩
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  -- the curve in the coordinate in which it is the unit circle
  let e : ↥(𝓘(ℝ, ℂ).interior ℂ \ P) ≃ₜ ↥(Ψ '' P)ᶜ := Ψ.subtype fun z => by
    simp [ModelWithCorners.interior_eq_univ]
  have hS : sphere (0 : ℂ) 1 ⊆ (Ψ '' P)ᶜ := by
    rw [← hΨ]
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩ ⟨y, hy, hyx⟩
    exact x.2.2 (Ψ.injective hyx ▸ hy)
  have he : e '' range γ = {x : ↥(Ψ '' P)ᶜ | (x : ℂ) ∈ sphere (0 : ℂ) 1} := by
    ext x
    rw [mem_ofPred_eq, ← hΨ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
      exact ⟨y, hy, Subtype.ext hyx⟩
  -- the marked points inside the curve are invariant
  have hin : g '' (P ∩ Jordan.inside (Subtype.val '' range γ)) =
      P ∩ Jordan.inside (Subtype.val '' range γ) := by
    rw [image_inter g.injective, hgP, ← Jordan.inside_image, hgc]
  have hΨin : Ψ '' Jordan.inside (Subtype.val '' range γ) = ball 0 1 := by
    rw [← Jordan.inside_image, hΨ, Jordan.inside_sphere one_pos]
  rcases hg _ inter_subset_left hin with h | h
  · left
    have hd : BoundsDisk {x : ↥(Ψ '' P)ᶜ | (x : ℂ) ∈ sphere (0 : ℂ) 1} := by
      rw [boundsDisk_round_circle_iff one_pos hS, ← ball_union_sphere]
      refine union_subset ?_ hS
      rintro w hw ⟨z, hz, rfl⟩
      rw [← hΨin] at hw
      obtain ⟨y, hy, hyz⟩ := hw
      exact notMem_empty z (h ▸ ⟨hz, Ψ.injective hyz ▸ hy⟩)
    rw [← he, boundsDisk_image_homeomorph] at hd
    exact hd.isContractibleCurve
  · right
    have hp : IsPeripheralLoop {x : ↥(Ψ '' P)ᶜ | (x : ℂ) ∈ sphere (0 : ℂ) 1} := by
      rw [isPeripheralLoop_round_circle_iff (by rw [compl_compl]; exact hP.image Ψ) one_pos hS,
        compl_compl, ← hΨin]
      exact Or.inr (image_mono (inter_eq_left.1 h))
    rw [← he] at hp
    have h' := hp.image_homeomorph e.symm
    rwa [← image_comp, e.symm_comp_self, image_id] at h'

/-- The rotation of the plane by `t` half turns after `t` half turns inside the circle of radius
`3 / 2` about `2`. -/
noncomputable def exchange (t : ℝ) : ℂ ≃ₜ ℂ :=
  (rotation (Circle.exp (Real.pi * t))).toHomeomorph * turn 2 (3 / 2) (t / 2)

/-- The value of the exchange. -/
theorem exchange_apply (t : ℝ) (z : ℂ) :
    exchange t z = Circle.exp (Real.pi * t) * turnFun 2 (3 / 2) (t / 2) z :=
  rfl

/-- The exchange is smooth in the number of half turns and the point together. -/
theorem contDiff_exchange : ContDiff ℝ ∞ fun p : ℝ × ℂ => exchange p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => turnFun 2 (3 / 2) (p.1 / 2) p.2 :=
    contDiff_iff_contDiffAt.2 fun _ => contDiffAt_turnFun contDiffAt_const contDiffAt_const
      (contDiffAt_fst.div_const 2) contDiffAt_snd (by norm_num)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp ((Real.pi * p.1 : ℝ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const).cexp
  exact h2.mul h1

/-- The inverse of the exchange is smooth. -/
theorem contDiff_exchange_symm (t : ℝ) : ContDiff ℝ ∞ (exchange t).symm := by
  have h1 : ContDiff ℝ ∞ (turnFun 2 (3 / 2) (-(t / 2))) :=
    contDiff_iff_contDiffAt.2 fun _ => contDiffAt_turnFun contDiffAt_const contDiffAt_const
      contDiffAt_const contDiffAt_id (by norm_num)
  exact h1.comp (rotation (Circle.exp (Real.pi * t))).symm.contDiff

/-- Inside the circle the exchange turns by half a turn about `2` and then about `0`. -/
theorem exchange_one_of_le {z : ℂ} (hz : ‖z - 2‖ ≤ 11 / 8) : exchange 1 z = z - 4 := by
  rw [exchange_apply, turnFun, turnProfile_of_le (by linarith), Circle.coe_exp]
  rw [show ((2 * Real.pi * (1 / 2) * 1 : ℝ) : ℂ) = Real.pi by push_cast; ring, mul_one,
    Complex.exp_pi_mul_I]
  ring

/-- Outside it turns by half a turn about `0`. -/
theorem exchange_one_of_ge {z : ℂ} (hz : 13 / 8 ≤ ‖z - 2‖) : exchange 1 z = -z := by
  rw [exchange_apply, turnFun, turnProfile_of_ge (by linarith), Circle.coe_exp, mul_one,
    Complex.exp_pi_mul_I, mul_zero]
  simp

/-- The exchange carries the distance from `2` to the distance from `-2`. -/
theorem norm_exchange_one_add (z : ℂ) : ‖exchange 1 z + 2‖ = ‖z - 2‖ := by
  rw [exchange_apply, Circle.coe_exp, mul_one, Complex.exp_pi_mul_I, ← norm_neg,
    ← norm_turnFun_sub 2 (3 / 2) (1 / 2) z]
  congr 1
  ring

/-- The exchange carries the circle of radius `3 / 2` about `2` onto the one about `-2`. -/
theorem exchange_one_image_right : exchange 1 '' sphere 2 (3 / 2) = sphere (-2) (3 / 2) := by
  ext w
  obtain ⟨z, rfl⟩ := (exchange 1).surjective w
  rw [(exchange 1).injective.mem_set_image, mem_sphere_iff_norm, mem_sphere_iff_norm,
    sub_neg_eq_add, norm_exchange_one_add]

/-- The exchange carries the circle of radius `3 / 2` about `-2` onto the one about `2`. -/
theorem exchange_one_image_left : exchange 1 '' sphere (-2) (3 / 2) = sphere 2 (3 / 2) := by
  have h : ∀ z ∈ sphere (-2 : ℂ) (3 / 2), exchange 1 z = -z := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    have h4 := norm_sub_le (z - -2) (z - 2)
    rw [hz, show z - -2 - (z - 2) = 4 by ring] at h4
    norm_num at h4
    exact exchange_one_of_ge (by linarith)
  rw [image_congr h, image_neg_eq_neg, neg_sphere, neg_neg]

/-- The exchange permutes the four marked points `±1`, `±3` in a cycle. -/
theorem exchange_one_marked : exchange 1 1 = -3 ∧ exchange 1 (-3) = 3 ∧ exchange 1 3 = -1 ∧
    exchange 1 (-1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exchange_one_of_le (by norm_num)]
    norm_num
  · rw [exchange_one_of_ge (by norm_num), neg_neg]
  · rw [exchange_one_of_le (by norm_num)]
    norm_num
  · rw [exchange_one_of_ge (by norm_num), neg_neg]

/-- The exchange preserves the set of the four marked points. -/
theorem exchange_one_image_marked :
    exchange 1 '' ({-3, -1, 1, 3} : Set ℂ) = ({-3, -1, 1, 3} : Set ℂ) := by
  obtain ⟨h1, h2, h3, h4⟩ := exchange_one_marked
  rw [image_insert_eq, image_insert_eq, image_insert_eq, image_singleton, h1, h2, h3, h4]
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- The exchange is an orientation-preserving diffeomorphism that preserves the marked points. -/
theorem exchange_one_mem (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    exchange 1 ∈ diffeoGroup o ({-3, -1, 1, 3} : Set ℂ) := by
  refine ⟨⟨⟨?_, (contDiff_exchange_symm 1).contMDiff, preserves_of_family o contDiff_exchange
    contDiff_exchange_symm ?_ 1⟩, fun x hx => ?_⟩, exchange_one_image_marked⟩
  · exact (contDiff_exchange.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  · ext z
    rw [exchange_apply, zero_div, turnFun_zero, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul]
    rfl
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- No part of the four marked points but the empty one and the whole is invariant. -/
theorem eq_empty_or_eq_of_image_eq {g : ℂ ≃ₜ ℂ}
    (hg : ∀ p ∈ ({-3, -1, 1, 3} : Set ℂ), g p = exchange 1 p) {A : Set ℂ}
    (hA : A ⊆ {-3, -1, 1, 3}) (h : g '' A = A) : A = ∅ ∨ A = {-3, -1, 1, 3} := by
  obtain ⟨h1, h2, h3, h4⟩ := exchange_one_marked
  have hs : ∀ p ∈ A, exchange 1 p ∈ A := fun p hp => by
    rw [← hg p (hA hp), ← h]
    exact mem_image_of_mem g hp
  have e1 : (1 : ℂ) ∈ A → (-3 : ℂ) ∈ A := fun h => h1 ▸ hs 1 h
  have e2 : (-3 : ℂ) ∈ A → (3 : ℂ) ∈ A := fun h => h2 ▸ hs (-3) h
  have e3 : (3 : ℂ) ∈ A → (-1 : ℂ) ∈ A := fun h => h3 ▸ hs 3 h
  have e4 : (-1 : ℂ) ∈ A → (1 : ℂ) ∈ A := fun h => h4 ▸ hs (-1) h
  rcases A.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · exact Or.inl h0
  · right
    have hall : (-3 : ℂ) ∈ A ∧ (-1 : ℂ) ∈ A ∧ (1 : ℂ) ∈ A ∧ (3 : ℂ) ∈ A := by
      have hp' := hA hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp'
      rcases hp' with rfl | rfl | rfl | rfl <;> tauto
    refine hA.antisymm ?_
    rintro z (rfl | rfl | rfl | rfl)
    exacts [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]

/-- A round circle of the plane with marked points that runs around a marked point is not
contractible. -/
theorem not_isContractibleCurve_sphere {P : Set ℂ} {c p : ℂ} {r : ℝ} (hp : p ∈ P)
    (hpc : p ∈ ball c r) (hS : sphere c r ⊆ 𝓘(ℝ, ℂ).interior ℂ \ P) :
    ¬ IsContractibleCurve (Subtype.val ⁻¹' sphere c r : Set ↥(𝓘(ℝ, ℂ).interior ℂ \ P)) := by
  rintro ⟨γ, hγ, hr, hn⟩
  let ι : C(↥(𝓘(ℝ, ℂ).interior ℂ \ P), ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : ∀ x, ι x ≠ p := fun x h => x.2.2 (mem_of_eq_of_mem (show (x : ℂ) = p from h) hp)
  have hrange : range (ι.comp γ) = sphere c r := by
    rw [ContinuousMap.coe_comp, range_comp, hr]
    exact EssentialCurve.image_val_preimage hS
  exact Disc.not_nullhomotopic_directionFrom_of_mem_ball (ι.comp γ)
    (Subtype.val_injective.comp hγ.injective) hrange hpc (fun w => hι _)
    (hn.comp_right (Disc.directionFrom p ι hι))

/-- With the four marked points `±1`, `±3`, the circle of radius `3 / 2` about `2` or `-2` is
essential: two marked points lie inside and two outside. -/
theorem essential_sphere {c : ℂ} (hc : c = 2 ∨ c = -2) :
    sphere c (3 / 2) ⊆ 𝓘(ℝ, ℂ).interior ℂ \ {-3, -1, 1, 3} ∧
      IsSimpleClosedCurve (Subtype.val ⁻¹' sphere c (3 / 2) :
        Set ↥(𝓘(ℝ, ℂ).interior ℂ \ {-3, -1, 1, 3})) ∧
      ¬ IsContractibleCurve (Subtype.val ⁻¹' sphere c (3 / 2) :
        Set ↥(𝓘(ℝ, ℂ).interior ℂ \ {-3, -1, 1, 3})) ∧
      ¬ IsPeripheralLoop (Subtype.val ⁻¹' sphere c (3 / 2) :
        Set ↥(𝓘(ℝ, ℂ).interior ℂ \ {-3, -1, 1, 3})) := by
  have hU : (𝓘(ℝ, ℂ).interior ℂ \ ({-3, -1, 1, 3} : Set ℂ))ᶜ = {-3, -1, 1, 3} := by
    rw [ModelWithCorners.interior_eq_univ, ← compl_eq_univ_sdiff, compl_compl]
  have hS : sphere c (3 / 2) ⊆ 𝓘(ℝ, ℂ).interior ℂ \ ({-3, -1, 1, 3} : Set ℂ) := by
    rw [← compl_subset_compl, hU]
    rintro z hz hzc
    rw [mem_sphere_iff_norm] at hzc
    rcases hc with rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> norm_num at hzc
  have hin : ∃ p ∈ ({-3, -1, 1, 3} : Set ℂ), p ∈ ball c (3 / 2) ∧
      ∃ q ∈ ({-3, -1, 1, 3} : Set ℂ), q ∈ ball c (3 / 2) ∧ p ≠ q ∧ -p ∉ ball c (3 / 2) := by
    rcases hc with rfl | rfl
    · exact ⟨1, by simp, by rw [mem_ball_iff_norm]; norm_num, 3, by simp,
        by rw [mem_ball_iff_norm]; norm_num, by norm_num, by rw [mem_ball_iff_norm]; norm_num⟩
    · exact ⟨-1, by simp, by rw [mem_ball_iff_norm]; norm_num, -3, by simp,
        by rw [mem_ball_iff_norm]; norm_num, by norm_num, by rw [mem_ball_iff_norm]; norm_num⟩
  obtain ⟨p, hp, hpc, q, hq, hqc, hpq, hpn⟩ := hin
  refine ⟨hS, isSimpleClosedCurve_round_circle (by norm_num) hS,
    not_isContractibleCurve_sphere hp hpc hS, fun h => ?_⟩
  rcases (isPeripheralLoop_round_circle_iff (by rw [hU]; simp) (by norm_num) hS).1 h with
    ⟨v, hv⟩ | h
  · rw [hU] at hv
    have h1 : p ∈ ({v} : Set ℂ) := hv ▸ ⟨hp, hpc⟩
    have h2 : q ∈ ({v} : Set ℂ) := hv ▸ ⟨hq, hqc⟩
    exact hpq (h1.trans h2.symm)
  · rw [hU] at h
    refine hpn (h ?_)
    rcases hp with rfl | rfl | rfl | rfl <;> simp

/-- With the four marked points `±1`, `±3`, the circles of radius `3 / 2` about `2` and `-2` form a
system of essential curves. -/
theorem isEssentialCurveSystem_two_spheres :
    IsEssentialCurveSystem 𝓘(ℝ, ℂ) ({-3, -1, 1, 3} : Set ℂ)
      (sphere 2 (3 / 2) ∪ sphere (-2) (3 / 2)) := by
  have h := isEssentialCurveSystem_iUnion (I := 𝓘(ℝ, ℂ)) (P := ({-3, -1, 1, 3} : Set ℂ)) (n := 2)
    two_ne_zero (fun i => sphere (if i = 0 then 2 else -2 : ℂ) (3 / 2))
    (fun i => (essential_sphere (by split_ifs <;> simp)).2)
    (fun i => (essential_sphere (by split_ifs <;> simp)).1) ?_
  · convert h using 1
    ext z
    simp [Fin.exists_fin_two]
  · have hd : Disjoint (sphere (2 : ℂ) (3 / 2)) (sphere (-2) (3 / 2)) := by
      refine Set.disjoint_left.2 fun z hz hz' => ?_
      rw [mem_sphere_iff_norm] at hz hz'
      have h4 := norm_sub_le (z - -2) (z - 2)
      rw [hz, hz', show z - -2 - (z - 2) = 4 by ring] at h4
      norm_num at h4
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end FourMarked

/-- The curves of a system may be permuted.  In the plane with the four marked points `±1`, `±3`,
turn the inside of the circle of radius `3 / 2` about `2` by half a turn and then the whole plane
by half a turn about `0`.  This exchanges the circles of radius `3 / 2` about `2` and `-2`, each of
which has two marked points inside, so the class is reducible.  It permutes the four marked points
in a cycle, and so no representative maps a single essential curve onto itself. -/
theorem isReducible_plane_exchange (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    ∃ f : diffeoGroup o ({-3, -1, 1, 3} : Set ℂ),
      (f : ℂ ≃ₜ ℂ) '' Metric.sphere 2 (3 / 2) = Metric.sphere (-2) (3 / 2) ∧
      (f : ℂ ≃ₜ ℂ) '' Metric.sphere (-2) (3 / 2) = Metric.sphere 2 (3 / 2) ∧
      IsEssentialCurveSystem 𝓘(ℝ, ℂ) ({-3, -1, 1, 3} : Set ℂ)
        (Metric.sphere 2 (3 / 2) ∪ Metric.sphere (-2) (3 / 2)) ∧
      Mod.IsReducible (QuotientGroup.mk f : Mod o ({-3, -1, 1, 3} : Set ℂ)) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o ({-3, -1, 1, 3} : Set ℂ)) ∧
      ∀ g : diffeoGroup o ({-3, -1, 1, 3} : Set ℂ),
        (QuotientGroup.mk g : Mod o ({-3, -1, 1, 3} : Set ℂ)) = QuotientGroup.mk f →
          ∀ C : Set ℂ, IsEssentialCurveSystem 𝓘(ℝ, ℂ) ({-3, -1, 1, 3} : Set ℂ) C →
            IsSimpleClosedCurve C → (g : ℂ ≃ₜ ℂ) '' C ≠ C := by
  have h1 := exchange_one_image_right
  have h2 := exchange_one_image_left
  have hC := isEssentialCurveSystem_two_spheres
  have hred : Mod.IsReducible (QuotientGroup.mk (⟨exchange 1, exchange_one_mem o⟩ :
      diffeoGroup o ({-3, -1, 1, 3} : Set ℂ)) : Mod o ({-3, -1, 1, 3} : Set ℂ)) :=
    ⟨_, rfl, _, hC, by rw [image_union, h1, h2, union_comm]⟩
  refine ⟨⟨exchange 1, exchange_one_mem o⟩, h1, h2, hC, hred, hred.not_isPseudoAnosov,
    fun g hg C hC hCs hgC => ?_⟩
  have hess := hC.essential_of_isSimpleClosedCurve hCs
  have himg : Subtype.val '' (Subtype.val ⁻¹' C : Set ↥(𝓘(ℝ, ℂ).interior ℂ \ {-3, -1, 1, 3})) = C :=
    EssentialCurve.image_val_preimage hC.subset
  have hfin : ({-3, -1, 1, 3} : Set ℂ).Finite := by simp
  refine (isContractibleCurve_or_isPeripheralLoop_of_image_eq hfin g.2.2
    (fun A hA h => eq_empty_or_eq_of_image_eq (fun p hp => ?_) hA h) ?_ (by rw [himg, hgC])).elim
    hess.1 hess.2
  · exact PlaneTranslation.apply_eq_of_smoothIsotopicThrough hfin.countable.isTotallyDisconnected
      inf_le_right (Mod.mk_eq_mk_iff.1 hg) hp
  · rwa [← EssentialCurve.isSimpleClosedCurve_image_val_iff, himg]

section Torus

/-- A diffeomorphism of the torus that maps the meridian `Circle × {1}` onto itself has a
reducible mapping class, which is therefore not pseudo-Anosov; the identity is one.  So has a
diffeomorphism that maps onto itself the union of the two parallel meridians `Circle × {1}` and
`Circle × {-1}`, which it may exchange. -/
theorem isReducible_torus_of_image_meridian
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (f : diffeoGroup o (∅ : Set (Circle × Circle)))
    (hf : (f : Circle × Circle ≃ₜ Circle × Circle) '' {x : Circle × Circle | x.2 = 1} =
        {x : Circle × Circle | x.2 = 1} ∨
      (f : Circle × Circle ≃ₜ Circle × Circle) ''
          ({x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.2 = -1}) =
        {x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.2 = -1}) :
    Mod.IsReducible (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) := by
  have h : Mod.IsReducible (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) := by
    rcases hf with hf | hf
    · exact ⟨f, rfl, _, isEssentialCurveSystem_torus_meridian, hf⟩
    · exact ⟨f, rfl, _, isEssentialCurveSystem_torus_two_meridians, hf⟩
  exact ⟨h, h.not_isPseudoAnosov⟩

/-- The quarter turn `(z, w) ↦ (w⁻¹, z)` of the torus maps onto itself a small round circle about
its fixed point `(1, 1)`, the circle of the points `(exp (i s), exp (i t))` with
`s² + t² = 1`.  That circle is not a system of essential curves: it is contractible.  The class
of the quarter turn is periodic, and not pseudo-Anosov. -/
theorem not_isEssentialCurveSystem_torus_small_circle
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ f : diffeoGroup o (∅ : Set (Circle × Circle)),
      (∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.2⁻¹, x.1)) ∧
      (f : Circle × Circle ≃ₜ Circle × Circle) ''
          (range fun z : Circle => (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)) =
        (range fun z : Circle => (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)) ∧
      ¬ IsEssentialCurveSystem ((𝓡 1).prod (𝓡 1)) (∅ : Set (Circle × Circle))
        (range fun z : Circle => (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)) ∧
      Mod.IsPeriodic (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) := by
  have h := Torus.isPeriodic_modHom_of_abs_trace_lt_two o Torus.quarterTurnMatrix
    (by rw [Torus.trace_quarterTurnMatrix]; norm_num)
  refine ⟨Torus.slDiffeo o Torus.quarterTurnMatrix, Torus.slDiffeo_quarterTurnMatrix_apply o,
    EssentialCurve.image_smallCircle_of_quarterTurn (Torus.slDiffeo_quarterTurnMatrix_apply o),
    fun hC => ?_, h, h.not_isPseudoAnosov⟩
  exact (hC.essential_of_isSimpleClosedCurve EssentialCurve.isSimpleClosedCurve_smallCircle).1
    ((EssentialCurve.torus_isContractibleCurve_preimage_iff _).2
      EssentialCurve.isContractibleCurve_smallCircle)

/-- The quarter turn `(z, w) ↦ (w⁻¹, z)` of the torus exchanges the meridian `Circle × {1}` and
the longitude `{1} × Circle`, so it maps their union onto itself.  The union is not a system of
essential curves: the curves of a system are disjoint.  The class of the quarter turn is
periodic, and not pseudo-Anosov. -/
theorem not_isEssentialCurveSystem_torus_meridian_union_longitude
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ f : diffeoGroup o (∅ : Set (Circle × Circle)),
      (∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.2⁻¹, x.1)) ∧
      (f : Circle × Circle ≃ₜ Circle × Circle) ''
          ({x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.1 = 1}) =
        {x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.1 = 1} ∧
      ¬ IsEssentialCurveSystem ((𝓡 1).prod (𝓡 1)) (∅ : Set (Circle × Circle))
        ({x : Circle × Circle | x.2 = 1} ∪ {x : Circle × Circle | x.1 = 1}) ∧
      Mod.IsPeriodic (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) := by
  have h := Torus.isPeriodic_modHom_of_abs_trace_lt_two o Torus.quarterTurnMatrix
    (by rw [Torus.trace_quarterTurnMatrix]; norm_num)
  exact ⟨Torus.slDiffeo o Torus.quarterTurnMatrix, Torus.slDiffeo_quarterTurnMatrix_apply o,
    EssentialCurve.image_meridian_union_longitude_of_quarterTurn
      (Torus.slDiffeo_quarterTurnMatrix_apply o),
    fun hC => EssentialCurve.not_isSimpleClosedCurve_meridian_union_longitude
      (hC.isSimpleClosedCurve_of_isPreconnected
        EssentialCurve.isPreconnected_meridian_union_longitude),
    h, h.not_isPseudoAnosov⟩

/-- The torus with the point `(1, 1)` marked.  The Dehn twist `(z, w) ↦ (z * w, w)` fixes the
marked point and maps the meridian `Circle × {-1}` onto itself.  That meridian is a system of
essential curves: it misses the marked point, it is not contractible, and it is not peripheral,
as it bounds no disc around the marked point.  So the class of the twist is reducible; it is not
periodic, and not pseudo-Anosov. -/
theorem isReducible_markedTorus_twist
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ f : diffeoGroup o ({(1, 1)} : Set (Circle × Circle)),
      (∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) ∧
      IsEssentialCurveSystem ((𝓡 1).prod (𝓡 1)) ({(1, 1)} : Set (Circle × Circle))
        {x : Circle × Circle | x.2 = -1} ∧
      (f : Circle × Circle ≃ₜ Circle × Circle) '' {x : Circle × Circle | x.2 = -1} =
        {x : Circle × Circle | x.2 = -1} ∧
      Mod.IsReducible (QuotientGroup.mk f : Mod o ({(1, 1)} : Set (Circle × Circle))) ∧
      ¬ Mod.IsPeriodic (QuotientGroup.mk f : Mod o ({(1, 1)} : Set (Circle × Circle))) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o ({(1, 1)} : Set (Circle × Circle))) := by
  have h1 : ((1 : Circle), (1 : Circle)) ∉ {x : Circle × Circle | x.2 = -1} := fun h =>
    Circle.neg_ne_self 1 (Eq.symm h)
  have hsub : {x : Circle × Circle | x.2 = -1} ⊆
      ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ ({(1, 1)} : Set (Circle × Circle)) := by
    rw [EssentialCurve.markedTorus_interior_diff]
    intro x hx hx1
    exact h1 (mem_singleton_iff.1 hx1 ▸ hx)
  have hC : IsEssentialCurveSystem ((𝓡 1).prod (𝓡 1)) ({(1, 1)} : Set (Circle × Circle))
      {x : Circle × Circle | x.2 = -1} :=
    isEssentialCurveSystem_of_essential hsub (EssentialCurve.markedTorus_essential
      (CurveSystem.isSimpleClosedCurve_torus_snd_eq (-1))
      (CurveSystem.not_isContractibleCurve_torus_snd_eq (-1)) h1)
  have himg : (Torus.slDiffeo o Torus.twistMatrix : Circle × Circle ≃ₜ Circle × Circle) ''
      {x : Circle × Circle | x.2 = -1} = {x : Circle × Circle | x.2 = -1} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨z, w⟩, hw, h⟩
      rw [Torus.slDiffeo_twistMatrix_apply, Prod.mk.injEq] at h
      exact h.2 ▸ hw
    · intro hb
      refine ⟨(a * b⁻¹, b), hb, ?_⟩
      rw [Torus.slDiffeo_twistMatrix_apply]
      simp
  have hred : Mod.IsReducible (QuotientGroup.mk (⟨Torus.slDiffeo o Torus.twistMatrix,
      Torus.slDiffeo_mem_diffeoGroup_one o _⟩ : diffeoGroup o ({(1, 1)} : Set (Circle × Circle))) :
        Mod o ({(1, 1)} : Set (Circle × Circle))) := ⟨_, rfl, _, hC, himg⟩
  exact ⟨_, Torus.slDiffeo_twistMatrix_apply o, hC, himg, hred,
    Torus.not_isPeriodic_mk_slDiffeo o _ (fun k hk => Torus.twistMatrix_pow_ne_one hk) _,
    hred.not_isPseudoAnosov⟩

/-- On the torus with the point `(1, 1)` marked, the quarter turn `(z, w) ↦ (w⁻¹, z)` fixes the
marked point and maps onto itself the small round circle about it.  That circle is not a system
of essential curves: it is peripheral, bounding a disc with one marked point.  The class of the
quarter turn is periodic, and not pseudo-Anosov. -/
theorem not_isEssentialCurveSystem_markedTorus_small_circle
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ f : diffeoGroup o ({(1, 1)} : Set (Circle × Circle)),
      (∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.2⁻¹, x.1)) ∧
      (f : Circle × Circle ≃ₜ Circle × Circle) ''
          (range fun z : Circle => (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)) =
        (range fun z : Circle => (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)) ∧
      ¬ IsEssentialCurveSystem ((𝓡 1).prod (𝓡 1)) ({(1, 1)} : Set (Circle × Circle))
        (range fun z : Circle => (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)) ∧
      Mod.IsPeriodic (QuotientGroup.mk f : Mod o ({(1, 1)} : Set (Circle × Circle))) ∧
      ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o ({(1, 1)} : Set (Circle × Circle))) := by
  have h := Torus.isPeriodic_mk_slDiffeo_of_abs_trace_lt_two o Torus.quarterTurnMatrix
    (by rw [Torus.trace_quarterTurnMatrix]; norm_num) (Torus.slDiffeo_mem_diffeoGroup_one o _)
  exact ⟨_, Torus.slDiffeo_quarterTurnMatrix_apply o,
    EssentialCurve.image_smallCircle_of_quarterTurn (Torus.slDiffeo_quarterTurnMatrix_apply o),
    fun hC => (hC.essential_of_isSimpleClosedCurve
      EssentialCurve.isSimpleClosedCurve_smallCircle).2
        EssentialCurve.isPeripheralLoop_markedTorus_smallCircle,
    h, h.not_isPseudoAnosov⟩

/-- The identity class of the torus is reducible, the identity preserving the meridian, and so
it is not pseudo-Anosov. -/
theorem isReducible_torus_one (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    Mod.IsReducible (1 : Mod o (∅ : Set (Circle × Circle))) ∧
      ¬ Mod.IsPseudoAnosov (1 : Mod o (∅ : Set (Circle × Circle))) :=
  ⟨⟨1, rfl, _, isEssentialCurveSystem_torus_meridian, image_id _⟩, Mod.not_isPseudoAnosov_one⟩

/-- Arnold's cat map `(z, w) ↦ (z ^ 2 * w, z * w)` is an orientation-preserving diffeomorphism
of the torus, whatever the orientation, and its mapping class is pseudo-Anosov. -/
theorem isPseudoAnosov_cat (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ f : diffeoGroup o (∅ : Set (Circle × Circle)),
      (∀ x : Circle × Circle,
        (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 ^ 2 * x.2, x.1 * x.2)) ∧
        Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) :=
  ⟨Torus.slDiffeo o Torus.catMatrix, Torus.slDiffeo_catMatrix_apply o,
    Torus.isPseudoAnosov_modHom_catMatrix o⟩

/-- On the torus with every point marked, the class of Arnold's cat map is not reducible, there
being no room for a curve off the marked points, and not periodic.  Yet it is not pseudo-Anosov:
the marked points are infinite in number, and the Nielsen–Thurston types are those of a surface
with finitely many marked points. -/
theorem not_isPseudoAnosov_cat_all_marked
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ f : diffeoGroup o (univ : Set (Circle × Circle)),
      (∀ x : Circle × Circle,
        (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 ^ 2 * x.2, x.1 * x.2)) ∧
        ¬ Mod.IsReducible (QuotientGroup.mk f : Mod o (univ : Set (Circle × Circle))) ∧
        ¬ Mod.IsPeriodic (QuotientGroup.mk f : Mod o (univ : Set (Circle × Circle))) ∧
        ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o (univ : Set (Circle × Circle))) := by
  have h := Torus.not_isReducible_and_not_isPeriodic_mk_slDiffeo_univ o Torus.catMatrix
    (by rw [Torus.trace_catMatrix]; norm_num)
  exact ⟨⟨Torus.slDiffeo o Torus.catMatrix, Torus.slDiffeo_mem_diffeoGroup_univ o _⟩,
    Torus.slDiffeo_catMatrix_apply o, h⟩

/-- The Dehn twist `(z, w) ↦ (z * w, w)` of the torus has a mapping class which is reducible and
not periodic; it has infinite order and is not pseudo-Anosov. -/
theorem isReducible_torus_twist (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ f : diffeoGroup o (∅ : Set (Circle × Circle)),
      (∀ x : Circle × Circle,
        (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) ∧
        Mod.IsReducible (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) ∧
        ¬ Mod.IsPeriodic (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) ∧
        ¬ IsOfFinOrder (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) ∧
        ¬ Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) :=
  ⟨Torus.slDiffeo o Torus.twistMatrix, Torus.slDiffeo_twistMatrix_apply o,
    Torus.isReducible_modHom_twistMatrix o, Torus.not_isPeriodic_modHom_twistMatrix o,
    fun h => Torus.not_isPeriodic_modHom_twistMatrix o (Mod.isPeriodic_of_isOfFinOrder h),
    fun h => h.not_isReducible (Torus.isReducible_modHom_twistMatrix o)⟩

/-- An integer matrix of determinant `1` that fixes a nonzero vector up to sign has trace `±2`. -/
theorem abs_trace_eq_two_of_mulVec {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = 1)
    {v : Fin 2 → ℤ} (hv : v ≠ 0) (h : A.mulVec v = v ∨ A.mulVec v = -v) : |A.trace| = 2 := by
  have key : ∀ ε : ℤ, A.mulVec v = ε • v → (A - ε • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det = 0 :=
    fun ε hε => Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hε, sub_self]⟩
  rw [Matrix.det_fin_two] at hdet
  rcases h with h | h
  · have h1 := key 1 (by rw [h, one_smul])
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] at h1
    norm_num at h1
    have h2 : A.trace = 2 := by
      rw [Matrix.trace_fin_two]
      linear_combination hdet - h1
    rw [h2]
    norm_num
  · have h1 := key (-1) (by rw [h, neg_smul, one_smul])
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] at h1
    norm_num at h1
    have h2 : A.trace = -2 := by
      rw [Matrix.trace_fin_two]
      linear_combination h1 - hdet
    rw [h2]
    norm_num

/-- A homeomorphism of the torus homotopic to the linear map of a matrix `A` of determinant `1` that
carries an essential simple closed curve onto itself, or onto a curve disjoint from it, fixes the
class of the curve up to sign, disjoint essential curves being isotopic.  So `tr A = ±2`. -/
theorem abs_trace_eq_two_of_image {g : Circle × Circle ≃ₜ Circle × Circle}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = 1)
    (h : (g : C(Circle × Circle, Circle × Circle)).Homotopic (Torus.monomialMap A))
    {C : Set (Circle × Circle)} (hC : IsSimpleClosedCurve C) (hC' : ¬ IsContractibleCurve C)
    (hg : g '' C = C ∨ Disjoint (g '' C) C) : |A.trace| = 2 := by
  have hCd : ¬ BoundsDisk C := fun h => hC' h.isContractibleCurve
  -- a homeomorphism homotopic to `g` maps the curve onto itself
  obtain ⟨G, hG, hGC⟩ : ∃ G : Circle × Circle ≃ₜ Circle × Circle,
      (G : C(Circle × Circle, Circle × Circle)).Homotopic (Torus.monomialMap A) ∧ G '' C = C := by
    rcases hg with hg | hg
    · exact ⟨g, h, hg⟩
    · obtain ⟨H, hH, h0, h1⟩ := ambientIsotopic_torus_of_disjoint (C := g '' C) (D := C)
        ((EssentialCurve.isSimpleClosedCurve_image_iff g.isEmbedding C).2 hC)
        (by rwa [boundsDisk_image_homeomorph]) hC hCd hg
      have hH1 : (ContinuousMap.id (Circle × Circle)).Homotopic
          (H 1 : C(Circle × Circle, Circle × Circle)) :=
        ⟨{ toFun := fun p => H p.1 p.2
           continuous_toFun := hH
           map_zero_left := fun x => by rw [h0]; rfl
           map_one_left := fun x => rfl }⟩
      exact ⟨H 1 * g, (hH1.symm.comp (.refl (g : C(Circle × Circle, Circle × Circle)))).trans h,
        (image_comp (H 1) g C).trans h1⟩
  obtain ⟨γ, hγ, rfl⟩ := hC
  let γ' : C(Circle, Circle × Circle) := ⟨γ, hγ.continuous⟩
  obtain ⟨s, hs⟩ := Circle.exists_homeomorph_of_range_eq (γ := γ) (γ' := G ∘ γ) hγ
    (G.isEmbedding.comp hγ) (by rw [range_comp, hGC])
  have hcomp : (G : C(Circle × Circle, Circle × Circle)).comp γ' =
      γ'.comp (s : C(Circle, Circle)) := ContinuousMap.ext hs
  have h1 := Torus.loopClass_comp_homeomorph γ' s
  rw [← hcomp, Torus.loopClass_comp_of_homotopic hG] at h1
  exact abs_trace_eq_two_of_mulVec hdet
    (fun h0 => hC' ⟨γ', hγ, rfl, Torus.loopClass_eq_zero_iff.1 h0⟩) h1

/-- A linear mapping class of the torus is reducible exactly when `|tr A| = 2`: for the other traces
no system of essential curves is preserved, even if its curves may be permuted. -/
theorem isReducible_modHom_iff (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Mod.IsReducible (Torus.modHom o A) ↔ |A.1.trace| = 2 := by
  refine ⟨?_, Torus.isReducible_modHom_of_abs_trace_eq_two o A⟩
  rintro ⟨f, hf, C, ⟨n, c, hc, hd, rfl, hne⟩, hfC⟩
  have hs : ∀ i, IsSimpleClosedCurve (Subtype.val '' c i) := fun i =>
    (EssentialCurve.isSimpleClosedCurve_image_val_iff (c i)).2 (hc i).1
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  have hd' : Pairwise (Function.onFun Disjoint fun i =>
      (Subtype.val '' c i : Set (Circle × Circle))) :=
    fun i j hij => (Set.disjoint_image_iff Subtype.val_injective).2 (hd hij)
  obtain ⟨e, he⟩ := Homeomorph.exists_perm_image_eq (fun i => (hs i).isCompact)
    (fun i => (hs i).isConnected) hd' (f : Circle × Circle ≃ₜ Circle × Circle) hfC
  refine abs_trace_eq_two_of_image A.det_coe (Torus.homotopic_of_mk_eq_modHom o hf) (hs i)
    (fun h => (hc i).2.1 ?_) ?_
  · exact (EssentialCurve.isContractibleCurve_image_val_iff EssentialCurve.torus_interior_diff_empty
      (c i)).1 h
  · rw [he i]
    rcases eq_or_ne (e i) i with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (hd' h)

/-- The Nielsen–Thurston type of a linear mapping class of the torus is read on the trace.  For
a matrix `A` of `SL(2, ℤ)`, the class of the linear diffeomorphism
`(z, w) ↦ (z ^ A 0 0 * w ^ A 0 1, z ^ A 1 0 * w ^ A 1 1)` is pseudo-Anosov exactly when
`|tr A| > 2`, reducible exactly when `|tr A| = 2`, and periodic exactly when `A` has finite order,
as it has when `|tr A| < 2`. -/
theorem isPseudoAnosov_torus_iff
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ f : diffeoGroup o (∅ : Set (Circle × Circle)),
      (∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x =
        (x.1 ^ A.1 0 0 * x.2 ^ A.1 0 1, x.1 ^ A.1 1 0 * x.2 ^ A.1 1 1)) ∧
      (Mod.IsPseudoAnosov (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) ↔
        2 < |A.1.trace|) ∧
      (Mod.IsReducible (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) ↔
        |A.1.trace| = 2) ∧
      (Mod.IsPeriodic (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle))) ↔
        IsOfFinOrder A) ∧
      (|A.1.trace| < 2 →
        Mod.IsPeriodic (QuotientGroup.mk f : Mod o (∅ : Set (Circle × Circle)))) :=
  ⟨Torus.slDiffeo o A, Torus.slDiffeo_apply o A, Torus.isPseudoAnosov_modHom_iff o A,
    isReducible_modHom_iff o A,
    Mod.isPeriodic_iff_isOfFinOrder.trans (Torus.modHom_injective o).isOfFinOrder_iff,
    Torus.isPeriodic_modHom_of_abs_trace_lt_two o A⟩

end Torus

end Surface.NielsenThurstonSanity
