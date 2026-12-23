/-
Tests for the filtration of a skein algebra by intersection numbers with finitely many arcs and
loops, of `Canon.Skein.IntersectionFiltration`.
-/
import Canon.Skein.IntersectionFiltration
import Canon.Skein.Torus.Sanity
import Canon.Lemmas.Skein.IntersectionFiltration
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Surface.IdealTriangulationEdges
import Canon.Lemmas.Surface.PuncturedTorusArcs
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Skein.IntersectionFiltrationPuncturedTorus

/-!
# Tests for `Skein.intersectionFiltration`

* Properties: `F_n` contains the class of every simple diagram whose intersection numbers with
  the members of `𝒜` add up to at most `n`, and it is the least subspace which does, in
  particular over the complex numbers at a non-zero parameter; `F_n ⊆ F_{n+1}`; the unit and the
  scalars lie in every term; the union of the terms is spanned by the simple diagrams all of
  whose intersection numbers are finite; a larger `𝒜` gives smaller terms, no curve at all gives
  the span of all simple diagrams, and a single curve `a` gives the diagrams with
  `I(α, a) ≤ n`.
* The torus, with `𝒜` the meridian `Circle × {1}` alone: the class of the curve of slope
  `(p, q)` lies in `F_{|q|}`; the class of the meridian lies in `F_0`; the class of the longitude
  `{1} × Circle` lies in `F_1` and, when `A + A⁻¹ = 1` and `2 ≠ 0`, not in `F_0`, so that
  `F_0 ≠ F_1`, for instance over the complex numbers at a primitive sixth root of unity.  The
  product of the classes of two curves of slopes `(p, q)` and `(r, s)` which cross once lies in
  `F_{|q| + |s|}`, an instance of the source's Proposition 3.7.
* The torus, with `𝒜` the two parallel meridians `Circle × {1}` and `Circle × {-1}`: the numbers
  are added, so the class of the longitude, which meets each of them once, lies in `F_2` and not
  in `F_1`.
* Ideal arcs: on the once-punctured torus, with `𝒜` the three edges of the ideal triangulation
  `Surface.IdealTriangulation.puncturedTorus`, the arcs of the meridian, the longitude and the
  diagonal, the class of the simple diagram `Circle × {-1}`, which has the intersection numbers
  `0`, `1` and `1` with them, lies in `F_2` and, when `A + A⁻¹ = 1` and `2 ≠ 0`, not in `F_1`,
  so that `F_1 ≠ F_2`, for instance over the complex numbers at a primitive sixth root of unity.
  These tests hold for every orientation of the once-punctured torus, and one of them is read
  for the orientation of the torus, restricted.
* The plane has no simple diagram but the empty one, so there every term is the scalars.
-/

noncomputable section

namespace Skein

namespace IntersectionFiltrationSanity

open scoped Manifold ContDiff

open Set Surface

/-! ### Properties -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a simple diagram whose intersection numbers with the members of `𝒜` add up to
at most `n` lies in `F_n`. -/
theorem curveClass_mem_intersectionFiltration [T2Space F] {𝒜 : Finset (Set F)} {n : ℕ} {α : Set F}
    (hα : IsMulticurve α) (h : ∑ a ∈ 𝒜, geometricIntersection α a ≤ n) :
    curveClass o R A α ∈ intersectionFiltration o R A 𝒜 n :=
  Submodule.subset_span ⟨α, ⟨hα, h⟩, rfl⟩

/-- `F_n` lies in a submodule `N` exactly when `N` contains the class of every simple diagram
whose intersection numbers with the members of `𝒜` add up to at most `n`. -/
theorem intersectionFiltration_le_iff [T2Space F] (𝒜 : Finset (Set F)) (n : ℕ)
    (N : Submodule R (SkeinAlgebra o R A)) :
    intersectionFiltration o R A 𝒜 n ≤ N ↔ ∀ α : Set F, IsMulticurve α →
      ∑ a ∈ 𝒜, geometricIntersection α a ≤ n → curveClass o R A α ∈ N := by
  unfold intersectionFiltration
  rw [Submodule.span_le]
  constructor
  · intro h α hα hn
    exact h ⟨α, ⟨hα, hn⟩, rfl⟩
  · rintro h _ ⟨α, ⟨hα, hn⟩, rfl⟩
    exact h α hα hn

/-- **The source's setting.**  Over the complex numbers, at a non-zero complex number `ζ`, the
term `F_n` is the least complex subspace of the skein algebra which contains the class of every
simple diagram whose intersection numbers with the members of `𝒜` add up to at most `n`. -/
theorem isLeast_intersectionFiltration_complex [T2Space F] (ζ : ℂ) (hζ : ζ ≠ 0) (𝒜 : Finset (Set F))
    (n : ℕ) :
    IsLeast {N : Submodule ℂ (SkeinAlgebra o ℂ (Units.mk0 ζ hζ)) | ∀ α : Set F, IsMulticurve α →
        ∑ a ∈ 𝒜, geometricIntersection α a ≤ n → curveClass o ℂ (Units.mk0 ζ hζ) α ∈ N}
      (intersectionFiltration o ℂ (Units.mk0 ζ hζ) 𝒜 n) :=
  ⟨(intersectionFiltration_le_iff o ℂ _ 𝒜 n _).1 le_rfl,
    fun N hN => (intersectionFiltration_le_iff o ℂ _ 𝒜 n N).2 hN⟩

/-- The terms grow with `n`. -/
theorem intersectionFiltration_mono [T2Space F] (𝒜 : Finset (Set F)) {n m : ℕ} (h : n ≤ m) :
    intersectionFiltration o R A 𝒜 n ≤ intersectionFiltration o R A 𝒜 m :=
  Submodule.span_mono (image_mono fun _ hα =>
    ⟨hα.1, hα.2.trans (by exact_mod_cast h)⟩)

/-- `F_n ⊆ F_{n+1}`, as in the proof of the source's Proposition 3.7. -/
theorem intersectionFiltration_le_succ [T2Space F] (𝒜 : Finset (Set F)) (n : ℕ) :
    intersectionFiltration o R A 𝒜 n ≤ intersectionFiltration o R A 𝒜 (n + 1) :=
  intersectionFiltration_mono o R A 𝒜 n.le_succ

/-- The class of the empty diagram is the unit of the skein algebra. -/
theorem curveClass_empty [T2Space F] : curveClass o R A (∅ : Set F) = 1 := by
  rw [curveClass_of_forall_isInteriorPoint o R A (C := (∅ : Set F)) (fun _ h => h.elim),
    empty_prod, FramedLink.ofSet_empty]
  rfl

/-- The unit of the skein algebra, the class of the empty diagram, lies in every term: the
empty diagram has intersection number zero with every subset. -/
theorem one_mem_intersectionFiltration [T2Space F] (𝒜 : Finset (Set F)) (n : ℕ) :
    (1 : SkeinAlgebra o R A) ∈ intersectionFiltration o R A 𝒜 n := by
  have h := curveClass_mem_intersectionFiltration o R A (𝒜 := 𝒜) (n := n)
    (isMulticurve_empty (X := F)) (by simp)
  rwa [curveClass_empty] at h

/-- The scalars lie in every term. -/
theorem algebraMap_mem_intersectionFiltration [T2Space F] (𝒜 : Finset (Set F)) (n : ℕ) (r : R) :
    algebraMap R (SkeinAlgebra o R A) r ∈ intersectionFiltration o R A 𝒜 n := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_intersectionFiltration o R A 𝒜 n)

/-- The union of the terms: the subspace spanned by the classes of the simple diagrams whose
intersection numbers with the members of `𝒜` are all finite. -/
theorem iSup_intersectionFiltration [T2Space F] (𝒜 : Finset (Set F)) :
    ⨆ n, intersectionFiltration o R A 𝒜 n = Submodule.span R (curveClass o R A ''
      {α | IsMulticurve α ∧ ∀ a ∈ 𝒜, geometricIntersection α a ≠ ⊤}) := by
  apply le_antisymm
  · refine iSup_le fun n => Submodule.span_mono (image_mono ?_)
    rintro α ⟨hα, hn⟩
    exact ⟨hα, ENat.sum_ne_top.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hn)⟩
  · rw [Submodule.span_le]
    rintro _ ⟨α, ⟨hα, hfin⟩, rfl⟩
    have hs : ∑ a ∈ 𝒜, geometricIntersection α a ≠ ⊤ := ENat.sum_ne_top.2 hfin
    exact Submodule.mem_iSup_of_mem (∑ a ∈ 𝒜, geometricIntersection α a).toNat
      (curveClass_mem_intersectionFiltration o R A hα (ENat.natCast_toNat hs).ge)

/-- A larger set of curves gives smaller terms. -/
theorem intersectionFiltration_anti [T2Space F] {𝒜 ℬ : Finset (Set F)} (h : 𝒜 ⊆ ℬ) (n : ℕ) :
    intersectionFiltration o R A ℬ n ≤ intersectionFiltration o R A 𝒜 n :=
  Submodule.span_mono (image_mono fun _ hα =>
    ⟨hα.1, (Finset.sum_le_sum_of_subset h).trans hα.2⟩)

/-- For the empty set of curves every term is the subspace spanned by the classes of all the
simple diagrams. -/
theorem intersectionFiltration_empty [T2Space F] (n : ℕ) :
    intersectionFiltration o R A ∅ n =
      Submodule.span R (curveClass o R A '' {α | IsMulticurve α}) := by
  unfold intersectionFiltration
  simp

/-- For a single curve `a` the term `F_n` is spanned by the classes of the simple diagrams `α`
with `I(α, a) ≤ n`. -/
theorem intersectionFiltration_singleton [T2Space F] (a : Set F) (n : ℕ) :
    intersectionFiltration o R A {a} n = Submodule.span R (curveClass o R A ''
      {α | IsMulticurve α ∧ geometricIntersection α a ≤ n}) := by
  unfold intersectionFiltration
  simp

end General

/-! ### The plane -/

section Plane

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The plane has no simple diagram but the empty one, every simple closed curve of the plane
bounding a disc; so every term of every filtration of its skein algebra is the scalars. -/
theorem intersectionFiltration_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (𝒜 : Finset (Set ℂ))
    (n : ℕ) :
    intersectionFiltration o R A 𝒜 n = Submodule.span R {(1 : SkeinAlgebra o R A)} := by
  have : {α : Set ℂ | IsMulticurve α ∧ ∑ a ∈ 𝒜, geometricIntersection α a ≤ n} = {∅} := by
    ext α
    constructor
    · intro h
      exact isMulticurve_complex_iff.1 h.1
    · rintro rfl
      exact ⟨isMulticurve_empty, by simp⟩
  unfold intersectionFiltration
  rw [this, image_singleton, curveClass_empty]

end Plane

/-! ### The once-punctured torus -/

section PuncturedTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- **Ideal arcs.**  The three edges of the ideal triangulation
`Surface.IdealTriangulation.puncturedTorus` of the once-punctured torus are ideal arcs: what is
left of the meridian, of the longitude and of the diagonal of the torus.  The simple diagram
`Circle × {-1}` has the intersection numbers `0`, `1` and `1` with them, so its class lies in
the term `F_2` of the filtration associated to the three arcs, for every orientation of the
punctured torus. -/
theorem curveClass_puncturedTorus_neg_meridian_mem
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus) :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
      intersectionFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 := by
  refine curveClass_mem_intersectionFiltration o R A isMulticurve_puncturedTorus_neg_meridian ?_
  rw [IdealTriangulation.sum_image_edgeSet, Fin.sum_univ_three,
    IdealTriangulation.puncturedTorus_edgeSet_zero, IdealTriangulation.puncturedTorus_edgeSet_one,
    IdealTriangulation.puncturedTorus_edgeSet_two,
    geometricIntersection_puncturedTorus_neg_meridian_meridian_arc,
    geometricIntersection_puncturedTorus_neg_meridian_longitude_arc,
    geometricIntersection_puncturedTorus_neg_meridian_diagonal_arc]
  rfl

open Classical in
/-- **A skein outside a term.**  When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients, the
class of the simple diagram `Circle × {-1}` of the once-punctured torus does not lie in the term
`F_1` of the filtration associated to the three edges of the ideal triangulation: the curves of
a simple diagram whose intersection numbers with the three arcs add up to at most `1` wind an
even number of times, in all, around the first factor, and a sign character of the skein algebra
tells the class of the curve `Circle × {-1}` from the classes of these diagrams. -/
theorem curveClass_puncturedTorus_neg_meridian_notMem_one
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
      intersectionFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 :=
  curveClass_neg_meridian_notMem_intersectionFiltration_one o R A hA h2

open Classical in
/-- The terms `F_1` and `F_2` of the filtration associated to the three edges of the ideal
triangulation of the once-punctured torus differ, when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients. -/
theorem intersectionFiltration_puncturedTorus_one_ne_two
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    intersectionFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 ≠
      intersectionFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 :=
  fun h => curveClass_puncturedTorus_neg_meridian_notMem_one R A o hA h2
    (h ▸ curveClass_puncturedTorus_neg_meridian_mem R A o)

open Classical in
/-- Over the complex numbers at the primitive sixth root of unity `1/2 + (√3/2) i`, the terms
`F_1` and `F_2` of the filtration associated to the three edges of the ideal triangulation of
the once-punctured torus differ. -/
theorem intersectionFiltration_puncturedTorus_complex_one_ne_two
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus) :
    intersectionFiltration o ℂ SixthRoot.unit
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 ≠
      intersectionFiltration o ℂ SixthRoot.unit
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 :=
  intersectionFiltration_puncturedTorus_one_ne_two ℂ SixthRoot.unit o SixthRoot.unit_add_inv
    two_ne_zero

open Classical in
/-- **A fixed orientation.**  The once-punctured torus carries the orientation of the torus
`Circle × Circle`, restricted to it.  For this orientation, over the complex numbers at the
primitive sixth root of unity `1/2 + (√3/2) i`, the class of the simple diagram `Circle × {-1}`
lies in the term `F_2` and not in the term `F_1`. -/
theorem curveClass_puncturedTorus_neg_meridian_restrictOpens :
    curveClass (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ SixthRoot.unit
          {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
        intersectionFiltration (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ
          SixthRoot.unit (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 ∧
      curveClass (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ SixthRoot.unit
          {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
        intersectionFiltration (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ
          SixthRoot.unit (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 :=
  ⟨curveClass_puncturedTorus_neg_meridian_mem ℂ SixthRoot.unit _,
    curveClass_puncturedTorus_neg_meridian_notMem_one ℂ SixthRoot.unit _ SixthRoot.unit_add_inv
      two_ne_zero⟩

end PuncturedTorus

/-! ### The torus -/

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- On the torus, for the meridian `Circle × {1}` alone, the class of the curve of slope
`(p, q)` lies in the term `F_{|q|}`: the curve meets the meridian `|q|` times and not less
after any isotopy. -/
theorem curveClass_torusCurve_mem {p q : ℤ} (h : IsCoprime p q) :
    curveClass Surface.torusOrientation R A (torusCurve p q) ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} q.natAbs := by
  refine curveClass_mem_intersectionFiltration _ R A (TorusSanity.isMulticurve_torusCurve h) ?_
  rw [Finset.sum_singleton, ← Torus.range_slopeMap_one_zero]
  unfold torusCurve
  rw [geometricIntersection_torus_slope h isCoprime_one_left]
  simp

/-- The class of the meridian lies in the term `F_0` for the meridian: a rotation moves the
meridian off itself. -/
theorem curveClass_torus_meridian_mem_zero :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1} ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 0 := by
  refine curveClass_mem_intersectionFiltration _ R A isMulticurve_torus_meridian ?_
  rw [Finset.sum_singleton, geometricIntersection_torus_meridian_self]
  rfl

/-- The class of the longitude `{1} × Circle` lies in the term `F_1` for the meridian, which it
crosses once. -/
theorem curveClass_torus_longitude_mem_one :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 1 := by
  refine curveClass_mem_intersectionFiltration _ R A isMulticurve_torus_longitude ?_
  rw [Finset.sum_singleton, geometricIntersection_torus_longitude_meridian]
  rfl

/-- The class of the longitude does not lie in the term `F_0` for the meridian, when
`A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients: no combination of simple diagrams which
can be moved off the meridian is the class of the longitude.  The two hypotheses are those of
the proof: at such a parameter the skein algebra has characters with the values `1` and `-1` on
the classes of curves, and two of them agree on the diagrams which can be moved off the meridian
and differ on the longitude. -/
theorem curveClass_torus_longitude_notMem_zero
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∉
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 0 := by
  intro h
  refine TorusEven.curveClass_longitude_notMem_span_of_even A hA h2
    (Submodule.span_mono (image_mono ?_) h)
  rintro α ⟨hα, hn⟩
  rw [Finset.sum_singleton] at hn
  exact ⟨hα, 0, Even.zero, le_antisymm hn zero_le⟩

/-- The terms `F_0` and `F_1` of the filtration of the skein algebra of the torus for the
meridian differ, when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients. -/
theorem intersectionFiltration_torus_zero_ne_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    intersectionFiltration Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 0 ≠
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 1 := fun h =>
  curveClass_torus_longitude_notMem_zero R A hA h2
    (h ▸ curveClass_torus_longitude_mem_one R A)

/-- **In the source's setting**, over the complex numbers at the primitive sixth root of unity
`1/2 + (√3/2) i`, the terms `F_0` and `F_1` of the filtration of the skein algebra of the torus
for the meridian differ: the class of the longitude lies in `F_1` and not in `F_0`. -/
theorem intersectionFiltration_torus_complex_zero_ne_one :
    intersectionFiltration Surface.torusOrientation ℂ SixthRoot.unit
        {{x : Circle × Circle | x.2 = 1}} 0 ≠
      intersectionFiltration Surface.torusOrientation ℂ SixthRoot.unit
        {{x : Circle × Circle | x.2 = 1}} 1 :=
  intersectionFiltration_torus_zero_ne_one ℂ SixthRoot.unit SixthRoot.unit_add_inv two_ne_zero

/-- An instance of the source's Proposition 3.7, by which `F_n F_l ⊆ F_{n+l}`.  On the torus,
for the meridian alone, let the curves of slopes `(p, q)` and `(r, s)` cross once,
`p s - q r = 1`; their classes lie in `F_{|q|}` and `F_{|s|}`, and the product of their classes
lies in `F_{|q| + |s|}`. -/
theorem curveClass_torusCurve_mul_mem {p q r s : ℤ} (h : p * s - q * r = 1) :
    curveClass Surface.torusOrientation R A (torusCurve p q) *
        curveClass Surface.torusOrientation R A (torusCurve r s) ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} (q.natAbs + s.natAbs) := by
  have h3 : IsCoprime (p + r) (q + s) := ⟨s, -r, by linarith⟩
  have h4 : IsCoprime (p - r) (q - s) := ⟨s, -r, by linarith⟩
  rw [curveClass_torusCurve_mul_of_det_eq_one R A h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact intersectionFiltration_mono _ R A _ (Int.natAbs_add_le q s)
      (curveClass_torusCurve_mem R A h3)
  · exact intersectionFiltration_mono _ R A _ (Int.natAbs_sub_le q s)
      (curveClass_torusCurve_mem R A h4)

/-- The meridians `Circle × {1}` and `Circle × {-1}` of the torus are different curves. -/
theorem torus_meridian_ne_neg :
    {x : Circle × Circle | x.2 = 1} ≠ {x : Circle × Circle | x.2 = -1} := by
  intro he
  have h1 : ((1 : Circle), (1 : Circle)) ∈ {x : Circle × Circle | x.2 = -1} := he ▸ rfl
  exact Circle.neg_ne_self 1 (Eq.symm h1)

open Classical in
/-- The intersection numbers with the members of `𝒜` are added.  On the torus, for the two
parallel meridians `Circle × {1}` and `Circle × {-1}`, the class of the longitude, which meets
each of them once, lies in the term `F_2`. -/
theorem curveClass_torus_longitude_mem_two :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}, {x : Circle × Circle | x.2 = -1}} 2 := by
  refine curveClass_mem_intersectionFiltration _ R A isMulticurve_torus_longitude ?_
  rw [Finset.sum_pair torus_meridian_ne_neg, geometricIntersection_torus_meridian_neg,
    geometricIntersection_torus_longitude_meridian]
  rfl

open Classical in
/-- On the torus, for the two parallel meridians `Circle × {1}` and `Circle × {-1}`, the class
of the longitude does not lie in the term `F_1`, when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients: a simple diagram in that term has the same intersection number with both
meridians, so it can be moved off them. -/
theorem curveClass_torus_longitude_notMem_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∉
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}, {x : Circle × Circle | x.2 = -1}} 1 := by
  intro h
  refine TorusEven.curveClass_longitude_notMem_span_of_even A hA h2
    (Submodule.span_mono (image_mono ?_) h)
  rintro α ⟨hα, hn⟩
  rw [Finset.sum_pair torus_meridian_ne_neg, geometricIntersection_torus_meridian_neg] at hn
  refine ⟨hα, 0, Even.zero, ?_⟩
  generalize geometricIntersection α {x : Circle × Circle | x.2 = 1} = k at hn
  induction k using ENat.recTopCoe with
  | top => simp at hn
  | coe k =>
    have hk : k + k ≤ 1 := by exact_mod_cast hn
    have : k = 0 := by omega
    rw [this]

end Torus

end IntersectionFiltrationSanity

end Skein

end
