/-
Tests for the degree filtration of the skein algebra of a surface and of its centre.
-/
import Canon.Skein.DegreeFiltration
import Canon.Skein.IntersectionFiltration.Sanity
import Canon.Lemmas.Skein.IntersectionFiltrationPuncturedTorus
import Canon.Lemmas.Skein.PuncturedTorusCommute
import Canon.Lemmas.Skein.TorusCenter
import Canon.Skein.TorusMulticurve.Sanity
import Canon.Lemmas.Skein.ClosedDegreeFiltration
import Canon.Lemmas.Skein.TorusMeridianDegree
import Canon.Lemmas.Skein.IntersectionFiltrationPuncturedTorusProduct

/-!
# Tests for the degree filtration of a skein algebra and of its centre

The tests read `Skein.degreeFiltration` against its source.  The first term of the pair is
`F_k(K)` and the second is `F_k(Z)`.

* The first term: `F_k(K)` is the term of index `k` of the filtration associated to `𝒜`; it
  lies in a submodule exactly when the submodule contains the class of every simple diagram
  whose coordinates add up to at most `k`.
* The second term: a skein lies in `F_k(Z)` exactly when it lies in `F_k(K)` and commutes with
  every skein; `F_k(Z) ⊆ F_k(K)`; when the skein algebra is commutative, `F_k(Z) = F_k(K)`.
* Both terms grow with `k`, and the scalars lie in both.
* The once-punctured torus with its ideal triangulation, a surface of the source's kind: the
  class of the simple diagram `Circle × {-1}`, of coordinates `0`, `1`, `1`, lies in `F_2(K)`
  and, when `A + A⁻¹ = 1` and `2 ≠ 0`, not in `F_1(K)`; it lies in `F_2(Z)` exactly when
  `A = A⁻¹`.  Over the complex numbers at the root of unity `-1` it lies in `F_2(Z)` and is not
  a scalar; at a primitive sixth root of unity it lies in `F_2(K)` and in no term `F_k(Z)`; over
  the integers modulo `3` at `-1` it lies in `F_2(Z)` and not in `F_1(Z)`.  These tests hold
  for every orientation of the once-punctured torus, and one of them is read for the
  orientation of the torus, restricted.
* The torus: an instance of `F_n(K) F_l(K) ⊆ F_{n+l}(K)`, the source's claim (i); at a parameter
  which is not a root of unity, every term `F_k(Z)` consists of the scalars.
-/

namespace Skein

namespace DegreeFiltrationSanity

open scoped Manifold ContDiff

open Set Surface

/-! ### Properties -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The first term** `F_k(K)` is the term of index `k` of the filtration of the skein algebra
associated to `𝒜`, of `Skein.intersectionFiltration`. -/
theorem degreeFiltration_fst [T2Space F] (𝒜 : Finset (Set F)) (k : ℕ) :
    (degreeFiltration o R A 𝒜 k).1 = intersectionFiltration o R A 𝒜 k :=
  rfl

/-- **The span of the simple diagrams of degree at most `k`.**  The term `F_k(K)` lies in a
submodule `N` exactly when `N` contains the class of every simple diagram whose intersection
numbers with the members of `𝒜`, its coordinates, add up to at most `k`. -/
theorem degreeFiltration_fst_le_iff [T2Space F] (𝒜 : Finset (Set F)) (k : ℕ)
    (N : Submodule R (SkeinAlgebra o R A)) :
    (degreeFiltration o R A 𝒜 k).1 ≤ N ↔ ∀ α : Set F, IsMulticurve α →
      ∑ a ∈ 𝒜, geometricIntersection α a ≤ k → curveClass o R A α ∈ N :=
  IntersectionFiltrationSanity.intersectionFiltration_le_iff o R A 𝒜 k N

/-- **Membership in the second term.**  A skein lies in `F_k(Z)` exactly when it lies in
`F_k(K)` and commutes with every skein. -/
theorem mem_degreeFiltration_snd_iff [T2Space F] (𝒜 : Finset (Set F)) (k : ℕ)
    (x : SkeinAlgebra o R A) :
    x ∈ (degreeFiltration o R A 𝒜 k).2 ↔
      x ∈ (degreeFiltration o R A 𝒜 k).1 ∧ ∀ y : SkeinAlgebra o R A, y * x = x * y := by
  unfold degreeFiltration
  rw [Submodule.mem_inf, Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]

/-- `F_k(Z) ⊆ F_k(K)`. -/
theorem degreeFiltration_snd_le_fst [T2Space F] (𝒜 : Finset (Set F)) (k : ℕ) :
    (degreeFiltration o R A 𝒜 k).2 ≤ (degreeFiltration o R A 𝒜 k).1 := fun x hx =>
  ((mem_degreeFiltration_snd_iff o R A 𝒜 k x).1 hx).1

/-- Both terms grow with `k`. -/
theorem degreeFiltration_mono [T2Space F] (𝒜 : Finset (Set F)) {k l : ℕ} (h : k ≤ l) :
    (degreeFiltration o R A 𝒜 k).1 ≤ (degreeFiltration o R A 𝒜 l).1 ∧
      (degreeFiltration o R A 𝒜 k).2 ≤ (degreeFiltration o R A 𝒜 l).2 :=
  ⟨IntersectionFiltrationSanity.intersectionFiltration_mono o R A 𝒜 h, fun x hx =>
    (mem_degreeFiltration_snd_iff o R A 𝒜 l x).2
      ⟨IntersectionFiltrationSanity.intersectionFiltration_mono o R A 𝒜 h
        ((mem_degreeFiltration_snd_iff o R A 𝒜 k x).1 hx).1,
        ((mem_degreeFiltration_snd_iff o R A 𝒜 k x).1 hx).2⟩⟩

/-- The scalars, among them the unit of the skein algebra, lie in every term `F_k(K)` and in
every term `F_k(Z)`. -/
theorem algebraMap_mem_degreeFiltration [T2Space F] (𝒜 : Finset (Set F)) (k : ℕ) (r : R) :
    algebraMap R (SkeinAlgebra o R A) r ∈ (degreeFiltration o R A 𝒜 k).1 ∧
      algebraMap R (SkeinAlgebra o R A) r ∈ (degreeFiltration o R A 𝒜 k).2 :=
  ⟨IntersectionFiltrationSanity.algebraMap_mem_intersectionFiltration o R A 𝒜 k r,
    (mem_degreeFiltration_snd_iff o R A 𝒜 k _).2
      ⟨IntersectionFiltrationSanity.algebraMap_mem_intersectionFiltration o R A 𝒜 k r,
        fun y => (Algebra.commutes r y).symm⟩⟩

/-- **The commutative case.**  When the skein algebra is commutative, `F_k(Z)` is the whole
term `F_k(K)`. -/
theorem degreeFiltration_snd_eq_fst_of_forall_mul_comm [T2Space F] (𝒜 : Finset (Set F)) (k : ℕ)
    (h : ∀ x y : SkeinAlgebra o R A, x * y = y * x) :
    (degreeFiltration o R A 𝒜 k).2 = (degreeFiltration o R A 𝒜 k).1 := by
  ext x
  rw [mem_degreeFiltration_snd_iff]
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun y => h y x⟩⟩

/-- A skein which does not commute with some skein lies in no term `F_k(Z)`. -/
theorem notMem_degreeFiltration_snd_of_mul_ne [T2Space F] (𝒜 : Finset (Set F)) (k : ℕ)
    {x y : SkeinAlgebra o R A} (h : y * x ≠ x * y) : x ∉ (degreeFiltration o R A 𝒜 k).2 :=
  fun hx => h (((mem_degreeFiltration_snd_iff o R A 𝒜 k x).1 hx).2 y)

end General

/-! ### The once-punctured torus with its ideal triangulation -/

section PuncturedTorus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- **The source's setting: a simple diagram of coordinates `0`, `1`, `1`.**  The
once-punctured torus has one puncture and Euler characteristic `-1`, and the three edges of its
ideal triangulation `Surface.IdealTriangulation.puncturedTorus` are a coordinate datum.  The
class of the simple diagram `Circle × {-1}`, whose coordinates add up to `2`, lies in
`F_2(K)`. -/
theorem curveClass_puncturedTorus_neg_meridian_mem_fst_two :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
      (degreeFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).1 :=
  curveClass_neg_meridian_mem_intersectionFiltration_two o R A

open Classical in
/-- **The degree is exact.**  When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients, the
class of the simple diagram `Circle × {-1}` of the once-punctured torus does not lie in
`F_1(K)`: its coordinates add up to `2`. -/
theorem curveClass_puncturedTorus_neg_meridian_notMem_fst_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
      (degreeFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1).1 :=
  curveClass_neg_meridian_notMem_intersectionFiltration_one o R A hA h2

open Classical in
/-- **A central simple diagram.**  The class of the simple diagram `Circle × {-1}` of the
once-punctured torus lies in `F_2(Z)` exactly when `A = A⁻¹`: for these parameters the skein
algebra is commutative, and for the others the class does not commute with the class of a curve
crossing it once. -/
theorem curveClass_puncturedTorus_neg_meridian_mem_snd_two_iff :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
        (degreeFiltration o R A
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).2 ↔
      (A : R) = ((A⁻¹ : Rˣ) : R) := by
  rw [mem_degreeFiltration_snd_iff, ← Punctured.curveClass_neg_meridian_mem_center_iff o R A,
    Subalgebra.mem_center_iff]
  exact ⟨fun h => h.2, fun h => ⟨curveClass_neg_meridian_mem_intersectionFiltration_two o R A, h⟩⟩

open Classical in
/-- **A simple diagram outside every term of the centre.**  When `A ≠ A⁻¹`, the class of the
simple diagram `Circle × {-1}` of the once-punctured torus lies in no term `F_k(Z)`, though it
lies in the terms `F_k(K)` for `k ≥ 2`. -/
theorem curveClass_puncturedTorus_neg_meridian_notMem_snd (hA : (A : R) ≠ ((A⁻¹ : Rˣ) : R))
    (k : ℕ) :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
      (degreeFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) k).2 := by
  intro h
  refine hA ((Punctured.curveClass_neg_meridian_mem_center_iff o R A).1 ?_)
  rw [Subalgebra.mem_center_iff]
  exact ((mem_degreeFiltration_snd_iff o R A _ k _).1 h).2

open Classical in
/-- When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients, the class of the simple diagram
`Circle × {-1}` of the once-punctured torus does not lie in `F_1(Z)`. -/
theorem curveClass_puncturedTorus_neg_meridian_notMem_snd_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
      (degreeFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1).2 :=
  fun h => curveClass_puncturedTorus_neg_meridian_notMem_fst_one o R A hA h2
    (degreeFiltration_snd_le_fst o R A _ 1 h)

open Classical in
/-- **The root of unity `-1` in characteristic `3`.**  Over the integers modulo `3` at the
parameter `-1`, where the skein algebra is commutative, the class of the simple diagram
`Circle × {-1}` of the once-punctured torus lies in `F_2(Z)` and not in `F_1(Z)`: the terms
`F_1(Z)` and `F_2(Z)` differ. -/
theorem degreeFiltration_puncturedTorus_zmod_three_snd :
    curveClass o (ZMod 3) (-1) {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
        (degreeFiltration o (ZMod 3) (-1)
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).2 ∧
      curveClass o (ZMod 3) (-1) {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
        (degreeFiltration o (ZMod 3) (-1)
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1).2 :=
  ⟨(curveClass_puncturedTorus_neg_meridian_mem_snd_two_iff o (ZMod 3) (-1)).2 (by decide),
    curveClass_puncturedTorus_neg_meridian_notMem_snd_one o (ZMod 3) (-1) (by decide)
      (by decide)⟩

open Classical in
/-- **The complex numbers at the root of unity `-1`.**  The class of the simple diagram
`Circle × {-1}` of the once-punctured torus lies in `F_2(Z)`, and it is not a scalar. -/
theorem curveClass_puncturedTorus_neg_meridian_mem_snd_two_complex_neg_one :
    curveClass o ℂ (-1) {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
        (degreeFiltration o ℂ (-1)
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).2 ∧
      curveClass o ℂ (-1) {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
        Submodule.span ℂ {(1 : SkeinAlgebra o ℂ (-1))} :=
  ⟨(curveClass_puncturedTorus_neg_meridian_mem_snd_two_iff o ℂ (-1)).2 (by simp),
    Punctured.curveClass_neg_meridian_notMem_span_one o ℂ (-1)⟩

open Classical in
/-- **The complex numbers at a primitive sixth root of unity.**  At the parameter
`1/2 + (√3/2) i`, the term `F_2(Z)` is smaller than the term `F_2(K)` for the once-punctured
torus: the class of the simple diagram `Circle × {-1}` lies in `F_2(K)` and not in `F_2(Z)`. -/
theorem degreeFiltration_puncturedTorus_complex_snd_ne_fst :
    (degreeFiltration o ℂ SixthRoot.unit
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).2 ≠
      (degreeFiltration o ℂ SixthRoot.unit
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).1 := by
  intro h
  refine curveClass_puncturedTorus_neg_meridian_notMem_snd o ℂ SixthRoot.unit ?_ 2
    (h ▸ curveClass_puncturedTorus_neg_meridian_mem_fst_two o ℂ SixthRoot.unit)
  intro hA
  have h1 := SixthRoot.unit_add_inv
  rw [← hA] at h1
  have h2 : ((SixthRoot.unit : ℂˣ) : ℂ) * ((SixthRoot.unit⁻¹ : ℂˣ) : ℂ) = 1 :=
    SixthRoot.unit.mul_inv
  rw [← hA] at h2
  have h3 : ((SixthRoot.unit : ℂˣ) : ℂ) = 1 / 2 := by linear_combination h1 / 2
  rw [h3] at h2
  norm_num at h2

open Classical in
/-- **A fixed orientation.**  The once-punctured torus carries the orientation of the torus
`Circle × Circle`, restricted to it.  For this orientation, over the complex numbers, the class
of the simple diagram `Circle × {-1}` lies in `F_2(Z)` at the root of unity `-1`, and the term
`F_2(Z)` is smaller than the term `F_2(K)` at the primitive sixth root of unity
`1/2 + (√3/2) i`. -/
theorem degreeFiltration_puncturedTorus_restrictOpens :
    curveClass (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ (-1)
          {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
        (degreeFiltration (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ (-1)
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).2 ∧
      (degreeFiltration (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ
          SixthRoot.unit (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).2 ≠
        (degreeFiltration (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ
          SixthRoot.unit (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).1 :=
  ⟨(curveClass_puncturedTorus_neg_meridian_mem_snd_two_complex_neg_one _).1,
    degreeFiltration_puncturedTorus_complex_snd_ne_fst _⟩

end PuncturedTorus

/-! ### The torus -/

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **An instance of the source's claim (i)**, by which `F_n(K) F_l(K) ⊆ F_{n+l}(K)`.  On the
torus, for the meridian `Circle × {1}` alone, let the curves of slopes `(p, q)` and `(r, s)`
cross once, `p s - q r = 1`.  Their classes lie in `F_{|q|}(K)` and `F_{|s|}(K)`, and the
product of the classes lies in `F_{|q| + |s|}(K)`. -/
theorem curveClass_torusCurve_mul_mem_fst {p q r s : ℤ} (h : p * s - q * r = 1) :
    curveClass Surface.torusOrientation R A (torusCurve p q) ∈
        (degreeFiltration Surface.torusOrientation R A
          {{x : Circle × Circle | x.2 = 1}} q.natAbs).1 ∧
      curveClass Surface.torusOrientation R A (torusCurve r s) ∈
        (degreeFiltration Surface.torusOrientation R A
          {{x : Circle × Circle | x.2 = 1}} s.natAbs).1 ∧
      curveClass Surface.torusOrientation R A (torusCurve p q) *
          curveClass Surface.torusOrientation R A (torusCurve r s) ∈
        (degreeFiltration Surface.torusOrientation R A
          {{x : Circle × Circle | x.2 = 1}} (q.natAbs + s.natAbs)).1 :=
  ⟨IntersectionFiltrationSanity.curveClass_torusCurve_mem R A ⟨s, -r, by linarith⟩,
    IntersectionFiltrationSanity.curveClass_torusCurve_mem R A ⟨-q, p, by linarith⟩,
    IntersectionFiltrationSanity.curveClass_torusCurve_mul_mem R A h⟩

/-- **The torus at a parameter which is not a root of unity.**  Over a ring without zero
divisors, when no power `A ^ n` with `n ≥ 1` is `1`, the centre of the skein algebra of the
torus consists of the scalars, and so does every term `F_k(Z)`, for every finite set `𝒜`. -/
theorem degreeFiltration_torus_snd_eq_span_one [NoZeroDivisors R]
    (hA : ∀ n : ℕ, 0 < n → (A : R) ^ n ≠ 1)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (𝒜 : Finset (Set (Circle × Circle))) (k : ℕ) :
    (degreeFiltration o R A 𝒜 k).2 = Submodule.span R {(1 : SkeinAlgebra o R A)} := by
  apply le_antisymm
  · intro x hx
    have hc : x ∈ Subalgebra.center R (SkeinAlgebra o R A) := by
      rw [Subalgebra.mem_center_iff]
      exact ((mem_degreeFiltration_snd_iff o R A 𝒜 k x).1 hx).2
    rw [center_skeinAlgebra_torus R A hA o] at hc
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hc
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_singleton_le_iff_mem]
    simpa using (algebraMap_mem_degreeFiltration o R A 𝒜 k 1).2

end Torus

end DegreeFiltrationSanity

end Skein

/-!
## Further tests: the source's claim (i)

The source's claim (i) is that the terms `F_k(K)` form an algebra filtration,
`F_k(K) F_l(K) ⊆ F_{k+l}(K)`.

* In general it holds exactly when it holds for the products of the classes of two simple
  diagrams, and where it holds the terms `F_k(Z)` of the centre satisfy it too.
* On the once-punctured torus with its ideal triangulation, a surface of the source's kind: the
  classes of the simple diagrams `Circle × {-1}` and `{-1} × Circle`, which cross once, lie in
  `F_2(K)` and their product lies in `F_4(K)`, for every orientation.
* On the torus, for the meridian alone: the claim holds for the links labelled by any two pairs
  of integers, which may cross any number of times and whose classes span the skein algebra;
  the terms `F_k(K)` exhaust the skein algebra.
-/

namespace Skein

namespace DegreeFiltrationSanity

open scoped Manifold ContDiff

open Set Surface

/-! ### Claim (i) in general -/

section ClaimGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- **Claim (i) is a statement about the simple diagrams.**  The product of the terms `F_k(K)`
and `F_l(K)` lies in `F_{k+l}(K)` exactly when the product of the classes of any two simple
diagrams, whose coordinates add up to at most `k` and to at most `l`, lies in `F_{k+l}(K)`. -/
theorem degreeFiltration_fst_mul_le_iff [T2Space F] (𝒜 : Finset (Set F)) (k l : ℕ) :
    (degreeFiltration o R A 𝒜 k).1 * (degreeFiltration o R A 𝒜 l).1 ≤
        (degreeFiltration o R A 𝒜 (k + l)).1 ↔
      ∀ α β : Set F, IsMulticurve α → ∑ a ∈ 𝒜, geometricIntersection α a ≤ k →
        IsMulticurve β → ∑ a ∈ 𝒜, geometricIntersection β a ≤ l →
        curveClass o R A α * curveClass o R A β ∈ (degreeFiltration o R A 𝒜 (k + l)).1 := by
  constructor
  · intro h α β hα hαk hβ hβl
    exact h (Submodule.mul_mem_mul (Submodule.subset_span ⟨α, ⟨hα, hαk⟩, rfl⟩)
      (Submodule.subset_span ⟨β, ⟨hβ, hβl⟩, rfl⟩))
  · intro h
    change Submodule.span R _ * Submodule.span R _ ≤ _
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨α, ⟨hα, hαk⟩, rfl⟩, _, ⟨β, ⟨hβ, hβl⟩, rfl⟩, rfl⟩
    exact h α β hα hαk hβ hβl

/-- **The terms of the centre inherit claim (i).**  Where `F_k(K) F_l(K) ⊆ F_{k+l}(K)`, also
`F_k(Z) F_l(Z) ⊆ F_{k+l}(Z)`: a product of central skeins is central. -/
theorem degreeFiltration_snd_mul_le [T2Space F] (𝒜 : Finset (Set F)) (k l : ℕ)
    (h : (degreeFiltration o R A 𝒜 k).1 * (degreeFiltration o R A 𝒜 l).1 ≤
      (degreeFiltration o R A 𝒜 (k + l)).1) :
    (degreeFiltration o R A 𝒜 k).2 * (degreeFiltration o R A 𝒜 l).2 ≤
      (degreeFiltration o R A 𝒜 (k + l)).2 := by
  rw [Submodule.mul_le]
  intro x hx y hy
  rw [mem_degreeFiltration_snd_iff] at hx hy ⊢
  refine ⟨h (Submodule.mul_mem_mul hx.1 hy.1), fun z => ?_⟩
  rw [← mul_assoc, hx.2 z, mul_assoc, hy.2 z, ← mul_assoc]

end ClaimGeneral

/-! ### Claim (i) on the once-punctured torus with its ideal triangulation -/

section ClaimPuncturedTorus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- **An instance of the source's claim (i) on a surface of the source's kind**, for every
orientation, commutative ring and unit.  On the once-punctured torus with the three edges of its
ideal triangulation, the simple diagrams `Circle × {-1}` and `{-1} × Circle`, of coordinates
`0`, `1`, `1` and `1`, `0`, `1`, cross once.  Their classes lie in `F_2(K)`, and the product of
the classes lies in `F_4(K) = F_{2+2}(K)`: it is a combination of the classes of the curves
`x₁ = -x₂` and `x₁ = -x₂⁻¹` obtained by resolving the crossing, of coordinates `1`, `1`, `0`
and `1`, `1`, `2`. -/
theorem curveClass_puncturedTorus_neg_meridian_mul_neg_longitude_mem_fst :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
        (degreeFiltration o R A
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).1 ∧
      curveClass o R A {x : puncturedTorus | (x : Circle × Circle).1 = -1} ∈
        (degreeFiltration o R A
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2).1 ∧
      curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} *
          curveClass o R A {x : puncturedTorus | (x : Circle × Circle).1 = -1} ∈
        (degreeFiltration o R A
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 4).1 :=
  ⟨curveClass_neg_meridian_mem_intersectionFiltration_two o R A,
    curveClass_neg_longitude_mem_intersectionFiltration_two o R A,
    curveClass_neg_meridian_mul_neg_longitude_mem_intersectionFiltration_four o R A⟩

end ClaimPuncturedTorus

/-! ### Claim (i) on the torus -/

section ClaimTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- On the torus, for the meridian `Circle × {1}` alone, the class of the link labelled by the
pair `(p, q)`, which is made of `gcd (p, q)` parallel curves of slope `(p, q) / gcd (p, q)`,
lies in `F_{|q|}(K)`: the link meets the meridian in at most `|q|` points. -/
theorem curveClass_torusMulticurve_mem_fst (v : ℤ × ℤ) :
    curveClass Surface.torusOrientation R A (torusMulticurve v) ∈
      (degreeFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} v.2.natAbs).1 := by
  refine IntersectionFiltrationSanity.curveClass_mem_intersectionFiltration _ R A
    (TorusMulticurveSanity.isMulticurve_torusMulticurve v) ?_
  rw [Finset.sum_singleton]
  exact geometricIntersection_torusMulticurve_meridian_le v

/-- **The source's claim (i) for all the labelled links of the torus**, over every commutative
ring and at every unit.  On the torus, for the meridian `Circle × {1}` alone, the product of the
classes of the links labelled by any two pairs `(p, q)` and `(r, s)`, which lie in `F_{|q|}(K)`
and in `F_{|s|}(K)`, lies in `F_{|q| + |s|}(K)`.  The two links may cross any number of times,
and the product is a combination of many labelled links, by the product-to-sum formula of
Frohman and Gelca. -/
theorem curveClass_torusMulticurve_mul_mem_fst (u w : ℤ × ℤ) :
    curveClass Surface.torusOrientation R A (torusMulticurve u) *
        curveClass Surface.torusOrientation R A (torusMulticurve w) ∈
      (degreeFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} (u.2.natAbs + w.2.natAbs)).1 := by
  have hle : ∀ k : ℕ,
      Submodule.span R (insert 1 (torusThreaded R A '' {v : ℤ × ℤ | v.2.natAbs ≤ k})) ≤
        (degreeFiltration Surface.torusOrientation R A
          {{x : Circle × Circle | x.2 = 1}} k).1 := by
    intro k
    rw [Submodule.span_le]
    rintro _ (rfl | ⟨v, hv, rfl⟩)
    · simpa using (algebraMap_mem_degreeFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} k 1).1
    · refine Submodule.span_le.2 ?_ (torusThreaded_mem_span_curveClass_torusMulticurve R A v)
      rintro _ ⟨w, hw, rfl⟩
      exact (degreeFiltration_mono Surface.torusOrientation R A _ (le_trans hw hv)).1
        (curveClass_torusMulticurve_mem_fst R A w)
  exact hle _ ((torusThreaded_isThreadedFamily R A).span_mul_span_le _ _
    (Submodule.mul_mem_mul (curveClass_torusMulticurve_mem_span_torusThreaded R A u)
      (curveClass_torusMulticurve_mem_span_torusThreaded R A w)))

/-- **The source's claim (i) on the torus, for the spans of the labelled links.**  On the torus,
for the meridian `Circle × {1}` alone, let `G_k` be the span of the classes of the links
labelled by the pairs `(p, q)` with `|q| ≤ k`, a part of `F_k(K)`.  Then
`G_k G_l ⊆ F_{k+l}(K)` for all `k` and `l`. -/
theorem span_curveClass_torusMulticurve_mul_le_fst (k l : ℕ) :
    Submodule.span R
          ((fun v : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve v)) ''
            {v : ℤ × ℤ | v.2.natAbs ≤ k}) *
        Submodule.span R
          ((fun v : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve v)) ''
            {v : ℤ × ℤ | v.2.natAbs ≤ l}) ≤
      (degreeFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} (k + l)).1 := by
  rw [Submodule.span_mul_span, Submodule.span_le]
  intro x hx
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩ := Set.mem_mul.1 hx
  exact (degreeFiltration_mono Surface.torusOrientation R A _ (add_le_add hu hw)).1
    (curveClass_torusMulticurve_mul_mem_fst R A u w)

/-- **The terms `F_k(K)` exhaust the skein algebra of the torus**, for the meridian
`Circle × {1}` alone: the classes of the labelled links span the skein algebra, and each of
them lies in a term. -/
theorem iSup_degreeFiltration_torus_fst :
    ⨆ k, (degreeFiltration Surface.torusOrientation R A
      {{x : Circle × Circle | x.2 = 1}} k).1 = ⊤ := by
  rw [eq_top_iff, ← span_range_curveClass_torusMulticurve R A, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (curveClass_torusMulticurve_mem_fst R A v)

end ClaimTorus

end DegreeFiltrationSanity

end Skein
