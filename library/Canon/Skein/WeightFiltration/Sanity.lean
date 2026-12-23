/-
Tests for the weight filtration of a skein algebra, of `Canon.Skein.WeightFiltration`.
-/
import Canon.Skein.WeightFiltration
import Canon.Skein.IntersectionFiltration
import Canon.Skein.Torus.Sanity
import Canon.Surface.DiagramWeight.Sanity
import Canon.Lemmas.Skein.IntersectionFiltration
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Skein.WeightFiltration

/-!
# Tests for `Skein.weightFiltration`

* Properties: `𝓕_i` contains the class of every simple diagram of weight at most `i`, and it is
  the least submodule which does; `𝓕_i ⊆ 𝓕_j` for `i ≤ j`; the terms of negative index are
  zero; the unit lies in the terms of index at least `0` and, when the skein algebra is not
  zero, in no term of negative index; the union of the terms is spanned by the simple diagrams
  of finite weight; the term of index `n ≥ 0` is the term `F_n` of
  `Skein.intersectionFiltration`.
* The source's definition: when the classes of the simple diagrams, one for each isotopy class,
  form a basis of the skein algebra, a skein lies in `𝓕_i` exactly when every simple diagram of
  its expansion has weight at most `i`, that is when it is zero or its weight, the greatest of
  these weights, is at most `i`.
* The once-punctured torus with the ideal triangulation
  `Surface.IdealTriangulation.puncturedTorus`, whose three edges are the arcs of the meridian,
  the longitude and the diagonal: the class of the curve `Circle × {-1}`, of weight `2`, lies
  in `𝓕_2` and, when `A + A⁻¹ = 1` and `2 ≠ 0`, not in `𝓕_1`, so that `𝓕_1 ≠ 𝓕_2`, for instance
  over the complex numbers at a primitive sixth root of unity.  These tests hold for every
  orientation of the once-punctured torus, and one of them is read for the orientation of the
  torus, restricted.
* The torus with the meridian and the longitude: the class of the curve of slope `(p, q)` lies
  in `𝓕_{|p| + |q|}`, and the product of the classes of two curves which cross once lies in the
  term whose index is the sum of their weights, an instance of `𝓕_i ∗ 𝓕_j ⊆ 𝓕_{i+j}`.
* The torus with the meridian alone: the class of the longitude lies in `𝓕_1` and, when
  `A + A⁻¹ = 1` and `2 ≠ 0`, not in `𝓕_0`, so that `𝓕_0 ≠ 𝓕_1`, for instance over the complex
  numbers at a primitive sixth root of unity; the unit does not lie in `𝓕_{-1}`.
* The plane has no simple diagram but the empty one, so there the terms of index at least `0`
  are the scalars.
-/

noncomputable section

namespace Skein

namespace WeightFiltrationSanity

open scoped Manifold ContDiff

open Set Surface

/-! ### Properties -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a simple diagram of weight `w` lies in `𝓕_i` for `w ≤ i`. -/
theorem curveClass_mem_weightFiltration [T2Space F] {𝒞 : Finset (Set F)} {S : Set F}
    (hS : IsMulticurve S)
    {w : ℕ} (hw : diagramWeight 𝒞 S = w) {i : ℤ} (hi : (w : ℤ) ≤ i) :
    curveClass o R A S ∈ weightFiltration o R A 𝒞 i :=
  Submodule.subset_span ⟨S, ⟨hS, w, hw, hi⟩, rfl⟩

/-- `𝓕_i` lies in a submodule `N` exactly when `N` contains the class of every simple diagram
of weight at most `i`. -/
theorem weightFiltration_le_iff [T2Space F] (𝒞 : Finset (Set F)) (i : ℤ)
    (N : Submodule R (SkeinAlgebra o R A)) :
    weightFiltration o R A 𝒞 i ≤ N ↔ ∀ (S : Set F) (w : ℕ), IsMulticurve S →
      diagramWeight 𝒞 S = w → (w : ℤ) ≤ i → curveClass o R A S ∈ N := by
  unfold weightFiltration
  rw [Submodule.span_le]
  constructor
  · intro h S w hS hw hi
    exact h ⟨S, ⟨hS, w, hw, hi⟩, rfl⟩
  · rintro h _ ⟨S, ⟨hS, w, hw, hi⟩, rfl⟩
    exact h S w hS hw hi

/-- The terms grow with the index. -/
theorem weightFiltration_mono [T2Space F] (𝒞 : Finset (Set F)) {i j : ℤ} (h : i ≤ j) :
    weightFiltration o R A 𝒞 i ≤ weightFiltration o R A 𝒞 j :=
  Submodule.span_mono (image_mono fun _ hS =>
    ⟨hS.1, hS.2.imp fun _ hw => ⟨hw.1, hw.2.trans h⟩⟩)

/-- The terms of negative index are zero: the zero skein alone has weight `-∞`. -/
theorem weightFiltration_of_neg [T2Space F] (𝒞 : Finset (Set F)) {i : ℤ} (hi : i < 0) :
    weightFiltration o R A 𝒞 i = ⊥ := by
  have : {S : Set F | IsMulticurve S ∧ ∃ w : ℕ, diagramWeight 𝒞 S = w ∧ (w : ℤ) ≤ i} = ∅ :=
    eq_empty_of_forall_notMem fun S ⟨_, w, _, hw⟩ => by omega
  unfold weightFiltration
  rw [this, image_empty, Submodule.span_empty]

/-- The class of the empty diagram is the unit of the skein algebra. -/
theorem curveClass_empty [T2Space F] : curveClass o R A (∅ : Set F) = 1 := by
  rw [curveClass_of_forall_isInteriorPoint o R A (C := (∅ : Set F)) (fun _ h => h.elim),
    empty_prod, FramedLink.ofSet_empty]
  rfl

/-- The unit of the skein algebra, the class of the empty diagram, has weight `0`: it lies in
the terms of index at least `0`. -/
theorem one_mem_weightFiltration [T2Space F] (𝒞 : Finset (Set F)) {i : ℤ} (hi : 0 ≤ i) :
    (1 : SkeinAlgebra o R A) ∈ weightFiltration o R A 𝒞 i := by
  have h := curveClass_mem_weightFiltration o R A (𝒞 := 𝒞) (isMulticurve_empty (X := F))
    (w := 0) (DiagramWeightSanity.diagramWeight_empty_diagram 𝒞) (i := i) (by simpa using hi)
  rwa [curveClass_empty] at h

/-- When `A + A⁻¹ = 1` over a ring which is not zero, the unit of the skein algebra of a
Hausdorff surface lies in no term of negative index. -/
theorem one_notMem_weightFiltration_of_neg [T2Space F] [Nontrivial R]
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (𝒞 : Finset (Set F)) {i : ℤ} (hi : i < 0) :
    (1 : SkeinAlgebra o R A) ∉ weightFiltration o R A 𝒞 i := by
  rw [weightFiltration_of_neg o R A 𝒞 hi, Submodule.mem_bot]
  intro h
  have h1 := map_one (SkeinAlgebra.sqrtSignChar o R A (fun _ : F => (1 : ℂ)) continuous_const
    (fun _ => one_ne_zero) hA)
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The term of index `n ≥ 0` is the term `F_n` of the filtration by intersection numbers with
the members of the family: the span of the classes of the simple diagrams whose intersection
numbers with the members add up to at most `n`. -/
theorem weightFiltration_natCast [T2Space F] (𝒞 : Finset (Set F)) (n : ℕ) :
    weightFiltration o R A 𝒞 (n : ℤ) = intersectionFiltration o R A 𝒞 n := by
  have : {S : Set F | IsMulticurve S ∧ ∃ w : ℕ, diagramWeight 𝒞 S = w ∧ (w : ℤ) ≤ (n : ℤ)} =
      {S | IsMulticurve S ∧ ∑ a ∈ 𝒞, geometricIntersection S a ≤ n} := by
    ext S
    constructor
    · rintro ⟨hS, w, hw, hi⟩
      refine ⟨hS, ?_⟩
      have h : diagramWeight 𝒞 S ≤ (n : ℕ∞) := by
        rw [hw]
        exact_mod_cast hi
      exact h
    · rintro ⟨hS, hn⟩
      obtain ⟨w, hw⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hn)
      refine ⟨hS, w, hw.symm, ?_⟩
      have h : (w : ℕ∞) ≤ n := hw ▸ hn
      exact_mod_cast h
  unfold weightFiltration intersectionFiltration
  rw [this]

/-- The union of the terms: the submodule spanned by the classes of the simple diagrams of
finite weight. -/
theorem iSup_weightFiltration [T2Space F] (𝒞 : Finset (Set F)) :
    ⨆ i, weightFiltration o R A 𝒞 i = Submodule.span R (curveClass o R A ''
      {S | IsMulticurve S ∧ diagramWeight 𝒞 S ≠ ⊤}) := by
  apply le_antisymm
  · refine iSup_le fun i => Submodule.span_mono (image_mono ?_)
    rintro S ⟨hS, w, hw, -⟩
    exact ⟨hS, by rw [hw]; exact ENat.natCast_ne_top w⟩
  · rw [Submodule.span_le]
    rintro _ ⟨S, ⟨hS, hfin⟩, rfl⟩
    obtain ⟨w, hw⟩ := ENat.ne_top_iff_exists.1 hfin
    exact Submodule.mem_iSup_of_mem (w : ℤ)
      (curveClass_mem_weightFiltration o R A hS hw.symm le_rfl)

/-! ### The source's definition -/

/-- **The source's definition**, under its theorem that the simple diagrams form a basis.  Let
`b` be a basis of the skein algebra made of the classes of simple diagrams `S j`, such that the
class of every simple diagram is one of the `b j`, with the same weight: one simple diagram for
each isotopy class.  A skein `β` lies in `𝓕_i` exactly when every simple diagram with a non-zero
coefficient in the expansion of `β` has weight at most `i`. -/
theorem mem_weightFiltration_iff_forall_support [T2Space F] {ι : Type*} (𝒞 : Finset (Set F))
    (b : Module.Basis ι R (SkeinAlgebra o R A)) (S : ι → Set F) (hS : ∀ j, IsMulticurve (S j))
    (hb : ∀ j, b j = curveClass o R A (S j))
    (hw : ∀ S' : Set F, IsMulticurve S' → ∃ j, curveClass o R A S' = b j ∧
      diagramWeight 𝒞 S' = diagramWeight 𝒞 (S j))
    (β : SkeinAlgebra o R A) (i : ℤ) :
    β ∈ weightFiltration o R A 𝒞 i ↔
      ∀ j ∈ (b.repr β).support, ∃ w : ℕ, diagramWeight 𝒞 (S j) = w ∧ (w : ℤ) ≤ i := by
  have hset : curveClass o R A ''
      {S' | IsMulticurve S' ∧ ∃ w : ℕ, diagramWeight 𝒞 S' = w ∧ (w : ℤ) ≤ i} =
        b '' {j | ∃ w : ℕ, diagramWeight 𝒞 (S j) = w ∧ (w : ℤ) ≤ i} := by
    ext x
    constructor
    · rintro ⟨S', ⟨hS', w, hw', hi⟩, rfl⟩
      obtain ⟨j, hj, hwj⟩ := hw S' hS'
      exact ⟨j, ⟨w, hwj ▸ hw', hi⟩, hj.symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨S j, ⟨hS j, hj⟩, (hb j).symm⟩
  unfold weightFiltration
  rw [hset, Module.Basis.mem_span_image]
  rfl

/-- **The source's definition, with the weight of a skein.**  Under the hypotheses of the
preceding test, a skein `β` lies in `𝓕_i` exactly when it is zero, of weight `-∞`, or its
weight, the greatest of the weights of the simple diagrams with a non-zero coefficient in its
expansion, is a natural number at most `i`. -/
theorem mem_weightFiltration_iff_weight_le [T2Space F] {ι : Type*} (𝒞 : Finset (Set F))
    (b : Module.Basis ι R (SkeinAlgebra o R A)) (S : ι → Set F) (hS : ∀ j, IsMulticurve (S j))
    (hb : ∀ j, b j = curveClass o R A (S j))
    (hw : ∀ S' : Set F, IsMulticurve S' → ∃ j, curveClass o R A S' = b j ∧
      diagramWeight 𝒞 S' = diagramWeight 𝒞 (S j))
    (β : SkeinAlgebra o R A) (i : ℤ) :
    β ∈ weightFiltration o R A 𝒞 i ↔ β = 0 ∨ ∃ w : ℕ, (w : ℤ) ≤ i ∧
      IsGreatest ((fun j => diagramWeight 𝒞 (S j)) '' ((b.repr β).support : Set ι)) w := by
  rw [mem_weightFiltration_iff_forall_support o R A 𝒞 b S hS hb hw]
  constructor
  · intro h
    by_cases hβ : β = 0
    · exact Or.inl hβ
    · have hne : (b.repr β).support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        exact fun h0 => hβ (b.repr.map_eq_zero_iff.1 h0)
      obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (b.repr β).support
        (fun j => diagramWeight 𝒞 (S j)) hne
      obtain ⟨w, hw₀, hi⟩ := h j₀ hj₀
      refine Or.inr ⟨w, hi, ⟨j₀, hj₀, hw₀⟩, ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      rw [← hw₀]
      exact hmax j hj
  · rintro (rfl | ⟨w, hi, -, hub⟩) j hj
    · simp at hj
    · have hle : diagramWeight 𝒞 (S j) ≤ (w : ℕ∞) := hub ⟨j, hj, rfl⟩
      obtain ⟨w', hw'⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top w) hle)
      refine ⟨w', hw'.symm, ?_⟩
      have h : (w' : ℕ∞) ≤ w := hw' ▸ hle
      have h' : w' ≤ w := by exact_mod_cast h
      omega

end General

/-! ### The once-punctured torus with its ideal triangulation -/

section PuncturedTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- **The source's setting.**  For the ideal triangulation
`Surface.IdealTriangulation.puncturedTorus` of the once-punctured torus, whose edges are the
arcs of the meridian, of the longitude and of the diagonal, the simple diagram `Circle × {-1}`
has weight `0 + 1 + 1 = 2`; so its class lies in the term `𝓕_2` of the weight filtration for the
edges of the triangulation, for every orientation of the punctured torus. -/
theorem curveClass_puncturedTorus_neg_meridian_mem_edges
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus) :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
      weightFiltration o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 :=
  curveClass_mem_weightFiltration o R A isMulticurve_puncturedTorus_neg_meridian (w := 2)
    DiagramWeightSanity.diagramWeight_puncturedTorus_edges le_rfl

open Classical in
/-- The same with the three arcs written out: the arcs of the meridian, of the longitude and of
the diagonal cut the once-punctured torus into two ideal triangles, and the class of the simple
diagram `Circle × {-1}`, of weight `2` with respect to them, lies in the term `𝓕_2`. -/
theorem curveClass_puncturedTorus_neg_meridian_mem
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus) :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
      weightFiltration o R A {{x : puncturedTorus | (x : Circle × Circle).2 = 1},
        {x : puncturedTorus | (x : Circle × Circle).1 = 1},
        {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2}} 2 :=
  curveClass_mem_weightFiltration o R A isMulticurve_puncturedTorus_neg_meridian (w := 2)
    DiagramWeightSanity.diagramWeight_puncturedTorus_neg_meridian le_rfl

open Classical in
/-- **A skein of weight exactly two.**  When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients, the class of the simple diagram `Circle × {-1}` of the once-punctured torus does
not lie in the term `𝓕_1` of the weight filtration for the edges of the ideal triangulation:
the curves of a simple diagram of weight at most `1` wind an even number of times, in all,
around the first factor, and a sign character of the skein algebra tells the class of the curve
`Circle × {-1}` from the classes of these diagrams. -/
theorem curveClass_puncturedTorus_neg_meridian_notMem_edges_one
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
      weightFiltration o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 :=
  Skein.curveClass_neg_meridian_notMem_weightFiltration_one o R A hA h2

open Classical in
/-- The terms `𝓕_1` and `𝓕_2` of the weight filtration for the edges of the ideal triangulation
of the once-punctured torus differ, when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients. -/
theorem weightFiltration_puncturedTorus_one_ne_two
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    weightFiltration o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 ≠
      weightFiltration o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 :=
  fun h => curveClass_puncturedTorus_neg_meridian_notMem_edges_one R A o hA h2
    (h ▸ curveClass_puncturedTorus_neg_meridian_mem_edges R A o)

open Classical in
/-- Over the complex numbers at the primitive sixth root of unity `1/2 + (√3/2) i`, the terms
`𝓕_1` and `𝓕_2` of the weight filtration for the edges of the ideal triangulation of the
once-punctured torus differ. -/
theorem weightFiltration_puncturedTorus_complex_one_ne_two
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus) :
    weightFiltration o ℂ SixthRoot.unit
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 ≠
      weightFiltration o ℂ SixthRoot.unit
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 :=
  weightFiltration_puncturedTorus_one_ne_two ℂ SixthRoot.unit o SixthRoot.unit_add_inv
    two_ne_zero

open Classical in
/-- **A fixed orientation.**  The once-punctured torus carries the orientation of the torus
`Circle × Circle`, restricted to it.  For this orientation, over the complex numbers at the
primitive sixth root of unity `1/2 + (√3/2) i`, the class of the simple diagram `Circle × {-1}`
lies in the term `𝓕_2` and not in the term `𝓕_1`. -/
theorem curveClass_puncturedTorus_neg_meridian_restrictOpens :
    curveClass (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ SixthRoot.unit
          {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
        weightFiltration (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ
          SixthRoot.unit (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 ∧
      curveClass (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ SixthRoot.unit
          {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
        weightFiltration (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ
          SixthRoot.unit (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 :=
  ⟨curveClass_puncturedTorus_neg_meridian_mem_edges ℂ SixthRoot.unit _,
    curveClass_puncturedTorus_neg_meridian_notMem_edges_one ℂ SixthRoot.unit _
      SixthRoot.unit_add_inv two_ne_zero⟩

end PuncturedTorus

/-! ### The torus -/

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- On the torus, for the meridian `Circle × {1}` and the longitude `{1} × Circle`, the class of
the curve of slope `(p, q)` lies in the term `𝓕_{|p| + |q|}`: the curve has weight
`|p| + |q|`. -/
theorem curveClass_torusCurve_mem {p q : ℤ} (h : IsCoprime p q) :
    curveClass Surface.torusOrientation R A (torusCurve p q) ∈
      weightFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}, {x : Circle × Circle | x.1 = 1}} (|p| + |q|) := by
  refine curveClass_mem_weightFiltration _ R A (TorusSanity.isMulticurve_torusCurve h)
    (DiagramWeightSanity.diagramWeight_torus_slope h) ?_
  push_cast
  rw [add_comm]

open Classical in
/-- **An instance of `𝓕_i ∗ 𝓕_j ⊆ 𝓕_{i+j}`.**  On the torus, for the meridian and the
longitude, let the curves of slopes `(p, q)` and `(r, s)` cross once, `p s - q r = 1`; their
classes lie in the terms of indices `|p| + |q|` and `|r| + |s|`, and the product of their
classes lies in the term of index `|p| + |q| + (|r| + |s|)`. -/
theorem curveClass_torusCurve_mul_mem {p q r s : ℤ} (h : p * s - q * r = 1) :
    curveClass Surface.torusOrientation R A (torusCurve p q) *
        curveClass Surface.torusOrientation R A (torusCurve r s) ∈
      weightFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}, {x : Circle × Circle | x.1 = 1}}
        (|p| + |q| + (|r| + |s|)) := by
  have h3 : IsCoprime (p + r) (q + s) := ⟨s, -r, by linarith⟩
  have h4 : IsCoprime (p - r) (q - s) := ⟨s, -r, by linarith⟩
  rw [curveClass_torusCurve_mul_of_det_eq_one R A h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · refine weightFiltration_mono _ R A _ ?_ (curveClass_torusCurve_mem R A h3)
    have h1 := abs_add_le p r
    have h2 := abs_add_le q s
    linarith
  · refine weightFiltration_mono _ R A _ ?_ (curveClass_torusCurve_mem R A h4)
    have h1 := abs_sub p r
    have h2 := abs_sub q s
    linarith

/-- The class of the meridian lies in the term `𝓕_0` for the meridian alone: a rotation moves
the meridian off itself. -/
theorem curveClass_torus_meridian_mem_zero :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1} ∈
      weightFiltration Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 0 :=
  curveClass_mem_weightFiltration _ R A isMulticurve_torus_meridian (w := 0)
    DiagramWeightSanity.diagramWeight_torus_meridian_self le_rfl

/-- The class of the longitude `{1} × Circle` lies in the term `𝓕_1` for the meridian alone,
which it crosses once. -/
theorem curveClass_torus_longitude_mem_one :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∈
      weightFiltration Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 1 := by
  refine curveClass_mem_weightFiltration _ R A isMulticurve_torus_longitude (w := 1) ?_ le_rfl
  rw [DiagramWeightSanity.diagramWeight_singleton, geometricIntersection_torus_longitude_meridian]
  rfl

/-- The class of the longitude does not lie in the term `𝓕_0` for the meridian alone, when
`A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients: no combination of simple diagrams which
can be moved off the meridian is the class of the longitude. -/
theorem curveClass_torus_longitude_notMem_zero
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∉
      weightFiltration Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 0 := by
  intro h
  refine TorusEven.curveClass_longitude_notMem_span_of_even A hA h2
    (Submodule.span_mono (image_mono ?_) h)
  rintro S ⟨hS, w, hw, hi⟩
  rw [DiagramWeightSanity.diagramWeight_singleton] at hw
  have hw0 : w = 0 := by omega
  exact ⟨hS, 0, Even.zero, by rw [hw, hw0]⟩

/-- The terms `𝓕_0` and `𝓕_1` of the weight filtration of the skein algebra of the torus for the
meridian alone differ, when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients. -/
theorem weightFiltration_torus_zero_ne_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    weightFiltration Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 0 ≠
      weightFiltration Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 1 :=
  fun h => curveClass_torus_longitude_notMem_zero R A hA h2
    (h ▸ curveClass_torus_longitude_mem_one R A)

/-- Over the complex numbers at the primitive sixth root of unity `1/2 + (√3/2) i`, the terms
`𝓕_0` and `𝓕_1` of the weight filtration of the skein algebra of the torus for the meridian
alone differ. -/
theorem weightFiltration_torus_complex_zero_ne_one :
    weightFiltration Surface.torusOrientation ℂ SixthRoot.unit
        {{x : Circle × Circle | x.2 = 1}} 0 ≠
      weightFiltration Surface.torusOrientation ℂ SixthRoot.unit
        {{x : Circle × Circle | x.2 = 1}} 1 :=
  weightFiltration_torus_zero_ne_one ℂ SixthRoot.unit SixthRoot.unit_add_inv two_ne_zero

/-- The unit of the skein algebra of the torus does not lie in the term `𝓕_{-1}`, when
`A + A⁻¹ = 1` over a ring which is not zero: the zero skein alone has weight less than `0`. -/
theorem one_notMem_weightFiltration_torus_neg_one [Nontrivial R]
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    (1 : SkeinAlgebra Surface.torusOrientation R A) ∉
      weightFiltration Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} (-1) :=
  one_notMem_weightFiltration_of_neg _ R A hA _ (by norm_num)

end Torus

/-! ### The plane -/

section Plane

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The plane has no simple diagram but the empty one, every simple closed curve of the plane
bounding a disc; so every term of index at least `0` of every weight filtration of its skein
algebra is the scalars. -/
theorem weightFiltration_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (𝒞 : Finset (Set ℂ))
    {i : ℤ} (hi : 0 ≤ i) :
    weightFiltration o R A 𝒞 i = Submodule.span R {(1 : SkeinAlgebra o R A)} := by
  have : {S : Set ℂ | IsMulticurve S ∧ ∃ w : ℕ, diagramWeight 𝒞 S = w ∧ (w : ℤ) ≤ i} = {∅} := by
    ext S
    constructor
    · intro h
      exact isMulticurve_complex_iff.1 h.1
    · rintro rfl
      exact ⟨isMulticurve_empty, 0, DiagramWeightSanity.diagramWeight_empty_diagram 𝒞,
        by simpa using hi⟩
  unfold weightFiltration
  rw [this, image_singleton, curveClass_empty]

end Plane

end WeightFiltrationSanity

end Skein

end
