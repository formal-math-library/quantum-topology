/-
Tests for non-separating curves and their complexes.
-/
import Canon.Published2.NonseparatingCurve
import Canon.Published3.SimplicialComplex.FlagComplex
import Canon.Surface.SmoothLoop
import Canon.Lemmas.Manifold.CircleTangent
import Canon.Lemmas.Links2.NonseparatingCurve.TorusClass
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for non-separating curves and their complexes

On the torus `S¹ × S¹`:

* the graph `z ↦ (z, f z)` of a smooth map `f` of the circle is a non-separating curve;
* the graphs of two different constants are near, being disjoint, and the graph of `1` is near the
  other factor circle, which it meets once;
* the graphs of `1` and of `z ↦ z²` are not near, having two common points;
* the graphs of `1` and of `z ↦ exp (i (1 - Re z))` are not near: they have one common point, but
  touch there;
* the injective smooth curve `exp (i t) ↦ (exp (i (t - sin t)), 1)` is not a non-separating curve in
  the sense of the definition, since it stops at `1`.

Nearness is reflexive and symmetric, and the classes of near curves span a simplex of `C^(1)`.

The complexes `C^(k)` grow with `k`, and each of them is the flag complex of its edges.  On the
torus the curves of the slopes `(p, q)` and `(r, s)` span a simplex of `C^(k)` exactly when
`|p s - q r| ≤ k`: there is no edge for `k = 0`, and for `k = 1` the edges form the Farey graph, in
which `(1, 0)`, `(0, 1)` and `(1, 1)` are the corners of a triangle.
-/

namespace Published2.NonseparatingCurveSanity

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    (a b : NonseparatingCurve I S)

omit [FiniteDimensional ℝ E] in
/-- The image of a non-separating curve is a smooth loop. -/
theorem isSmoothLoop_range : Surface.IsSmoothLoop I (range a) :=
  ⟨a, a.contMDiff, a.injective, a.injective_mfderiv, rfl⟩

/-- A non-separating curve is near itself. -/
theorem isNear_refl : a.IsNear a := Or.inl rfl

/-- Nearness is symmetric. -/
theorem isNear_symm (h : a.IsNear b) : b.IsNear a := by
  refine h.imp Eq.symm fun h => ⟨fun x y hxy w => ?_, inter_comm (range a) (range b) ▸ h.2⟩
  obtain ⟨v, hv⟩ := h.1 y x hxy.symm (by exact w)
  exact ⟨v.swap, (add_comm _ _).trans hv⟩

/-- The intersection number of two classes does not depend on their order. -/
theorem intersection_comm {S : Type*} [TopologicalSpace S] (c d : Surface.CurveClass S) :
    c.intersection d = d.intersection c := by
  obtain ⟨C, hC, rfl⟩ := c.exists_mk
  obtain ⟨D, hD, rfl⟩ := d.exists_mk
  exact Surface.geometricIntersection_comm _ _

open Classical in
/-- Two classes span a simplex if and only if they are equal or meet at most `k` times. -/
theorem pair_mem_faces_iff {S : Type*} [TopologicalSpace S] {k : ℕ} {c d} :
    {c, d} ∈ (nonseparatingCurveComplex S k).faces ↔ c = d ∨ c.1.intersection d.1 ≤ (k : ℕ∞) := by
  have h := intersection_comm d.1 c.1
  constructor
  · exact fun hs => or_iff_not_imp_left.2 (hs.2 c (by simp) d (by simp))
  · intro hs
    refine ⟨⟨c, by simp⟩, fun x hx y hy hxy => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hs.resolve_left hxy
    · exact h ▸ hs.resolve_left (Ne.symm hxy)
    · exact absurd rfl hxy

open Classical in
/-- The classes of near curves span a simplex of `C^(1)`. -/
theorem mem_faces_of_isNear (h : a.IsNear b) {c d}
    (hc : c.1 = Surface.CurveClass.mk (range a) a.isNonseparatingCurve.1)
    (hd : d.1 = Surface.CurveClass.mk (range b) b.isNonseparatingCurve.1) :
    {c, d} ∈ (nonseparatingCurveComplex S 1).faces := by
  have key (hcd : c ≠ d) : c.1.intersection d.1 ≤ 1 := by
    rw [hc, hd, Surface.CurveClass.intersection_mk]
    rcases h with h | h
    · exact absurd (Subtype.ext (by simp only [hc, hd, h])) hcd
    · exact (Surface.geometricIntersection_le_encard_inter_self _ _).trans
        (encard_le_one_iff_subsingleton.2 h.2)
  rw [pair_mem_faces_iff]
  exact or_iff_not_imp_left.2 key

/-- Disjoint non-separating curves are near. -/
theorem isNear_of_disjoint (h : Disjoint (range a) (range b)) : a.IsNear b := by
  refine Or.inr ⟨fun x y hxy => ?_, ?_⟩
  · exact (Set.disjoint_left.1 h ⟨x, rfl⟩ ⟨y, hxy.symm⟩).elim
  · rw [Set.disjoint_iff_inter_eq_empty.1 h]
    exact subsingleton_empty

end General

/-! ### Curves on the torus -/

/-- The graph of a smooth map of the circle, as a curve on the torus. -/
def graph (f : Circle → Circle) (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) :
    NonseparatingCurve ((𝓡 1).prod (𝓡 1)) (Circle × Circle) where
  toFun z := (z, f z)
  contMDiff := contMDiff_id.prodMk hf
  injective _ _ h := congrArg Prod.fst h
  injective_mfderiv := CircleGraph.injective_mfderiv hf
  isNonseparatingCurve := CircleGraph.isNonseparatingCurve hf.continuous

/-- The circle factor `z ↦ (1, z)` of the torus. -/
noncomputable def meridian : NonseparatingCurve ((𝓡 1).prod (𝓡 1)) (Circle × Circle) where
  toFun z := (1, z)
  contMDiff := contMDiff_const.prodMk contMDiff_id
  injective _ _ h := congrArg Prod.snd h
  injective_mfderiv z v w h := by
    rw [mfderiv_prod_right] at h
    exact congrArg Prod.snd h
  isNonseparatingCurve := CircleGraph.isNonseparatingCurve_right

/-- The graphs of two different constants are near: they are disjoint. -/
theorem isNear_const {c d : Circle} (h : c ≠ d) :
    (graph (fun _ => c) contMDiff_const).IsNear (graph (fun _ => d) contMDiff_const) := by
  refine isNear_of_disjoint _ _ (Set.disjoint_left.2 ?_)
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  exact h (congrArg Prod.snd hw).symm

/-- The two circle factors of the torus are near: they meet once, transversally. -/
theorem isNear_meridian : (graph (fun _ => 1) contMDiff_const).IsNear meridian := by
  refine Or.inr ⟨fun z w _ x => ⟨x, ?_⟩, ?_⟩
  · exact (CircleGraph.sumDeriv_apply (A := ContinuousLinearMap.inl ℝ _ _)
      (B := ContinuousLinearMap.inr ℝ _ _) mfderiv_prod_left mfderiv_prod_right x).trans (by simp)
  · rintro _ ⟨⟨z, rfl⟩, w, hw⟩ _ ⟨⟨z', rfl⟩, w', hw'⟩
    have h1 : 1 = z := congrArg Prod.fst hw
    have h2 : 1 = z' := congrArg Prod.fst hw'
    rw [← h1, ← h2]

/-- The graphs of two maps are different if the maps are. -/
theorem range_graph_ne {f g : Circle → Circle} (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f)
    (hg : ContMDiff (𝓡 1) (𝓡 1) ∞ g) {z : Circle} (h : f z ≠ g z) :
    range (graph f hf) ≠ range (graph g hg) := by
  intro hr
  obtain ⟨w, hw⟩ : (z, f z) ∈ range (graph g hg) := hr ▸ ⟨z, rfl⟩
  have h1 : w = z := congrArg Prod.fst hw
  have h2 : g w = f z := congrArg Prod.snd hw
  exact h (h1 ▸ h2).symm

/-- The graphs of `1` and of `z ↦ z²` are not near: they have two common points. -/
theorem not_isNear_sq : ¬ (graph (fun _ => 1) contMDiff_const).IsNear
    (graph (fun z => z ^ 2) (contMDiff_id.pow 2)) := by
  rintro (h | ⟨-, h⟩)
  · refine range_graph_ne _ _ (z := Circle.exp (Real.pi / 2)) (fun h1 => ?_) h
    have h2 : ((1 : Circle) : ℂ) = (Circle.exp (Real.pi / 2) ^ 2 : Circle) := congrArg _ h1
    rw [← Circle.exp_nsmul, Circle.coe_exp, nsmul_eq_mul] at h2
    push_cast at h2
    rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_pi_mul_I] at h2
    norm_num at h2
  · have h1 : ((1 : Circle), (1 : Circle)) = ((-1 : Circle), (1 : Circle)) :=
      h ⟨⟨1, rfl⟩, 1, by simp [graph]⟩ ⟨⟨-1, rfl⟩, -1, by simp [graph]⟩
    have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ (congrArg Prod.fst h1)
    norm_num at h2

/-- The distance `1 - Re z` of a point of the circle from the tangent at `1`. -/
noncomputable def depth (z : Circle) : ℝ := 1 - (z : ℂ).re

/-- The depth is a smooth function. -/
theorem contMDiff_depth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ depth :=
  contMDiff_const.sub (Complex.reCLM.contMDiff.comp Manifold.contMDiff_circle_coe)

/-- The graphs of `1` and of `z ↦ exp (i (1 - Re z))` are not near: they have one common point, but
they touch there. -/
theorem not_isNear_touching : ¬ (graph (fun _ => 1) contMDiff_const).IsNear
    (graph (fun z => Circle.exp (depth z)) (contMDiff_circleExp.comp contMDiff_depth)) := by
  have hd : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) depth 1 = 0 := by
    by_contra h
    rw [← Circle.exp_zero] at h
    refine (Manifold.mfderiv_circle_ne_zero_iff
      (contMDiff_depth.mdifferentiableAt (by simp))).1 h ?_
    have h1 : depth ∘ Circle.exp = fun t : ℝ => 1 - Real.cos t := by
      funext t
      simp [depth, Complex.exp_ofReal_mul_I_re]
    rw [h1]
    simp
  have hf : mfderiv (𝓡 1) (𝓡 1) (fun z => Circle.exp (depth z)) 1 = 0 := by
    have h1 := mfderiv_comp (1 : Circle) (g := Circle.exp) (f := depth) (I'' := 𝓡 1)
      (contMDiff_circleExp.mdifferentiableAt (n := ∞) (by simp))
      (contMDiff_depth.mdifferentiableAt (by simp))
    rw [hd] at h1
    exact h1.trans (ContinuousLinearMap.comp_zero _)
  rintro (h | ⟨h, -⟩)
  · refine range_graph_ne _ _ (z := -1) (fun h1 => ?_) h
    have h2 : Circle.exp (depth (-1)) = 1 := h1.symm
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h2
    have h3 : depth (-1) = 2 := by
      norm_num [depth]
    have h4 := Real.two_le_pi
    rw [h3] at hn
    rcases lt_trichotomy n 0 with h5 | rfl | h5
    · have h6 : (n : ℝ) < 0 := by exact_mod_cast h5
      nlinarith
    · norm_num at hn
    · have h6 : (1 : ℝ) ≤ n := by exact_mod_cast h5
      nlinarith
  · have h0 : depth 1 = 0 := by simp [depth]
    obtain ⟨v, hv⟩ := h 1 1 (Prod.ext rfl (by simp [graph, h0]))
      (show EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) from
        (0, EuclideanSpace.single 0 1))
    have h1 := (CircleGraph.hasMFDerivAt (contMDiff_circleExp.comp contMDiff_depth) 1).mfderiv
    have h2 := (CircleGraph.sumDeriv_apply (A := ContinuousLinearMap.inl ℝ _ _)
      (B := (ContinuousLinearMap.id ℝ _).prod 0) mfderiv_prod_left
      (h1.trans (congrArg _ hf)) v).symm.trans hv
    have h3 : (0 : EuclideanSpace ℝ (Fin 1)) + 0 = EuclideanSpace.single 0 1 :=
      congrArg Prod.snd h2
    have h4 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h3
    simp at h4

/-! ### The complexes -/

section Complex

variable {S : Type*} [TopologicalSpace S]

/-- The bound may be raised. -/
theorem faces_mono {k l : ℕ} (h : k ≤ l) :
    (nonseparatingCurveComplex S k).faces ⊆ (nonseparatingCurveComplex S l).faces :=
  fun _ hs => ⟨hs.1, fun c hc d hd hcd => (hs.2 c hc d hd hcd).trans (by exact_mod_cast h)⟩

/-- The complex is the flag complex of its edges. -/
theorem faces_eq_flagComplex (k : ℕ) : (nonseparatingCurveComplex S k).faces =
    (Published3.SimplicialComplex.flagComplex
      (.fromRel fun c d => c.1.intersection d.1 ≤ (k : ℕ∞))).faces := by
  refine Set.ext fun s => and_congr_right fun _ => ⟨fun h c hc d hd hcd =>
    ⟨hcd, .inl (h c hc d hd hcd)⟩, fun h c hc d hd hcd => ?_⟩
  rcases (h hc hd hcd).2 with h | h
  · exact h
  · exact (intersection_comm _ _).trans_le h

end Complex

/-- The curve of a coprime pair is a vertex of the complexes of the torus. -/
theorem exists_vertex {p q : ℤ} (h : IsCoprime p q) :
    ∃ (C : Set (Circle × Circle)) (hC : Surface.IsNonseparatingCurve C),
      Surface.CurveClass.mk C hC.1 = Published3.torusClass h :=
  ⟨_, NonseparatingCurve.isNonseparatingCurve_torus h, rfl⟩

open Classical in
/-- On the torus two coprime pairs span a simplex if and only if their determinant is bounded by
`k`. -/
theorem pair_mem_faces_torus_iff {p q r s : ℤ} (h : IsCoprime p q) (h' : IsCoprime r s) (k : ℕ) :
    {⟨_, exists_vertex h⟩, ⟨_, exists_vertex h'⟩} ∈
      (nonseparatingCurveComplex (Circle × Circle) k).faces ↔ (p * s - q * r).natAbs ≤ k := by
  rw [pair_mem_faces_iff, Published3.torusClass_intersection, Nat.cast_le, or_iff_right_iff_imp]
  intro h1
  have h2 := congrArg (Published3.torusClass h).intersection (congrArg Subtype.val h1)
  rw [Published3.torusClass_intersection, Published3.torusClass_intersection] at h2
  have h3 : (p * s - q * r).natAbs = 0 := by
    rw [← Nat.cast_inj (R := ℕ∞), ← h2]
    simp [mul_comm]
  omega

open Classical in
/-- The slopes `(1, 0)`, `(0, 1)` and `(1, 1)` are the corners of a triangle of `C^(1)`. -/
theorem triangle_mem_faces : {⟨_, exists_vertex (isCoprime_one_left (x := (0 : ℤ)))⟩,
      ⟨_, exists_vertex (isCoprime_one_right (x := (0 : ℤ)))⟩,
      ⟨_, exists_vertex (isCoprime_one_left (x := (1 : ℤ)))⟩} ∈
    (nonseparatingCurveComplex (Circle × Circle) 1).faces := by
  refine ⟨⟨_, Finset.mem_insert_self _ _⟩, fun c hc d hd _ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    rw [Published3.torusClass_intersection] <;> norm_num

/-! ### A curve that stops -/

/-- The map `exp (i t) ↦ exp (i (t - sin t))` of the circle to itself, which stops at `1`. -/
noncomputable def stopping (z : Circle) : Circle := z * Circle.exp (-(z : ℂ).im)

/-- The differential of `t ↦ exp (i (t - sin t))` at `0` is zero. -/
theorem hasMFDerivAt_stopping_exp :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (stopping ∘ Circle.exp) 0 0 := by
  have h1 : stopping ∘ Circle.exp = Circle.exp ∘ fun t : ℝ => t - Real.sin t := by
    funext t
    simp only [Function.comp_apply, stopping]
    rw [sub_eq_add_neg, Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h2 : HasFDerivAt (fun t : ℝ => t - Real.sin t) (0 : ℝ →L[ℝ] ℝ) 0 := by
    have h3 := ((hasDerivAt_id (0 : ℝ)).sub (Real.hasDerivAt_sin 0)).hasFDerivAt
    rw [Real.cos_zero, sub_self] at h3
    refine h3.congr_fderiv ?_
    ext
    simp
  have h4 := HasMFDerivAt.comp (0 : ℝ)
    (Manifold.mdifferentiableAt_circleExp (0 - Real.sin 0)).hasMFDerivAt h2.hasMFDerivAt
  rw [h1]
  convert h4 using 1
  exact (ContinuousLinearMap.comp_zero (M₁ := ℝ) (M₂ := ℝ) (M₃ := EuclideanSpace ℝ (Fin 1)) _).symm

/-- A factor circle of the torus which is run through with a stop at `1` is not a non-separating
curve: its velocity vanishes there. -/
theorem ne_stopping (a : NonseparatingCurve ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    a ≠ (fun z => (stopping z, 1) : Circle → Circle × Circle) := by
  intro ha
  have h1 := (a.contMDiff.mdifferentiableAt (x := Circle.exp 0) (by simp)).hasMFDerivAt
  have h2 := HasMFDerivAt.comp (0 : ℝ) h1 (Manifold.mdifferentiableAt_circleExp 0).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (a ∘ Circle.exp) (0 : ℝ)
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod 0) := by
    rw [ha]
    exact hasMFDerivAt_stopping_exp.prodMk (hasMFDerivAt_const (1 : Circle) (0 : ℝ))
  have h4 := hasMFDerivAt_unique h2 h3
  have h5 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
    A 1) h4
  apply Manifold.circleExpVelocity_ne_zero 0
  apply a.injective_mfderiv (Circle.exp 0)
  exact h5.trans (map_zero _).symm

end Published2.NonseparatingCurveSanity
