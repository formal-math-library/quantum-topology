/-
Tests for the parametrised moduli space of holomorphic triangles.
-/
import Canon.Lemmas.Links2.TrianglePath.FoldedDisc
import Canon.Published2.TrianglePath.Moduli

/-!
# Tests for `Published2.TrianglePath.parametrizedModuli`

* Examples: in the plane with the complex structures `1 ↦ (1 + τ) i` there is one map of a family
  of folded discs for each parameter, at that parameter alone; with `1 ↦ (1 / 2 + τ) i` one triangle
  is holomorphic at `τ = 1 / 2` and at no other parameter.
* Properties: the union of the source; the fibres over the ends are the moduli spaces of the two
  families that the path joins; a constant path gives a product with the interval; the reversed path
  gives the reflected space; constant triangles at a common point stay for every path.
-/

namespace Published2.TrianglePath

namespace ParametrizedModuliSanity

open scoped Manifold ContDiff

open Complex Metric Set FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I₀ : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {J : ℝ → ℂ → ∀ x : X, TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x} {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {u : C(closedBall (0 : ℂ) 1, X)} {τ : ℝ}

/-- Example. For the complex structures `1 ↦ (1 + τ) i` the folded disc with stretching factor `c`
is holomorphic at the parameter `τ = c - 1` alone. -/
theorem foldedDisc_mem_iff {c : ℝ} (ψ : TriangleClass (univ : Set ℂ) univ univ 0 1 0) :
    (τ, foldedDisc c) ∈ parametrizedModuli 𝓘(ℝ, ℂ) (fun τ _ _ => stretched (1 + τ)) ψ ↔
      0 ≤ τ ∧ τ ≤ 1 ∧ c = 1 + τ := by
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    exact ⟨h0, h1, (foldedDisc_mem_triangleModuli_iff (by linarith : (1 : ℝ) + τ ≠ 0) ψ).1 h⟩
  · rintro ⟨h0, h1, h⟩
    exact ⟨⟨h0, h1⟩, (foldedDisc_mem_triangleModuli_iff (by linarith : (1 : ℝ) + τ ≠ 0) ψ).2 h⟩

/-- Example. For the complex structures `1 ↦ (1 / 2 + τ) i` the triangle `(z² + 1) / 2` is
holomorphic in the middle of the path and at no other parameter, so it is no triangle for either of
the two structures that the path joins. -/
theorem foldedDisc_one_mem_iff (ψ : TriangleClass (univ : Set ℂ) univ univ 0 1 0) :
    (τ, foldedDisc 1) ∈ parametrizedModuli 𝓘(ℝ, ℂ) (fun τ _ _ => stretched (1 / 2 + τ)) ψ ↔
      τ = 1 / 2 := by
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    have := (foldedDisc_mem_triangleModuli_iff (by linarith : (1 / 2 : ℝ) + τ ≠ 0) ψ).1 h
    linarith
  · rintro rfl
    exact ⟨⟨by norm_num, by norm_num⟩,
      (foldedDisc_mem_triangleModuli_iff (by norm_num) ψ).2 (by norm_num)⟩

/-- The source's union. A map is a triangle of the parametrised moduli space, at some parameter,
exactly when it lies in the union of the moduli spaces of the families of the path. -/
theorem image_snd_eq_iUnion :
    Prod.snd '' parametrizedModuli I₀ J ψ = ⋃ τ ∈ Icc (0 : ℝ) 1, triangleModuli I₀ (J τ) ψ := by
  ext u
  simp only [mem_image, Prod.exists, exists_eq_right, mem_iUnion, exists_prop]
  rfl

/-- Property. Over the two ends of the path lie the moduli spaces of the families that it joins. -/
theorem fibre_ends :
    {u | ((0 : ℝ), u) ∈ parametrizedModuli I₀ J ψ} = triangleModuli I₀ (J 0) ψ ∧
      {u | ((1 : ℝ), u) ∈ parametrizedModuli I₀ J ψ} = triangleModuli I₀ (J 1) ψ :=
  ⟨ext fun _ => and_iff_right ⟨le_rfl, zero_le_one⟩, ext fun _ => and_iff_right ⟨zero_le_one, le_rfl⟩⟩

/-- Property. For a constant path the space is the product of the interval with the moduli space. -/
theorem parametrizedModuli_const (K : ℂ → ∀ x : X, TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x) :
    parametrizedModuli I₀ (fun _ => K) ψ = Icc (0 : ℝ) 1 ×ˢ triangleModuli I₀ K ψ :=
  rfl

/-- Property. The reversed path has the reflected space. -/
theorem mem_reverse_iff :
    (τ, u) ∈ parametrizedModuli I₀ (fun τ => J (1 - τ)) ψ ↔
      (1 - τ, u) ∈ parametrizedModuli I₀ J ψ := by
  refine and_congr_left fun _ => ?_
  simp only [mem_Icc]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- Property. A constant triangle at a common point of the three subsets is in the space at every
parameter, for every path. -/
theorem const_mem (p : X)
    (h : IsWhitneyTriangle Tα Tβ Tγ p p p (ContinuousMap.const (closedBall (0 : ℂ) 1) p))
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (τ, ContinuousMap.const (closedBall (0 : ℂ) 1) p) ∈
      parametrizedModuli I₀ J (Quot.mk _ ⟨_, h⟩ : TriangleClass Tα Tβ Tγ p p p) := by
  have hc : HeegaardFloer.diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) p) =
      fun _ => p := funext fun z => by unfold HeegaardFloer.diskExtension; split_ifs <;> rfl
  refine ⟨⟨h0, h1⟩, h, rfl, ?_, fun z _ => ?_⟩
  · rw [hc]
    exact contMDiffOn_const
  · rw [hc, mfderiv_const]
    exact (map_zero _).symm

end ParametrizedModuliSanity

end Published2.TrianglePath
