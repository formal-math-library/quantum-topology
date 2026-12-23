/-
Tests for lambda lengths and Penner coordinates of arcs.
-/
import Canon.Teichmuller.LambdaLength
import Canon.Teichmuller.Decorated.Sanity
import Canon.Lemmas.Teichmuller.HorocycleScaling
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.MappingClassAction
import Canon.Lemmas.Teichmuller.Penner.PennerShearForm
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.PuncturedTorus

/-!
# Tests for lambda lengths

* Values on the sphere with three punctures: horocycles of length `2` touch, so the Penner
  coordinate is `1` and the lambda length `√2`; horocycles of length `4` overlap, with values
  `1/2` and `√2/2`; of length `1` they are apart, with values `2` and `2√2`.
* The flip of the once punctured torus with all Penner coordinates `1` gives the new diagonal
  the Penner coordinate `2` and the lambda length `2√2`.
* Forgetting the horocycles, in Penner coordinates: the shear of an edge is the alternating sum
  of the logarithms around its quadrilateral; on the torus `(1, 1, 2)` has `1/4`, `4`, `1`.
* Properties: both are positive, depend only on the isotopy class, scale by the inverse square
  roots of the factors of the two horocycles, satisfy Ptolemy's relation, and are coordinates.
-/

noncomputable section

namespace Teichmuller.LambdaLengthSanity

open DecoratedSpace DecoratedSanity Topology

/-- `√(4 / (h h₀))` on the axis of the sphere with three punctures. -/
theorem pennerCoordinate_axis (h h₀ : {r : ℝ // 0 < r}) :
    pennerCoordinate (decorated h h₀) negativeAxis = Real.sqrt (4 / ((h : ℝ) * h₀)) := by
  rw [pennerCoordinate, signedLength_axis, Real.exp_half,
    Real.exp_log (div_pos four_pos (mul_pos h.2 h₀.2))]

/-- The horocycles of length `2` touch: the Penner coordinate is `1`. -/
theorem pennerCoordinate_touching :
    pennerCoordinate (decorated ⟨2, two_pos⟩ ⟨2, two_pos⟩) negativeAxis = 1 := by
  rw [pennerCoordinate_axis]
  norm_num

/-- The horocycles of length `4` overlap: the Penner coordinate is `1/2`. -/
theorem pennerCoordinate_overlapping :
    pennerCoordinate (decorated ⟨4, four_pos⟩ ⟨4, four_pos⟩) negativeAxis = 1 / 2 := by
  rw [pennerCoordinate_axis, Real.sqrt_eq_iff_eq_sq] <;> norm_num

/-- The horocycles of length `2` touch: the lambda length is `√2`. -/
theorem lambdaLength_touching :
    lambdaLength (decorated ⟨2, two_pos⟩ ⟨2, two_pos⟩) negativeAxis = Real.sqrt 2 := by
  have h := pennerCoordinate_touching
  rw [pennerCoordinate] at h
  rw [lambdaLength, h, mul_one]

/-- The horocycles of length `1` are apart: the lambda length is `2 √2`. -/
theorem lambdaLength_apart :
    lambdaLength (decorated ⟨1, one_pos⟩ ⟨1, one_pos⟩) negativeAxis = 2 * Real.sqrt 2 := by
  have h := pennerCoordinate_axis ⟨1, one_pos⟩ ⟨1, one_pos⟩
  rw [show (4 : ℝ) / (((⟨1, one_pos⟩ : {r : ℝ // 0 < r}) : ℝ) * 1) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two, pennerCoordinate] at h
  rw [lambdaLength, h, mul_comm]

/-- The defaults: the empty set has the values `1` and `√2`. -/
theorem values_empty (h h₀ : {r : ℝ // 0 < r}) :
    pennerCoordinate (decorated h h₀) ∅ = 1 ∧ lambdaLength (decorated h h₀) ∅ = Real.sqrt 2 := by
  simp [pennerCoordinate, lambdaLength, (signedLength_empty h h₀).2]

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- Kashaev's lambda length is `√2` times the Penner coordinate, and both are positive. -/
theorem lambdaLength_eq (x : DecoratedSpace ι) (A : Set S) :
    lambdaLength x A = Real.sqrt 2 * pennerCoordinate x A ∧ 0 < pennerCoordinate x A ∧
      0 < lambdaLength x A :=
  ⟨rfl, Real.exp_pos _, mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)⟩

/-- Both depend only on the isotopy class of the arc. -/
theorem values_eq_of_mk_eq (hS : Surface.IsPuncturedSurface ι g n) (x : DecoratedSpace ι)
    {A B : Set S} (h : IsotopyClass.mk A = IsotopyClass.mk B) :
    lambdaLength x A = lambdaLength x B ∧ pennerCoordinate x A = pennerCoordinate x B := by
  simp [lambdaLength, pennerCoordinate, signedLength_eq_of_mk_eq hS x h]

/-- **Scaling of horocycles**: horocycles shorter by factors `a` and `b` at the two ends multiply
both coordinates by `√(a b)`. -/
theorem lambdaLength_scale (hS : Surface.IsPuncturedSurface ι g n) (x : DecoratedSpace ι)
    {A : Set S} {δ : ℝ} (hA : HasSignedLength x A δ) :
    ∃ q₀ q₁ : Puncture ι, ∀ x' : DecoratedSpace ι, x'.forget = x.forget →
      lambdaLength x' A = Real.sqrt ((x.horocycleLength q₀ : ℝ) / x'.horocycleLength q₀ *
        ((x.horocycleLength q₁ : ℝ) / x'.horocycleLength q₁)) * lambdaLength x A := by
  obtain ⟨-, q₀, q₁, -, -, -, -, hch⟩ := hA.exists_change
  refine ⟨q₀, q₁, fun x' hx' => ?_⟩
  have h0 := (x.horocycleLength q₀).2
  have h1 := (x.horocycleLength q₁).2
  have k0 := (x'.horocycleLength q₀).2
  have k1 := (x'.horocycleLength q₁).2
  rw [lambdaLength, lambdaLength, (hch x' hx').signedLength_eq hS, hA.signedLength_eq hS,
    mul_left_comm, ← Real.exp_log (mul_pos (div_pos h0 k0) (div_pos h1 k1)), ← Real.exp_half,
    ← Real.exp_add, Real.log_mul (div_pos h0 k0).ne' (div_pos h1 k1).ne',
    Real.log_div h0.ne' k0.ne', Real.log_div h1.ne' k1.ne']
  ring_nf

/-- On the once punctured torus the flip of an edge, at the point with all Penner coordinates `1`,
gives the new diagonal the Penner coordinate `2` and the lambda length `2√2`. -/
theorem values_flip_puncturedTorus
    {T' : Surface.IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3)}
    (hflip : Surface.IdealTriangulation.puncturedTorus.IsDiagonalExchange T' 0 2 1 0)
    (x : DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (hx : ∀ e, pennerCoordinate x (Surface.IdealTriangulation.puncturedTorus.edgeSet e) = 1) :
    pennerCoordinate x (T'.edgeSet 2) = 2 ∧ lambdaLength x (T'.edgeSet 2) = 2 * Real.sqrt 2 := by
  have hr : (Set.range (Subtype.val : Surface.puncturedTorus → Circle × Circle))ᶜ = {1} := by
    ext z
    simp [Surface.puncturedTorus]
  have hS : Surface.IsPuncturedSurface (Subtype.val : Surface.puncturedTorus → Circle × Circle)
      1 1 :=
    ⟨Surface.isOfType_torus, Surface.puncturedTorus.isOpen.isOpenEmbedding_subtypeVal,
      by rw [hr]; exact Set.finite_singleton _, by rw [hr, Set.ncard_singleton]⟩
  have h1 := (ptolemy_of_isDiagonalExchange hS _ _ (by decide) hflip x).1
  simp only [pennerCoordinate] at hx
  simp only [hx, mul_one, show Surface.IdealTriangulation.puncturedTorus.side 0 2 = 2 from rfl]
    at h1
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hnew : Real.exp (signedLength x (T'.edgeSet 2) / 2) = 2 := by
    refine mul_left_cancel₀ hs (mul_left_cancel₀ hs ?_)
    linear_combination h1
  exact ⟨hnew, by rw [lambdaLength, hnew, mul_comm]⟩

variable {F E : Type*}

/-- **Ptolemy's relation** for lambda lengths under a flip. -/
theorem lambdaLength_mul_flip [DecidableEq F] (hS : Surface.IsPuncturedSurface ι g n)
    (T T' : Surface.IdealTriangulation S F E) {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂)
    (hflip : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (x : DecoratedSpace ι) :
    lambdaLength x (T.edgeSet (T.side f₁ k₁)) * lambdaLength x (T'.edgeSet (T.side f₁ k₁)) =
      lambdaLength x (T.edgeSet (T.side f₁ (k₁ + 1))) *
          lambdaLength x (T.edgeSet (T.side f₂ (k₂ + 1))) +
        lambdaLength x (T.edgeSet (T.side f₁ (k₁ + 2))) *
          lambdaLength x (T.edgeSet (T.side f₂ (k₂ + 2))) :=
  (ptolemy_of_isDiagonalExchange hS T T' hne hflip x).1

/-- **Penner coordinates are coordinates**: they identify decorated space with the orthant. -/
theorem exists_homeomorph_pennerCoordinate (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) :
    ∃ Φ : DecoratedSpace ι ≃ₜ (E → {r : ℝ // 0 < r}),
      ∀ x e, (Φ x e : ℝ) = pennerCoordinate x (T.edgeSet e) := by
  obtain ⟨-, -, -, Φ, hΦ⟩ := Teichmuller.exists_homeomorph_lambdaLength hS T
  exact ⟨Φ, hΦ⟩

/-- **Forgetting the horocycles in Penner coordinates.**  Every positive vector `y` is that of a
decorated point whose metric has a representative with the triangulation geodesic and with the
shear `log s = log a - log b + log c - log d` at each edge, the sides `a, c` following the edge. -/
theorem exists_forget_shear (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) {y : E → ℝ} (hy : ∀ e, 0 < y e) :
    ∃ x : DecoratedSpace ι, (∀ e, pennerCoordinate x (T.edgeSet e) = y e) ∧
      ∃ (p : UpperHalfPlane → S) (hp : IsFiniteAreaUniformization p) (s : E → ℝ),
        x.forget = FiniteAreaSpace.mk p hp ∧ IsShearCoordinates T p id s ∧
        ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
          Real.log (s (T.side f k)) = Real.log (y (T.side f (k + 1))) -
            Real.log (y (T.side f (k + 2))) + Real.log (y (T.side f' (k' + 1))) -
            Real.log (y (T.side f' (k' + 2))) := by
  obtain ⟨x, hx, p, hp, s, hf, hs, hform⟩ :=
    Teichmuller.exists_point_isShearCoordinates hS T hy
  refine ⟨x, hx, p, hp, s, hf, hs, fun f f' k k' hne he => ?_⟩
  rw [hform f f' k k' hne he, Teichmuller.sideCrossRatio,
    Real.log_div (mul_pos (hy _) (hy _)).ne' (mul_pos (hy _) (hy _)).ne',
    Real.log_mul (hy _).ne' (hy _).ne', Real.log_mul (hy _).ne' (hy _).ne']
  ring

/-- Every representative of the forgotten metric with the triangulation geodesic has these
shears, so the Penner coordinates determine them. -/
theorem shear_of_forget (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) (x : DecoratedSpace ι) {p : UpperHalfPlane → S}
    (hp : IsFiniteAreaUniformization p) (hf : x.forget = FiniteAreaSpace.mk p hp) {s : E → ℝ}
    (hs : IsShearCoordinates T p id s) {f f' : F} {k k' : Fin 3} (hne : (f, k) ≠ (f', k'))
    (he : T.side f k = T.side f' k') :
    s (T.side f k) =
      pennerCoordinate x (T.edgeSet (T.side f (k + 1))) *
          pennerCoordinate x (T.edgeSet (T.side f' (k' + 1))) /
        (pennerCoordinate x (T.edgeSet (T.side f (k + 2))) *
          pennerCoordinate x (T.edgeSet (T.side f' (k' + 2)))) :=
  Teichmuller.shear_eq_sideCrossRatio hS T x hp hf hs hne he

/-- **Values**: on the torus a point with Penner coordinates `(1, 1, 2)` has a metric with the
shears `1/4`, `4` and `1`. -/
theorem shear_values_puncturedTorus (x : DecoratedSpace
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (hx : ∀ e, pennerCoordinate x (Surface.IdealTriangulation.puncturedTorus.edgeSet e) =
      ![1, 1, 2] e)
    {p : UpperHalfPlane → Surface.puncturedTorus} (hp : IsFiniteAreaUniformization p)
    (hf : x.forget = FiniteAreaSpace.mk p hp) {s : Fin 3 → ℝ}
    (hs : IsShearCoordinates Surface.IdealTriangulation.puncturedTorus p id s) :
    s 0 = 1 / 4 ∧ s 1 = 4 ∧ s 2 = 1 := by
  have hr : (Set.range (Subtype.val : Surface.puncturedTorus → Circle × Circle))ᶜ = {1} := by
    ext z
    simp [Surface.puncturedTorus]
  have hS : Surface.IsPuncturedSurface (Subtype.val : Surface.puncturedTorus → Circle × Circle)
      1 1 :=
    ⟨Surface.isOfType_torus, Surface.puncturedTorus.isOpen.isOpenEmbedding_subtypeVal,
      by rw [hr]; exact Set.finite_singleton _, by rw [hr, Set.ncard_singleton]⟩
  have key := fun {f f' : Fin 2} {k k' : Fin 3} (hne : (f, k) ≠ (f', k')) hside =>
    shear_of_forget hS Surface.IdealTriangulation.puncturedTorus x hp hf hs
      (f := f) (f' := f') (k := k) (k' := k') hne hside
  simp only [hx] at key
  refine ⟨(key (f := 0) (k := 0) (f' := 1) (k' := 1) (by decide) rfl).trans ?_,
    (key (f := 0) (k := 1) (f' := 1) (k' := 2) (by decide) rfl).trans ?_,
    (key (f := 0) (k := 2) (f' := 1) (k' := 0) (by decide) rfl).trans ?_⟩
  · show (![1, 1, 2] : Fin 3 → ℝ) 1 * (![1, 1, 2] : Fin 3 → ℝ) 1 /
      ((![1, 1, 2] : Fin 3 → ℝ) 2 * (![1, 1, 2] : Fin 3 → ℝ) 2) = 1 / 4
    simp
    norm_num
  · show (![1, 1, 2] : Fin 3 → ℝ) 2 * (![1, 1, 2] : Fin 3 → ℝ) 2 /
      ((![1, 1, 2] : Fin 3 → ℝ) 0 * (![1, 1, 2] : Fin 3 → ℝ) 0) = 4
    simp
    norm_num
  · show (![1, 1, 2] : Fin 3 → ℝ) 0 * (![1, 1, 2] : Fin 3 → ℝ) 0 /
      ((![1, 1, 2] : Fin 3 → ℝ) 1 * (![1, 1, 2] : Fin 3 → ℝ) 1) = 1
    simp

end Teichmuller.LambdaLengthSanity

end
