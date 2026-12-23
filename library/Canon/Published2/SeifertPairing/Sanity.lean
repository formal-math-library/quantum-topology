/-
Tests for the Seifert pairing of a Seifert surface.
-/
import Canon.Published2.SeifertPairing
import Canon.Lemmas.Links2.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.SeifertMatrixHandle
import Canon.Lemmas.Knot.SeifertMatrixExistence

/-!
# Tests for the Seifert pairing

* On an oriented Seifert surface with smooth closed curves whose classes form a basis of the first
  homology there is exactly one Seifert pairing, and every Seifert surface of a knot has one.
* The matrix of a Seifert pairing in such a basis is a Seifert matrix in the sense of
  `Knot.IsSeifertMatrix`, and every Seifert matrix arises in this way.
* The flat disc with the downward normal field has no Seifert pairing as a surface of the unknot,
  which runs counterclockwise: the field is not the positive one.
* On the torus with one hole `Knot.handleSurface`, bounded by the unknot, the meridian and the
  longitude have the values `V (μ, λ) = -1` and `V (λ, μ) = 0`, so the form is not symmetric and
  neither the zero form nor the transposed form is its Seifert pairing.
-/

namespace Published2.SeifertPairingSanity

open Knot
open scoped Manifold ContDiff Topology

variable {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x₀ : F}

/-- **Existence.**  If smooth closed curves of an oriented Seifert surface represent a basis of its
first homology, the surface has a Seifert pairing. -/
theorem exists_isSeifertPairing (h : IsSeifertMatrix.IsOrientedSurface L F ν)
    (a : Fin r → C(Circle, F))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hrep : ∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g)) :
    ∃ V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀))),
      IsSeifertPairing L F ν V := by
  obtain ⟨V, hV⟩ := SeifertForm.exists_bilinForm h a b hsm hrep
  exact ⟨V, h, hV⟩

/-- **Uniqueness.**  Two Seifert pairings of one surface agree, when smooth closed curves represent
a basis of the first homology. -/
theorem unique
    {V V' : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀)))}
    (h : IsSeifertPairing L F ν V) (h' : IsSeifertPairing L F ν V') (a : Fin r → C(Circle, F))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hrep : ∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g)) : V = V' := by
  refine LinearMap.BilinForm.ext_basis b fun i j => ?_
  obtain ⟨g, hg, hi⟩ := hrep i
  obtain ⟨g', hg', hj⟩ := hrep j
  obtain ⟨ε, hε, hε'⟩ := ((h.apply_eq _ _ _ _ (hsm i) (hsm j) hg hg').and
    (h'.apply_eq _ _ _ _ (hsm i) (hsm j) hg hg')).exists
  rw [hi, hj, hε, hε']

/-- **The matrix of a Seifert pairing is a Seifert matrix.** -/
theorem isSeifertMatrix_toMatrix
    {V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀)))}
    (h : IsSeifertPairing L F ν V) (a : Fin r → C(Circle, F))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hrep : ∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g)) :
    IsSeifertMatrix L (LinearMap.BilinForm.toMatrix b V) := by
  refine ⟨F, ν, h.isOrientedSurface, x₀, a, b, hsm, hrep,
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_⟩
  obtain ⟨g, hg, hi⟩ := hrep i
  obtain ⟨g', hg', hj⟩ := hrep j
  simp only [LinearMap.BilinForm.toMatrix_apply, hi, hj]
  exact h.apply_eq _ _ _ _ (hsm i) (hsm j) hg hg'

/-- **Every Seifert matrix is the matrix of a Seifert pairing**, in a basis of the first homology
of a Seifert surface of the link. -/
theorem exists_isSeifertPairing_of_isSeifertMatrix {S : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSeifertMatrix L S) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x₀ : F)
      (V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
      (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
      IsSeifertPairing L F ν V ∧ LinearMap.BilinForm.toMatrix b V = S := by
  obtain ⟨F, ν, hF, x₀, a, b, hsm, hrep, hS⟩ := h
  obtain ⟨V, hV⟩ := exists_isSeifertPairing hF a b hsm hrep
  refine ⟨F, ν, x₀, V, b, hV, Matrix.ext fun i j => ?_⟩
  obtain ⟨g, hg, hi⟩ := hrep i
  obtain ⟨g', hg', hj⟩ := hrep j
  obtain ⟨ε, hε, hε'⟩ := ((hV.apply_eq _ _ _ _ (hsm i) (hsm j) hg hg').and hS).exists
  rw [LinearMap.BilinForm.toMatrix_apply, hi, hj, hε, hε' i j]

/-- **Every Seifert surface of a knot has a Seifert pairing.** -/
theorem exists_isSeifertPairing_of_isSeifertSurface {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSeifertSurface K F) :
    ∃ (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x₀ : F)
      (V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
      IsSeifertPairing K F ν V := by
  obtain ⟨g, hg⟩ := h.1
  obtain ⟨ν, S, hF, x₀, a, b, hsm, hrep, -⟩ := h.exists_isSeifertMatrixOn hg
  obtain ⟨V, hV⟩ := exists_isSeifertPairing hF a b hsm hrep
  exact ⟨ν, x₀, V, hV⟩

/-- The flat disc with the downward normal field has no Seifert pairing as a surface of the
unknot that runs counterclockwise. -/
theorem not_isSeifertPairing_planeDisc_downward {x₀ : planeDisc}
    (V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup planeDisc x₀)))) :
    ¬ IsSeifertPairing unknot planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) V := by
  intro h
  have h1 := (h.isOrientedSurface.2.2.2.2.2 radialCurve _ radialCurve_mem_planeDisc
    hasDerivWithinAt_radialCurve).2 0 0 (radialCurve_zero 0)
  rw [det_single_two_deriv_unknot] at h1
  simp at h1
  linarith

/-! ### The torus with one hole -/

/-- **The values on the torus with one hole.**  It has a Seifert pairing `V`, and the classes `l` of
the longitude and `m` of the meridian have the values `V l l = V m m = V l m = 0` and `V m l = -1`:
the meridian links the longitude pushed off to the positive side, and the longitude does not link
the meridian pushed off. -/
theorem exists_isSeifertPairing_handleSurface :
    ∃ (x₀ : handleSurface)
      (V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup handleSurface x₀))))
      (l m : FundamentalGroup handleSurface x₀),
      IsSeifertPairing unknot handleSurface handleNormal V ∧
      FundamentalGroup.RepresentsLoop l (handleBasisLoop 0) ∧
      FundamentalGroup.RepresentsLoop m (handleBasisLoop 1) ∧
      V (Additive.ofMul (Abelianization.of l)) (Additive.ofMul (Abelianization.of l)) = 0 ∧
      V (Additive.ofMul (Abelianization.of l)) (Additive.ofMul (Abelianization.of m)) = 0 ∧
      V (Additive.ofMul (Abelianization.of m)) (Additive.ofMul (Abelianization.of l)) = -1 ∧
      V (Additive.ofMul (Abelianization.of m)) (Additive.ofMul (Abelianization.of m)) = 0 := by
  obtain ⟨x₀, b, hsm, hrep, hev⟩ := exists_seifertForm_handleSurface
  obtain ⟨V, hV⟩ := exists_isSeifertPairing SeifertForm.isOrientedSurface_handleSurface
    handleBasisLoop b hsm hrep
  choose g hg hb using hrep
  have key : ∀ i j, V (Additive.ofMul (Abelianization.of (g i)))
      (Additive.ofMul (Abelianization.of (g j))) =
        (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j :=
    fun i j => by
      obtain ⟨ε, hε, hε'⟩ := ((hV.apply_eq _ _ _ _ (hsm i) (hsm j) (hg i) (hg j)).and hev).exists
      rw [hε, hε' i j]
      rfl
  exact ⟨x₀, V, g 0, g 1, hV, hg 0, hg 1, key 0 0, key 0 1, key 1 0, key 1 1⟩

/-- Every Seifert pairing of the torus with one hole takes the value `-1` at the meridian and the
longitude, in this order, and `0` in the opposite order. -/
theorem apply_handleSurface {x₀ : handleSurface}
    {V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup handleSurface x₀)))}
    (h : IsSeifertPairing unknot handleSurface handleNormal V)
    {l m : FundamentalGroup handleSurface x₀}
    (hl : FundamentalGroup.RepresentsLoop l (handleBasisLoop 0))
    (hm : FundamentalGroup.RepresentsLoop m (handleBasisLoop 1)) :
    V (Additive.ofMul (Abelianization.of m)) (Additive.ofMul (Abelianization.of l)) = -1 ∧
      V (Additive.ofMul (Abelianization.of l)) (Additive.ofMul (Abelianization.of m)) = 0 := by
  obtain ⟨x₁, b, hsm, -, hev⟩ := exists_seifertForm_handleSurface
  obtain ⟨ε, ⟨hε, hε'⟩, hε''⟩ := (((h.apply_eq _ _ _ _ (hsm 1) (hsm 0) hm hl).and
    (h.apply_eq _ _ _ _ (hsm 0) (hsm 1) hl hm)).and hev).exists
  exact ⟨hε.trans (hε'' 1 0).symm, hε'.trans (hε'' 0 1).symm⟩

/-- The zero form is not a Seifert pairing of the torus with one hole, at the base point of
`exists_isSeifertPairing_handleSurface`. -/
theorem exists_not_isSeifertPairing_handleSurface_zero :
    ∃ x₀ : handleSurface, ¬ IsSeifertPairing unknot handleSurface handleNormal
      (0 : LinearMap.BilinForm ℤ
        (Additive (Abelianization (FundamentalGroup handleSurface x₀)))) := by
  obtain ⟨x₀, V, l, m, -, hl, hm, -⟩ := exists_isSeifertPairing_handleSurface
  exact ⟨x₀, fun h => by simpa using (apply_handleSurface h hl hm).1⟩

/-- The transpose of the Seifert pairing of the torus with one hole is not a Seifert pairing of
it. -/
theorem exists_not_isSeifertPairing_handleSurface_flip :
    ∃ (x₀ : handleSurface)
      (V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup handleSurface x₀)))),
      IsSeifertPairing unknot handleSurface handleNormal V ∧
        ¬ IsSeifertPairing unknot handleSurface handleNormal V.flip := by
  obtain ⟨x₀, V, l, m, hV, hl, hm, -⟩ := exists_isSeifertPairing_handleSurface
  refine ⟨x₀, V, hV, fun h => ?_⟩
  have h1 := (apply_handleSurface h hl hm).2
  rw [LinearMap.BilinForm.flip_apply, (apply_handleSurface hV hl hm).1] at h1
  simp at h1

end Published2.SeifertPairingSanity
