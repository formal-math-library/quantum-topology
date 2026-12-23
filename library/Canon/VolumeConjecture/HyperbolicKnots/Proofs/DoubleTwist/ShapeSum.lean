import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Octahedra
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.OctahedronValue
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.ShapeMatrices

/-!
# The Bloch–Wigner sum of the octahedra of a double twist knot

Let a map of the points at infinity carry the group of the double twist knot `J(k, l)` to the
matrices of the shapes `s` and `t`.  Then the images of the eight tetrahedra of the two octahedra
have the shapes of octahedra of the shapes `s` and `t`, so their Bloch–Wigner values have the sum
`-2 (D(s) + D(-1 / s) + D(t) + D(-1 / t))`.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.octahedronValue_dualShape`: an octahedron seen from another
  axis.
* `KashaevVolumeConjecture.DoubleTwist.IsShapePair.sum_evenTetrahedra`, `sum_oddTetrahedra`
-/

noncomputable section

open Hyperbolic FiniteTypeFoundations
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture

/-- The cross-ratio of `∞` and three complex numbers. -/
theorem crossRatio_infty_coe (a b c : ℂ) :
    PreBloch.crossRatio ∞ a b c = (b - a) / (c - a) := by
  rw [← neg_div_neg_eq]
  simp [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]

namespace DoubleTwist

/-- The shape of an octahedron seen from another axis. -/
def dualShape (s : ℂ) : ℂ := (s + 1) / (s - 1)

/-- **Another axis of the octahedron.** -/
theorem octahedronValue_dualShape {s : ℂ} (hs : s ≠ 0) :
    octahedronValue (dualShape s) = -octahedronValue s := by
  have h := congrArg blochWignerHom (PreBloch.sum_tupleSymbol_eq_zero
    ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (s : OnePoint ℂ), ((-s : ℂ) : OnePoint ℂ)])
  rw [map_zero, map_sum, Fin.sum_univ_five] at h
  simp only [map_zsmul, blochWignerHom_tupleSymbol] at h
  have e0 : -(s * (s - 1)) / ((-s - 1) * s) = (dualShape s)⁻¹ := by
    rw [dualShape, inv_div, mul_comm s, ← neg_mul, mul_div_mul_right _ _ hs, ← neg_div_neg_eq]
    ring_nf
  have e1 : (s - 1) / (-s - 1) = -(dualShape s)⁻¹ := by
    rw [dualShape, inv_div, ← div_neg]
    ring_nf
  have e2 : Complex.blochWigner (s / -s) = 0 := by
    rw [div_neg, div_self hs]
    exact_mod_cast FurtherTheory.QuadType.blochWigner_ofReal (-1)
  simp [Fin.succAbove, crossRatio_infty_coe, crossRatio_coe, e0, e1, e2, blochWigner_inv s,
    blochWigner_inv (dualShape s)] at h
  rw [octahedronValue, octahedronValue]
  linarith

/-- The Bloch–Wigner value of a tetrahedron with a vertex at `∞`. -/
theorem blochWignerHom_infty {a e b c : ℂ} (he : e ≠ 0) :
    blochWignerHom (PreBloch.tupleSymbol ![∞, (a : OnePoint ℂ), ((a + e * b : ℂ) : OnePoint ℂ),
      ((a + e * c : ℂ) : OnePoint ℂ)]) = Complex.blochWigner (b / c) := by
  rw [blochWignerHom_tupleSymbol]
  refine congrArg _ ((crossRatio_infty_coe a _ _).trans ?_)
  rw [add_sub_cancel_left, add_sub_cancel_left, mul_div_mul_left _ _ he]

/-- The Bloch–Wigner sum of two octahedra.  The ends of their axes are at `∞`, `0` and `a`, and
the vertices round the second axis are `a + e * z`, where `z` is one of `1`, `1 / t`,
`dualShape s / t` and `-dualShape s`. -/
theorem octahedra_sum {s t a e : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) (hσs : dualShape s ≠ 0)
    (hσt : dualShape t ≠ 0) (he : e ≠ 0) (h1 : a + e * 1 = 1)
    (h2 : a + e * -dualShape s = dualShape t) :
    let D := fun b c d => blochWignerHom (PreBloch.tupleSymbol ![∞, b, c, d])
    D (0 : ℂ) (1 : ℂ) s + D (0 : ℂ) s (-(s * dualShape t) : ℂ) -
        D (0 : ℂ) (dualShape t) (-(s * dualShape t) : ℂ) - D (0 : ℂ) (1 : ℂ) (dualShape t) -
        D a (1 : ℂ) (a + e * t⁻¹ : ℂ) - D a (a + e * t⁻¹ : ℂ) (a + e * (dualShape s / t) : ℂ) +
        D a (dualShape t) (a + e * (dualShape s / t) : ℂ) + D a (1 : ℂ) (dualShape t) =
      -2 * (octahedronValue s + octahedronValue t) := by
  intro D
  have key : ∀ {a e : ℂ} (b c : ℂ), e ≠ 0 →
      D a (a + e * b : ℂ) (a + e * c : ℂ) = Complex.blochWigner (b / c) := fun b c he =>
    blochWignerHom_infty he
  have key0 : ∀ b c : ℂ, D (0 : ℂ) b c = Complex.blochWigner (b / c) := fun b c => by
    simpa using key (a := 0) b c one_ne_zero
  have e4 := key (a := a) 1 t⁻¹ he
  have e5 := key (a := a) t⁻¹ (dualShape s / t) he
  have e6 := key (a := a) (-dualShape s) (dualShape s / t) he
  have e7 := key (a := a) 1 (-dualShape s) he
  rw [h1] at e4 e7
  rw [h2] at e6 e7
  have hS := octahedronValue_dualShape hs
  have hT := octahedronValue_dualShape ht
  have d1 : s / -(s * dualShape t) = -(dualShape t)⁻¹ := by field_simp
  have d2 : dualShape t / -(s * dualShape t) = -s⁻¹ := by field_simp
  have d5 : t⁻¹ / (dualShape s / t) = (dualShape s)⁻¹ := by field_simp
  have d6 : -dualShape s / (dualShape s / t) = -t := by field_simp
  have d7 : 1 / -dualShape s = -(dualShape s)⁻¹ := by field_simp
  have d8 := blochWigner_inv (-t)
  rw [inv_neg] at d8
  rw [e4, e5, e6, e7, key0, key0, key0, key0, d1, d2, d5, d6, d7, one_div, one_div, one_div,
    inv_inv, blochWigner_inv, blochWigner_inv, blochWigner_inv]
  simp only [octahedronValue] at hS hT ⊢
  linarith

/-- The image of a complex number under a fractional linear map. -/
theorem moebiusAtInfinity_coe_eq {M : SL(2, ℂ)} {a b c d z w : ℂ} (hM : M.1 = !![a, b; c, d])
    (h0 : c * z + d ≠ 0) (h : a * z + b = w * (c * z + d)) :
    moebiusAtInfinity M (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
  have e00 : M 0 0 = a := congrFun (congrFun hM 0) 0
  have e01 : M 0 1 = b := congrFun (congrFun hM 0) 1
  have e10 : M 1 0 = c := congrFun (congrFun hM 1) 0
  have e11 : M 1 1 = d := congrFun (congrFun hM 1) 1
  rw [moebiusAtInfinity, Kleinian.toGL_smul_coe, e00, e01, e10, e11, if_neg h0, OnePoint.coe_eq_coe,
    h, mul_div_cancel_right₀ _ h0]

/-- The image of a complex number under a matrix with the axis from `∞` to `p`. -/
theorem moebiusAtInfinity_upperAxis {p z w : ℂ} {μ : ℂˣ}
    (h : z + ((μ : ℂ) ^ 2 - 1) * p = (μ : ℂ) ^ 2 * w) :
    moebiusAtInfinity (upperAxis p μ) (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
  have h0 : (μ : ℂ) ≠ 0 := μ.ne_zero
  refine moebiusAtInfinity_coe_eq (M := upperAxis p μ) rfl (by simp) ?_
  field_simp
  linear_combination h

/-- The image of a complex number under a matrix with an axis that ends at `0`. -/
theorem moebiusAtInfinity_lowerAxis {q z w : ℂ} {κ : ℂˣ}
    (h0 : ((κ : ℂ) ^ 2 - 1) * q * z + 1 ≠ 0)
    (h : (κ : ℂ) ^ 2 * z = w * (((κ : ℂ) ^ 2 - 1) * q * z + 1)) :
    moebiusAtInfinity (lowerAxis q κ) (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
  have hκ : (κ : ℂ) ≠ 0 := κ.ne_zero
  have e : ((κ : ℂ) - (κ : ℂ)⁻¹) * q * z + (κ : ℂ)⁻¹ =
      (((κ : ℂ) ^ 2 - 1) * q * z + 1) * (κ : ℂ)⁻¹ := by
    field_simp
  refine moebiusAtInfinity_coe_eq (M := lowerAxis q κ) rfl ?_ ?_ <;> rw [e]
  · exact mul_ne_zero h0 (inv_ne_zero hκ)
  · field_simp
    linear_combination h

/-- The meridian carries the end of the second axis to the centre of the second octahedron. -/
theorem moebiusAtInfinity_meridian {s t : ℂ} (hs : s ≠ 0) (hs1 : s - 1 ≠ 0) (ht1 : t - 1 ≠ 0) :
    moebiusAtInfinity (parabolicMatrix 1 ((s * t - 1) / (s - 1))) ((0 : ℂ) : OnePoint ℂ) =
      (((s * t - 1) / (s * (t - 1)) : ℂ) : OnePoint ℂ) := by
  have h1 : (s * t - 1) / (s - 1) * 0 + (1 - (s * t - 1) / (s - 1) * 1) =
      -(s * (t - 1)) / (s - 1) := by
    field_simp
    ring
  refine moebiusAtInfinity_coe_eq (M := parabolicMatrix 1 ((s * t - 1) / (s - 1))) rfl ?_ ?_ <;>
    rw [h1]
  · exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hs ht1)) hs1
  · field_simp
    ring

/-- The remaining vertices of the second octahedron. -/
theorem second_vertices {s t : ℂ} (hs : s ≠ 0) (hs1 : s - 1 ≠ 0) (ht1 : t - 1 ≠ 0) :
    (s * t - 1) / (s * (t - 1)) + -(s - 1) / (s * (t - 1)) * 1 = 1 ∧
      (s * t - 1) / (s * (t - 1)) + -(s - 1) / (s * (t - 1)) * -dualShape s = dualShape t := by
  rw [dualShape, dualShape]
  constructor <;> field_simp <;> ring

/-- A map applied to four points. -/
theorem comp_vec4 {P Q : Type*} (φ : P → Q) (a b c d : P) :
    φ ∘ ![a, b, c, d] = ![φ a, φ b, φ c, φ d] := by
  ext i
  fin_cases i <;> rfl

section Sum

variable {G P : Type*} [Group G] [MulAction G P] {φ : P → OnePoint ℂ}
  {θ : G →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)} {X v w : G} {F p₁ p₂ : P}
  {k m r n : ℤ} {s t : ℂ} {κ μ : ℂˣ}
  (hφ : ∀ γ A, θ γ = moebius A → ∀ x, φ (γ • x) = moebiusAtInfinity A (φ x))
  (hμ : (μ : ℂ) = s * t) (hκ : (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1)))
  (hX : θ X = moebius (parabolicMatrix 1 ((s * t - 1) / (s - 1))))
  (hv : θ v = moebius (upperAxis (s * (1 + t) / (1 + s * t)) μ))
  (hw : θ w = moebius (lowerAxis ((1 - t) / (s - t)) κ))
  (h₁ : φ p₁ = ∞) (h₂ : φ p₂ = ((0 : ℂ) : OnePoint ℂ)) (hF : φ F = ((1 : ℂ) : OnePoint ℂ))
include hφ

include hκ hw in
/-- The power of the second element at the vertices of the first octahedron. -/
theorem IsShapePair.apply_second (h : IsShapePair k (2 * n) s t) :
    (∀ y, φ y = ((1 : ℂ) : OnePoint ℂ) → φ (w ^ (-n) • y) = (s : OnePoint ℂ)) ∧
      ∀ y, φ (w ^ (-n) • y) = ((-(s * dualShape t) : ℂ) : OnePoint ℂ) →
        φ y = (dualShape t : OnePoint ℂ) := by
  obtain ⟨hs2, hs1, ht2, ht1, -, hne⟩ := h.factors_ne_zero
  have ht := h.right_ne_zero
  have hB : θ (w ^ (-n)) = moebius (lowerAxis ((1 - t) / (s - t)) (κ ^ (-n))) := by
    rw [map_zpow, hw, map_zpow, map_zpow]
  have hβ : ((κ ^ (-n) : ℂˣ) : ℂ) ^ 2 = s / t := by
    rw [h.second, show (s + 1) * (t - 1) / ((s - 1) * (t + 1)) = -(κ : ℂ)⁻¹ by rw [hκ]; field_simp,
      (even_two_mul n).neg_zpow, inv_zpow', Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  have e : ∀ z : ℂ, (((κ ^ (-n) : ℂˣ) : ℂ) ^ 2 - 1) * ((1 - t) / (s - t)) * z + 1 =
      ((1 - t) * z + t) / t := fun z => by
    rw [hβ]
    field_simp
  have key : ∀ {z x : ℂ}, (1 - t) * z + t ≠ 0 → s * z = x * ((1 - t) * z + t) →
      moebiusAtInfinity (lowerAxis ((1 - t) / (s - t)) (κ ^ (-n))) (z : OnePoint ℂ) =
        (x : OnePoint ℂ) := fun h0 h1 => by
    refine moebiusAtInfinity_lowerAxis ?_ ?_ <;> rw [e]
    · exact div_ne_zero h0 ht
    · rw [hβ]
      field_simp
      linear_combination h1
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [hφ _ _ hB, hy]
    exact key (by simp) (by ring)
  · rw [hφ _ _ hB, ← key (z := dualShape t)] at hy
    · have h' := congrArg (moebiusAtInfinity (lowerAxis ((1 - t) / (s - t)) (κ ^ (-n)))⁻¹) hy
      rwa [moebiusAtInfinity_inv_apply, moebiusAtInfinity_inv_apply] at h'
    · rw [show (1 - t) * dualShape t + t = -1 by
        rw [dualShape]
        field_simp
        ring]
      exact neg_ne_zero.2 one_ne_zero
    · rw [dualShape]
      field_simp
      ring

include hμ hX hv h₂ in
/-- The meridian and the first element at the vertices of the octahedra. -/
theorem IsShapePair.apply_first (h : IsShapePair k (2 * n) s t) :
    φ (X • p₂) = (((s * t - 1) / (s * (t - 1)) : ℂ) : OnePoint ℂ) ∧
      (∀ y, φ y = (s : OnePoint ℂ) → φ (v • y) = (((s * t - 1) / (s * (t - 1)) +
        -(s - 1) / (s * (t - 1)) * t⁻¹ : ℂ) : OnePoint ℂ)) ∧
      ∀ y, φ y = ((-(s * dualShape t) : ℂ) : OnePoint ℂ) → φ (v • y) =
        (((s * t - 1) / (s * (t - 1)) +
          -(s - 1) / (s * (t - 1)) * (dualShape s / t) : ℂ) : OnePoint ℂ) := by
  obtain ⟨hs2, hs1, ht2, ht1, hst, -⟩ := h.factors_ne_zero
  have hs := h.left_ne_zero
  have ht := h.right_ne_zero
  refine ⟨?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hφ _ _ hX, h₂, moebiusAtInfinity_meridian hs hs1 ht1]
  · rw [hφ _ _ hv, hy]
    refine moebiusAtInfinity_upperAxis ?_
    rw [hμ]
    field_simp
    ring
  · rw [hφ _ _ hv, hy]
    refine moebiusAtInfinity_upperAxis ?_
    rw [hμ, dualShape, dualShape]
    field_simp
    ring

include hμ hκ hX hv hw h₁ h₂ hF

/-- **The Bloch–Wigner sum of the octahedra for an even first band.** -/
theorem IsShapePair.sum_evenTetrahedra (h : IsShapePair (2 * m) (2 * n) s t) :
    blochWignerHom (∑ i, evenSign i •
      PreBloch.tupleSymbol (φ ∘ evenTetrahedra X v (v ^ m) (w ^ (-n)) F p₁ p₂ i)) =
        -2 * (octahedronValue s + octahedronValue t) := by
  obtain ⟨hs2, hs1, ht2, ht1, hst, -⟩ := h.factors_ne_zero
  have hs := h.left_ne_zero
  have ht := h.right_ne_zero
  have hA : θ (v ^ m) = moebius (upperAxis (s * (1 + t) / (1 + s * t)) (μ ^ m)) := by
    rw [map_zpow, hv, map_zpow, map_zpow]
  have hα : ((μ ^ m : ℂˣ) : ℂ) ^ 2 = -((s - 1) * (t - 1)) / ((s + 1) * (t + 1)) := by
    rw [← h.first, (even_two_mul m).neg_zpow, ← hμ, Units.val_zpow_eq_zpow_val, ← zpow_natCast,
      ← zpow_mul, mul_comm]
    rfl
  have hBF := (h.apply_second hφ hκ hw).1 F hF
  have hAF : φ (v ^ m • F) = (dualShape t : OnePoint ℂ) := by
    rw [hφ _ _ hA, hF]
    refine moebiusAtInfinity_upperAxis ?_
    rw [hα, dualShape]
    field_simp
    ring
  have hABF : φ (v ^ m • w ^ (-n) • F) = ((-(s * dualShape t) : ℂ) : OnePoint ℂ) := by
    rw [hφ _ _ hA, hBF]
    refine moebiusAtInfinity_upperAxis ?_
    rw [hα, dualShape]
    field_simp
    ring
  obtain ⟨hXp, hv1, hv2⟩ := h.apply_first hφ hμ hX hv h₂
  have hvBF := hv1 _ hBF
  have hvABF := hv2 _ hABF
  have he : -(s - 1) / (s * (t - 1)) ≠ 0 := div_ne_zero (neg_ne_zero.2 hs1) (mul_ne_zero hs ht1)
  obtain ⟨f1, f2⟩ := second_vertices hs hs1 ht1
  rw [← octahedra_sum hs ht (div_ne_zero hs2 hs1) (div_ne_zero ht2 ht1) he f1 f2, map_sum,
    Fin.sum_univ_eight]
  simp only [map_zsmul, evenTetrahedra, comp_vec4, h₁, h₂, hF, hBF, hAF, hABF, hvBF, hvABF, hXp]
  simp [evenSign]
  ring

/-- **The Bloch–Wigner sum of the octahedra for an odd first band.** -/
theorem IsShapePair.sum_oddTetrahedra (h : IsShapePair (2 * r + 1) (2 * n) s t) :
    blochWignerHom (∑ i, oddSign i •
      PreBloch.tupleSymbol (φ ∘ oddTetrahedra X v (v ^ r) (w ^ (-n)) F p₁ p₂ i)) =
        -2 * (octahedronValue s + octahedronValue t) := by
  obtain ⟨hs2, hs1, ht2, ht1, hst, -⟩ := h.factors_ne_zero
  have hs := h.left_ne_zero
  have ht := h.right_ne_zero
  have hA : θ (v ^ r) = moebius (upperAxis (s * (1 + t) / (1 + s * t)) (μ ^ r)) := by
    rw [map_zpow, hv, map_zpow, map_zpow]
  have hα : ((μ ^ r : ℂˣ) : ℂ) ^ 2 = (s - 1) * (t - 1) / (s * t * ((s + 1) * (t + 1))) := by
    have h1 := h.first
    rw [(odd_two_mul_add_one r).neg_zpow, zpow_add_one₀ (mul_ne_zero hs ht), neg_div, neg_inj,
      ← eq_div_iff (mul_ne_zero hs ht)] at h1
    rw [Units.val_zpow_eq_zpow_val, hμ, ← zpow_natCast, ← zpow_mul, mul_comm r]
    refine h1.trans ?_
    field_simp
  have hBF := (h.apply_second hφ hκ hw).1 F hF
  have hAF : φ (v ^ r • F) = ((-(s * dualShape t) : ℂ) : OnePoint ℂ) := by
    rw [hφ _ _ hA, hF]
    refine moebiusAtInfinity_upperAxis ?_
    rw [hα, dualShape]
    field_simp
    ring
  have hBAF : φ ((w ^ (-n))⁻¹ • v ^ r • F) = (dualShape t : OnePoint ℂ) :=
    (h.apply_second hφ hκ hw).2 _ (by rw [smul_inv_smul, hAF])
  obtain ⟨hXp, hv1, hv2⟩ := h.apply_first hφ hμ hX hv h₂
  have hvBF := hv1 _ hBF
  have hvAF := hv2 _ hAF
  have he : -(s - 1) / (s * (t - 1)) ≠ 0 := div_ne_zero (neg_ne_zero.2 hs1) (mul_ne_zero hs ht1)
  obtain ⟨f1, f2⟩ := second_vertices hs hs1 ht1
  rw [← octahedra_sum hs ht (div_ne_zero hs2 hs1) (div_ne_zero ht2 ht1) he f1 f2, map_sum,
    Fin.sum_univ_eight]
  simp only [map_zsmul, oddTetrahedra, comp_vec4, h₁, h₂, hF, hBF, hAF, hBAF, hvBF, hvAF, hXp,
    PreBloch.tupleSymbol_swap_right _ _ (dualShape t : OnePoint ℂ)]
  simp [oddSign]
  ring

end Sum

end DoubleTwist

end KashaevVolumeConjecture

end
