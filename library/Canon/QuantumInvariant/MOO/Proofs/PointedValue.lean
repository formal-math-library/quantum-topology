/-
The Gauss sum invariant as the normalised colour sum of a pointed category.
-/
import Canon.Lemmas.AbelianInvariant.Root
import Canon.Lemmas.Inertia.Nondegenerate
import Canon.Lemmas.Knot.LinkingNumber
import Canon.QuantumInvariant.MOO.Proofs.ColourSum

/-!
# The Gauss sum invariant as a normalised colour sum

In a cyclic pointed category of `ζ = root N` the normalised colour sum of a framed link,
multiplied by `√N` to the nullity of the linking matrix, is the normalised Gauss sum.

## Main results

* `MurakamiOhtsukiOkada.orderOf_root_sq`: `ζ ^ 2` has order `N`.
* `MurakamiOhtsukiOkada.normalisedGaussSum_eq_of_isColourSum`.
-/

universe v u

open scoped Manifold
open CategoryTheory MonoidalCategory

namespace MurakamiOhtsukiOkada

variable {N : ℕ} [NeZero N]

/-- The square of the root has order `N`. -/
theorem orderOf_root_sq : orderOf (root N ^ 2) = N := by
  have h := isPrimitiveRoot_root (NeZero.ne N)
  split_ifs at h with hodd
  · exact ((h.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)).eq_orderOf).symm
  · exact ((h.pow (Nat.mul_pos two_pos (NeZero.pos N)) rfl).eq_orderOf).symm

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Limits.HasFiniteBiproducts C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ZMod N → C}

/-- **The normalised colour sum is the normalised Gauss sum.** -/
theorem normalisedGaussSum_eq_of_isColourSum (hP : TensorCat.IsPremodular ℂ θ)
    (hd : ∀ S : C, Simple S → TensorCat.ribbonScalarDim ℂ θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, TensorCat.twistScalar ℂ θ (V x) = root N ^ (x.val ^ 2)) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (F : ℂ)
    (hF : ReshetikhinTuraev.IsColourSum ℂ θ V L F) :
    let A := L.toLink.linkingMatrix L.framing
    let σp := (A.map (Int.cast : ℤ → ℝ)).posInertia
    let σm := (A.map (Int.cast : ℤ → ℝ)).negInertia
    let D : ℂ := (Real.sqrt N : ℂ)
    let τ : ℂ := F /
      ((∑ y, TensorCat.twistScalar ℂ θ (V y)) ^ σp *
        (∑ y, (TensorCat.twistScalar ℂ θ (V y))⁻¹) ^ σm * D ^ (m - σp - σm))
    normalisedGaussSum N (root N) A = D ^ (m - σp - σm) * τ ∧
      (A.det ≠ 0 → normalisedGaussSum N (root N) A = τ) := by
  intro A σp σm D τ
  have hD : D ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.sqrt_ne_zero'.2 (by exact_mod_cast NeZero.pos N))
  have hτ : normalisedGaussSum N (root N) A = D ^ (m - σp - σm) * τ := by
    simp only [τ]
    rw [sum_twistScalar_eq_gaussSum (root N) _ htw,
      sum_twistScalar_inv_eq_gaussSum (root N) _ htw,
      (isColourSum_iff_eq_gaussSum hP hd hs hu hadd htw root_pow_two_mul root_pow_mul_self
        L F).1 hF,
      ← div_div _ (_ * _) (D ^ (m - σp - σm)), mul_div_cancel₀ _ (pow_ne_zero _ hD)]
    rfl
  refine ⟨hτ, fun hdet => ?_⟩
  have hν : σp + σm = m := (Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero
    (L.toLink.linkingMatrix_isSymm L.framing) hdet).trans (Fintype.card_fin m)
  rw [hτ, show m - σp - σm = 0 by omega, pow_zero, one_mul]

end MurakamiOhtsukiOkada
