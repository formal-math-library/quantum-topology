/-
Colour sums of framed links in cyclic pointed categories are Gauss sums.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.TensorCat.PointedCyclicModular
import Canon.QuantumInvariant.MOO
import Canon.ReshetikhinTuraev.ColourSum

/-!
# The colour sum of a cyclic pointed category is a Gauss sum

In a cyclic pointed category of a scalar `ξ` the sum over the colourings of a framed link of the
invariants of the coloured links is the Gauss sum of its linking matrix at `ξ`; in particular it
does not depend on the braid word that presents the link.

## Main results

* `MurakamiOhtsukiOkada.sum_twistScalar_eq_gaussSum`, `sum_twistScalar_inv_eq_gaussSum`.
* `MurakamiOhtsukiOkada.isColourSum_iff_eq_gaussSum`.
-/

universe v u

open scoped Manifold
open CategoryTheory MonoidalCategory

namespace MurakamiOhtsukiOkada

variable {N : ℕ} [NeZero N]

/-- The Gauss sum of a `1 × 1` matrix as a sum over `ℤ/N`. -/
theorem gaussSum_unique (q : ℂ) (A : Matrix (Fin 1) (Fin 1) ℤ) :
    gaussSum N q A = ∑ y : ZMod N, q ^ (A 0 0 * (y.val : ℤ) ^ 2) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod N)) _ _ fun x => ?_
  simp [dotProduct, Matrix.mulVec, Equiv.funUnique]
  ring_nf

/-- The sum of the twists of a cyclic pointed category is the Gauss sum of `(1)`. -/
theorem sum_twistScalar_eq_gaussSum (q : ℂ) (t : ZMod N → ℂ)
    (ht : ∀ y, t y = q ^ (y.val ^ 2)) :
    ∑ y, t y = gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  rw [gaussSum_unique]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ht, Matrix.one_apply_eq, one_mul, ← Nat.cast_pow, zpow_natCast]

/-- The sum of the inverse twists of a cyclic pointed category is the Gauss sum of `(-1)`. -/
theorem sum_twistScalar_inv_eq_gaussSum (q : ℂ) (t : ZMod N → ℂ)
    (ht : ∀ y, t y = q ^ (y.val ^ 2)) :
    ∑ y, (t y)⁻¹ = gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  rw [gaussSum_unique]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ht, Matrix.neg_apply, Matrix.one_apply_eq, neg_one_mul, zpow_neg, ← Nat.cast_pow,
    zpow_natCast]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Limits.HasFiniteBiproducts C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ZMod N → C} {ξ : ℂ}

/-- The sum over the colourings of a framed closure of a word is the Gauss sum of the linking
matrix of the framed link. -/
theorem sum_endScalar_colouredTrace_eq_gaussSum (hP : TensorCat.IsPremodular ℂ θ)
    (hd : ∀ S : C, Simple S → TensorCat.ribbonScalarDim ℂ θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, TensorCat.twistScalar ℂ θ (V x) = ξ ^ (x.val ^ 2))
    (h₁ : ξ ^ (2 * N) = 1) (h₂ : ξ ^ (N * N) = 1) {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}
    (h : Braid.IsFramedClosure w L e) :
    ∑ col : ReshetikhinTuraev.Component w → ZMod N,
        TensorCat.endScalar ℂ (ReshetikhinTuraev.braidClosureValue.colouredTrace θ V w col) =
      gaussSum N ξ (L.toLink.linkingMatrix L.framing) := by
  let E : Fin m ≃ ReshetikhinTuraev.Component w := Equiv.ofBijective e h.bijective
  refine (Fintype.sum_equiv (E.arrowCongr (Equiv.refl (ZMod N))) _ _ fun x => ?_).symm
  rw [TensorCat.endScalar_colouredTrace_of_cyclic hP hd hs hu hadd htw h₁ h₂]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_apply]
  refine Fintype.sum_equiv E _ _ fun i => ?_
  rw [E.symm_apply_apply]
  congr 1
  refine Fintype.sum_equiv E _ _ fun j => ?_
  rw [E.symm_apply_apply, h.linkingMatrix_apply i j]
  rfl

/-- **A colour sum of a framed link is the Gauss sum of its linking matrix.** -/
theorem isColourSum_iff_eq_gaussSum (hP : TensorCat.IsPremodular ℂ θ)
    (hd : ∀ S : C, Simple S → TensorCat.ribbonScalarDim ℂ θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, TensorCat.twistScalar ℂ θ (V x) = ξ ^ (x.val ^ 2))
    (h₁ : ξ ^ (2 * N) = 1) (h₂ : ξ ^ (N * N) = 1) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (F : ℂ) :
    ReshetikhinTuraev.IsColourSum ℂ θ V L F ↔
      F = gaussSum N ξ (L.toLink.linkingMatrix L.framing) := by
  have hK : ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool)),
      ReshetikhinTuraev.braidClosureValue.kirbySum ℂ θ V w =
        ∑ col : ReshetikhinTuraev.Component w → ZMod N,
          TensorCat.endScalar ℂ (ReshetikhinTuraev.braidClosureValue.colouredTrace θ V w col) :=
    fun w => by
      simp only [ReshetikhinTuraev.braidClosureValue.kirbySum, fun x => hd (V x) (hs x),
        Finset.prod_const_one, one_mul]
  constructor
  · rintro ⟨-, n, w, e, h, rfl⟩
    exact (hK w).trans (sum_endScalar_colouredTrace_eq_gaussSum hP hd hs hu hadd htw h₁ h₂ h)
  · rintro rfl
    obtain ⟨n, w, e, h⟩ := L.exists_isFramedClosure
    exact ⟨hP.2, n, w, e, h,
      ((hK w).trans (sum_endScalar_colouredTrace_eq_gaussSum hP hd hs hu hadd htw h₁ h₂ h)).symm⟩

end MurakamiOhtsukiOkada
