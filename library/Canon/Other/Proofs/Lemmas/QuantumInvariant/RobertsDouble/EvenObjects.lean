import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Category
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.MoveIdentities
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.MoveTransfer
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.TriangleSpaces
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# The simple objects of `PSU(2)_k` numbered by the even colours

The even colours at `r = k + 2` number a complete family of simple objects of `PSU(2)_k`. A vertex
on each triple with the trihedral and tetrahedral values therefore gives the identities of the
elementary moves at every parameter whose square is a primitive `r`-th root of unity.

## Main definitions and results

* `Canon.RobertsDouble.colourObj`: the simple object of an even colour.
* `Canon.RobertsDouble.isVertexFamily_colourObj`: what is to be proved of vertices in `PSU(2)_k`.
* `Canon.RobertsDouble.hasMoveIdentities_of_isVertexFamily`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module Finset

namespace Canon.RobertsDouble

open StateSum Sl2Level LusztigSpecialisation

variable {k : ℕ}

/-- The even colours at `r = k + 2` are twice the numbers up to `k / 2`. -/
def colourIndexEquiv (k : ℕ) : Colour (k + 2) ≃ Fin (k / 2 + 1) where
  toFun a := ⟨a.1 / 2, by
    have := a.2
    simp only [mem_filter, mem_Iic] at this
    omega⟩
  invFun b := ⟨2 * b, by
    simp only [mem_filter, mem_Iic]
    exact ⟨by omega, even_two_mul _⟩⟩
  left_inv a := by
    have := a.2
    simp only [mem_filter, mem_Iic, Nat.even_iff] at this
    exact Subtype.ext (by simp; omega)
  right_inv b := Fin.ext (by simp)

/-- A colour is twice its number. -/
theorem two_mul_colourIndexEquiv (a : Colour (k + 2)) : 2 * (colourIndexEquiv k a : ℕ) = a.1 :=
  congrArg Subtype.val ((colourIndexEquiv k).symm_apply_apply a)

/-- The simple object of `PSU(2)_k` of an even colour. -/
abbrev colourObj (a : Colour (k + 2)) : (integer k).prop.FullSubcategory :=
  integerObj (colourIndexEquiv k a)

/-- The objects of the even colours are a complete family of simple objects. -/
theorem isCompleteSimpleFamily_colourObj :
    IsCompleteSimpleFamily ℂ
      (colourObj : Colour (k + 2) → (integer k).prop.FullSubcategory) := by
  have h := isSplittingFamily_integerObj (k := k)
  refine IsSplittingFamily.isCompleteSimpleFamily ℂ ⟨fun i j hij f =>
    h.eq_zero _ _ ((colourIndexEquiv k).injective.ne hij) f, fun i => h.exists_smul _,
    fun i => h.id_ne_zero _, fun X => Submodule.span_mono ?_ (h.id_mem_span X)⟩
  rintro f ⟨i, u, v, huv⟩
  obtain ⟨a, rfl⟩ := (colourIndexEquiv k).surjective i
  exact ⟨a, u, v, huv⟩

/-- The dimension of the object of a colour is the weight of the colour. -/
theorem qdim_colourObj (a : Colour (k + 2)) : qdim ℂ (colourObj a) = colorWeight (param k) a.1 := by
  rw [qdim_integerObj, two_mul_colourIndexEquiv]

/-- The square of the parameter of `PSU(2)_k` is a primitive root. -/
theorem isPrimitiveRoot_param_sq : IsPrimitiveRoot ((param k : ℂ) ^ 2) (k + 2) := by
  rw [← Units.val_pow_eq_pow_val, IsPrimitiveRoot.coe_units_iff]
  exact isPrimitiveRoot_levelParameter_sq (ℓ := k + 2) (Nat.succ_ne_zero _)

section Spherical

variable [IsFiniteSemisimpleSpherical ℂ (integer k).prop.FullSubcategory]
  {x : ∀ a b c : Colour (k + 2), triangleSpace (colourObj a) (colourObj b) (colourObj c)}
  {y : ∀ a b c : Colour (k + 2), dualTriangleSpace (colourObj a) (colourObj b) (colourObj c)}

open Classical in
/-- The dimension of `PSU(2)_k` over the even colours. -/
theorem familyDimension_colourObj (hk : Odd k) :
    familyDimension ℂ (colourObj : Colour (k + 2) → (integer k).prop.FullSubcategory) =
      (so3TuraevViroEta (k + 2) (param k) ^ 2)⁻¹ := by
  have : Finite (SimpleClass (integer k).prop.FullSubcategory) :=
    Finite.of_equiv _ (integerClassEquiv k)
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← sphericalDim_integer_mul_eta_sq hk, isSplittingFamily_integerObj.sphericalDim_eq,
    familyDimension]
  congr 1
  exact Fintype.sum_equiv (colourIndexEquiv k) _ _ fun a => rfl

/-- Vertices in `PSU(2)_k` are a vertex family as soon as their pairings and tetrahedra have the
values of the coefficients. -/
theorem isVertexFamily_colourObj
    (hθ : ∀ a b c : Colour (k + 2), IsAdmissibleTriple (k + 2) a.1 b.1 c.1 →
      homTracePairing ℂ (colourObj b) (colourObj a ⊗ colourObj c) (x a b c) (y a b c) =
          thetaCoefficient (param k) a.1 b.1 c.1 ∧
        thetaCoefficient (param k) a.1 b.1 c.1 ≠ 0)
    (hpos : ∀ a b c d e f : Colour (k + 2),
      IsAdmissibleSextuple (k + 2) a.1 b.1 c.1 d.1 e.1 f.1 →
      tetrahedronPos ℂ (x d f b) (x c b a) (y d e c) (y e f a) =
        tetrahedralCoefficient (param k) a.1 b.1 c.1 d.1 e.1 f.1)
    (hneg : ∀ a b c d e f : Colour (k + 2),
      IsAdmissibleSextuple (k + 2) a.1 b.1 c.1 d.1 e.1 f.1 →
      tetrahedronNeg ℂ (x d e c) (x e f a) (y d f b) (y c b a) =
        tetrahedralCoefficient (param k) a.1 b.1 c.1 d.1 e.1 f.1) :
    IsVertexFamily (param k) colourObj x y := by
  classical
  refine ⟨isCompleteSimpleFamily_colourObj, qdim_colourObj, fun a b c h => ?_, fun a b c h => ?_,
    hθ, hpos, hneg⟩ <;>
  rw [finrank_triangleSpace_integerObj, two_mul_colourIndexEquiv, two_mul_colourIndexEquiv,
    two_mul_colourIndexEquiv]
  exacts [if_neg h, if_pos h]

/-- A vertex family in `PSU(2)_k` at odd `k` gives the identities of the elementary moves at
every parameter whose square is a primitive root of unity of order `k + 2`. -/
theorem hasMoveIdentities_of_isVertexFamily (hk : Odd k)
    (h : IsVertexFamily (param k) colourObj x y) {q : ℂˣ}
    (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) (k + 2)) :
    HasMoveIdentities (k + 2) q (so3TuraevViroEta (k + 2) q ^ 2)⁻¹ := by
  refine hasMoveIdentities_of_root (Nat.succ_pos _) isPrimitiveRoot_param_sq hq ?_
  rw [← familyDimension_colourObj hk]
  exact h.hasMoveIdentities

end Spherical

end Canon.RobertsDouble

end
