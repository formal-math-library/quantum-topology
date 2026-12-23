import Canon.AlgebraicGeometry.SheafTheory.InfiniteType
import Canon.AlgebraicGeometry.SheafTheory.InfiniteType.Sanity
import Mathlib.Algebra.Polynomial.Derivation

noncomputable section

universe u

open CategoryTheory Algebra.DModule

namespace RT.Witnesses.AlgebraicGeometry.SheafTheory.InfiniteType

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The commutator of first-order differential operators `f + ξ` on `X = Spec A`:
`[(f, ξ), (g, η)] = (ξ(g) - η(f), [ξ, η])`, as a biadditive map on `O_X ⊕ Θ_X`. -/
def firstOrderBracket :
    (A × Derivation k A A) →+ (A × Derivation k A A) →+ (A × Derivation k A A) :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (x.2 y.1 - y.2 x.1, ⁅x.2, y.2⁆)) fun y y' => by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.snd_add, map_add, Derivation.coe_add, Pi.add_apply]
        abel
      · exact lie_add _ _ _)
    fun x x' => AddMonoidHom.ext fun y => by
      refine Prod.ext ?_ ?_
      · change (x.2 + x'.2) y.1 - y.2 (x.1 + x'.1) = (x.2 y.1 - y.2 x.1) + (x'.2 y.1 - y.2 x'.1)
        rw [Derivation.coe_add, Pi.add_apply, map_add]
        abel
      · exact add_lie _ _ _

theorem firstOrderBracket_apply (x y : A × Derivation k A A) :
    firstOrderBracket k A x y = (x.2 y.1 - y.2 x.1, ⁅x.2, y.2⁆) := rfl

/-- The commutator bracket of `D_X^{≤1}` is a `k`-bilinear bidifferential operator (of order
`1`). -/
theorem firstOrderBracket_mem : firstOrderBracket k A ∈ diffSubgroup k
    (adBi (A := A) (M := A × Derivation k A A) (N := A × Derivation k A A)
      (R := A × Derivation k A A)) := by
  refine ⟨fun s c => ?_, 2, ?_⟩
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => ?_
    cases s
    · rw [adBi_false_apply]
      refine Prod.ext ?_ ?_
      · simp [firstOrderBracket_apply, Algebra.smul_def, Derivation.map_algebraMap]; ring
      · simp [firstOrderBracket_apply, Algebra.smul_def, Derivation.map_algebraMap, smul_lie]
    · rw [adBi_true_apply]
      refine Prod.ext ?_ ?_
      · simp [firstOrderBracket_apply, Algebra.smul_def, Derivation.map_algebraMap]; ring
      · simp [firstOrderBracket_apply, Algebra.smul_def, Derivation.map_algebraMap, lie_smul]
  · rintro ⟨s, f⟩ ⟨s', g⟩
    change adBi (s', g) (adBi (s, f) (firstOrderBracket k A)) = 0
    refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => ?_
    cases s <;> cases s' <;> refine Prod.ext ?_ (Derivation.ext fun a => ?_) <;>
      simp [adBi_false_apply, adBi_true_apply, firstOrderBracket_apply,
        Derivation.commutator_apply, Derivation.leibniz] <;> ring

/-- The Lie-* algebra `D_X^{≤1} = O_X ⊕ Θ_X` of first-order differential operators on
`X = Spec A` (induced: `D_X^{≤1} ⊗ D_X`), with the commutator as its `*`-bracket. -/
def firstOrderLieStar : LieStarAlgebra (polyDiffOps k A) where
  carrier := ModuleCat.of A (A × Derivation k A A)
  bracket := ⟨firstOrderBracket k A, firstOrderBracket_mem k A⟩
  antisymm := Subtype.ext <| AddMonoidHom.ext fun (x : A × Derivation k A A) =>
    AddMonoidHom.ext fun (y : A × Derivation k A A) => by
      change firstOrderBracket k A y x = -firstOrderBracket k A x y
      refine Prod.ext ?_ ?_
      · simp [firstOrderBracket_apply]
      · exact (lie_skew y.2 x.2).symm
  jacobi := Subtype.ext <| AddMonoidHom.ext fun (x : A × Derivation k A A) =>
    AddMonoidHom.ext fun (y : A × Derivation k A A) =>
      AddMonoidHom.ext fun (z : A × Derivation k A A) => by
        change firstOrderBracket k A (firstOrderBracket k A x y) z +
          firstOrderBracket k A (firstOrderBracket k A z x) y +
          firstOrderBracket k A (firstOrderBracket k A y z) x = 0
        refine Prod.ext ?_ ?_
        · simp only [firstOrderBracket_apply, Prod.fst_add, Prod.fst_zero, map_sub,
            Derivation.commutator_apply]
          ring
        · change ⁅⁅x.2, y.2⁆, z.2⁆ + ⁅⁅z.2, x.2⁆, y.2⁆ + ⁅⁅y.2, z.2⁆, x.2⁆ = 0
          rw [← lie_skew ⁅x.2, y.2⁆ z.2, ← lie_skew ⁅z.2, x.2⁆ y.2, ← lie_skew ⁅y.2, z.2⁆ x.2,
            ← neg_add, ← neg_add, neg_eq_zero, ← lie_jacobi x.2 y.2 z.2]
          abel

/-- The symbol (anchor) map `σ : D_X^{≤1} → Θ_X`, `f + ξ ↦ ξ`, a morphism of Lie-* algebras on
`X = Spec A`: `σ[f + ξ, g + η] = [ξ, η]`. -/
def symbolHom : LieStarAlgebra.Hom (firstOrderLieStar k A) (vectorFieldsLieStar k A) where
  hom := ModuleCat.ofHom (LinearMap.snd A A (Derivation k A A))
  map_bracket := Subtype.ext <| AddMonoidHom.ext fun _ => AddMonoidHom.ext fun _ => rfl

/-- The symbol map `σ : D^{≤1}_{𝔸¹} → Θ_{𝔸¹}` on the affine line `𝔸¹ = Spec ℚ[x]`, a morphism in
`Lie-alg^*(𝔸¹)` from first-order differential operators (commutator bracket) onto vector fields
(BD §2.5; Gaitsgory, Contractibility of the space of rational maps, §5.3.2, p. 70).
Catalogue: rt-def-lie-algebra-2. -/
def symbolLine : LieStarAlgebra.Hom (P := polyDiffOpsLine)
    (firstOrderLieStar ℚ (Polynomial ℚ)) vectorFieldsLine :=
  symbolHom ℚ (Polynomial ℚ)

/-- The symbol map is not zero: `σ(0 + d/dx) = d/dx`, which sends `x` to `1`. -/
theorem symbolLine_derivative :
    (show Derivation ℚ (Polynomial ℚ) (Polynomial ℚ) from symbolLine.hom.hom
      (show (firstOrderLieStar ℚ (Polynomial ℚ)).carrier from (0, Polynomial.derivative')))
        Polynomial.X = 1 :=
  Polynomial.derivative_X

end RT.Witnesses.AlgebraicGeometry.SheafTheory.InfiniteType
