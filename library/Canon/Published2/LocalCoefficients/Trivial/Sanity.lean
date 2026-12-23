import Canon.Published2.LocalCoefficients.Trivial

/-!
# Tests for singular chains with coefficients in a constant system

The isomorphism with the ordinary singular chains sends a simplex with a coefficient to the multiple
of the simplex, and the boundary of an edge with a coefficient is its end minus its start, both with
the same coefficient.
-/

namespace Published2.LocalCoefficients.TrivialTests

universe u v w

open CategoryTheory Opposite Simplicial TensorProduct

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

open scoped Classical in
/-- The isomorphism sends a simplex `σ` with a coefficient `a` in any module to `σ ⊗ a`. -/
theorem constantEquiv_simplex (A : ModuleCat.{w} R) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : A) :
    constantEquiv A n (DFinsupp.single σ a) =
      Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) (1 : R) ⊗ₜ a :=
  constantEquiv_single A σ a

open scoped Classical in
/-- The isomorphism sends a simplex `σ` with the coefficient `r` to the chain `r σ`. -/
theorem trivialIso_hom_single {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    ((trivialIso R X).hom.f n).hom (DFinsupp.single σ r : Chain (constant X (ModuleCat.of R R)) n) =
      Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) r := by
  refine (congrArg (TensorProduct.rid R _) (constantEquiv_single (ModuleCat.of R R) σ r)).trans ?_
  refine (TensorProduct.rid_tmul _ r).trans ((Finsupp.smul_single _ _ _).trans ?_)
  rw [smul_eq_mul, mul_one]

open scoped Classical in
/-- The inverse sends the chain `r σ` to the simplex `σ` with the coefficient `r`. -/
theorem trivialIso_inv_single {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    ((trivialIso R X).inv.f n).hom
        (Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) r) =
      (DFinsupp.single σ r : Chain (constant X (ModuleCat.of R R)) n) := by
  rw [← trivialIso_hom_single]
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (trivialIso R X).hom_inv_id n) _

open scoped Classical in
/-- The boundary of an edge with the coefficient `a` is its end minus its start, both with the
coefficient `a`. -/
theorem constantEquiv_boundary_edge (A : ModuleCat.{w} R) (σ : C(stdSimplex ℝ (Fin 2), X)) (a : A) :
    constantEquiv A 0 (boundary (constant X A) 0 (DFinsupp.single σ a)) =
      (Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm
          (.const _ (σ (stdSimplex.vertex 1)))) (1 : R) -
        Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm
          (.const _ (σ (stdSimplex.vertex 0)))) (1 : R)) ⊗ₜ a := by
  have h : ∀ i j : Fin 2, i.succAbove 0 = j → .const (stdSimplex ℝ (Fin 1))
      (σ (stdSimplex.vertex j)) = σ.comp (simplexMap i.succAbove) := by
    rintro i _ rfl
    refine ContinuousMap.ext fun x : stdSimplex ℝ (Fin 1) => ?_
    have hx : x = stdSimplex.vertex 0 := Subsingleton.elim _ _
    rw [hx]
    exact congrArg σ (stdSimplex.map_vertex _ _).symm
  rw [h 0 1 rfl, h 1 0 rfl, constantEquiv_boundary, constantEquiv_single]
  exact congrArg (· ⊗ₜ[R] a) (SingularHomology.d_single_one R _)

end Published2.LocalCoefficients.TrivialTests
