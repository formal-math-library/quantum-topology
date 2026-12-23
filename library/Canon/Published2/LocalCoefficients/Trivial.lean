import Canon.Lemmas.Links2.SingularHomology.ChainBoundary
import Canon.Published2.LocalCoefficients.Chains
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Singular chains with coefficients in a constant system

In a constant system of local coefficients all fibres are the same module `A`, and no path acts. A
singular chain with coefficients in it is an ordinary singular chain with coefficients in `A`, and
the boundary is the ordinary one.

## Main definitions

* `Published2.LocalCoefficients.constantEquiv A n`: the isomorphism from the `n`-chains with
  coefficients in the constant system to `S_n(X; R) ⊗ A`.
* `Published2.LocalCoefficients.trivialIso R X`: the isomorphism of the chain complex of the
  constant system with fibre `R` with the singular chain complex `S_*(X; R)`.
-/

universe u v w

open CategoryTheory Opposite Simplicial TensorProduct

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

open scoped Classical in
/-- **Singular chains with constant coefficients** are ordinary singular chains: for an `R`-module
`A`, the linear isomorphism from the `n`-chains of `X` with coefficients in the constant system with
fibre `A` to `S_n(X; R) ⊗ A` that sends a singular simplex `σ` with the coefficient `a` to
`σ ⊗ a`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.112.
See more: Kwasik, Sun, Local Coefficients Revisited, arXiv:1801.01148
Convention: one degree at a time, and over any commutative ring `R`; a standard treatment has `R = ℤ`. -/
def constantEquiv (A : ModuleCat.{w} R) (n : ℕ) : Chain (constant X A) n ≃ₗ[R]
    ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n ⊗[R] A :=
  ((finsuppLequivDFinsupp R).symm : (Π₀ _ : C(stdSimplex ℝ (Fin (n + 1)), X), A) ≃ₗ[R] _) ≪≫ₗ
    Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm ≪≫ₗ
      (TensorProduct.finsuppScalarLeft R A _).symm

open scoped Classical in
/-- The value of the isomorphism at a simplex with a coefficient. -/
theorem constantEquiv_single (A : ModuleCat.{w} R) {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (a : A) : constantEquiv A n (DFinsupp.single σ a) =
      Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) (1 : R) ⊗ₜ a := by
  have h : (finsuppLequivDFinsupp R).symm (DFinsupp.single σ a :
      Π₀ _ : C(stdSimplex ℝ (Fin (n + 1)), X), A) = Finsupp.single σ a :=
    DFinsupp.toFinsupp_single σ a
  refine (congrArg (fun c => (TensorProduct.finsuppScalarLeft R A _).symm
    (Finsupp.domLCongr (R := R) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm c)) h).trans ?_
  rw [Finsupp.domLCongr_single]
  exact TensorProduct.finsuppScalarLeft_symm_apply_single _ _

private theorem transport_constant (A : ModuleCat.{w} R) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (p q : stdSimplex ℝ (Fin (n + 1))) :
    transport (constant X A) σ p q = LinearMap.id :=
  rfl

open scoped Classical in
private theorem along_constant (A : ModuleCat.{w} R) {m n : ℕ}
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))))
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : (constant X A).obj ⟨σ (stdSimplex.vertex 0)⟩) :
    along (constant X A) α (DFinsupp.single σ a) =
      DFinsupp.single (σ.comp α) (show A from a) := by
  rw [along_single, transport_constant]
  rfl

/-- The isomorphism from chains with constant coefficients to ordinary chains respects the
boundaries. -/
theorem constantEquiv_boundary (A : ModuleCat.{w} R) (n : ℕ) (c : Chain (constant X A) (n + 1)) :
    constantEquiv A n (boundary (constant X A) n c) =
      (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom.rTensor A
        (constantEquiv A (n + 1) c) := by
  classical
  let S := (TopCat.singularChainComplexOver R).obj (TopCat.of X)
  refine LinearMap.congr_fun (f := (constantEquiv A n).toLinearMap ∘ₗ boundary (constant X A) n)
    (g := (S.d (n + 1) n).hom.rTensor A ∘ₗ (constantEquiv A (n + 1)).toLinearMap)
    (DFinsupp.lhom_ext fun σ (a : A) => ?_) c
  change constantEquiv A n (boundary (constant X A) n (DFinsupp.single σ a)) =
    (S.d (n + 1) n).hom.rTensor A (constantEquiv A (n + 1) (DFinsupp.single σ a))
  rw [constantEquiv_single]
  refine Eq.trans ?_ (congrArg ((TensorProduct.mk R (S.X n) A).flip a)
    (SingularHomology.d_single R _ 1)).symm
  refine Eq.trans ?_ (map_sum _ _ _).symm
  rw [boundary, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : constantEquiv A n (along (constant X A) (simplexMap i.succAbove)
      (DFinsupp.single σ a)) = Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm
        (σ.comp (simplexMap i.succAbove))) (1 : R) ⊗ₜ a :=
    (congrArg (constantEquiv A n) (along_constant A _ σ a)).trans (constantEquiv_single A _ a)
  have e : ∀ s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
      (Finsupp.single s ((-1 : R) ^ (i : ℕ) * 1) : S.X n) =
        (-1 : ℤ) ^ (i : ℕ) • (Finsupp.single s (1 : R) : S.X n) := fun s => by
    refine Eq.trans ?_ (Finsupp.smul_single _ _ _).symm
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [LinearMap.smul_apply, map_zsmul, h]
  exact (map_zsmul ((TensorProduct.mk R (S.X n) A).flip a) _ _).symm.trans
    (congrArg ((TensorProduct.mk R (S.X n) A).flip a) (e _).symm)

variable (R X) in
/-- **Singular chains with coefficients in the trivial system** `R` are ordinary singular chains:
the isomorphism from the chain complex of `X` with coefficients in the constant system with fibre
`R` to the singular chain complex `S_*(X; R)` that sends a singular simplex `σ` with the coefficient
`r` to `r σ`. For `R = ℤ` it identifies the chains with coefficients in the trivial system of
integers with the integral singular chains.

See more: fnop-foundations-four-manifolds p.140
Convention: coefficients in a commutative ring `R`, the integers being the case of the source. -/
def trivialIso : chainComplex (constant X (ModuleCat.of R R)) ≅
    (TopCat.singularChainComplexOver R).obj (TopCat.of X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (constantEquiv (ModuleCat.of R R) n ≪≫ₗ TensorProduct.rid R _).toModuleIso) <| by
      rintro _ n rfl
      let L : LocalSystem.{u, v, v} R X := constant X (ModuleCat.of R R)
      let S := (TopCat.singularChainComplexOver R).obj (TopCat.of X)
      have hd : (chainComplex L).d (n + 1) n = ModuleCat.ofHom (boundary L n) :=
        ChainComplex.of_d (fun n => ModuleCat.of R (Chain L n))
          (fun n => ModuleCat.ofHom (boundary L n)) n
      have hr : (S.d (n + 1) n).hom ∘ₗ (TensorProduct.rid R (S.X (n + 1))).toLinearMap =
          (TensorProduct.rid R (S.X n)).toLinearMap ∘ₗ (S.d (n + 1) n).hom.rTensor R :=
        TensorProduct.ext' fun x r => by simp
      refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      rw [hd]
      exact (LinearMap.congr_fun hr (constantEquiv _ _ c)).trans
        (congrArg (TensorProduct.rid R (S.X n)) (constantEquiv_boundary _ n c).symm)

end Published2.LocalCoefficients
