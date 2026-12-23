/-
Tests of the p-DG bimodules.
-/
import Canon.Lemmas.Links3.PDG.BimoduleExamples
import Canon.Lemmas.Links3.PDG.BimoduleOp
import Canon.Lemmas.PDG.Fixture
import Canon.Published3.PDG.Bimodule

/-!
# Tests of the p-DG bimodules

* A p-DG algebra `A` is a bimodule over `A` and `B` along a morphism `B → A`.
* The polynomials with `∂ X = X²` on the left and those with `∂ X = 0` on the right do not act on a
  bimodule by multiplication.
* Elements of non-zero degree fix no homogeneous vector other than zero.
* Bimodules are the same as modules over `A ⊗ Bᵒᵖ`.
-/

noncomputable section

open MulOpposite TensorProduct MvPolynomial

namespace Published3.PDG.BimoduleSanity

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ}

/-- Example. The algebra `A` is a bimodule over `A` and `B` along a unital morphism `φ : B → A`,
with the right action `x b = x φ(b)`. -/
theorem exists_along (φ : AlgHom B A) (h : φ.toNonUnitalAlgHom 1 = 1) :
    ∃ (X : Bimodule A B) (e : X.carrier ≃ₗ[A.carrier] A.carrier),
      (∀ i x, x ∈ X.grading i ↔ e x ∈ A.grading i) ∧ (∀ x, e (X.d x) = A.d (e x)) ∧
        ∀ (x : X.carrier) (b : B.carrier), e (op b • x) = e x * φ.toNonUnitalAlgHom b :=
  ⟨Bimodule.along φ h, LinearEquiv.refl A.carrier A.carrier, fun _ _ => Iff.rfl, fun _ => rfl,
    fun _ _ => rfl⟩

/-- The polynomials in `X` with `∂ X = X²`. -/
def poly (k : Type) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] : Alg k p 2 where
  carrier := MvPolynomial (Fin 1) k
  grading := Fixture.polyGrading k
  d := Fixture.polyDif k
  isPDGAlgebra := Fixture.isPDGAlgebra_polyDif k p

/-- The polynomials in `X` with `∂ X = 0`. -/
def polyZero (k : Type) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] : Alg k p 2 where
  carrier := MvPolynomial (Fin 1) k
  grading := Fixture.polyGrading k
  d := 0
  isPDGAlgebra :=
    { graded := (Fixture.isPDGAlgebra_polyDif k p).graded
      isInternal := (Fixture.isPDGAlgebra_polyDif k p).isInternal
      leibniz := fun a b => by simp
      map_mem := fun _ _ _ => zero_mem _
      pow_eq_zero := zero_pow (Fact.out : p.Prime).ne_zero }

/-- The polynomials with `∂ X = X²` on the left and `∂ X = 0` on the right are no bimodule: the
right action breaks the Leibniz rule. -/
theorem not_exists_polyZero (k : Type) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ¬ ∃ (X : Bimodule (poly k p) (polyZero k p)) (e : X.carrier ≃ₗ[k] MvPolynomial (Fin 1) k),
      (∀ x, e (X.d x) = Fixture.polyDif k (e x)) ∧
        ∀ (x : X.carrier) (b : MvPolynomial (Fin 1) k),
          e (op (show (polyZero k p).carrier from b) • x) = e x * b := by
  rintro ⟨X, e, hd, hb⟩
  have : Nontrivial k := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  let b : (polyZero k p).carrier := (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)
  have h := congrArg e (X.leibniz_op (e.symm 1) b)
  rw [show op ((polyZero k p).d b) = 0 from rfl, zero_smul, add_zero, hd, hb _ (MvPolynomial.X 0),
    hb _ (MvPolynomial.X 0), hd, e.apply_symm_apply, one_mul] at h
  have h₁ : Fixture.polyDif k 1 = 0 := by simp [Fixture.polyDif]
  have h₂ : Fixture.polyDif k (MvPolynomial.X 0) = MvPolynomial.X 0 ^ 2 := by simp [Fixture.polyDif]
  rw [h₁, h₂, zero_mul] at h
  rw [X_pow_eq_monomial, monomial_eq_zero] at h
  exact one_ne_zero h

/-- An element of non-zero degree of `B` fixes no homogeneous vector other than zero. -/
theorem eq_zero_of_op_smul_eq (X : Bimodule A B) {i j : ℤ} {x : X.carrier} {b : B.carrier}
    (hx : x ∈ X.grading i) (hb : b ∈ B.grading j) (hj : j ≠ 0) (h : op b • x = x) : x = 0 := by
  have h' := X.op_smul_mem hx hb
  rw [h] at h'
  exact Submodule.disjoint_def.1 (X.isInternal.submodule_iSupIndep.pairwiseDisjoint
    (show i ≠ i + j by omega)) x hx h'

/-- The element `a ⊗ b` of `A ⊗ Bᵒᵖ`. -/
def tmulOp [Fact p.Prime] [CharP k p] (a : A.carrier) (b : B.carrier) :
    (Alg.tensor A (opAlg B)).carrier :=
  (a ⊗ₜ[k] op b : A.carrier ⊗[k] B.carrierᵐᵒᵖ)

/-- A bimodule is a module over `A ⊗ Bᵒᵖ` with `(a ⊗ b) x = a x b`. -/
theorem toTensorOp_smul [Fact p.Prime] [CharP k p] (X : Bimodule A B) (a : A.carrier)
    (b : B.carrier) (x : X.toTensorOp.carrier) :
    tmulOp a b • x = (show X.toTensorOp.carrier from a • op b • (show X.carrier from x)) :=
  rfl

/-- A module over `A ⊗ Bᵒᵖ` is a bimodule with `a x b = (a ⊗ b) x`. -/
theorem ofTensorOp_smul [Fact p.Prime] [CharP k p] (Y : Mod (Alg.tensor A (opAlg B)))
    (a : A.carrier) (b : B.carrier) (y : (Bimodule.ofTensorOp Y).carrier) :
    a • op b • y = (show (Bimodule.ofTensorOp Y).carrier from
      tmulOp a b • (show Y.carrier from y)) := by
  refine (smul_smul (tmulOp a 1) (tmulOp 1 b) (show Y.carrier from y)).trans
    (congrArg (· • (show Y.carrier from y)) ?_)
  refine (Algebra.TensorProduct.tmul_mul_tmul a 1 (1 : B.carrierᵐᵒᵖ) (op b)).trans ?_
  rw [mul_one, one_mul]
  rfl

end Published3.PDG.BimoduleSanity

end
