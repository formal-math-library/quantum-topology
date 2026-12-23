import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Sites.Whiskering

noncomputable section

open CategoryTheory MulOpposite

universe u v w w'

namespace AlgCat

variable (R : Type u) [CommRing R]

/-- The autoequivalence `B ↦ Bᵐᵒᵖ` of the category of `R`-algebras: the opposite algebra has the
same underlying `R`-module and the reversed multiplication; it is its own inverse.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 8, prose.
Catalogue: rt-not-opposite-algebra. -/
def opEquivalence : AlgCat.{w} R ≌ AlgCat.{w} R :=
  CategoryTheory.Equivalence.mk
    { obj := fun B => of R Bᵐᵒᵖ
      map := fun f => ofHom (AlgHom.op f.hom) }
    { obj := fun B => of R Bᵐᵒᵖ
      map := fun f => ofHom (AlgHom.op f.hom) }
    (NatIso.ofComponents (fun B : AlgCat.{w} R => (AlgEquiv.opOp R B).toAlgebraIso) fun _ => rfl)
    (NatIso.ofComponents (fun B : AlgCat.{w} R => (AlgEquiv.opOp R B).symm.toAlgebraIso)
      fun _ => rfl)

end AlgCat

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [CommRing R]

/-- The opposite sheaf of algebras `A°` of a sheaf `A` of `R`-algebras: the same underlying sheaf
of `R`-modules, with multiplication reversed on every module of sections.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 8, prose.
Catalogue: rt-not-opposite-algebra. -/
def algebraOp (A : Sheaf J (AlgCat.{w'} R)) : Sheaf J (AlgCat.{w'} R) :=
  (sheafCompose J (AlgCat.opEquivalence R).functor).obj A

end CategoryTheory.Sheaf

namespace WeylAlgebra

/-- The defining relations of the Weyl algebra on the free algebra on `X_i = inl i` and
`∂_i = inr i`: `X_i X_j = X_j X_i`, `∂_i ∂_j = ∂_j ∂_i`, `∂_i X_j = X_j ∂_i` for `i ≠ j`, and
`∂_i X_i = X_i ∂_i + 1`, the canonical commutation relations that present the Weyl algebra.
See more: frenkel-langlands-loop-groups p.145 -/
inductive Rel (R : Type u) [CommRing R] (ι : Type v) :
    FreeAlgebra R (ι ⊕ ι) → FreeAlgebra R (ι ⊕ ι) → Prop
  | XX (i j : ι) : Rel R ι (FreeAlgebra.ι R (.inl i) * FreeAlgebra.ι R (.inl j))
      (FreeAlgebra.ι R (.inl j) * FreeAlgebra.ι R (.inl i))
  | DD (i j : ι) : Rel R ι (FreeAlgebra.ι R (.inr i) * FreeAlgebra.ι R (.inr j))
      (FreeAlgebra.ι R (.inr j) * FreeAlgebra.ι R (.inr i))
  | DX (i j : ι) (h : i ≠ j) : Rel R ι (FreeAlgebra.ι R (.inr i) * FreeAlgebra.ι R (.inl j))
      (FreeAlgebra.ι R (.inl j) * FreeAlgebra.ι R (.inr i))
  | DXSelf (i : ι) : Rel R ι (FreeAlgebra.ι R (.inr i) * FreeAlgebra.ι R (.inl i))
      (FreeAlgebra.ι R (.inl i) * FreeAlgebra.ι R (.inr i) + 1)

end WeylAlgebra

variable (R : Type u) [CommRing R] (ι : Type v)

/-- The Weyl algebra `D(n) = R⟨X_i, ∂_i⟩ / ([X_i, X_j], [∂_i, ∂_j], [∂_i, X_j] - δ_{ij})`; over a
field of characteristic zero and for finite `ι` it is the ring of differential operators of affine
space `𝔸^ι`, and `D(n)` is `WeylAlgebra k (Fin n)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23, prose.
See more: frenkel-langlands-loop-groups p.145 -/
abbrev WeylAlgebra : Type (max u v) := RingQuot (WeylAlgebra.Rel R ι)

namespace WeylAlgebra

variable {R ι}

/-- The coordinate generator `X_i` of `D(n)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23, prose.
Catalogue: rt-con-principal-antiautomorphism-weyl-algebra. -/
def X (i : ι) : WeylAlgebra R ι :=
  (RingQuot.mkAlgHom R _ : _ →ₐ[R] WeylAlgebra R ι) (FreeAlgebra.ι R (.inl i))

/-- The derivation generator `∂_i` of `D(n)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23, prose.
Catalogue: rt-con-principal-antiautomorphism-weyl-algebra. -/
def D (i : ι) : WeylAlgebra R ι :=
  (RingQuot.mkAlgHom R _ : _ →ₐ[R] WeylAlgebra R ι) (FreeAlgebra.ι R (.inr i))

variable (R ι)

/-- The transpose `D(n) → D(n)°`, `X_i ↦ X_i`, `∂_i ↦ -∂_i`: the inverse of the principal
antiautomorphism, as an algebra map into the opposite algebra.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23, prose.
Catalogue: rt-con-principal-antiautomorphism-weyl-algebra. -/
def transposeHom : WeylAlgebra R ι →ₐ[R] (WeylAlgebra R ι)ᵐᵒᵖ :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim (fun i => op (X i)) fun i => op (-D i)), by
    have key {a b : FreeAlgebra R (ι ⊕ ι)} (h : Rel R ι a b) :
        RingQuot.mkAlgHom R (Rel R ι) a = RingQuot.mkAlgHom R (Rel R ι) b :=
      RingQuot.mkAlgHom_rel R h
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;> apply unop_injective <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        unop_mul, unop_op, unop_add, unop_one]
    · have hr : (X j * X i : WeylAlgebra R ι) = X i * X j := by
        simpa only [map_mul, X, D] using key (.XX j i)
      exact hr
    · have hr : (D j * D i : WeylAlgebra R ι) = D i * D j := by
        simpa only [map_mul, X, D] using key (.DD j i)
      exact (neg_mul_neg (D j) (D i)).trans
        (hr.trans (neg_mul_neg (D i) (D j)).symm)
    · have hr : (D i * X j : WeylAlgebra R ι) = X j * D i := by
        simpa only [map_mul, X, D] using key (.DX i j h)
      exact (mul_neg (X j) (D i)).trans
        ((congrArg Neg.neg hr.symm).trans (neg_mul (D i) (X j)).symm)
    · have hr : (D i * X i : WeylAlgebra R ι) = X i * D i + 1 := by
        simpa only [map_mul, map_add, map_one, X, D] using key (.DXSelf i)
      calc X i * -D i = -(X i * D i) := mul_neg (X i) (D i)
        _ = -(X i * D i + 1) + 1 := by abel
        _ = -(D i * X i) + 1 := congrArg (fun t => -t + 1) hr.symm
        _ = -D i * X i + 1 := congrArg (· + 1) (neg_mul (D i) (X i)).symm⟩

/-- The principal antiautomorphism `φ : D(n)° → D(n)`, the unique algebra isomorphism with
`φ(X_i) = X_i` and `φ(∂_i) = -∂_i` (the formal adjoint of differential operators).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23, prose.
Catalogue: rt-con-principal-antiautomorphism-weyl-algebra. -/
def principalAntiautomorphism : (WeylAlgebra R ι)ᵐᵒᵖ ≃ₐ[R] WeylAlgebra R ι :=
  have hX (i : ι) : transposeHom R ι (X i) = op (X i) := by
    simp only [transposeHom, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl]
  have hD (i : ι) : transposeHom R ι (D i) = op (-D i) := by
    simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr]
  have h : (AlgHom.opComm (transposeHom R ι)).comp (transposeHom R ι) = AlgHom.id R _ := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => ?_))
    rcases a with i | i
    · change unop (transposeHom R ι (unop (transposeHom R ι (X i)))) = X i
      rw [hX, unop_op, hX, unop_op]
    · change unop (transposeHom R ι (unop (transposeHom R ι (D i)))) = D i
      rw [hD, unop_op]
      calc unop (transposeHom R ι (-D i)) = unop (-transposeHom R ι (D i)) :=
            congrArg unop (map_neg (transposeHom R ι) (D i))
        _ = D i := by rw [hD]; exact neg_neg (D i)
  AlgEquiv.ofAlgHom (AlgHom.opComm (transposeHom R ι)) (transposeHom R ι) h
    (AlgHom.ext fun x => unop_injective (AlgHom.congr_fun h (unop x)))

/-- `φ` evaluated through the transpose: `φ(x) = (transposeHom (unop x)).unop`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23, prose.
Catalogue: rt-con-principal-antiautomorphism-weyl-algebra. -/
@[simp] theorem principalAntiautomorphism_apply (x : (WeylAlgebra R ι)ᵐᵒᵖ) :
    principalAntiautomorphism R ι x = unop (transposeHom R ι (unop x)) := rfl

/-- The inverse of `φ` is the transpose.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23, prose.
Catalogue: rt-con-principal-antiautomorphism-weyl-algebra. -/
@[simp] theorem principalAntiautomorphism_symm_apply (x : WeylAlgebra R ι) :
    (principalAntiautomorphism R ι).symm x = transposeHom R ι x := rfl

end WeylAlgebra
