import Canon.StandardForms.AnySize.Algebras.Proofs.Family
import Canon.StandardForms.AnySize.Algebras.Proofs.SeparableStrings
import Canon.StandardForms.AnySize.Algebras.Proofs.Vertex

/-!
# Underlying vectors in the algebras of a family without steps

Sets of labels that are equal give algebras with the same vectors, and on vectors the product is
associative and the unit at the empty set is neutral.  So products in the algebras of a family can
be compared through vectors, whatever the presentation of the sets of labels.

## Main definitions and results

* `StandardForms.AnySize.Algebras.Family.vec`, `Family.labEquiv`, `Family.pairEquiv`
* `StandardForms.AnySize.Algebras.Family.vec_mul_assoc`, `vec_one_mul`, `vec_mul_one`
-/

universe u

open CategoryTheory Morita
open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

open Labels

variable {k : Type u} [Field k] {m : ℕ}

namespace Family

variable (F : Family k m 0)

/-- The algebra of a family without steps at a set of labels. -/
abbrev algAt (S : Labels m) : Alg2.{u} k := (F.chain S).vertexAlg 0

/-- The product along a partition, on the algebras. -/
abbrev algMul {S T U : Labels m} (h : IsPartition S T U) (x : (F.algAt S).carrier)
    (y : (F.algAt T).carrier) : (F.algAt U).carrier :=
  F.mul h (le_refl (0 : Fin (0 + 1))) x y

/-- An element of one of the algebras, together with the space in which it lies. -/
def vec {S : Labels m} (x : (F.algAt S).carrier) : Σ V : ModuleCat.{u} k, V :=
  ⟨(F.chain S).car 0 0 le_rfl, x⟩

variable {F}

variable (F) in
/-- The algebras at equal sets of labels. -/
def labEquiv {S T : Labels m} (h : S = T) : (F.algAt S).carrier ≃ₐ[k] (F.algAt T).carrier :=
  h ▸ AlgEquiv.refl

/-- The identification at equal sets of labels keeps the vectors. -/
@[simp]
theorem vec_labEquiv {S T : Labels m} (h : S = T) (x : (F.algAt S).carrier) :
    F.vec (F.labEquiv h x) = F.vec x := by
  subst h
  rfl

/-- A union is determined by its two parts. -/
theorem union_unique {S T U U' : Labels m} (h : IsPartition S T U) (h' : IsPartition S T U') :
    U = U' :=
  Labels.ext fun i => (h.2 i).trans (h'.2 i).symm

/-- The product is associative on vectors. -/
theorem vec_mul_assoc {S T R ST TR U U' : Labels m} (hST : IsPartition S T ST)
    (hTR : IsPartition T R TR) (h₁ : IsPartition ST R U) (h₂ : IsPartition S TR U')
    (x : (F.algAt S).carrier) (y : (F.algAt T).carrier) (z : (F.algAt R).carrier) :
    F.vec (F.algMul h₁ (F.algMul hST x y) z) = F.vec (F.algMul h₂ x (F.algMul hTR y z)) := by
  obtain rfl : U = U' := Labels.ext fun i => by
    rw [h₁.2, h₂.2, hST.2, hTR.2, or_assoc]
  exact congrArg F.vec (F.mul_assoc hST hTR h₁ h₂ _ x y z)

/-- The unit of the algebra at the empty set is neutral on vectors. -/
theorem vec_one_mul {S T U : Labels m} (h : IsPartition S T U) (hS : S = empty m)
    (y : (F.algAt T).carrier) : F.vec (F.algMul h 1 y) = F.vec y := by
  subst hS
  obtain rfl : U = T := union_unique h (isPartition_empty T).symm
  have e : F.algMul h 1 y = y := by
    refine (F.mul_comm h (le_refl (0 : Fin (0 + 1))) _ _).trans ?_
    refine Eq.trans (congrArg (F.mul h.symm (le_refl (0 : Fin (0 + 1))) y) ?_) (F.mul_gen _ y)
    exact (F.gen_self 0).symm
  exact congrArg F.vec e

/-- The unit of the algebra at the empty set is neutral on the right, on vectors. -/
theorem vec_mul_one {S T U : Labels m} (h : IsPartition S T U) (hT : T = empty m)
    (x : (F.algAt S).carrier) : F.vec (F.algMul h x 1) = F.vec x := by
  refine Eq.trans (congrArg F.vec ?_) (vec_one_mul h.symm hT x)
  exact F.mul_comm h _ _ _

variable (F) in
/-- The algebra at a union from identifications of the algebras of the parts. -/
def pairEquiv {S T U : Labels m} (h : IsPartition S T U) {P Q : Type u} [Ring P] [Algebra k P]
    [Ring Q] [Algebra k Q] (eS : P ≃ₐ[k] (F.algAt S).carrier) (eT : Q ≃ₐ[k] (F.algAt T).carrier) :
    P ⊗[k] Q ≃ₐ[k] (F.algAt U).carrier :=
  (Algebra.TensorProduct.congr eS eT).trans (F.mulVertexEquiv h 0)

/-- The identification of a union on pure tensors is the product. -/
theorem pairEquiv_tmul {S T U : Labels m} (h : IsPartition S T U) {P Q : Type u} [Ring P]
    [Algebra k P] [Ring Q] [Algebra k Q] (eS : P ≃ₐ[k] (F.algAt S).carrier)
    (eT : Q ≃ₐ[k] (F.algAt T).carrier) (p : P) (q : Q) :
    F.pairEquiv h eS eT (p ⊗ₜ[k] q) = F.algMul h (eS p) (eT q) := by
  simp [pairEquiv, mulVertexEquiv]
  rfl

end Family

end StandardForms.AnySize.Algebras
