import Canon.StandardForms.AnySize.Algebras.Proofs.LabelInduction
import Canon.StandardForms.AnySize.Algebras.Proofs.Subcategory
import Canon.StandardForms.AnySize.Algebras.Proofs.Vertex
import Canon.Lemmas.Algebra.SemisimpleTensorPerfect
import Canon.Lemmas.Frobenius.GroundRing
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Strings of finite-dimensional bimodules over separable algebras

A chain is finite separable when all its carriers are finite-dimensional and all the algebras at
its vertices are separable.  This passes along restrictions and isomorphisms, to the composite of
two steps and from the singletons to all sets of labels, so it cuts a full subobject out of the
families of chains.

## Main results

* `StandardForms.AnySize.Algebras.Chain.IsFiniteSeparable`: the property.
* `StandardForms.AnySize.Algebras.Family.isFiniteSeparable_of_singles`
* `StandardForms.AnySize.Algebras.isStringClosed_finiteSeparableString`
* `StandardForms.AnySize.Algebras.subProp_finiteSeparableString_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

/-- Separability passes along isomorphisms of algebras. -/
theorem isSeparableAlgebra_of_algEquiv {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : A ≃ₐ[k] B) (h : Frobenius.IsSeparableAlgebra k A) :
    Frobenius.IsSeparableAlgebra k B := by
  obtain ⟨e, he, h1⟩ := h
  refine ⟨Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom e, fun b => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := φ.surjective b
    simpa using congrArg (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom) (he a)
  · have key : ∀ t : A ⊗[k] A, LinearMap.mul' k B
        (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom t) = φ (LinearMap.mul' k A t) :=
      fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp
        | add u v hu hv => simp only [map_add, hu, hv]
    rw [key, h1, map_one]

namespace Chain

variable {p q : ℕ}

/-- All carriers are finite-dimensional and all algebras at the vertices are separable. -/
def IsFiniteSeparable (C : Chain k p) : Prop :=
  (∀ {i j : Fin (p + 1)} (h : i ≤ j), Module.Finite k (C.car i j h)) ∧
    ∀ i, Frobenius.IsSeparableAlgebra k (C.vertexAlg i).carrier

/-- The property passes to restrictions. -/
theorem IsFiniteSeparable.restrict {C : Chain k p} (h : C.IsFiniteSeparable)
    (θ : Fin (q + 1) →o Fin (p + 1)) : ((Chain.restrict θ).obj C).IsFiniteSeparable :=
  ⟨fun hij => h.1 (θ.monotone hij), fun i => h.2 (θ i)⟩

/-- The property passes along isomorphisms. -/
theorem IsFiniteSeparable.of_iso {C D : Chain k p} (e : C ≅ D) (h : C.IsFiniteSeparable) :
    D.IsFiniteSeparable :=
  ⟨fun {i j} hij => by
    have := h.1 hij
    refine Module.Finite.of_surjective (Hom.app e.hom hij) fun y => ⟨Hom.app e.inv hij y, ?_⟩
    exact congrArg (fun f => Hom.app f hij y) e.inv_hom_id,
    fun i => isSeparableAlgebra_of_algEquiv (Hom.vertexEquiv e.hom i) (h.2 i)⟩

/-- The long carrier of two finite steps is finite-dimensional. -/
theorem finite_car_trans (C : Chain k p) {i j l : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    [Module.Finite k (C.car i j hij)] [Module.Finite k (C.car j l hjl)] :
    Module.Finite k (C.car i l (hij.trans hjl)) := by
  refine Module.Finite.of_surjective (TensorProduct.lift (C.comp hij hjl)) fun z => ?_
  induction z using (C.balanced hij hjl).induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x y => exact ⟨x ⊗ₜ y, TensorProduct.lift.tmul x y⟩
  | add u v hu hv =>
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact ⟨a + b, map_add _ a b⟩

end Chain

namespace Family

variable {m p : ℕ} (F : Family k m p)

/-- The algebra of the empty set of labels is the field. -/
def emptyVertexEquiv (i : Fin (p + 1)) :
    k ≃ₐ[k] ((F.chain (Labels.empty m)).vertexAlg i).carrier :=
  AlgEquiv.ofBijective (Algebra.ofId k _) (by
    refine (congrArg Function.Bijective (funext fun c => ?_)).mpr (F.gen_bijective (le_refl i))
    exact (Algebra.algebraMap_eq_smul_one c).trans (congrArg (c • ·) (F.gen_self i).symm))

/-- The algebra of a union is the tensor product of the two algebras. -/
def mulVertexEquiv {S T U : Labels m} (h : Labels.IsPartition S T U) (i : Fin (p + 1)) :
    ((F.chain S).vertexAlg i).carrier ⊗[k] ((F.chain T).vertexAlg i).carrier ≃ₐ[k]
      ((F.chain U).vertexAlg i).carrier :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (LinearEquiv.ofBijective (TensorProduct.lift (F.mul h (le_refl i))) (F.bijective h (le_refl i)))
    (fun a₁ a₂ b₁ b₂ => (F.interchange h le_rfl le_rfl a₁ b₁ a₂ b₂).symm)
    (F.mul_one h i)

/-- A family with finite separable singletons has only finite separable chains. -/
theorem isFiniteSeparable_of_singles
    (h : ∀ β : Fin m, (F.chain (Labels.single β)).IsFiniteSeparable) (S : Labels m) :
    (F.chain S).IsFiniteSeparable := by
  suffices H : ∀ n, n ≤ m → ∀ S : Labels m, S.Below n → (F.chain S).IsFiniteSeparable from
    H m le_rfl S S.below_self
  intro n
  induction n with
  | zero =>
    intro _ S hS
    rw [Labels.eq_empty_of_below_zero hS]
    exact ⟨fun {i j} hij => Module.Finite.equiv (LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton k _ (F.gen hij)) (F.gen_bijective hij)),
      fun i => isSeparableAlgebra_of_algEquiv (F.emptyVertexEquiv i)
        (Frobenius.isSeparableAlgebra_groundRing k)⟩
  | succ n ih =>
    intro hn S hS
    by_cases hm : S.1 (⟨n, hn⟩ : Fin m).succ
    · have h₁ := h ⟨n, hn⟩
      have h₂ := ih (Nat.le_of_succ_le hn) _ (hS.erase (hn := hn))
      refine ⟨fun {i j} hij => ?_, fun i => isSeparableAlgebra_of_algEquiv
        (F.mulVertexEquiv (Labels.isPartition_erase hm) i) ((h₁.2 i).tensorProduct (h₂.2 i))⟩
      have := h₁.1 hij
      have := h₂.1 hij
      exact Module.Finite.equiv (LinearEquiv.ofBijective _
        (F.bijective (Labels.isPartition_erase hm) hij))
    · exact ih (Nat.le_of_succ_le hn) S (hS.of_not_mem hm)

end Family

variable (k) in
/-- The strings of length one at `⟨1⟩` with finite-dimensional carriers and separable algebras. -/
def finiteSeparableString :
    ObjectProperty (((familyFunctor k).obj (1 : ℕ)).obj (op ⦋1⦌)) :=
  fun x => ∀ S, (Family.chain x S).IsFiniteSeparable

/-- The finite separable strings are closed. -/
theorem isStringClosed_finiteSeparableString :
    IsStringClosed (familyFunctor k) (finiteSeparableString k) where
  of_iso {_ _} e h S :=
    (h S).of_iso ⟨Family.Hom.app e.hom S, Family.Hom.app e.inv S,
      congrArg (fun f => Family.Hom.app f S) e.hom_inv_id,
      congrArg (fun f => Family.Hom.app f S) e.inv_hom_id⟩
  comp z h₀₁ h₁₂ S := by
    have h := h₀₁ S
    have h' := h₁₂ S
    have a : Module.Finite k ((Family.chain z S).car 0 1 (by decide)) :=
      h.1 (i := 0) (j := 1) (by decide)
    have b : Module.Finite k ((Family.chain z S).car 1 2 (by decide)) :=
      h'.1 (i := 0) (j := 1) (by decide)
    have c : Module.Finite k ((Family.chain z S).car 0 2 (by decide)) :=
      Chain.finite_car_trans (Family.chain z S) (j := 1) _ _
    refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
    · match i, j, hij with
      | 0, 0, _ => exact h.1 (i := 0) le_rfl
      | 0, 1, _ => exact c
      | 1, 1, _ => exact h'.1 (i := 1) le_rfl
      | 1, 0, hij => exact absurd hij (by decide)
    · match i with
      | 0 => exact h.2 0
      | 1 => exact h'.2 1
  labels m x hx g S :=
    (Family.isFiniteSeparable_of_singles x (fun β => by
      have h := hx β (Labels.single 0)
      exact Labels.preimage_segalMorphism β ▸ h)
      (Labels.preimage g.hom.toFun g.hom.map_point S)).restrict _

/-- An object of the subobject on finite separable strings is one all of whose chains are finite
separable. -/
theorem subProp_finiteSeparableString_iff {m p : ℕ}
    (x : ((familyFunctor k).obj m).obj (op ⦋p⦌)) :
    subProp (familyFunctor k) (finiteSeparableString k) m (op ⦋p⦌) x ↔
      ∀ S, (Family.chain x S).IsFiniteSeparable := by
  refine ⟨fun h => Family.isFiniteSeparable_of_singles x fun β => ?_,
    fun h g e S => ((h _).restrict OrderHom.id).restrict e.toOrderHom⟩
  have key : ∀ (i j : Fin (p + 1)) (hij : i ≤ j),
      ((Chain.restrict (SimplexCategory.mkOfLe i j hij).toOrderHom).obj
        (Family.chain x (Labels.single β))).IsFiniteSeparable := fun i j hij => by
    have h' := h (SegalGamma.segalMorphism m β) (SimplexCategory.mkOfLe i j hij) (Labels.single 0)
    exact Labels.preimage_segalMorphism β ▸ h'
  exact ⟨fun {i j} hij => (key i j hij).1 (i := 0) (j := 1) (by decide),
    fun i => (key i i le_rfl).2 0⟩

end StandardForms.AnySize.Algebras
