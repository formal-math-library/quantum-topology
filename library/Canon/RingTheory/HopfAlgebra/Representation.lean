import Canon.Hopf.RepSemiring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps


universe u v

open CategoryTheory

namespace HopfAlgebra

structure FDRep (k : Type u) (U : Type v) [Field k] [Ring U] [Algebra k U] where
  carrier : Type u
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module k carrier]
  [instFinite : Module.Finite k carrier]
  ρ : U →ₐ[k] Module.End k carrier

namespace FDRep

attribute [instance] instAddCommGroup instModule instFinite

section Algebra
variable {k : Type u} {U : Type v} [Field k] [Ring U] [Algebra k U]

instance : CoeSort (FDRep k U) (Type u) := ⟨carrier⟩

@[ext]
structure Hom (X Y : FDRep k U) where
  toLinearMap : X →ₗ[k] Y
  comm (a : U) : toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ toLinearMap

instance : Category (FDRep k U) where
  Hom := Hom
  id (X : FDRep k U) := ⟨LinearMap.id, fun a => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩
  comp {X Y Z : FDRep k U} (f : Hom X Y) (g : Hom Y Z) :=
    ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun a => by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def prod (X Y : FDRep k U) : FDRep k U where
  carrier := X × Y
  ρ := (LinearMap.prodMapAlgHom k X Y).comp (X.ρ.prod Y.ρ)

def prodIso {X X' Y Y' : FDRep k U} (e : X ≅ X') (e' : Y ≅ Y') : X.prod Y ≅ X'.prod Y' :=
  let h {A B C D : FDRep k U} (f : A ⟶ B) (g : C ⟶ D) : A.prod C ⟶ B.prod D :=
    Hom.mk (f.toLinearMap.prodMap g.toLinearMap) fun a => LinearMap.ext fun x : A × C =>
      Prod.ext (LinearMap.congr_fun (f.comm a) x.1) (LinearMap.congr_fun (g.comm a) x.2)
  { hom := h e.hom e'.hom, inv := h e.inv e'.inv
    hom_inv_id := Hom.ext <| LinearMap.ext fun x : X × Y => Prod.ext
      (LinearMap.congr_fun (congrArg Hom.toLinearMap e.hom_inv_id) x.1)
      (LinearMap.congr_fun (congrArg Hom.toLinearMap e'.hom_inv_id) x.2)
    inv_hom_id := Hom.ext <| LinearMap.ext fun x : X' × Y' => Prod.ext
      (LinearMap.congr_fun (congrArg Hom.toLinearMap e.inv_hom_id) x.1)
      (LinearMap.congr_fun (congrArg Hom.toLinearMap e'.inv_hom_id) x.2) }

end Algebra

section Bialgebra
variable {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U]

noncomputable def trivial (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V] :
    FDRep k U where
  carrier := V
  ρ := (Algebra.ofId k (Module.End k V)).comp (Bialgebra.counitAlgHom k U)

noncomputable def tensor (X Y : FDRep k U) : FDRep k U where
  carrier := TensorProduct k X Y
  ρ := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    ((Algebra.TensorProduct.map X.ρ Y.ρ).comp (Bialgebra.comulAlgHom k U))

noncomputable def tensorHom {X X' Y Y' : FDRep k U} (f : X ⟶ X') (g : Y ⟶ Y') :
    X.tensor Y ⟶ X'.tensor Y' :=
  Hom.mk (TensorProduct.map f.toLinearMap g.toLinearMap) fun a => by
    have key (t : TensorProduct k U U) : TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map X.ρ Y.ρ t) =
        Module.endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map X'.ρ Y'.ρ t) ∘ₗ
          TensorProduct.map f.toLinearMap g.toLinearMap := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | tmul b c =>
        refine TensorProduct.ext' (R := k) fun (x : X) (y : Y) => ?_
        have hf := LinearMap.congr_fun (f.comm b) x
        have hg := LinearMap.congr_fun (g.comm c) y
        simp only [LinearMap.comp_apply] at hf hg
        simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
          LinearMap.coe_comp, Function.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
          TensorProduct.map_tmul, hf, hg]
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    exact key _

noncomputable def tensorIso {X X' Y Y' : FDRep k U} (e : X ≅ X') (e' : Y ≅ Y') :
    X.tensor Y ≅ X'.tensor Y' where
  hom := tensorHom e.hom e'.hom
  inv := tensorHom e.inv e'.inv
  hom_inv_id := Hom.ext <| (TensorProduct.map_comp _ _ _ _).symm.trans <| by
    have h : e.inv.toLinearMap ∘ₗ e.hom.toLinearMap = .id := congrArg Hom.toLinearMap e.hom_inv_id
    have h' : e'.inv.toLinearMap ∘ₗ e'.hom.toLinearMap = .id :=
      congrArg Hom.toLinearMap e'.hom_inv_id
    rw [h, h']; exact TensorProduct.map_id
  inv_hom_id := Hom.ext <| (TensorProduct.map_comp _ _ _ _).symm.trans <| by
    have h : e.hom.toLinearMap ∘ₗ e.inv.toLinearMap = .id := congrArg Hom.toLinearMap e.inv_hom_id
    have h' : e'.hom.toLinearMap ∘ₗ e'.inv.toLinearMap = .id :=
      congrArg Hom.toLinearMap e'.inv_hom_id
    rw [h, h']; exact TensorProduct.map_id

end Bialgebra

section Hopf
variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

noncomputable def dual (X : FDRep k U) : FDRep k U where
  carrier := Module.Dual k X
  ρ :=
    { toFun (a : U) := (X.ρ (antipode k a)).dualMap
      map_one' := LinearMap.ext fun φ : Module.Dual k X => LinearMap.ext fun x : X => by
        simp only [antipode_one, map_one, LinearMap.dualMap_apply, Module.End.one_apply]
      map_mul' (a b : U) := LinearMap.ext fun φ : Module.Dual k X =>
        LinearMap.ext fun x : X => by
        simp only [antipode_mul_antidistrib, map_mul, LinearMap.dualMap_apply,
          Module.End.mul_apply]
      map_zero' := LinearMap.ext fun φ : Module.Dual k X => LinearMap.ext fun x : X => by
        simp only [map_zero, LinearMap.dualMap_apply, LinearMap.zero_apply]
      map_add' (a b : U) := LinearMap.ext fun φ : Module.Dual k X =>
        LinearMap.ext fun x : X => by
        simp only [map_add, LinearMap.dualMap_apply, LinearMap.add_apply]
      commutes' (c : k) := LinearMap.ext fun φ : Module.Dual k X =>
        LinearMap.ext fun x : X => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, map_one,
          LinearMap.dualMap_apply, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul] }

end Hopf

end FDRep

/-- The class of a representation in the semiring `R(U)` of `Hopf.RepSemiring`: the class of the
same space with the same action. -/
def FDRep.classOf {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U] (X : FDRep k U) :
    Hopf.RepSemiring.Carrier k U :=
  Hopf.RepSemiring.mk ⟨X.carrier, X.ρ⟩

/-- Every class in `R(U)` is the class of a representation. -/
theorem FDRep.exists_classOf_eq {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U]
    (x : Hopf.RepSemiring.Carrier k U) : ∃ X : FDRep k U, X.classOf = x :=
  Hopf.RepSemiring.induction_on (p := fun x => ∃ X : FDRep k U, X.classOf = x) x
    fun M => ⟨⟨M.V, M.ρ⟩, rfl⟩

/-- Two representations have the same class exactly when they are isomorphic. -/
theorem FDRep.classOf_eq_classOf_iff {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U]
    {X Y : FDRep k U} : X.classOf = Y.classOf ↔ Nonempty (X ≅ Y) := by
  rw [FDRep.classOf, FDRep.classOf, Hopf.RepSemiring.mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ => ⟨⟨⟨e.hom.1, e.hom.2⟩, ⟨e.inv.1, e.inv.2⟩,
      Hom.ext (congrArg Subtype.val e.hom_inv_id), Hom.ext (congrArg Subtype.val e.inv_hom_id)⟩⟩,
    fun ⟨e⟩ => ⟨⟨⟨e.hom.toLinearMap, e.hom.comm⟩, ⟨e.inv.toLinearMap, e.inv.comm⟩,
      Subtype.ext (congrArg Hom.toLinearMap e.hom_inv_id),
      Subtype.ext (congrArg Hom.toLinearMap e.inv_hom_id)⟩⟩⟩

structure PivotalElement (k : Type u) (U : Type v) [Field k] [Ring U] [HopfAlgebra k U] where
  val : U
  isGroupLikeElem : IsGroupLikeElem k val
  antipode_antipode (x : U) : antipode k (antipode k x) = val * x * antipode k val

namespace FDRep

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

noncomputable def quantumTrace (g : PivotalElement k U) {X : FDRep k U} (f : X ⟶ X) : k :=
  LinearMap.trace k X (X.ρ g.val ∘ₗ f.toLinearMap)

end FDRep

end HopfAlgebra
