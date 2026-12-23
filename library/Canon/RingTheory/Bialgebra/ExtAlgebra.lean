import Canon.Algebra.Homology.ExtAlgebra
import Canon.Hopf.Representation
import Canon.RingTheory.Bialgebra.TrivialModule
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# The cohomology algebra of a bialgebra and its action on self-extensions

For a bialgebra `H` over a field `k` the tensor product over `k` with a fixed module `M` is an
exact functor on `H`-modules that sends the trivial module to `M`.  It induces a homomorphism of
the cohomology algebra `H^•(H, k) = Ext^•_H(k, k)` to `Ext^•_H(M, M)`.

## Main definitions

* `Bialgebra.CohomologyAlgebra k H`: the algebra `Ext^•_H(k, k)`.
* `Bialgebra.extAction k H M`: the homomorphism `Ext^•_H(k, k) → Ext^•_H(M, M)`, `a ↦ a ⊗ id_M`.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits
open Coalgebra (counit comul)
open scoped TensorProduct ModuleCat

namespace Bialgebra

variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]

/-- The cohomology algebra `H^•(H, k) = Ext^•_H(k, k)` of a bialgebra `H` over a field `k`: the
Yoneda algebra of the trivial module in the category of all left `H`-modules, a ring under the
Yoneda product.

See more: mpsw-cohomology-finite-dimensional p.2
See more: standard textbooks
Convention: `Ext` is taken among left `H`-modules of any dimension; the product is composition of classes, `f * g` being `g` followed by `f`. -/
abbrev CohomologyAlgebra : RingCat.{u} :=
  ExtAlgebra (trivialModule k H)

variable {k H}

/-- The action of `H` on an `H`-module, as a representation over `k`. -/
abbrev moduleRep (M : ModuleCat.{u} H) : H →ₐ[k] Module.End k M :=
  Algebra.lsmul k k M

variable (k) in
/-- The carrier `N ⊗[k] M` of the tensor product of two `H`-modules. -/
def TensorCarrier (N M : ModuleCat.{u} H) : Type u :=
  N ⊗[k] M

instance (N M : ModuleCat.{u} H) : AddCommGroup (TensorCarrier k N M) :=
  inferInstanceAs (AddCommGroup (N ⊗[k] M))

/-- `H` acts on `N ⊗ M` through the comultiplication. -/
instance moduleTensorCarrier (N M : ModuleCat.{u} H) : Module H (TensorCarrier k N M) :=
  Module.compHom (N ⊗[k] M) (Hopf.tensorRep (moduleRep (k := k) N) (moduleRep M)).toRingHom

variable (k) in
/-- The `H`-module `N ⊗ M`. -/
def tensorObj (N M : ModuleCat.{u} H) : ModuleCat.{u} H :=
  ModuleCat.of H (TensorCarrier k N M)

/-- The underlying linear map of `f ⊗ id_M`. -/
abbrev rTensorHom {N N' : ModuleCat.{u} H} (f : N ⟶ N') (M : ModuleCat.{u} H) :
    N ⊗[k] M →ₗ[k] N' ⊗[k] M :=
  (f.hom.restrictScalars k).rTensor M

/-- `f ⊗ id_M` commutes with the diagonal action. -/
theorem rTensorHom_tensorRep {N N' : ModuleCat.{u} H} (f : N ⟶ N') (M : ModuleCat.{u} H) (a : H) :
    rTensorHom (k := k) f M ∘ₗ Hopf.tensorRep (moduleRep N) (moduleRep M) a =
      Hopf.tensorRep (moduleRep N') (moduleRep M) a ∘ₗ rTensorHom f M := by
  have key : ∀ t : H ⊗[k] H, rTensorHom (k := k) f M ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := N) (N := M)
          (Algebra.TensorProduct.map (moduleRep N) (moduleRep M) t) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := N') (N := M)
          (Algebra.TensorProduct.map (moduleRep N') (moduleRep M) t) ∘ₗ rTensorHom f M := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      refine TensorProduct.ext' fun n m => ?_
      simp [rTensorHom, moduleRep, Module.endTensorEndAlgHom_apply]
    | add t t' h h' => simp [LinearMap.comp_add, LinearMap.add_comp, h, h']
  exact key _

/-- The map `f ⊗ id_M` of `H`-modules. -/
def tensorMap {N N' : ModuleCat.{u} H} (f : N ⟶ N') (M : ModuleCat.{u} H) :
    tensorObj k N M ⟶ tensorObj k N' M :=
  ModuleCat.ofHom (X := TensorCarrier k N M) (Y := TensorCarrier k N' M)
    { toFun := rTensorHom (k := k) f M
      map_add' := map_add (rTensorHom (k := k) f M)
      map_smul' := fun a x => LinearMap.congr_fun (rTensorHom_tensorRep (k := k) f M a) x }

variable (k) in
/-- The functor `N ↦ N ⊗ M` on `H`-modules. -/
def tensorRightFunctor (M : ModuleCat.{u} H) : ModuleCat.{u} H ⥤ ModuleCat.{u} H where
  obj N := tensorObj k N M
  map f := tensorMap f M
  map_id N := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (LinearMap.rTensor_id (R := k) M N) x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (LinearMap.rTensor_comp M (g.hom.restrictScalars k)
      (f.hom.restrictScalars k)) x)

instance (M : ModuleCat.{u} H) : (tensorRightFunctor k M).Additive where
  map_add {_ _} f g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (LinearMap.rTensor_add M (f.hom.restrictScalars k)
      (g.hom.restrictScalars k)) x)

/-- The scalars `k` act on `N ⊗ M` through `H` by scalar multiplication. -/
theorem tensorRep_algebraMap (N M : ModuleCat.{u} H) (r : k) :
    Hopf.tensorRep (moduleRep (k := k) N) (moduleRep M) (algebraMap k H r) =
      r • LinearMap.id := by
  rw [AlgHom.commutes]
  rfl

instance (M : ModuleCat.{u} H) : (tensorRightFunctor k M).Linear k where
  map_smul {N N'} f r := ModuleCat.hom_ext (LinearMap.ext fun x => by
    show rTensorHom (r • f) M x =
      Hopf.tensorRep (moduleRep N') (moduleRep M) (algebraMap k H r) (rTensorHom f M x)
    rw [tensorRep_algebraMap]
    exact LinearMap.congr_fun (LinearMap.rTensor_smul M r (f.hom.restrictScalars k)) x)

/-- Tensoring with a module over a field sends short exact sequences to short exact sequences. -/
theorem shortExact_map_tensorRightFunctor (M : ModuleCat.{u} H)
    {S : ShortComplex (ModuleCat.{u} H)} (hS : S.ShortExact) :
    (S.map (tensorRightFunctor k M)).ShortExact := by
  have hex : Function.Exact (S.f.hom.restrictScalars k) (S.g.hom.restrictScalars k) := fun y =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact y
  have hsurj : Function.Surjective (S.g.hom.restrictScalars k) :=
    (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
  have hinj : Function.Injective (S.f.hom.restrictScalars k) :=
    (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y =>
      rTensor_exact M hex hsurj y
  · exact (ModuleCat.mono_iff_injective _).2
      (Module.Flat.rTensor_preserves_injective_linearMap (M := M) _ hinj)
  · exact (ModuleCat.epi_iff_surjective _).2 (LinearMap.rTensor_surjective M hsurj)

/-- Tensoring with a module over a field is exact. -/
theorem preserves_tensorRightFunctor (M : ModuleCat.{u} H) :
    PreservesFiniteLimits (tensorRightFunctor k M) ∧
      PreservesFiniteColimits (tensorRightFunctor k M) :=
  ((tensorRightFunctor k M).exact_tfae.out 0 3).1 fun _ hS =>
    shortExact_map_tensorRightFunctor M hS

instance (M : ModuleCat.{u} H) : PreservesFiniteLimits (tensorRightFunctor k M) :=
  (preserves_tensorRightFunctor M).1

instance (M : ModuleCat.{u} H) : PreservesFiniteColimits (tensorRightFunctor k M) :=
  (preserves_tensorRightFunctor M).2

variable (k H) in
/-- The trivial module is `k` as a vector space. -/
def trivialModuleEquiv : trivialModule k H ≃ₗ[k] k where
  toFun c := c
  invFun c := c
  map_add' _ _ := rfl
  map_smul' r c := by
    refine (congrArg (fun t : k => t * (show k from c)) (AlgHom.commutes (counitAlgHom k H) r)).trans ?_
    rfl

/-- `H` acts on the trivial module through the counit. -/
theorem trivialModuleEquiv_smul (a : H) (c : trivialModule k H) :
    trivialModuleEquiv k H (a • c) = counit (R := k) a * trivialModuleEquiv k H c :=
  rfl

/-- The linear isomorphism `k ⊗ M ≅ M`. -/
abbrev trivialTensorEquiv (M : ModuleCat.{u} H) : trivialModule k H ⊗[k] M ≃ₗ[k] M :=
  (_root_.TensorProduct.congr (trivialModuleEquiv k H) (LinearEquiv.refl k M)).trans
    (_root_.TensorProduct.lid k M)

/-- `k ⊗ M ≅ M` commutes with the action of `H`, by the counit law. -/
theorem trivialTensorEquiv_tensorRep (M : ModuleCat.{u} H) (a : H) :
    (trivialTensorEquiv (k := k) M).toLinearMap ∘ₗ
        Hopf.tensorRep (moduleRep (trivialModule k H)) (moduleRep M) a =
      moduleRep M a ∘ₗ (trivialTensorEquiv (k := k) M).toLinearMap := by
  have key : ∀ t : H ⊗[k] H, (trivialTensorEquiv (k := k) M).toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := trivialModule k H) (N := M)
          (Algebra.TensorProduct.map (moduleRep (trivialModule k H)) (moduleRep M) t) =
      moduleRep M (_root_.TensorProduct.lid k H ((counit (R := k)).rTensor H t)) ∘ₗ
        (trivialTensorEquiv (k := k) M).toLinearMap := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      refine TensorProduct.ext' fun n m => ?_
      simp [moduleRep, Module.endTensorEndAlgHom_apply, trivialModuleEquiv_smul, mul_smul,
        smul_comm c]
    | add t t' h h' => simp [LinearMap.comp_add, LinearMap.add_comp, h, h']
  refine (key (comul a)).trans ?_
  rw [Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul]

variable (k) in
/-- The isomorphism `k ⊗ M ≅ M`. -/
def trivialTensorIso (M : ModuleCat.{u} H) :
    (tensorRightFunctor k M).obj (trivialModule k H) ≅ M :=
  LinearEquiv.toModuleIso (X₁ := TensorCarrier k (trivialModule k H) M) (X₂ := M)
    { (trivialTensorEquiv (k := k) M).toAddEquiv with
      map_smul' := fun a x => LinearMap.congr_fun (trivialTensorEquiv_tensorRep (k := k) M a) x }

/-- The action of the cohomology algebra of `H` on the self-extensions of an `H`-module `M`: the
homomorphism of graded algebras `Ext^•_H(k, k) → Ext^•_H(M, M)` induced by the exact functor
`- ⊗ M` (diagonal action through the comultiplication) and the isomorphism `k ⊗ M ≅ M`; it sends
a class `a` to `a ⊗ id_M`.  Through it `Ext^•_H(M, M)` is a module over the cohomology algebra,
by `a • u = extAction k H M a * u`.

See more: mpsw-cohomology-finite-dimensional p.30
See more: standard textbooks
Convention: the fixed module is the right factor of the tensor product and may have any dimension. -/
def extAction (M : ModuleCat.{u} H) : CohomologyAlgebra k H →ₐ[k] ExtAlgebra M :=
  ExtAlgebra.mapTo k (tensorRightFunctor k M) (trivialTensorIso k M)

end Bialgebra
