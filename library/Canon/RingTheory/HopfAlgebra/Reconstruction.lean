/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Category/BialgCat/Monoidal.lean
  Copyright (c) 2024 Amelia Livingston. Authors: Amelia Livingston
-/
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.RingTheory.Bialgebra.Basic
import Canon.CategoryTheory.Monoidal.Basic
import Canon.RingTheory.Coalgebra.Comodule
import Canon.RingTheory.HopfAlgebra.RepresentationTensor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace Bialgebra

variable {k H X Y : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [AddCommMonoid X]
  [Module k X] [AddCommMonoid Y] [Module k Y]

/-- The tensor product in `H-comod` of right comodules: for `π_X(x) = Σ x_i ⊗ a_i` and
`π_Y(y) = Σ y_j ⊗ b_j`, the coaction `π_{X ⊗ Y}(x ⊗ y) = Σ (x_i ⊗ y_j) ⊗ a_i b_j`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 93.
Catalogue: qt-con-comodule-category-over-a-bialgebra. -/
def tensorCoaction (πX : X →ₗ[k] X ⊗[k] H) (πY : Y →ₗ[k] Y ⊗[k] H) :
    X ⊗[k] Y →ₗ[k] (X ⊗[k] Y) ⊗[k] H :=
  (LinearMap.mul' k H).lTensor (X ⊗[k] Y) ∘ₗ (tensorTensorTensorComm k X H Y H).toLinearMap ∘ₗ
    TensorProduct.map πX πY

/-- Auxiliary: the formula of the dual coaction for an arbitrary linear `S : H → H`, on the dual
`X*` of a finite projective `X` with a linear `π_X : X → X ⊗ H`:
`⟨π_{X*}(f), x ⊗ φ⟩ = ⟨(id ⊗ S)(π_X x), f ⊗ φ⟩`, i.e. `π_{X*}(f)` is `x ↦ Σ f(x_i) S(a_i)`
in `X* ⊗ H = Hom(X, H)`. The printed notion, where `S` is the antipode of `H` or its inverse, is
`HopfAlgebra.leftDualCoaction` and `HopfAlgebra.rightDualCoaction`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 5.3.8, p. 96 (auxiliary; the
printed notion is the dual comodule with `S` the antipode or its inverse).
Catalogue: qt-con-dual-comodule-via-the-antipode. -/
def dualCoaction [Module.Finite k X] [Module.Projective k X] (S : H →ₗ[k] H)
    (πX : X →ₗ[k] X ⊗[k] H) : Module.Dual k X →ₗ[k] Module.Dual k X ⊗[k] H :=
  (dualTensorHomEquiv k X H).symm.toLinearMap ∘ₗ (dualTensorHom k (Module.Dual k X) H ∘ₗ
    (Module.Dual.eval k X).rTensor H ∘ₗ S.lTensor X ∘ₗ πX).flip

end Bialgebra

namespace Bialgebra

/-- An object of the category `Rep(H)` of all representations (left modules) of `H`, not only the
finite dimensional ones: a `k`-module `X` with an algebra map `ρ_X : H → End(X)`. The carrier lies
in the universe of `k`, as in `ModuleCat k`; `k` is a commutative ring (the source: a field).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
structure Rep (k : Type u) (H : Type v) [CommRing k] [Semiring H] [Algebra k H] where
  /-- The underlying `k`-module `X`. -/
  carrier : Type u
  /-- The additive group of `X`. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- The `k`-module structure of `X`. -/
  [isModule : Module k carrier]
  /-- The representation `ρ_X : H → End(X)`, an algebra map. -/
  ρ : H →ₐ[k] Module.End k carrier

namespace Rep

variable {k : Type u} {H : Type v} [CommRing k] [Semiring H]

section Algebra

variable [Algebra k H]

/-- An object of `Rep(H)` is read as its underlying `k`-module.
See more: no printed notion.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
instance : CoeSort (Rep k H) (Type u) := ⟨Rep.carrier⟩

attribute [instance] isAddCommGroup isModule

/-- A morphism of `Rep(H)`: a `k`-linear map `f : X → Y` that intertwines the actions,
`f ∘ ρ_X(a) = ρ_Y(a) ∘ f` for all `a ∈ H`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
@[ext]
structure Hom (X Y : Rep k H) where
  /-- The underlying `k`-linear map. -/
  toLinearMap : X →ₗ[k] Y
  /-- The map intertwines the actions of `H`. -/
  comm : ∀ a, toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ toLinearMap

/-- `Rep(H)` is a category: identities and composites of intertwiners.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
instance : Category (Rep k H) where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun a => by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]⟩

/-- The isomorphism of `Rep(H)` given by a `k`-linear equivalence that intertwines the actions.
See more: no printed notion.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
def isoMk {X Y : Rep k H} (e : X ≃ₗ[k] Y)
    (h : ∀ a, e.toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ e.toLinearMap) : X ≅ Y where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, fun a => by rw [LinearEquiv.toLinearMap_symm_comp_eq,
    ← LinearMap.comp_assoc, LinearEquiv.eq_comp_toLinearMap_symm, h]⟩
  hom_inv_id := Hom.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (LinearMap.ext e.apply_symm_apply)

variable (k H) in
/-- The forgetful functor `Forget : Rep(H) → Vec`, `(X, ρ_X) ↦ X`, to `k`-modules.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
@[simps]
def forget : Rep k H ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k X
  map f := ModuleCat.ofHom f.toLinearMap

/-- The forgetful functor is faithful.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
instance : (forget k H).Faithful := ⟨fun h => Hom.ext (congrArg ModuleCat.Hom.hom h)⟩

end Algebra

section Bialgebra

variable [Bialgebra k H]

/-- The tensor product `X ⊗ Y` in `Rep(H)`: the `k`-module `X ⊗ Y` with the action
`ρ_{X ⊗ Y}(a) = (ρ_X ⊗ ρ_Y)(Δ a)` of `tensorRep`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
def tensor (X Y : Rep k H) : Rep k H := ⟨X ⊗[k] Y, tensorRep X.ρ Y.ρ⟩

variable (k H) in
/-- The unit object of `Rep(H)`: the 1-dimensional space `k` with `H` acting by the counit,
`a ↦ ε(a)`, the action `unitRep`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
def unit : Rep k H := ⟨k, unitRep k H⟩

/-- The tensor product `f ⊗ g` of morphisms of `Rep(H)`: the map `f ⊗ g` of `k`-modules, which
intertwines the actions `(ρ ⊗ ρ)(Δ a)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
def tensorHom {X X' Y Y' : Rep k H} (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  ⟨TensorProduct.map f.toLinearMap g.toLinearMap, fun a => by
    have key (t : H ⊗[k] H) : TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map X.ρ Y.ρ t) =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map X'.ρ Y'.ρ t) ∘ₗ
          TensorProduct.map f.toLinearMap g.toLinearMap := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
      | tmul b c =>
        refine TensorProduct.ext' fun x y => ?_
        have hf := LinearMap.congr_fun (f.comm b) x
        have hg := LinearMap.congr_fun (g.comm c) y
        simp only [LinearMap.coe_comp, Function.comp_apply] at hf hg
        simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
          LinearMap.coe_comp, Function.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
          TensorProduct.map_tmul, hf, hg]
    exact key (Coalgebra.comul a)⟩

/-- The tensor structure of `Rep(H)`: `tensor`, `unit k H`, and the associator and unitors of
`k`-modules (`TensorProduct.assoc`, `lid`, `rid`), which intertwine the actions by the
coassociativity and the counit laws of `H`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
instance : MonoidalCategoryStruct (Rep k H) where
  tensorObj := tensor
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unit k H
  associator X Y Z := isoMk (X := (X.tensor Y).tensor Z) (Y := X.tensor (Y.tensor Z))
      (TensorProduct.assoc k X Y Z) fun a => by
    let e := (TensorProduct.assoc k X Y Z).toLinearMap
    let A₂ (X Y : Rep k H) := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      (Algebra.TensorProduct.map X.ρ Y.ρ)
    let Φ := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      (Algebra.TensorProduct.map X.ρ (A₂ Y Z))
    have key (s : H ⊗[k] H) (c : H) : e ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (A₂ X Y s ⊗ₜ Z.ρ c) = Φ (TensorProduct.assoc k H H H (s ⊗ₜ c)) ∘ₗ e := by
      induction s using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul, LinearMap.comp_zero,
          LinearMap.zero_comp]
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, LinearMap.comp_add,
          LinearMap.add_comp, hs, ht]
      | tmul b b' => exact TensorProduct.ext_threefold fun x y z => rfl
    have hL (t : H ⊗[k] H) : e ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ((A₂ X Y).comp (comulAlgHom k H)) Z.ρ t) =
        Φ (TensorProduct.assoc k H H H (Coalgebra.comul.rTensor H t)) ∘ₗ e := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
      | tmul b c => exact key (Coalgebra.comul b) c
    have hR (t : H ⊗[k] H) : Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map X.ρ ((A₂ Y Z).comp (comulAlgHom k H)) t) =
        Φ (Coalgebra.comul.lTensor H t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul b c => rfl
    have := hL (Coalgebra.comul a)
    rw [Coalgebra.coassoc_apply, ← hR] at this
    exact this
  leftUnitor X := isoMk (X := (unit k H).tensor X) (Y := X) (TensorProduct.lid k X) fun a => by
    have key (t : H ⊗[k] H) : (TensorProduct.lid k X).toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map ((Algebra.ofId k (Module.End k k)).comp
            (counitAlgHom k H)) X.ρ t) =
        X.ρ (TensorProduct.lid k H (Coalgebra.counit.rTensor H t)) ∘ₗ
          (TensorProduct.lid k X).toLinearMap := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
      | tmul b c =>
        refine TensorProduct.ext' fun c' x => ?_
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
          counitAlgHom_apply, Algebra.ofId_apply, Module.endTensorEndAlgHom_apply,
          LinearMap.coe_comp, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.map_tmul,
          Module.algebraMap_end_apply, smul_eq_mul, TensorProduct.lid_tmul,
          LinearMap.rTensor_tmul, map_smul, LinearMap.coe_smul, Pi.smul_apply, smul_smul]
    have := key (Coalgebra.comul a)
    rwa [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at this
  rightUnitor X := isoMk (X := X.tensor (unit k H)) (Y := X) (TensorProduct.rid k X) fun a => by
    have key (t : H ⊗[k] H) : (TensorProduct.rid k X).toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map X.ρ ((Algebra.ofId k (Module.End k k)).comp
            (counitAlgHom k H)) t) =
        X.ρ (TensorProduct.rid k H (Coalgebra.counit.lTensor H t)) ∘ₗ
          (TensorProduct.rid k X).toLinearMap := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
      | tmul b c =>
        refine TensorProduct.ext' fun x c' => ?_
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
          counitAlgHom_apply, Algebra.ofId_apply, Module.endTensorEndAlgHom_apply,
          LinearMap.coe_comp, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.map_tmul,
          Module.algebraMap_end_apply, smul_eq_mul, TensorProduct.rid_tmul,
          LinearMap.lTensor_tmul, map_smul, LinearMap.coe_smul, Pi.smul_apply, smul_smul]
    have := key (Coalgebra.comul a)
    rwa [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at this

variable (k H) in
/-- The forgetful functor carries `⊗`, the unit, the associator and the unitors of `Rep(H)` to
those of `k`-modules, with identity comparison maps: the data that pulls the monoidal laws back.
See more: no printed notion.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
def inducingFunctorData : Monoidal.InducingFunctorData (forget k H) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := by ext; rfl
  whiskerRight_eq _ _ := by ext; rfl
  tensorHom_eq _ _ := by ext; rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := ModuleCat.hom_ext <| TensorProduct.ext_threefold fun _ _ _ => rfl
  leftUnitor_eq _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl
  rightUnitor_eq _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl

/-- `Rep(H)` is a monoidal category (the laws pulled back along the faithful forgetful functor).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
instance : MonoidalCategory (Rep k H) :=
  Monoidal.induced (forget k H) (inducingFunctorData k H)

/-- The forgetful functor `Forget : Rep(H) → Vec` is a (strict) monoidal functor.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
instance : (forget k H).Monoidal :=
  Monoidal.fromInducedMonoidal (forget k H) (inducingFunctorData k H)

end Bialgebra

end Rep

end Bialgebra

namespace HopfAlgebra

variable {k H X : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [AddCommMonoid X]
  [Module k X] [Module.Finite k X] [Module.Projective k X]

/-- The coaction of the left dual `X*` of a finite projective right comodule `(X, π_X)` over a
bialgebra `H` with an antipode `S` (Mathlib's `HopfAlgebra`, `S` not assumed invertible):
`⟨π_{X*}(f), x ⊗ φ⟩ = ⟨(id ⊗ S)(π_X x), f ⊗ φ⟩`, with `S` the antipode of `H`.
Not claimed: that `π_{X*}` is coassociative and counital when `π_X` is, nor that `X*` with it is a
left dual of `X` in `H-comod` (the monoidal structure of `H-comod` is not built here).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 5.3.8, p. 96.
Catalogue: qt-con-dual-comodule-via-the-antipode. -/
def leftDualCoaction (πX : X →ₗ[k] X ⊗[k] H) : Module.Dual k X →ₗ[k] Module.Dual k X ⊗[k] H :=
  Bialgebra.dualCoaction (antipode k) πX

/-- The coaction of the right dual `*X` of a finite projective right comodule `(X, π_X)` over a
bialgebra `H` with a bijective antipode `S`: the formula of the left dual with `S` replaced by
`S⁻¹`, `⟨π_{*X}(f), x ⊗ φ⟩ = ⟨(id ⊗ S⁻¹)(π_X x), f ⊗ φ⟩`.
Not claimed: that `π_{*X}` is coassociative and counital when `π_X` is, nor that `*X` with it is a
right dual of `X` in `H-comod` (the monoidal structure of `H-comod` is not built here).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 5.3.8, p. 96.
Catalogue: qt-con-dual-comodule-via-the-antipode. -/
def rightDualCoaction (hS : Function.Bijective (antipode k (A := H))) (πX : X →ₗ[k] X ⊗[k] H) :
    Module.Dual k X →ₗ[k] Module.Dual k X ⊗[k] H :=
  Bialgebra.dualCoaction (LinearEquiv.ofBijective (antipode k) hS).symm.toLinearMap πX

end HopfAlgebra

namespace Bialgebra

/-- The structure maps `(μ, i, Δ, ε)` of a bialgebra on `H`, without laws: the carrier of the
opposite and co-opposite bialgebras on the module of `H`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 5.3.18 (Ex. 5.3.17), p. 97.
Catalogue: qt-def-opposite-and-co-opposite-hopf-algebra. -/
structure StructureMaps (R H : Type*) [CommSemiring R] [AddCommMonoid H] [Module R H] where
  /-- The multiplication `μ : H ⊗ H → H`. -/
  mul : H ⊗[R] H →ₗ[R] H
  /-- The unit `i : R → H`. -/
  unit : R →ₗ[R] H
  /-- The comultiplication `Δ : H → H ⊗ H`. -/
  comul : H →ₗ[R] H ⊗[R] H
  /-- The counit `ε : H → R`. -/
  counit : H →ₗ[R] R

variable (R H : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The opposite bialgebra `H^op = (H, μ^op, i, Δ, ε)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 5.3.18 (Ex. 5.3.17), p. 97.
Catalogue: qt-def-opposite-and-co-opposite-hopf-algebra. -/
def opMaps : StructureMaps R H where
  mul := LinearMap.mul' R H ∘ₗ (TensorProduct.comm R H H).toLinearMap
  unit := Algebra.linearMap R H
  comul := Coalgebra.comul
  counit := Coalgebra.counit

/-- The co-opposite bialgebra `H^cop = (H, μ, i, Δ^op, ε)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 5.3.18 (Ex. 5.3.17), p. 97.
Catalogue: qt-def-opposite-and-co-opposite-hopf-algebra. -/
def copMaps : StructureMaps R H where
  mul := LinearMap.mul' R H
  unit := Algebra.linearMap R H
  comul := (TensorProduct.comm R H H).toLinearMap ∘ₗ Coalgebra.comul
  counit := Coalgebra.counit

end Bialgebra

namespace HopfAlgebra

/-- The structure maps `(μ, i, Δ, ε, S)` of a Hopf algebra on `H`, without laws: the carrier of
`H^op`, `H^cop`, `H^{op,cop}` on the module of `H`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 5.3.18 (Ex. 5.3.17), p. 97.
Catalogue: qt-def-opposite-and-co-opposite-hopf-algebra. -/
structure StructureMaps (R H : Type*) [CommSemiring R] [AddCommMonoid H] [Module R H]
    extends Bialgebra.StructureMaps R H where
  /-- The antipode `S : H → H`. -/
  antipode : H →ₗ[R] H

variable (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- The opposite Hopf algebra `H^op = (H, μ^op, i, Δ, ε, S⁻¹)`, for a bijective antipode `S`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 5.3.18 (Ex. 5.3.17), p. 97.
Catalogue: qt-def-opposite-and-co-opposite-hopf-algebra. -/
def opMaps (hS : Function.Bijective (antipode R (A := H))) : StructureMaps R H :=
  { Bialgebra.opMaps R H with antipode := (LinearEquiv.ofBijective (antipode R) hS).symm }

/-- The co-opposite Hopf algebra `H^cop = (H, μ, i, Δ^op, ε, S⁻¹)`, for a bijective antipode `S`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 5.3.18 (Ex. 5.3.17), p. 97.
Catalogue: qt-def-opposite-and-co-opposite-hopf-algebra. -/
def copMaps (hS : Function.Bijective (antipode R (A := H))) : StructureMaps R H :=
  { Bialgebra.copMaps R H with antipode := (LinearEquiv.ofBijective (antipode R) hS).symm }

/-- The Hopf algebra `H^{op,cop} = (H, μ^op, i, Δ^op, ε, S)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 5.3.18 (Ex. 5.3.17), p. 97.
Catalogue: qt-def-opposite-and-co-opposite-hopf-algebra. -/
def opCopMaps : StructureMaps R H where
  mul := LinearMap.mul' R H ∘ₗ (TensorProduct.comm R H H).toLinearMap
  unit := Algebra.linearMap R H
  comul := (TensorProduct.comm R H H).toLinearMap ∘ₗ Coalgebra.comul
  counit := Coalgebra.counit
  antipode := antipode R

end HopfAlgebra

namespace CategoryTheory

/-- A quasi-fiber functor on a `k`-linear monoidal category `C`: an exact, faithful, `k`-linear
functor `F : C ⥤ Vec` to finite-dimensional spaces with `F(1) ≅ k` and a natural isomorphism
`J : F(X) ⊗ F(Y) ≅ F(X ⊗ Y)`, with no coherence conditions. When `J` is a tensor structure, `F` is a
fiber functor (`CategoryTheory.FiberFunctor`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 5.1.1, p. 91.
Catalogue: qt-def-fiber-functor. -/
structure QuasiFiberFunctor (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] where
  /-- The underlying functor to finite-dimensional vector spaces. -/
  toFunctor : C ⥤ FGModuleCat.{w} k
  [linear : toFunctor.Linear k]
  [faithful : toFunctor.Faithful]
  [preservesFiniteLimits : Limits.PreservesFiniteLimits toFunctor]
  [preservesFiniteColimits : Limits.PreservesFiniteColimits toFunctor]
  /-- The identification `F(1) ≅ k`. -/
  unitIso : toFunctor.obj (𝟙_ C) ≅ 𝟙_ (FGModuleCat.{w} k)
  /-- The natural isomorphism `J_{X,Y} : F(X) ⊗ F(Y) ≅ F(X ⊗ Y)`. -/
  tensorIso : toFunctor.prod toFunctor ⋙ tensor (FGModuleCat.{w} k) ≅ tensor C ⋙ toFunctor

end CategoryTheory

namespace CategoryTheory.Functor

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

/-- The comultiplication of `End(F)` before `α⁻¹`: `Δ̂(a)_{X,Y} = J_{X,Y}⁻¹ ∘ a_{X⊗Y} ∘ J_{X,Y}`,
a natural endomorphism of `F ⊠ F`, i.e. of `(X, Y) ↦ F X ⊗ F Y` on `C × C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 91.
Catalogue: qt-con-canonical-bialgebra-structure-on-end-f. -/
def endComul (a : End F) : End (F.prod F ⋙ tensor (ModuleCat.{w} k)) where
  app XY := μ F XY.1 XY.2 ≫ a.app (XY.1 ⊗ XY.2) ≫ δ F XY.1 XY.2
  naturality := by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
    simp only [comp_obj, prod_obj, tensor_obj, comp_map, prod_map, tensor_map, μ_natural_assoc,
      NatTrans.naturality_assoc, Category.assoc, δ_natural]

/-- The counit of `End(F)`: `ε(a) = a_1 ∈ End(F(1)) = k`, read through `F(1) ≅ k`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 91.
Catalogue: qt-con-canonical-bialgebra-structure-on-end-f. -/
def endCounit (a : End F) : k := (ε F ≫ a.app (𝟙_ C) ≫ η F).hom (1 : k)

/-- The comparison map `α : End(F) ⊗ End(F) → End(F ⊠ F)`, `a ⊗ b ↦ (a_X ⊗ b_Y)_{X,Y}`; it is
bijective when `C` is finite.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 91.
Catalogue: qt-con-canonical-bialgebra-structure-on-end-f. -/
def endTensorComparison :
    End F ⊗[k] End F →ₗ[k] End (F.prod F ⋙ tensor (ModuleCat.{w} k)) :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun a b =>
      { app := fun XY => a.app XY.1 ⊗ₘ b.app XY.2
        naturality := by
          rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
          simp only [comp_obj, prod_obj, tensor_obj, comp_map, prod_map, tensor_map,
            tensorHom_comp_tensorHom, NatTrans.naturality] })
    (fun a a' b => NatTrans.ext (funext fun XY => by
      change (a.app XY.1 + a'.app XY.1) ⊗ₘ b.app XY.2 = a.app XY.1 ⊗ₘ b.app XY.2 +
        a'.app XY.1 ⊗ₘ b.app XY.2
      simp only [MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp]))
    (fun c a b => NatTrans.ext (funext fun XY => by
      change (c • a.app XY.1) ⊗ₘ b.app XY.2 = c • (a.app XY.1 ⊗ₘ b.app XY.2)
      simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp]))
    (fun a b b' => NatTrans.ext (funext fun XY => by
      change a.app XY.1 ⊗ₘ (b.app XY.2 + b'.app XY.2) = a.app XY.1 ⊗ₘ b.app XY.2 +
        a.app XY.1 ⊗ₘ b'.app XY.2
      simp only [MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.comp_add]))
    (fun c a b => NatTrans.ext (funext fun XY => by
      change a.app XY.1 ⊗ₘ (c • b.app XY.2) = c • (a.app XY.1 ⊗ₘ b.app XY.2)
      simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
        Linear.comp_smul]))

/-- The comultiplication `Δ = α⁻¹ ∘ Δ̂ : End(F) → End(F) ⊗ End(F)`, for `α` bijective (`C` finite).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 91.
Catalogue: qt-con-canonical-bialgebra-structure-on-end-f. -/
def endComulOfBijective (h : Function.Bijective F.endTensorComparison) (a : End F) :
    End F ⊗[k] End F :=
  (LinearEquiv.ofBijective F.endTensorComparison h).symm (F.endComul a)

/-- `Coend(F)` with its algebra structure: a coend `ι_X : F(X)* ⊗ F(X) → Coend(F)`, product dual
to `Δ`, `ι_X(φ ⊗ x) · ι_Y(ψ ⊗ y) = ι_{X⊗Y}((φ ⊗ ψ) ∘ J⁻¹ ⊗ J(x ⊗ y))`, and unit dual to `ε`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.4, opening paragraphs, p. 97.
Catalogue: qt-con-algebra-structure-on-coend-f-in-the-infinite-setting. -/
structure CoendAlgebra where
  /-- The vector space `Coend(F)`. -/
  carrier : ModuleCat.{w} k
  /-- The coend maps `ι_X : F(X)* ⊗ F(X) → Coend(F)`. -/
  ι : ∀ X : C, Module.Dual k (F.obj X) ⊗[k] F.obj X →ₗ[k] carrier
  /-- Dinaturality: `ι_X(φ ∘ F f ⊗ x) = ι_Y(φ ⊗ F f x)` for `f : X ⟶ Y`. -/
  dinatural : ∀ {X Y : C} (f : X ⟶ Y) (φ : Module.Dual k (F.obj Y)) (x : F.obj X),
    ι X ((φ ∘ₗ (F.map f).hom) ⊗ₜ x) = ι Y (φ ⊗ₜ (F.map f).hom x)
  /-- Universality among dinatural families. -/
  universal : ∀ (M : ModuleCat.{w} k)
    (g : ∀ X : C, Module.Dual k (F.obj X) ⊗[k] F.obj X →ₗ[k] M),
    (∀ {X Y : C} (f : X ⟶ Y) (φ : Module.Dual k (F.obj Y)) (x : F.obj X),
      g X ((φ ∘ₗ (F.map f).hom) ⊗ₜ x) = g Y (φ ⊗ₜ (F.map f).hom x)) →
    ∃! h : carrier →ₗ[k] M, ∀ X, h ∘ₗ ι X = g X
  /-- The multiplication, dual to `Δ`. -/
  mul : carrier ⊗[k] carrier →ₗ[k] carrier
  /-- The product on generators. -/
  mul_ι : ∀ (X Y : C) (φ : Module.Dual k (F.obj X)) (x : F.obj X)
    (ψ : Module.Dual k (F.obj Y)) (y : F.obj Y),
    mul (ι X (φ ⊗ₜ x) ⊗ₜ ι Y (ψ ⊗ₜ y)) = ι (X ⊗ Y)
      ((dualDistrib k (F.obj X) (F.obj Y) (φ ⊗ₜ ψ) ∘ₗ (δ F X Y).hom) ⊗ₜ (μ F X Y).hom (x ⊗ₜ y))
  /-- The unit, dual to `ε`. -/
  one : carrier
  /-- The unit on generators: `1 = ι_1(η ⊗ ε(1))`. -/
  one_eq : one = ι (𝟙_ C) ((η F).hom ⊗ₜ (ε F).hom (1 : k))

variable [RightRigidCategory C]

/-- The antipode of `End(F)` on components: `S(a)_X = (a_{X*})*`, the transpose of `a_{X*}` under
the pairing `F(X*) ⊗ F(X) → F(1) = k` given by `F(ev_X)`, with copairing `F(coev_X)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.3, prose before Prop. 5.3.1, p. 94.
Catalogue: qt-con-antipode-map-built-from-left-duals. -/
def endAntipodeApp (a : End F) (X : C) : F.obj X ⟶ F.obj X :=
  (λ_ (F.obj X)).inv ≫ (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ▷ F.obj X ≫ (α_ _ _ _).hom ≫
    F.obj X ◁ (a.app Xᘁ ▷ F.obj X ≫ μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F) ≫ (ρ_ (F.obj X)).hom

/-- The exact pairing `(F(X), F(X*))` transported from `(X, X*)` through the tensor structure:
`coev = J⁻¹ ∘ F(coev_X) ∘ (k ≅ F(1))`, `ev = (F(1) ≅ k) ∘ F(ev_X) ∘ J` (`F(X)* ≅ F(X*)`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.3, prose before Prop. 5.3.1, p. 94.
Catalogue: qt-con-antipode-map-built-from-left-duals. -/
@[instance_reducible]
def dualPairing (X : C) : ExactPairing (F.obj X) (F.obj Xᘁ) where
  coevaluation' := ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ
  evaluation' := μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F
  coevaluation_evaluation' := by
    have h := congrArg (fun g => F.obj Xᘁ ◁ ε F ≫ μ F Xᘁ (𝟙_ C) ≫ g ≫ δ F (𝟙_ C) Xᘁ ≫
      η F ▷ F.obj Xᘁ) (F.congr_map (ExactPairing.coevaluation_evaluation X Xᘁ))
    simp only [Functor.map_comp, Monoidal.map_whiskerLeft, Monoidal.map_whiskerRight,
      Monoidal.map_associator_inv, Monoidal.map_rightUnitor, Monoidal.map_leftUnitor_inv,
      Category.assoc, Monoidal.μ_δ_assoc, Monoidal.whiskerLeft_ε_η_assoc,
      Monoidal.whiskerRight_ε_η, Category.comp_id] at h
    simpa only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] using h
  evaluation_coevaluation' := by
    have h := congrArg (fun g => ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ g ≫ δ F X (𝟙_ C) ≫
      F.obj X ◁ η F) (F.congr_map (ExactPairing.evaluation_coevaluation X Xᘁ))
    simp only [Functor.map_comp, Monoidal.map_whiskerLeft, Monoidal.map_whiskerRight,
      Monoidal.map_associator, Monoidal.map_leftUnitor, Monoidal.map_rightUnitor_inv,
      Category.assoc, Monoidal.μ_δ_assoc, Monoidal.whiskerRight_ε_η_assoc,
      Monoidal.whiskerLeft_ε_η, Category.comp_id] at h
    simpa only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] using h

/-- The antipode `S : End(F) → End(F)`, `S(a)_X = (a_{X*})*`: the left mate of `a_{X*}` under the
exact pairing `dualPairing X`; its components are `endAntipodeApp`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.3, prose before Prop. 5.3.1, p. 94.
Catalogue: qt-con-antipode-map-built-from-left-duals. -/
def endAntipode : End F →ₗ[k] End F where
  toFun a :=
    { app := fun X =>
        letI := F.dualPairing X
        letI : HasLeftDual (F.obj Xᘁ) := ⟨F.obj X⟩
        (ᘁ(a.app Xᘁ) : F.obj X ⟶ F.obj X)
      naturality := fun X Y f => by
        let _ := F.dualPairing X
        let _ := F.dualPairing Y
        let _ : HasLeftDual (F.obj Xᘁ) := ⟨F.obj X⟩
        let _ : HasLeftDual (F.obj Yᘁ) := ⟨F.obj Y⟩
        have mate : F.map (rightAdjointMate f) ▷ F.obj X ≫ ε_ (F.obj X) (F.obj Xᘁ) =
            F.obj Yᘁ ◁ F.map f ≫ ε_ (F.obj Y) (F.obj Yᘁ) := by
          change _ ≫ μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F = _ ≫ μ F Yᘁ Y ≫ F.map (ε_ Y Yᘁ) ≫ η F
          rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc,
            ← F.map_comp_assoc, rightAdjointMate_comp_evaluation]
        have tX : F.obj Xᘁ ◁ (ᘁ(a.app Xᘁ) : F.obj X ⟶ F.obj X) ≫ ε_ (F.obj X) (F.obj Xᘁ) =
            a.app Xᘁ ▷ F.obj X ≫ ε_ (F.obj X) (F.obj Xᘁ) :=
          leftAdjointMate_comp_evaluation _
        have tY : F.obj Yᘁ ◁ (ᘁ(a.app Yᘁ) : F.obj Y ⟶ F.obj Y) ≫ ε_ (F.obj Y) (F.obj Yᘁ) =
            a.app Yᘁ ▷ F.obj Y ≫ ε_ (F.obj Y) (F.obj Yᘁ) :=
          leftAdjointMate_comp_evaluation _
        have mate' : F.map (rightAdjointMate f) ▷ HasLeftDual.leftDual (F.obj Xᘁ) ≫
            ε_ (F.obj X) (F.obj Xᘁ) =
            F.obj Yᘁ ◁ F.map f ≫ ε_ (F.obj Y) (F.obj Yᘁ) := mate
        apply (cancel_mono (ρ_ (F.obj Y)).inv).1
        refine (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := F.obj Yᘁ) _).symm.trans
          (Eq.trans ?_ (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := F.obj Yᘁ) _))
        congr 1
        change F.obj Yᘁ ◁ (F.map f ≫ (ᘁ(a.app Yᘁ) : F.obj Y ⟶ F.obj Y)) ≫
            ε_ (F.obj Y) (F.obj Yᘁ) =
          F.obj Yᘁ ◁ ((ᘁ(a.app Xᘁ) : F.obj X ⟶ F.obj X) ≫ F.map f) ≫ ε_ (F.obj Y) (F.obj Yᘁ)
        rw [MonoidalCategory.whiskerLeft_comp_assoc, tY, whisker_exchange_assoc, ← mate,
          ← comp_whiskerRight_assoc, ← a.naturality, comp_whiskerRight_assoc, ← tX,
          ← whisker_exchange_assoc, mate', ← MonoidalCategory.whiskerLeft_comp_assoc] }
  map_add' a b := NatTrans.ext (funext fun X => by
    have h : (a + b).app Xᘁ = a.app Xᘁ + b.app Xᘁ := rfl
    let _ := F.dualPairing X
    let _ : HasLeftDual (F.obj Xᘁ) := ⟨F.obj X⟩
    change (ᘁ((a + b).app Xᘁ) : F.obj X ⟶ F.obj X) =
      (ᘁ(a.app Xᘁ) : F.obj X ⟶ F.obj X) + ᘁ(b.app Xᘁ)
    simp only [leftAdjointMate, h, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add])
  map_smul' c a := NatTrans.ext (funext fun X => by
    have h : (c • a).app Xᘁ = c • a.app Xᘁ := rfl
    let _ := F.dualPairing X
    let _ : HasLeftDual (F.obj Xᘁ) := ⟨F.obj X⟩
    change (ᘁ((c • a).app Xᘁ) : F.obj X ⟶ F.obj X) = c • (ᘁ(a.app Xᘁ) : F.obj X ⟶ F.obj X)
    simp only [leftAdjointMate, h, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul])

/-- The antipode of `Coend(F)` when `C` has left duals, dual to `endAntipodeApp`:
`S(ι_X(φ ⊗ x)) = ι_{X*}(⟨-, x⟩ ⊗ φ̃)`, where `⟨ψ, x⟩` is the pairing by `F(ev_X)` and
`φ̃ = (φ ⊗ id)(F(coev_X)) ∈ F(X*)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.4, opening paragraph, p. 98.
Catalogue: qt-con-antipode-on-coend-f-in-the-infinite-setting. -/
structure CoendAlgebra.Antipode (A : F.CoendAlgebra) where
  /-- The antipode `S : Coend(F) → Coend(F)`. -/
  antipode : A.carrier →ₗ[k] A.carrier
  /-- The antipode on generators. -/
  antipode_ι : ∀ (X : C) (φ : Module.Dual k (F.obj X)) (x : F.obj X),
    antipode (A.ι X (φ ⊗ₜ x)) = A.ι Xᘁ
      (((μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F).hom ∘ₗ (TensorProduct.mk k _ _).flip x) ⊗ₜ
        TensorProduct.lid k _ (φ.rTensor _ ((ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ).hom 1)))

end CategoryTheory.Functor
