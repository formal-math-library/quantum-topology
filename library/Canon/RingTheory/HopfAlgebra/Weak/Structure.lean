import Canon.CategoryTheory.Monoidal.Fusion.Distinguished
import Canon.RingTheory.HopfAlgebra.Weak.Basic


universe u v w w'

open Coalgebra TensorProduct

namespace WeakHopfAlgebra

variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

section Rep
variable (V : Type w) (W : Type w') [AddCommMonoid V] [Module R V] [Module A V]
  [IsScalarTower R A V] [AddCommMonoid W] [Module R W] [Module A W] [IsScalarTower R A W]

noncomputable def tensorAction : A →ₗ[R] Module.End R (V ⊗[R] W) :=
  (Module.endTensorEndAlgHom.comp
    (Algebra.TensorProduct.map (Algebra.lsmul R R V) (Algebra.lsmul R R W))).toLinearMap ∘ₗ comul

noncomputable def tensorRep : Submodule R (V ⊗[R] W) :=
  LinearMap.range (tensorAction R A V W 1)

@[instance_reducible]
noncomputable def tensorRepModule : Module A (tensorRep R A V W) where
  smul h x := ⟨tensorAction R A V W h (x : V ⊗[R] W), tensorAction R A V W h (x : V ⊗[R] W), by
    simp only [tensorAction, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ← Module.End.mul_apply, ← map_mul, ← comul_mul, one_mul]⟩
  one_smul := by
    rintro ⟨_, y, rfl⟩
    refine Subtype.ext ?_
    change tensorAction R A V W 1 (tensorAction R A V W 1 y) = tensorAction R A V W 1 y
    simp only [tensorAction, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ← Module.End.mul_apply, ← map_mul, ← comul_mul, one_mul]
  mul_smul g h x := Subtype.ext <| by
    change tensorAction R A V W (g * h) x = tensorAction R A V W g (tensorAction R A V W h x)
    simp only [tensorAction, LinearMap.comp_apply, AlgHom.toLinearMap_apply, comul_mul, map_mul,
      Module.End.mul_apply]
  smul_zero h := Subtype.ext (map_zero (tensorAction R A V W h))
  smul_add h x y := Subtype.ext (map_add (tensorAction R A V W h) (x : V ⊗[R] W) y)
  add_smul g h x := Subtype.ext <| by
    change tensorAction R A V W (g + h) x = tensorAction R A V W g x + tensorAction R A V W h x
    rw [map_add, LinearMap.add_apply]
  zero_smul x := Subtype.ext <| by
    change tensorAction R A V W 0 x = 0
    rw [map_zero, LinearMap.zero_apply]

end Rep

namespace TensorRep

attribute [scoped instance] tensorRepModule

end TensorRep

noncomputable def unitRep : Submodule R A := LinearMap.range (targetCounitalMap R A)

noncomputable def unitAction : A →ₗ[R] Module.End R (unitRep R A) :=
  LinearMap.mk₂ R (fun h z => ⟨targetCounitalMap R A (h * z), LinearMap.mem_range_self _ _⟩)
    (fun h h' z => Subtype.ext <| by simp only [add_mul, map_add, Submodule.coe_add])
    (fun c h z => Subtype.ext <| by simp only [smul_mul_assoc, map_smul, Submodule.coe_smul])
    (fun h z z' => Subtype.ext <| by simp only [Submodule.coe_add, mul_add, map_add])
    (fun c h z => Subtype.ext <| by simp only [Submodule.coe_smul, mul_smul_comm, map_smul])

def IsConnected : Prop :=
  Nontrivial A ∧ ∀ z ∈ Subalgebra.center R A, z ∈ unitRep R A → z ∈ (⊥ : Subalgebra R A)

def IsCoconnected [Module.Free R A] [Module.Finite R A] : Prop :=
  IsConnected R (WithConv (Module.Dual R A))

def IsBiconnected [Module.Free R A] [Module.Finite R A] : Prop :=
  IsConnected R A ∧ IsCoconnected R A

def IsIndecomposable : Prop :=
  Nontrivial A ∧ ∀ z ∈ Subalgebra.center R A, z ∈ LinearMap.range (targetCounitalMap R A) →
    z ∈ LinearMap.range (sourceCounitalMap R A) → z ∈ (⊥ : Subalgebra R A)

def IsRegular : Prop :=
  ∀ x ∈ minimalSubalgebra R A, antipode R (antipode R x) = x

end WeakHopfAlgebra

namespace CategoryTheory

open MonoidalCategory

namespace QuasiTensorFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {R : Type w} [Ring R] [Algebra k R]
  (F : QuasiTensorFunctor k C (AlgCat.Bimodules k R))

abbrev EndAlgebra : Type _ := End (F.toFunctor ⋙ Bimod.forget _)

noncomputable def endComul (a : F.EndAlgebra) :
    End ((F.toFunctor.prod F.toFunctor ⋙ tensor _) ⋙ Bimod.forget _) :=
  Functor.whiskerRight F.tensorIso.hom (Bimod.forget _) ≫ Functor.whiskerLeft (tensor C) a ≫
    Functor.whiskerRight F.tensorIso.inv (Bimod.forget _)

noncomputable def endCounit (a : F.EndAlgebra) :
    End ((Bimod.forget _).obj (𝟙_ (AlgCat.Bimodules k R))) :=
  (Bimod.forget _).map F.unitIso.hom ≫ a.app (𝟙_ C) ≫ (Bimod.forget _).map F.unitIso.inv

noncomputable def endAssociator :
    (F.toFunctor.prod (F.toFunctor.prod F.toFunctor) ⋙ leftAssocTensor _) ⋙ Bimod.forget _ ≅
      (F.toFunctor.prod (F.toFunctor.prod F.toFunctor) ⋙ leftAssocTensor _) ⋙ Bimod.forget _ :=
  Functor.isoWhiskerRight
    ((Functor.isoWhiskerLeft (prod.inverseAssociator C C C)
        (Functor.isoWhiskerRight (NatIso.prod F.tensorIso (Iso.refl F.toFunctor)) (tensor _)) :
      prod.inverseAssociator C C C ⋙
        ((F.toFunctor.prod F.toFunctor ⋙ tensor _).prod F.toFunctor ⋙ tensor _) ≅ _) ≪≫
      (Functor.isoWhiskerLeft (prod.inverseAssociator C C C ⋙ (tensor C).prod (𝟭 C))
        F.tensorIso : _ ≅ leftAssocTensor C ⋙ F.toFunctor) ≪≫
      Functor.isoWhiskerRight (associatorNatIso C) F.toFunctor ≪≫
      (Functor.isoWhiskerLeft ((𝟭 C).prod (tensor C)) F.tensorIso.symm :
        rightAssocTensor C ⋙ F.toFunctor ≅ _) ≪≫
      (Functor.isoWhiskerRight (NatIso.prod (Iso.refl F.toFunctor) F.tensorIso.symm) (tensor _) :
        (F.toFunctor.prod (tensor C ⋙ F.toFunctor)) ⋙ tensor _ ≅ _) ≪≫
      (Functor.isoWhiskerLeft (F.toFunctor.prod (F.toFunctor.prod F.toFunctor))
        (associatorNatIso _)).symm)
    (Bimod.forget _)

end QuasiTensorFunctor

def FiberFunctor.IsClassical {k : Type u} [Field k] {G : Type u} [Group G]
    (F : FiberFunctor k (FDRep k G)) : Prop :=
  ∀ V : FDRep k G, Module.finrank k (F.toFunctor.obj V).obj = Module.finrank k V.V.obj

namespace TwistedMonoidGradedVect

variable {k : Type u} [Field k] {G : Type u} [Group G] [DecidableEq G] (ω : G × G × G → kˣ)
  (L : Subgroup G)

noncomputable def subgroupAlgebra : TwistedGradedObject k ω :=
  (fun g => ModuleCat.of k ({a : L // (a : G) = g.toMul} →₀ k) : MonoidGradedVect k G)

variable [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ);
  groupCohomology.IsMulActionCocycle₃ ω)]

noncomputable def subgroupAlgebraMul (ψ : L → L → kˣ) :
    subgroupAlgebra ω L ⊗ subgroupAlgebra ω L ⟶ subgroupAlgebra ω L :=
  fun n => GradedObject.Monoidal.tensorObjDesc fun (a b : Additive G) h => ModuleCat.ofHom <|
    Finsupp.linearCombination k (fun p : {x : L // (x : G) = a.toMul} ×
        {y : L // (y : G) = b.toMul} => (ψ p.1 p.2 : k) •
      Finsupp.single (⟨p.1.1 * p.2.1, by rw [Subgroup.coe_mul, p.1.2, p.2.2, ← h]; rfl⟩ :
        {z : L // (z : G) = n.toMul}) 1) ∘ₗ (finsuppTensorFinsupp' k _ _).toLinearMap

end TwistedMonoidGradedVect

end CategoryTheory
