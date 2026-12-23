import Canon.RepresentationTheory.Categorification.KLR.Grothendieck
import Mathlib.RingTheory.TensorProduct.Maps


noncomputable section

open CategoryTheory QuiverHecke TensorProduct

universe u v

namespace ModuleCat

variable (k : Type u) [CommRing k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

@[instance_reducible]
def algebraModule (X : ModuleCat.{u} A) : Module k X := Module.compHom X (algebraMap k A)

attribute [local instance] algebraModule

def externalTensorAction (X : ModuleCat.{u} A) (Y : ModuleCat.{u} B) :
    A ⊗[k] B →ₐ[k] Module.End k (X ⊗[k] Y) :=
  letI : IsScalarTower k A X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower k B Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  Algebra.TensorProduct.lift ((Module.End.rTensorAlgHom k X Y).comp (Algebra.lsmul k k X))
    ((Module.End.lTensorAlgHom k Y X).comp (Algebra.lsmul k k Y)) fun _ _ =>
      (LinearMap.rTensor_comp_lTensor ..).trans (LinearMap.lTensor_comp_rTensor ..).symm

def externalTensor (X : ModuleCat.{u} A) (Y : ModuleCat.{u} B) : ModuleCat.{u} (A ⊗[k] B) :=
  letI := Module.compHom (X ⊗[k] Y) (externalTensorAction k X Y).toRingHom
  ModuleCat.of (A ⊗[k] B) (X ⊗[k] Y)

def externalTensorLeft (Y : ModuleCat.{u} B) : ModuleCat.{u} A ⥤ ModuleCat.{u} (A ⊗[k] B) where
  obj X := externalTensor k X Y
  map {X X'} f :=
    letI := Module.compHom (X ⊗[k] Y) (externalTensorAction k X Y).toRingHom
    letI := Module.compHom (X' ⊗[k] Y) (externalTensorAction k X' Y).toRingHom
    let fk : X →ₗ[k] X' :=
      { toFun := f.hom
        map_add' := f.hom.map_add
        map_smul' := fun r => f.hom.map_smul (algebraMap k A r) }
    ModuleCat.ofHom
      { toFun := LinearMap.rTensor Y fk
        map_add' := map_add (LinearMap.rTensor Y fk)
        map_smul' := by
          change ∀ (r : A ⊗[k] B) (z : X ⊗[k] Y), LinearMap.rTensor Y fk
            (externalTensorAction k X Y r z) =
              externalTensorAction k X' Y r (LinearMap.rTensor Y fk z)
          intro r z
          induction r using TensorProduct.induction_on with
          | zero => simp only [map_zero, LinearMap.zero_apply]
          | add r r' hr hr' => simp only [map_add, LinearMap.add_apply, hr, hr']
          | tmul a b =>
            induction z using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | add z z' hz hz' => simp only [map_add, hz, hz']
            | tmul x y => exact congrArg (· ⊗ₜ[k] (b • y)) (f.hom.map_smul a x) }
  map_id X := by
    let := Module.compHom (X ⊗[k] Y) (externalTensorAction k X Y).toRingHom
    refine ModuleCat.hom_ext (LinearMap.ext ?_)
    change ∀ z : X ⊗[k] Y, LinearMap.rTensor Y _ z = z
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul x y => rfl
    | add z z' hz hz' => exact (map_add _ z z').trans (by rw [hz, hz'])
  map_comp {X X' X''} f g := by
    let := Module.compHom (X ⊗[k] Y) (externalTensorAction k X Y).toRingHom
    let := Module.compHom (X'' ⊗[k] Y) (externalTensorAction k X'' Y).toRingHom
    refine ModuleCat.hom_ext (LinearMap.ext ?_)
    change ∀ z : X ⊗[k] Y,
      LinearMap.rTensor Y _ z = LinearMap.rTensor Y _ (LinearMap.rTensor Y _ z)
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']

def externalTensorRight (X : ModuleCat.{u} A) : ModuleCat.{u} B ⥤ ModuleCat.{u} (A ⊗[k] B) where
  obj Y := externalTensor k X Y
  map {Y Y'} f :=
    letI := Module.compHom (X ⊗[k] Y) (externalTensorAction k X Y).toRingHom
    letI := Module.compHom (X ⊗[k] Y') (externalTensorAction k X Y').toRingHom
    let fk : Y →ₗ[k] Y' :=
      { toFun := f.hom
        map_add' := f.hom.map_add
        map_smul' := fun r => f.hom.map_smul (algebraMap k B r) }
    ModuleCat.ofHom
      { toFun := LinearMap.lTensor X fk
        map_add' := map_add (LinearMap.lTensor X fk)
        map_smul' := by
          change ∀ (r : A ⊗[k] B) (z : X ⊗[k] Y), LinearMap.lTensor X fk
            (externalTensorAction k X Y r z) =
              externalTensorAction k X Y' r (LinearMap.lTensor X fk z)
          intro r z
          induction r using TensorProduct.induction_on with
          | zero => simp only [map_zero, LinearMap.zero_apply]
          | add r r' hr hr' => simp only [map_add, LinearMap.add_apply, hr, hr']
          | tmul a b =>
            induction z using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | add z z' hz hz' => simp only [map_add, hz, hz']
            | tmul x y => exact congrArg ((a • x) ⊗ₜ[k] ·) (f.hom.map_smul b y) }
  map_id Y := by
    let := Module.compHom (X ⊗[k] Y) (externalTensorAction k X Y).toRingHom
    refine ModuleCat.hom_ext (LinearMap.ext ?_)
    change ∀ z : X ⊗[k] Y, LinearMap.lTensor X _ z = z
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul x y => rfl
    | add z z' hz hz' => exact (map_add _ z z').trans (by rw [hz, hz'])
  map_comp {Y Y' Y''} f g := by
    let := Module.compHom (X ⊗[k] Y) (externalTensorAction k X Y).toRingHom
    let := Module.compHom (X ⊗[k] Y'') (externalTensorAction k X Y'').toRingHom
    refine ModuleCat.hom_ext (LinearMap.ext ?_)
    change ∀ z : X ⊗[k] Y,
      LinearMap.lTensor X _ z = LinearMap.lTensor X _ (LinearMap.lTensor X _ z)
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']

end ModuleCat

namespace SimpleGraph

variable {I : Type u} (G : SimpleGraph I) (k : Type u) [CommRing k]

variable (ι : ∀ ν ν' μ h, G.KlrParabolicInclusion k ν ν' μ h)

variable {G k} {ν : I →₀ ℕ}

def GradedKlrModule.stringTruncation (M : G.GradedKlrModule.{v} k ν) (i : I) (n : ℕ) :
    Submodule k M.carrier :=
  Submodule.span k {x | ∃ j ∈ KLR.seq ν.degree ν, n ≤ ν.degree ∧
    (∀ a : Fin ν.degree, ν.degree ≤ a.1 + n → j a = i) ∧
      ∃ y : M.carrier, x = (Hull.gen _ _ ∅ (.idem j) : G.KlrHull k ν.degree) • y}

open scoped Classical in
def GradedKlrModule.epsilon (i : I) (M : G.GradedKlrModule.{v} k ν) : ℕ :=
  Nat.findGreatest (fun n => M.stringTruncation i n ≠ ⊥) (ν i)

def GradedKlrModule.IsBalanced (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ)
    (M : G.GradedKlrModule.{v} k ν) : Prop :=
  ∃ e : M.carrier ≃ₗ[G.KlrHull k ν.degree] M.finDual ψ,
    ∀ d x, x ∈ M.grading d ↔ (e x : Module.Dual k M.carrier) ∈ M.finDualGradedPart d

def KlrMod.IsBalancedCover (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ)
    {P S : G.KlrMod.{v} k ν} (p : P ⟶ S) : Prop :=
  IsUniversalProjectiveCover p ∧ Simple S ∧ S.obj.IsBalanced ψ

variable (G k) in
structure KlrProjectiveBasis (ψ : ∀ ν, G.KlrAntiinvolution k ν) where
  simple (b : G.KlrSimpleLabels.{v} k) : G.KlrMod.{v} k b.1
  proj (b : G.KlrSimpleLabels.{v} k) : G.KlrPMod.{v} k b.1
  cover (b : G.KlrSimpleLabels.{v} k) : (proj b).obj ⟶ simple b
  isBalancedCover (b : G.KlrSimpleLabels.{v} k) : KlrMod.IsBalancedCover (ψ b.1).1 (cover b)
  label (b : G.KlrSimpleLabels.{v} k) (h : Simple (simple b)) :
    Quot.mk _ ⟨simple b, h⟩ = b.2

def KlrProjectiveBasis.classes [DecidableEq I] {ψ : ∀ ν, G.KlrAntiinvolution k ν}
    (B : G.KlrProjectiveBasis k ψ) (b : G.KlrSimpleLabels.{v} k) : G.KlrK0Sum.{v} k :=
  DirectSum.of (fun ν => G.KlrK0.{v} k ν) b.1 (QuotientAddGroup.mk (.of (B.proj b)))

end SimpleGraph
