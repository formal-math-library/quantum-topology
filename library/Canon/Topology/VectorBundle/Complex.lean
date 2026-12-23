import Canon.AlgebraicTopology.CharacteristicClass.Euler
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Topology.VectorBundle.Riemannian

open Bundle Complex

namespace Bundle

section ComplexStructure

variable {B : Type*} (F : Type*) (E : B → Type*) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)]

structure ComplexStructure where
  toFun : ∀ b, E b →ₗ[ℝ] E b
  toFun_toFun : ∀ b (v : E b), toFun b (toFun b v) = -v
  continuous_totalSpace : Continuous fun x : TotalSpace F E => TotalSpace.mk' F x.proj
    (toFun x.proj x.snd)

variable {F E}

noncomputable abbrev ComplexStructure.fiberModule (J : ComplexStructure F E) (b : B) :
    Module ℂ (E b) :=
  Module.compHom (E b) (Complex.liftAux (J.toFun b) (LinearMap.ext fun v => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply,
      J.toFun_toFun])).toRingHom

end ComplexStructure

section HermitianMetric

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, Module ℂ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

structure HermitianMetric [∀ b, IsScalarTower ℝ ℂ (E b)] [VectorBundle ℂ F E]
    extends ContinuousRiemannianMetric F E where
  inner_I_smul_self (b : B) (v : E b) : inner b ((I : ℂ) • v) ((I : ℂ) • v) = inner b v v

variable {F E} [∀ b, IsScalarTower ℝ ℂ (E b)] [VectorBundle ℂ F E]

noncomputable def HermitianMetric.hermitianInner (g : HermitianMetric F E) {b : B} (v w : E b) :
    ℂ :=
  ⟨g.inner b v w, g.inner b v ((I : ℂ) • w)⟩

def HermitianMetric.IsOrtho (g : HermitianMetric F E) {b : B} (v w : E b) : Prop :=
  g.hermitianInner v w = 0

end HermitianMetric

end Bundle
