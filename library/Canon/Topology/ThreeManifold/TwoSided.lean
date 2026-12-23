import Mathlib.Analysis.Complex.Circle

open Set Topology Real

namespace ContinuousMap

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M]

structure Bicollar (f : C(F, M)) where
  toFun : C(F × ℝ, M)
  isOpenEmbedding : IsOpenEmbedding toFun
  zero : ∀ x, toFun (x, 0) = f x

def IsTwoSided (f : C(F, M)) : Prop :=
  IsClosedEmbedding f ∧ Nonempty f.Bicollar

def Bicollar.IsCollapse {f : C(F, M)} (C : f.Bicollar) (u : C(M, Circle)) : Prop :=
  (∀ x t, t ∈ Icc (-1 : ℝ) 1 → u (C.toFun (x, t)) = Circle.exp (π * (t + 1))) ∧
    ∀ y ∉ C.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1), u y = 1

end ContinuousMap
