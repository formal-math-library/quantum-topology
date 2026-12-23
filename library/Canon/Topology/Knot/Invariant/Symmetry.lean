import Canon.Topology.Knot.Invariant.Basic
import Canon.Topology.Knot.Diagram.Basic
import Canon.Topology.Knot.Isotopy
import Canon.Topology.Knot.Invariant.Symmetry.KnotGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


open Set Function Matrix

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ParametrizedKnot

/-- The reflection of `ℝ³` across the plane `z = 0`: the linear map `(x, y, z) ↦ (x, y, -z)`,
written as `p ↦ p - 2 ⟨p, e₃⟩ e₃`. -/
noncomputable def mirrorMap : ℝ³ →L[ℝ] ℝ³ :=
  ContinuousLinearMap.id ℝ ℝ³ -
    (2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single (2 : Fin 3) 1)

/-- The mirror image of a knot `k : S¹ → ℝ³`: the knot `σ ∘ k`, where `σ` is the reflection
`(x, y, z) ↦ (x, y, -z)` of `ℝ³` across the plane `z = 0`.

See more: cdm-vassiliev-book p.23
Convention: the source takes the reflection across any plane; here it is the plane `z = 0`, every other plane giving an isotopic knot, and the operation is given on the representing maps `k`, where it respects isotopy. -/
noncomputable def mirror (k : ParametrizedKnot) : ParametrizedKnot :=
  have hf : Injective mirrorMap := Involutive.injective fun x => by
    ext i; fin_cases i <;>
      simp only [mirrorMap, Fin.isValue, _root_.sub_apply, ContinuousLinearMap.id_apply,
        _root_.smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
        sub_zero]; ring
  { toFun := fun z => mirrorMap (k.toFun z)
    injective' := hf.comp k.injective'
    contDiff' := mirrorMap.contDiff.comp k.contDiff'
    deriv_ne_zero' := fun t h => by
      have hd : DifferentiableAt ℝ (fun t => k.toFun (Circle.exp t)) t := by
        by_contra h'; exact k.deriv_ne_zero' t (deriv_zero_of_not_differentiableAt h')
      change deriv (⇑mirrorMap ∘ fun t => k.toFun (Circle.exp t)) t = 0 at h
      rw [(mirrorMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv] at h
      exact k.deriv_ne_zero' t (hf (h.trans mirrorMap.map_zero.symm)) }

/-- The inverse of a knot `k : S¹ → ℝ³`: the knot `k ∘ r`, where `r` is the complex conjugation
`z ↦ z⁻¹ = z̄` of the unit circle, which runs the parametrization of the circle backwards.

See more: cdm-vassiliev-book p.23
Convention: the map running the circle backwards is `z ↦ z̄`, the source's instance; every orientation reversing diffeomorphism of the circle gives an isotopic knot, and the operation is given on the representing maps `k`, where it respects isotopy. -/
noncomputable def inverse (k : ParametrizedKnot) : ParametrizedKnot where
  toFun z := k.toFun z⁻¹
  injective' _ _ h := inv_injective (k.injective' h)
  contDiff' := by simp only [← Circle.exp_neg]; exact k.contDiff'.comp contDiff_neg
  deriv_ne_zero' t := by
    simp only [← Circle.exp_neg, deriv_comp_neg (f := fun t => k.toFun (Circle.exp t))]
    exact neg_ne_zero.2 (k.deriv_ne_zero' _)

@[simp] theorem inverse_apply (k : ParametrizedKnot) (z : Circle) : k.inverse z = k z⁻¹ := rfl
@[simp] theorem mirror_apply (k : ParametrizedKnot) (z : Circle) :
    k.mirror z = mirrorMap (k z) := rfl

end ParametrizedKnot

def KnotDiagram.IsCrossingChange (D D' : KnotDiagram) : Prop :=
  D'.toFun = D.toFun ∧ ∃ z w, z ≠ w ∧ D.toFun z = D.toFun w ∧ symmDiff D.over D'.over = {z, w}

namespace KnotType

def IsInvertible (K : KnotType) : Prop := ∃ k, mk k = K ∧ mk k.inverse = K

def IsPlusAmphicheiral (K : KnotType) : Prop := ∃ k, mk k = K ∧ mk k.mirror = K

def IsMinusAmphicheiral (K : KnotType) : Prop := ∃ k, mk k = K ∧ mk k.mirror = mk k.inverse

def IsAmphicheiral (K : KnotType) : Prop := IsPlusAmphicheiral K ∨ IsMinusAmphicheiral K

def IsFullySymmetric (K : KnotType) : Prop :=
  ∃ k, mk k = K ∧ mk k.inverse = K ∧ mk k.mirror = K ∧ mk k.mirror.inverse = K

def IsTotallyAsymmetric (K : KnotType) : Prop :=
  ∀ k, mk k = K → [mk k, mk k.inverse, mk k.mirror, mk k.mirror.inverse].Nodup

def IsCrossingChange (K K' : KnotType) : Prop :=
  ∃ D D' : KnotDiagram, D.IsDiagramOf K ∧ D'.IsDiagramOf K' ∧ D.IsCrossingChange D'

noncomputable def unknottingNumber (K : KnotType) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ f : Fin (n + 1) → KnotType, f 0 = K ∧ f (Fin.last n) = unknot ∧
    ∀ i : Fin n, IsCrossingChange (f i.castSucc) (f i.succ)), (n : ℕ∞)

def IsSymmetryRelated (K L : KnotType) : Prop :=
  ∃ k, mk k = K ∧ L ∈ [mk k, mk k.inverse, mk k.mirror, mk k.mirror.inverse]

end KnotType

def Circle.IsLinkedPair (a b c d : Circle) : Prop :=
  let I := Ioo (min (Complex.arg a) (Complex.arg b)) (max (Complex.arg a) (Complex.arg b))
  Xor (Complex.arg c ∈ I) (Complex.arg d ∈ I)

def KnotDiagram.AreInterlaced (D : KnotDiagram) (z w : Circle) : Prop :=
  z ∈ D.over ∧ w ∈ D.over ∧ ∃ z' w', z' ≠ z ∧ D.toFun z' = D.toFun z ∧ w' ≠ w ∧
    D.toFun w' = D.toFun w ∧ Circle.IsLinkedPair z z' w w'
