/-
Duals of the representations of a quasi-Hopf algebra.
-/
import Canon.Lemmas.Links2.QuasiHopf.Duality
import Canon.Lemmas.Links2.QuasiHopf.Rep
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of the representations of a quasi-Hopf algebra

An antipode `(S, α, β)` of a quasi-bialgebra lets it act on the dual of each of its
representations. On finite-dimensional representations the evaluation and the coevaluation of
vector spaces, changed by `α` and `β`, make this representation a dual object in the monoidal
category of representations. If `S` is bijective, its inverse gives duals on the other side.

## Main definitions

* `Published2.QuasiHopf.rightRigidCategory`: the duals by an antipode.
* `Published2.QuasiHopf.leftRigidCategory`: the duals by the inverse of a bijective antipode.
-/

open CategoryTheory

universe u v

namespace Published2.QuasiHopf

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] {Q : Hopf.QuasiBialgebra k H}
  {S : H →ₗ[k] H} {α β : H}

/-- The dual of `M` by the antipode, with its evaluation and coevaluation. -/
private noncomputable abbrev rightDual (h : Q.IsAntipode S α β) (M : Hopf.FDRep k H) :
    HasRightDual (C := Rep Q) M where
  rightDual := ⟨Module.Dual k M.V, dualRep S h.1 h.2.1 M.ρ⟩
  exact :=
    { coevaluation' := ⟨coevalBy M.ρ β, coevalBy_isRepHom M.ρ h⟩
      evaluation' := ⟨evalBy M.ρ α, evalBy_isRepHom M.ρ h⟩
      coevaluation_evaluation' := Hopf.FDRep.hom_ext (evalBy_coevalBy_dual M.ρ h)
      evaluation_coevaluation' := Hopf.FDRep.hom_ext (evalBy_coevalBy M.ρ h) }

/-- The **right duals** of the finite-dimensional representations of a quasi-bialgebra `Q` with an
antipode `(S, α, β)`. The dual of `M` is the dual space `M*`, on which `a` acts as the transpose of
`S(a)`. The evaluation from `M* ⊗ M` to `k` is `φ ⊗ v ↦ φ(α v)`, and the coevaluation from `k` to
`M ⊗ M*` is `1 ↦ ∑ β vᵢ ⊗ φᵢ`, for a basis `vᵢ` of `M` with dual basis `φᵢ`.

See more: egno-tensor-categories p.130
Convention: as in Mathlib the right dual is the one with an evaluation on `M* ⊗ M`; the source calls it the left dual. -/
@[instance_reducible]
noncomputable def rightRigidCategory (h : Q.IsAntipode S α β) : RightRigidCategory (Rep Q) where
  rightDual M := rightDual h M

/-- The dual of `M` by the inverse `T` of the antipode, with its evaluation and coevaluation. -/
private noncomputable abbrev leftDual (h : Q.IsAntipode S α β) {T : H →ₗ[k] H} (one : T 1 = 1)
    (mul : ∀ a b : H, T (a * b) = T b * T a) (hT : ∀ a, T (S a) = a) (M : Hopf.FDRep k H) :
    HasLeftDual (C := Rep Q) M where
  leftDual := ⟨Module.Dual k M.V, dualRep T one mul M.ρ⟩
  exact :=
    { coevaluation' := ⟨coevalFlip M.ρ (T β), coevalFlip_isRepHom M.ρ one mul hT h⟩
      evaluation' := ⟨evalFlip M.ρ (T α), evalFlip_isRepHom M.ρ one mul hT h⟩
      coevaluation_evaluation' := Hopf.FDRep.hom_ext (evalFlip_coevalFlip M.ρ one mul hT h)
      evaluation_coevaluation' := Hopf.FDRep.hom_ext (evalFlip_coevalFlip_dual M.ρ one mul hT h) }

/-- The **left duals** of the finite-dimensional representations of a quasi-Hopf algebra `Q` with an
antipode `(S, α, β)`, where `S` is bijective. The dual of `M` is the dual space `M*`, on which `a`
acts as the transpose of `S⁻¹(a)`. The evaluation from `M ⊗ M*` to `k` is `v ⊗ φ ↦ φ(S⁻¹(α) v)`, and
the coevaluation from `k` to `M* ⊗ M` is `1 ↦ ∑ φᵢ ⊗ S⁻¹(β) vᵢ`, for a basis `vᵢ` of `M` with dual
basis `φᵢ`.

See more: egno-tensor-categories p.130
Convention: as in Mathlib the left dual is the one with an evaluation on `M ⊗ M*`; the source calls it the right dual. -/
@[instance_reducible]
noncomputable def leftRigidCategory (h : Q.IsAntipode S α β) (hS : Function.Bijective S) :
    LeftRigidCategory (Rep Q) where
  leftDual M :=
    leftDual h (T := (LinearEquiv.ofBijective S hS).symm.toLinearMap)
      ((LinearEquiv.ofBijective S hS).symm_apply_eq.2 h.1.symm)
      (fun a b => (LinearEquiv.ofBijective S hS).symm_apply_eq.2 (by
        refine Eq.trans ?_ (h.2.1 _ _).symm
        exact (congrArg₂ (· * ·) ((LinearEquiv.ofBijective S hS).apply_symm_apply a)
          ((LinearEquiv.ofBijective S hS).apply_symm_apply b)).symm))
      (LinearEquiv.ofBijective S hS).symm_apply_apply M

end Published2.QuasiHopf
