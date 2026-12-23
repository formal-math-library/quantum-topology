/-
The holonomy functor from principal bundles to homomorphisms of the fundamental group.
-/
import Canon.FiniteGauge.HomGroupoid
import Canon.FiniteGauge.Holonomy
import Canon.Lemmas.FiniteGauge.Classification

/-!
# The holonomy functor

A principal `Γ`-bundle with a point in its fibre over `x` has a holonomy, a homomorphism from the
fundamental group at `x` to `Γ`.  When a point is chosen in the fibre of every bundle, a morphism
of bundles moves the chosen point of the first bundle to a point of the fibre of the second one
that differs from the chosen one by an element of `Γ`, and the holonomies are conjugate by this
element.  This makes the holonomy a functor to the action groupoid of `Γ` acting by conjugation
on the homomorphisms.

## Main definition

* `Published2.FiniteGauge.holonomyFunctor x e`: the holonomy functor at the base point `x`, for
  the points `e P` of the fibres.
-/

universe u v

open CategoryTheory FiniteGauge MulOpposite

namespace Published2.FiniteGauge

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The **holonomy functor** from the category of principal `Γ`-bundles over `X` to the action
groupoid of `Γ` acting by conjugation on the homomorphisms from the fundamental group of `X` at
`x` to `Γ`.  A point `e P` is given in the fibre over `x` of every bundle `P`.  The functor sends
`P` to its holonomy (monodromy) at `e P`, and a morphism `φ : P ⟶ Q` to the arrow labelled by the
element `g` of `Γ` with `φ (e P) = e Q · g`, which conjugates the holonomy of `P` at `e P` into
that of `Q` at `e Q`.

See more: fht-consistent-orientation-moduli p.4
See more: freed-quinn-finite-gauge-group p.4
See more: freed-quinn-finite-gauge-group p.5
Convention: the source's equivalence of groupoids, for a discrete group and one base point; on classes it is the identification of the second source. It needs a point in every fibre over the base point, an argument; other points give an isomorphic functor. The group acts on the right; the base is any space. -/
noncomputable def holonomyFunctor (x : X) (e : ∀ P : PrincipalBundleB Γ X, P.proj ⁻¹' {x}) :
    PrincipalBundleB Γ X ⥤ HomGroupoid (FundamentalGroup X x) Γ where
  obj P := HomGroupoid.of (P.holonomy (e P))
  map {P Q} φ :=
    ⟨unop (Q.isQuotientCoveringMap.fiberEquivGroup (e Q)
        ⟨φ.toFun (e P), (φ.proj_toFun (e P)).trans (e P).2⟩), by
      refine MonoidHom.ext fun γ => ?_
      have h := Q.holonomy_smul (e Q) (unop (Q.isQuotientCoveringMap.fiberEquivGroup (e Q)
        ⟨φ.toFun (e P), (φ.proj_toFun (e P)).trans (e P).2⟩)) γ
      simp only [op_unop, Q.isQuotientCoveringMap.fiberEquivGroup_smul_self,
        PrincipalBundleB.holonomy_eq_of_hom φ (e P)] at h
      change unop (Q.isQuotientCoveringMap.fiberEquivGroup (e Q) _) * P.holonomy (e P) γ *
        (unop (Q.isQuotientCoveringMap.fiberEquivGroup (e Q) _))⁻¹ = Q.holonomy (e Q) γ
      rw [h]
      group⟩
  map_id P := Subtype.ext (congrArg unop (P.isQuotientCoveringMap.fiberEquivGroup_self (e P)))
  map_comp {P Q R} φ ψ := by
    refine Subtype.ext (op_injective ?_)
    refine (R.isQuotientCoveringMap.fiberEquivGroup_eq_iff _ _ _).2 ?_
    change ψ.toFun (φ.toFun (e P)) = (op (unop (R.isQuotientCoveringMap.fiberEquivGroup (e R) _) *
      unop (Q.isQuotientCoveringMap.fiberEquivGroup (e Q) _)) : Γᵐᵒᵖ) • (e R : R.TotalSpace)
    rw [op_mul, op_unop, op_unop, mul_smul, R.isQuotientCoveringMap.fiberEquivGroup_smul_self,
      ← ψ.map_smul', Q.isQuotientCoveringMap.fiberEquivGroup_smul_self]

end Published2.FiniteGauge
