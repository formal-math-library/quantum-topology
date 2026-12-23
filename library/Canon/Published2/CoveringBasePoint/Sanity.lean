/-
Tests for the change of the base point in the chain complex of the maximal abelian covering.
-/
import Canon.Lemmas.CWComplex.CircleTorsion
import Canon.Lemmas.Links2.CoveringBasePoint
import Canon.Published2.CoveringBasePoint

/-!
# Tests for the change of the base point

* The complex at the new base point is the cellular chain complex of the same covering, on which the
  classes of the loops at the new base point act through their lifts.
* It does not depend on the path, and its incidence coefficients are the images of the old ones.
* For the line over the circle the boundary of the edge is `t - 1` times the vertex, for every base
  point, where `t` is the class of the loop that runs once around from this point.
-/

namespace Published2.CoveringBasePoint.Sanity

open CategoryTheory Topology Topology.CWComplex FundamentalGroup

universe u

section General

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {x y : X}
  [MulAction (Abelianization (FundamentalGroup X x)) E]
  (hp : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X x)))

/-- **The group at the new base point.** Let the covering space be path connected, and let the
classes of loops at `x` and those of loops at `y` act on it through the lifts of loops.  Then the
complex moved from `x` to `y` is isomorphic to the cellular chain complex of the covering with the
group at `y`, and every family of lifted cells gives corresponding bases. -/
theorem exists_iso_coveringCellularChainComplex [PathConnectedSpace E]
    [MulAction (Abelianization (FundamentalGroup X y)) E]
    (hq : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X y)))
    (hx : ActsByLifts p x) (hy : ActsByLifts p y) (γ : Path x y) :
    ∃ φ : chainComplex hp γ ≅ coveringCellularChainComplex hq,
      ∀ f o n i, (φ.hom.f n).hom (basis f hp o γ n i) = f.cellularBasis hq o n i :=
  ⟨chainIso hp hq hx hy γ, chainEquiv_basis hp hq hx hy γ⟩

/-- **Two paths** from `x` to `y` give the same complex. -/
theorem chainComplex_eq (γ δ : Path x y) : chainComplex hp γ = chainComplex hp δ :=
  congrArg (fun e : Abelianization (FundamentalGroup X x) ≃*
      Abelianization (FundamentalGroup X y) =>
    ((ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom ℤ e.symm.toMonoidHom)
      ).mapHomologicalComplex _).obj (coveringCellularChainComplex hp)) (abelianizationCongr_eq γ δ)

/-- **Incidence coefficients.** The coefficient of a lifted cell in the boundary of another one is
the image of the old coefficient under the isomorphism of the group rings. -/
theorem repr_d (f : FundamentalFamily p) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (γ : Path x y)
    (n m : ℕ) (i : cell (Set.univ : Set X) n) (j : cell (Set.univ : Set X) m) :
    (basis f hp o γ m).repr (((chainComplex hp γ).d n m).hom (basis f hp o γ n i)) j =
      MonoidAlgebra.mapDomainRingEquiv ℤ (fundamentalGroupMulEquivOfPath γ).abelianizationCongr
        ((f.cellularBasis hp o m).repr (((coveringCellularChainComplex hp).d n m).hom
          (f.cellularBasis hp o n i)) j) := by
  rw [basis_apply]
  rfl

end General

section Line

open UnitAddCircle

attribute [local instance] cwComplex lineAction

/-- **The circle.** For the vertex `0` and the edge `[0, 1]` of the line, the boundary of the edge
is `t - 1` times the vertex, where `t` is the class of the loop once around from the new base
point. -/
theorem d_edge {x y : UnitAddCircle} (γ : Path x y) :
    ((chainComplex (isQuotientCoveringMap_line x) γ).d 1 0).hom
      (basis (fundamentalFamily 0 0) (isQuotientCoveringMap_line x) (fun _ _ => 1) γ 1 edge) =
    (MonoidAlgebra.of ℤ _ (Abelianization.of
      (fromPath (Path.Homotopic.Quotient.mk (once y)))) - 1) •
        basis (fundamentalFamily 0 0) (isQuotientCoveringMap_line x) (fun _ _ => 1) γ 0 vertex := by
  have hq := isQuotientCoveringMap_line y
  let e := chainEquiv (isQuotientCoveringMap_line x) hq (actsByLifts_line x) (actsByLifts_line y) γ
  refine (e 0).injective ?_
  have := hq.toContinuousConstSMul
  have h := d_equivariantCellClass_edgeLift_of_smul (fun g _ => hq.map_smul g) ℤ _
    (once_smul y) 0 0
  rw [sub_zero, zpow_zero, map_one, mul_one] at h
  rw [map_smul, chainEquiv_d, chainEquiv_basis, chainEquiv_basis]
  have h1 : ∀ n i, (fundamentalFamily 0 0).cellularBasis hq (fun _ _ => 1) n i = _ :=
    fun n i => (Module.Basis.mk_apply _ _ i).trans (one_smul _ _)
  rw [h1, h1]
  exact h

end Line

end Published2.CoveringBasePoint.Sanity
