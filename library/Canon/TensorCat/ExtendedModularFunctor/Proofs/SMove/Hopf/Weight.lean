/-
The weight of a closed cobordism cut along a sphere, two handles and a cylinder.
-/
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.SingularCohomology.One
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Cohandle
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Lagrangian

/-!
# The weights of the two solid tori add up

When a handle, any cobordism between its upper ends and a reversed handle are glued, and the
lower ends are closed by any cobordisms, no Maslov correction appears: the handles carry the
Lagrangian subspaces and the first cohomology of a sphere vanishes.

## Main results

* `BordismPresentation.ModularFunctor.weight_eq_add_of_subsingleton`: gluing along a surface
  without first cohomology.
* `BordismPresentation.ModularFunctor.weight_handle_cohandle`: the handles with the middle piece.
* `BordismPresentation.ModularFunctor.weight_closed_handles`: the closed cobordism.
-/

open AlgebraicTopology BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Gluing along a surface whose first cohomology vanishes adds the weights. -/
theorem weight_eq_add_of_subsingleton {R T U : DecoratedSurface C}
    [Subsingleton (singularCohomologyB ℝ T.surface.carrier ℝ 1)]
    {M : DecoratedCobordism R T} {N : DecoratedCobordism T U} {Q : DecoratedCobordism R U}
    (h : M.IsGluing N Q) : Q.weight = M.weight + N.weight := by
  obtain ⟨-, -, -, -, -, -, β, -, hw⟩ := h
  rw [hw, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β
    (fun a _ b _ => by rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply])
    fun x _ _ _ _ => by rw [Subsingleton.elim x 0]; exact zero_mem _, sub_zero]

/-- A cobordism glued after one which carries the Lagrangian subspace forward adds the
weights. -/
theorem weight_eq_add_of_push {R T U : DecoratedSurface C} {M : DecoratedCobordism R T}
    {N : DecoratedCobordism T U} {Q : DecoratedCobordism R U}
    (hM : M.toBordismB.pushLagrangian R.lagrangian = T.lagrangian) (h : M.IsGluing N Q) :
    Q.weight = M.weight + N.weight := by
  obtain ⟨-, -, -, -, -, -, β, hβ, hw⟩ := h
  rw [hw, hM, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β
    (isotropic_lagrangian _ hβ) fun _ hx _ _ _ => hx, sub_zero]

/-- A cobordism glued before one which carries the Lagrangian subspace back adds the weights. -/
theorem weight_eq_add_of_pull {R T U : DecoratedSurface C} {M : DecoratedCobordism R T}
    {N : DecoratedCobordism T U} {Q : DecoratedCobordism R U}
    (hN : N.toBordismB.pullLagrangian U.lagrangian = T.lagrangian) (h : M.IsGluing N Q) :
    Q.weight = M.weight + N.weight := by
  obtain ⟨-, -, -, -, -, -, β, hβ, hw⟩ := h
  rw [hw, hN, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right β _
    (isotropic_lagrangian _ hβ), sub_zero]

variable {S T : ParametrizedSurface} {a b : S.index} {G G' : Gluing S a b T}
  {X X' : SmoothModel S} {Y Y' : SmoothModel T} {lS lS' : S.index → C} {l l' : T.index → C}
  {V₁ V₁' V₂ V₂' : C}

/-- A reversed handle carries the Lagrangian subspace of the lower end back to the upper one. -/
theorem IsCohandle.pullLagrangian_eq {E : RibbonDiagramB C (.of (V₁', false)) (.of (V₁, true))}
    {W : DecoratedCobordism (Y.decorate l) (X.decorate lS)} (hW : IsCohandle G X Y E W) :
    W.toBordismB.pullLagrangian X.lagrangian = Y.lagrangian := by
  obtain ⟨-, -, -, -, q, hq, -⟩ := hW
  exact hq.carried_lagrangian_eq.1

/-- **A handle, any cobordism and a reversed handle**: the weight is that of the middle piece. -/
theorem weight_handle_cohandle {E : RibbonDiagramB C (.of (V₁, true)) (.of (V₁', false))}
    {E' : RibbonDiagramB C (.of (V₂', false)) (.of (V₂, true))}
    {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}
    {Z : DecoratedCobordism (Y.decorate l) (Y'.decorate l')}
    {W' : DecoratedCobordism (Y'.decorate l') (X'.decorate lS')}
    (hW : IsHandle G X Y E W) (hW' : IsCohandle G' X' Y' E' W')
    {Q : DecoratedCobordism (X.decorate lS) (Y'.decorate l')} (hQ : W.IsGluing Z Q)
    {Q' : DecoratedCobordism (X.decorate lS) (X'.decorate lS')} (hQ' : Q.IsGluing W' Q') :
    Q'.weight = Z.weight := by
  rw [weight_eq_add_of_pull hW'.pullLagrangian_eq hQ',
    weight_eq_add_of_push hW.carriesLagrangians.1 hQ, hW.2.2.2.1, hW'.2.2.2.1]
  ring

/-- **The closed cobordism of the two handles**: glued between two pieces of weight zero across
surfaces without first cohomology, it has the weight of the middle piece. -/
theorem weight_closed_handles {R U : DecoratedSurface C}
    [Subsingleton (singularCohomologyB ℝ X.surface.carrier ℝ 1)]
    [Subsingleton (singularCohomologyB ℝ X'.surface.carrier ℝ 1)]
    {E : RibbonDiagramB C (.of (V₁, true)) (.of (V₁', false))}
    {E' : RibbonDiagramB C (.of (V₂', false)) (.of (V₂, true))}
    {A : DecoratedCobordism R (X.decorate lS)}
    {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}
    {Z : DecoratedCobordism (Y.decorate l) (Y'.decorate l')}
    {W' : DecoratedCobordism (Y'.decorate l') (X'.decorate lS')}
    {B : DecoratedCobordism (X'.decorate lS') U}
    (hA : A.weight = 0) (hB : B.weight = 0)
    (hW : IsHandle G X Y E W) (hW' : IsCohandle G' X' Y' E' W')
    {Q : DecoratedCobordism (X.decorate lS) (Y'.decorate l')} (hQ : W.IsGluing Z Q)
    {Q' : DecoratedCobordism (X.decorate lS) (X'.decorate lS')} (hQ' : Q.IsGluing W' Q')
    {N : DecoratedCobordism R (X'.decorate lS')} (hN : A.IsGluing Q' N)
    {M : DecoratedCobordism R U} (hM : N.IsGluing B M) :
    M.weight = Z.weight := by
  have : Subsingleton (singularCohomologyB ℝ (X.decorate lS).surface.carrier ℝ 1) :=
    inferInstanceAs (Subsingleton (singularCohomologyB ℝ X.surface.carrier ℝ 1))
  have : Subsingleton (singularCohomologyB ℝ (X'.decorate lS').surface.carrier ℝ 1) :=
    inferInstanceAs (Subsingleton (singularCohomologyB ℝ X'.surface.carrier ℝ 1))
  rw [weight_eq_add_of_subsingleton hM, weight_eq_add_of_subsingleton hN,
    weight_handle_cohandle hW hW' hQ hQ', hA, hB, zero_add, add_zero]

/-- A standard sphere has a model without first cohomology. -/
theorem subsingleton_cohomology_of_standardSphere {n : ℕ} (P : StandardSphere S n)
    (X : SmoothModel S) : Subsingleton (singularCohomologyB ℝ X.surface.carrier ℝ 1) := by
  have : Subsingleton
      (singularCohomologyB ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  let e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ≃ₜ X.surface.carrier :=
    (StereoSphere.model.symm.trans P.model).trans X.homeo
  exact (singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ 1 e.toHomotopyEquiv).toEquiv.subsingleton

end BordismPresentation.ModularFunctor

end
