/-
Turaev's modular functor with its glueing isomorphisms rescaled.
-/
import Canon.DefectTQFT.Proofs.RT.CouponMap
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Rescale

/-!
# Multiples of the isomorphism on the arc of a handle

The map of a handle cobordism is linear in the morphism on its arc.  So multiplying the
isomorphisms of the labels by scalars rescales the glueing isomorphisms of Turaev's modular functor,
and every rescaling of the functor is one of the same construction.

## Main results

* `FarTopology.ConformalBlocks.IsHandleCobordism.exists_smul`: multiples of the morphism.
* `FarTopology.ConformalBlocks.IsTuraevModularFunctor.rescale`: rescalings.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.RT RibbonGraphB
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))} {G : S.Glueing p q c S'}
  {C : Type u} [Category.{0} C] [MonoidalCategory C]

section Recolour

variable [RightRigidCategory C] {δ : SurfaceDecoration S} {δ' : SurfaceDecoration S'}
  {col : S.points → C} {col' : S'.points → C} {φ ψ : col p ⟶ (col q)ᘁ}
  {M : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ)}

/-- A handle cobordism with its coupon recoloured is one for the new colour. -/
theorem IsHandleCobordism.withCoupon (hM : IsHandleCobordism G φ M)
    (a : Fin M.graph.diagram.graph.coupons)
    {g : M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon a false ⟶
      M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon a true}
    (hg : Arrow.mk g = Arrow.mk ψ) : IsHandleCobordism G ψ (cobordismWithCoupon M a g) := by
  obtain ⟨hw, P, Q, j, hj, hfig⟩ := hM
  obtain ⟨z₀, hz₀, -, hr₀⟩ := exists_mem_figure_snd M.graph a
  have h2 := congrArg Prod.snd hfig
  have hK : ∀ z ∈ M.graph.figure.2, range z.1 = couponImage M.graph a := fun z hz =>
    ((h2.subset hz).2.range_eq.trans (h2.subset hz₀).2.range_eq.symm).trans hr₀
  refine ⟨hw, P, Q, j, hj, Prod.ext ?_ ?_⟩
  · exact (figure_fst_graphWithCoupon M.graph a g).trans (congrArg Prod.fst hfig :)
  · refine (figure_snd_graphWithCoupon M.graph a g).trans ?_
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [recolourSquare, if_pos (hK z hz)]
      exact ⟨hg, (h2.subset hz).2⟩
    · rintro ⟨hw, hs⟩
      have hz : (w.1, Arrow.mk φ) ∈ M.graph.figure.2 := h2.superset ⟨rfl, hs⟩
      refine ⟨_, hz, ?_⟩
      rw [recolourSquare, if_pos (hK _ hz)]
      exact Prod.ext rfl (hg.trans hw.symm)

end Recolour

variable [BraidedCategory C] [Preadditive C] [Linear ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}

/-- **The map of a handle cobordism is homogeneous in the morphism on its arc.** -/
theorem IsHandleCobordism.exists_smul [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] {δ : SurfaceDecoration S} {δ' : SurfaceDecoration S'} {col : S.points → C}
    {col' : S'.points → C} {φ : col p ⟶ (col q)ᘁ}
    {M : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ)}
    (Z : DefectTQFT.RTTheory ℂ θ D) (hM : IsHandleCobordism G φ M) (t : ℂ) :
    ∃ M' : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ),
      IsHandleCobordism G (t • φ) M' ∧ Z.map M' = t • Z.map M := by
  obtain ⟨P, Q, j, -, hfig⟩ := hM.2
  obtain ⟨a, ha, -⟩ := exists_coupon_of_mem M.graph (z := (_, Arrow.mk φ))
    ((congrArg Prod.snd hfig).superset ⟨rfl, IsSameCoupon.refl _⟩)
  obtain ⟨f, hf, hlin⟩ := exists_castFamily (k := ℂ) ha ![φ, t • φ]
  have h0 := sum_smul_map_withCoupon_eq_zero Z M a (hlin ![t, -1] (by simp [Fin.sum_univ_two]))
  have h1 : cobordismWithCoupon M a (f 0) = M := by
    rw [show f 0 = M.graph.diagram.colouring.coupon a from
      Arrow.mk_injective _ _ ((hf 0).trans ha.symm)]
    exact congrArg (fun f => ({ M with graph := { M.graph with diagram := { M.graph.diagram with
      colouring := ⟨M.graph.diagram.colouring.ribbon, f⟩ } } } : DecoratedCobordism _ _))
      (Function.update_eq_self a M.graph.diagram.colouring.coupon)
  refine ⟨cobordismWithCoupon M a (f 1), hM.withCoupon a (hf 1), ?_⟩
  rw [Fin.sum_univ_two, h1] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_smul, add_neg_eq_zero] at h0
  exact h0.symm

open Classical in
/-- A summand is included by the rescaled glueing isomorphism with the inverse scalar. -/
theorem scaleComponents_symm_lof {Λ : Type} {A : Type*} [AddCommGroup A] [Module ℂ A]
    {B : Λ → Type*} [∀ ν, AddCommGroup (B ν)] [∀ ν, Module ℂ (B ν)] (g : A ≃ₗ[ℂ] ⨁ ν, B ν)
    (a : Λ → ℂˣ) (μ : Λ) (y : B μ) :
    (g.trans (scaleComponents a B)).symm (DirectSum.lof ℂ Λ B μ y) =
      ((a μ)⁻¹ : ℂˣ).1 • g.symm (DirectSum.lof ℂ Λ B μ y) := by
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.trans_apply, map_smul, LinearEquiv.apply_symm_apply]
  refine DFinsupp.ext fun ν => ?_
  rw [scaleComponents_apply, DirectSum.smul_apply, DirectSum.lof_eq_of]
  by_cases h : ν = μ
  · subst h
    rw [smul_smul, Units.mul_inv, one_smul]
  · rw [DirectSum.of_eq_of_ne _ _ _ h, smul_zero, smul_zero]

/-- **Rescalings of Turaev's modular functor** belong to the same construction: the isomorphisms of
the labels take up the scalars. -/
theorem IsTuraevModularFunctor.rescale [RightRigidCategory C] {Λ : Type} [LabelSet Λ] [Finite Λ]
    {col : Λ → C} {V : BordismB.ModularFunctor Λ} (hθ : TensorCat.IsModular ℂ θ)
    (h : IsTuraevModularFunctor θ D col V) (a : Λ → ℂˣ) :
    IsTuraevModularFunctor θ D col (rescale a V) := by
  classical
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨_, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  obtain ⟨obj, map, m, η, hZ, δ, e, φ, hmor, hunion, hglue⟩ := h
  refine ⟨obj, map, m, η, hZ, δ, e, fun μ => ⟨((a μ)⁻¹ : ℂˣ) • (φ μ).hom, a μ • (φ μ).inv, ?_, ?_⟩,
    hmor, hunion, fun {S S' p q c} G l μ => ?_⟩
  · simp
  · simp
  obtain ⟨M, hM, hMe⟩ := hglue G l μ
  obtain ⟨M', hM', he'⟩ := hM.exists_smul ⟨obj, map, m, η, hZ⟩ (((a μ)⁻¹ : ℂˣ) : ℂ)
  refine ⟨M', ?_, fun y => ?_⟩
  · rw [← Units.smul_def, ← Linear.comp_units_smul, ← Linear.units_smul_comp] at hM'
    exact hM'
  · refine (congrArg (e _) (scaleComponents_symm_lof (V.glueIso G l) a μ y)).trans
      (((e _).map_smul _ _).trans ((congrArg (_ • ·) (hMe y)).trans ?_))
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he') _).symm

end FarTopology.ConformalBlocks

end
