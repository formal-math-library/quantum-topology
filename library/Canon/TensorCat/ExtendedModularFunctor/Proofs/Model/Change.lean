/-
The cobordisms of morphisms absorb changes of model.
-/
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Cylinder

/-!
# Changes of model

The identity morphisms are units of the composition of morphisms of extended surfaces, so the
cobordisms of morphisms between models absorb changes of model on either side.

## Main results

* `BordismPresentation.ModularFunctor.morphism_comp_id`, `morphism_id_comp`.
* `BordismPresentation.ModularFunctor.cylinderMor_id_comp`, `cylinderMor_comp_id`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface}

/-- The identity moves no subspace. -/
theorem push_id (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    (Morphism.id S).push L = L := by
  show L.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id S.surface.carrier)) = L
  rw [singularCohomologyB.map_id, Submodule.comap_id]

/-- Morphisms with one weight and one class are equal. -/
theorem morphism_eq {f g : Morphism S T} (hw : f.weight = g.weight) {h : S.surface.carrier ≃ₜ
    T.surface.carrier} (hf : f.IsRepresentedBy h) (hg : g.IsRepresentedBy h)
    (hσ : f.perm = g.perm) : f = g := by
  obtain ⟨σ, c, n⟩ := f
  obtain ⟨σ', c', n'⟩ := g
  obtain rfl : σ = σ' := hσ
  obtain rfl : n = n' := hw
  obtain ⟨(w : IsDiscHomeo σ h), (h1 : Quot.mk _ (⟨h, w⟩ : DiscHomeo σ) = c)⟩ := hf
  obtain ⟨(w' : IsDiscHomeo σ h), (h2 : Quot.mk _ (⟨h, w'⟩ : DiscHomeo σ) = c')⟩ := hg
  subst h1 h2
  rfl

/-- A morphism pushes the Lagrangian subspace to an isotropic one. -/
theorem isotropic_push (f : Morphism S T) :
    ∀ a ∈ f.push S.lagrangian, ∀ b ∈ f.push S.lagrangian, T.form a b = 0 := by
  obtain ⟨⟨h, hh⟩, hc⟩ := Quot.exists_rep f.isotopyClass
  obtain ⟨d, H, hbij, h0, h1, -⟩ := exists_diffeomorph_path h isCompact_empty
    fun x hx => absurd hx (Set.notMem_empty x)
  have he : singularCohomologyB.map ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)) =
      singularCohomologyB.map ℝ ℝ 1 ⟨d, d.continuous⟩ :=
    singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 ⟨⟨H, fun x => h0 x, fun x => h1 x⟩⟩
  rw [Morphism.push, ← hc]
  intro a ha b hb
  refine (S.isLagrangian.choose_spec.1.apply_map_map (k := 1) T.isLagrangian.choose_spec.1 d
    (preserves_of_path hh.1 H hbij h0 h1) a b).symm.trans ?_
  change a ∈ S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
    (h : C(S.surface.carrier, T.surface.carrier))) at ha
  change b ∈ S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
    (h : C(S.surface.carrier, T.surface.carrier))) at hb
  rw [he, Submodule.mem_comap] at ha hb
  exact S.isLagrangian.choose_spec.2.apply_eq_zero ha hb

/-- The identity is a unit on the right. -/
theorem morphism_comp_id (f : Morphism S T) : f.comp (Morphism.id S) = f := by
  obtain ⟨⟨h, hh⟩, hc⟩ := Quot.exists_rep f.isotopyClass
  refine morphism_eq (h := h) ?_ ⟨hh, ?_⟩ ⟨hh, hc⟩ ?_
  · show f.weight + 0 - _ = f.weight
    rw [push_id, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem T.form
      (isotropic_push f) (fun x hx _ _ _ => hx)]
    simp
  · show _ = Morphism.compClass f (Morphism.id S)
    rw [Morphism.compClass, ← hc]
    rfl
  · exact _root_.Equiv.refl_trans _

/-- The identity is a unit on the left. -/
theorem morphism_id_comp (f : Morphism S T) : (Morphism.id T).comp f = f := by
  obtain ⟨⟨h, hh⟩, hc⟩ := Quot.exists_rep f.isotopyClass
  refine morphism_eq (h := h) ?_ ⟨hh, ?_⟩ ⟨hh, hc⟩ ?_
  · show 0 + f.weight - _ = f.weight
    have : FiniteDimensional ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
      singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) T.surface.carrier
    rw [push_id, push_id, LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic T.form _
      fun a ha b hb => T.isLagrangian.choose_spec.2.apply_eq_zero ha hb]
    simp
  · show _ = Morphism.compClass (Morphism.id T) f
    rw [Morphism.compClass, ← hc]
    rfl
  · exact _root_.Equiv.trans_refl _

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A change of model before the cobordism of a morphism is absorbed. -/
theorem cylinderMor_id_comp (X X' : SmoothModel S) (Y : SmoothModel T) (f : Morphism S T)
    (l : T.index → C) :
    cylinderMor X X' (Morphism.id S) (fun i => l (f.perm i)) ≫ cylinderMor X' Y f l =
      cylinderMor X Y f l := by
  have key : ∀ g : Morphism S T, g = f → ∀ h : (fun i => l (g.perm i)) = fun i => l (f.perm i),
      cylinderMor X Y g l = eqToHom (by rw [h]) ≫ cylinderMor X Y f l := by
    rintro g rfl h
    rw [eqToHom_refl, Category.id_comp]
  refine ((cylinderMor_comp f (Morphism.id S) l).symm.trans
    (key _ (morphism_comp_id f) rfl)).trans ?_
  exact Category.id_comp _

/-- A change of model after the cobordism of a morphism is absorbed. -/
theorem cylinderMor_comp_id (X : SmoothModel S) (Y Y' : SmoothModel T) (f : Morphism S T)
    (l : T.index → C) :
    cylinderMor X Y f l ≫ cylinderMor Y Y' (Morphism.id T) l = cylinderMor X Y' f l := by
  have key : ∀ g : Morphism S T, g = f → ∀ h : (fun i => l (g.perm i)) = fun i => l (f.perm i),
      cylinderMor X Y' g l = eqToHom (by rw [h]) ≫ cylinderMor X Y' f l := by
    rintro g rfl h
    rw [eqToHom_refl, Category.id_comp]
  refine ((cylinderMor_comp (Morphism.id T) f l).symm.trans
    (key _ (morphism_id_comp f) rfl)).trans ?_
  exact Category.id_comp _

end BordismPresentation.ModularFunctor

end
