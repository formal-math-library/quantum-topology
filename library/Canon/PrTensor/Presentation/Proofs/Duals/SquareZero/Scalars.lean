import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Cocontinuous
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The unit in degree one over a field

Over a field a vector space all of whose endomorphisms are scalars is zero or the field. So a
fully faithful linear endofunctor of the square-zero extension of vector spaces which keeps
degree one fixes the unit in degree one.

* `BraidedDualizability.BrTensModel.Duals.SquareZero.nonempty_map_inOne_unit`
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel.Duals.SquareZero

universe u

variable {k : Type u} [Field k]

/-- A nonzero vector space all of whose endomorphisms are scalars is the field. -/
theorem nonempty_iso_unit_of_end (V : ModuleCat.{u} k) (hV : ¬ IsZero V)
    (h : ∀ f : V ⟶ V, ∃ c : k, c • 𝟙 V = f) : Nonempty (V ≅ 𝟙_ (ModuleCat.{u} k)) := by
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra! hc
    have : Subsingleton V := ⟨fun a b => (hc a).trans (hc b).symm⟩
    exact hV (ModuleCat.isZero_of_subsingleton V)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, f v ≠ 0 := by
    by_contra! hc
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 hc)
  obtain ⟨c, hc⟩ := h (ModuleCat.ofHom (LinearMap.smulRight f v))
  have hw : ∀ w, c • w = f w • v := fun w =>
    congrArg (fun t : V ⟶ V => t.hom w) hc
  have hcv : c = f v := smul_left_injective k hv (hw v)
  exact ⟨(LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton k V v) ((f v)⁻¹ • f)
    (LinearMap.ext fun w => by
      simp [← smul_smul, ← hw, hcv, hf])
    (LinearMap.ext_ring (by simp [hf]))).symm.toModuleIso⟩

/-- A fully faithful linear endofunctor keeping degree one fixes the unit in degree one. -/
theorem nonempty_map_inOne_unit (φ : SquareZero (ModuleCat.{u} k) ⥤ SquareZero (ModuleCat.{u} k))
    [φ.Full] [φ.Faithful] [φ.Linear k]
    (h : IsZero (φ.obj ((inOne _).obj (𝟙_ (ModuleCat.{u} k)))).zero') :
    Nonempty (φ.obj ((inOne _).obj (𝟙_ (ModuleCat.{u} k))) ≅
      (inOne _).obj (𝟙_ (ModuleCat.{u} k))) := by
  let H := inOne (ModuleCat.{u} k) ⋙ φ
  let i := isoInOne h
  have h₁ : ∀ g : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k), ∃ c : k, c • 𝟙 _ = g :=
    fun g => ⟨g.hom 1, ModuleCat.hom_ext (LinearMap.ext_ring (mul_one _))⟩
  refine (nonempty_iso_unit_of_end _ ?_ fun f => ?_).map fun e => i ≪≫ (inOne _).mapIso e
  · intro hV
    have hz := ((inOne (ModuleCat.{u} k)).map_isZero hV).of_iso i
    have : 𝟙 (𝟙_ (ModuleCat.{u} k)) = 0 := H.map_injective (hz.eq_of_src _ _)
    exact one_ne_zero (α := k)
      (congrArg (fun g : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => g.hom 1) this)
  · obtain ⟨g, hg⟩ := H.map_surjective (i.hom ≫ (inOne _).map f ≫ i.inv)
    obtain ⟨c, rfl⟩ := h₁ g
    refine ⟨c, (inOne (ModuleCat.{u} k)).map_injective ?_⟩
    rw [← cancel_epi i.hom, ← cancel_mono i.inv, Category.assoc, Category.assoc, ← hg,
      H.map_smul, H.map_id, (inOne _).map_smul, (inOne _).map_id]
    simp [H]

end BraidedDualizability.BrTensModel.Duals.SquareZero

end
