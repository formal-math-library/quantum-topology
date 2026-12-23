import Canon.RepresentationTheory.FiniteGroup.ModuleSeries
import Canon.RepresentationTheory.FiniteGroup.Vertex
import Canon.RepresentationTheory.FiniteGroup.RepresentationType
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.SimpleModule.Rank

universe u

noncomputable section

namespace RepresentationTypeVariantChecks

open CategoryTheory Limits ModuleCat

variable (k : Type u) {A : Type u} [Field k] [Ring A] [Algebra k A]

/-- Not the library's main version. The arrows `[M] → [N]` of the AR quiver: `dim_k Irr(M, N)`,
`Irr = rad / rad²`, over any field `k` and any `k`-algebra `A`. -/
local instance instQuiverAuslanderReitenQuiverOld : Quiver (AuslanderReitenQuiver k A) where
  Hom M N := Fin (Module.finrank k (radical k M.out.1 N.out.1 ⧸
    (radicalSq k M.out.1 N.out.1).comap (radical k M.out.1 N.out.1).subtype))

/-- As it stood:
Over a field, every indecomposable module is isomorphic to `k`. -/
theorem iso_of_indecomposable_field {k : Type u} [Field k] (M : ModuleCat.{u} k)
    (hM : Indecomposable M) : Nonempty (M ≅ ModuleCat.of k k) := by
  obtain ⟨hnz, h⟩ := hM
  have : Nontrivial M := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hnz (ModuleCat.isZero_of_subsingleton M)
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (k ∙ v)
  let e : M ≃ₗ[k] (k ∙ v) × W := (Submodule.prodEquivOfIsCompl _ _ hW).symm
  rcases h (ModuleCat.of k (k ∙ v)) (ModuleCat.of k W)
    (e.toModuleIso ≪≫ (biprodIsoProd (ModuleCat.of k (k ∙ v)) (ModuleCat.of k W)).symm) with h1 | h2
  · exfalso
    have := (ModuleCat.isZero_iff_subsingleton.1 h1).elim
      (⟨v, Submodule.mem_span_singleton_self v⟩ : k ∙ v) 0
    exact hv (congrArg Subtype.val this)
  · have hW0 : W = ⊥ := by
      have := ModuleCat.isZero_iff_subsingleton.1 h2
      exact (Submodule.eq_bot_iff W).2 fun x hx =>
        congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0)
    have htop : k ∙ v = ⊤ := by simpa [hW0] using hW.sup_eq_top
    exact ⟨((LinearEquiv.ofTop _ htop).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton k M v hv).symm).toModuleIso⟩

/-- As it stood:
The Auslander–Reiten quiver of a field has no arrows: `rad(k, k) = 0`. -/
theorem auslanderReitenQuiver_field_isEmpty_hom_old (k : Type u) [Field k]
    (x y : AuslanderReitenQuiver k k) : IsEmpty (x ⟶ y) := by
  have hsimple : ∀ M : {M : ModuleCat.{u} k // Module.Finite k M ∧ Indecomposable M}, Simple M.1 :=
    fun M => by
      obtain ⟨e⟩ := iso_of_indecomposable_field M.1 M.2.2
      have : IsSimpleModule k k := isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self k)
      exact (simple_iff_isSimpleModule' _).2 (IsSimpleModule.congr e.toLinearEquiv)
  have := hsimple x.out
  have := hsimple y.out
  have hrad : radical k x.out.1 y.out.1 = ⊥ := by
    refine (Submodule.span_eq_bot).2 fun f hf => ?_
    by_contra hf0
    have := isIso_of_hom_simple hf0
    have := hf (inv f)
    rw [IsIso.hom_inv_id, sub_self] at this
    exact (indecomposable_of_simple x.out.1).1 ((IsZero.iff_id_eq_zero _).2
      (by rw [← IsIso.hom_inv_id (0 : x.out.1 ⟶ x.out.1), Limits.zero_comp]))
  change IsEmpty (Fin _)
  rw [hrad]
  simp [Module.finrank_zero_of_subsingleton]
  infer_instance

end RepresentationTypeVariantChecks
