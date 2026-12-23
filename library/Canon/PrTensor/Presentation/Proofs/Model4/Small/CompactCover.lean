import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd

/-!
# A countable cover of the compact objects

In a finite semisimple category in the presentable setting the compact objects are the finite
coproducts of finitely many simple objects, so there are countably many of them up to
isomorphism, and the spaces of morphisms between them are finite-dimensional.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Compacts M`: the category of compact objects.
* `BraidedDualizability.BrTensModel.exists_cover_compacts`
* `BraidedDualizability.BrTensModel.finite_hom_compacts`
-/

open CategoryTheory Limits

universe u

namespace BraidedDualizability.BrTensModel

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The compact objects of a category. -/
abbrev Compacts (M : Type (u + 1)) [Category.{u} M] : Type (u + 1) :=
  (isCardinalPresentable M Cardinal.aleph0.{u}).FullSubcategory

variable (k : Type u) [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

/-- The compact objects of a finite semisimple category have finite-dimensional spaces of
morphisms. -/
theorem finite_hom_compacts (h : PrTensor.IsFiniteSemisimple k M) (X Y : Compacts M) :
    Module.Finite k (X ⟶ Y) := by
  obtain ⟨ha, hind⟩ := Closure.exists_isIndFiniteSemisimple h
  let := ha.abelian
  have : IsFinitelyPresentable.{u} X.obj := X.property
  have : IsFinitelyPresentable.{u} Y.obj := Y.property
  have := Canon.IsIndFiniteSemisimple.finite_hom k X.obj Y.obj
  have := Canon.IsIndFiniteSemisimple.isClosedUnderSubobjects_compact k (M := M)
  have := Canon.IsIndFiniteSemisimple.isClosedUnderQuotients_compact k (M := M)
  have := Canon.IsIndFiniteSemisimple.containsZero_compact (M := M)
  have := Canon.IsIndFiniteSemisimple.isClosedUnderFiniteProducts_compact k (M := M)
  exact Canon.finite_hom_fullSubcategory _ k X Y

/-- A sequence of compact objects meets every isomorphism class of compact objects of a finite
semisimple category. -/
theorem exists_cover_compacts (h : PrTensor.IsFiniteSemisimple k M) :
    ∃ r : ℕ → Compacts M, ∀ X, ∃ a, Nonempty (r a ≅ X) := by
  obtain ⟨ha, hind⟩ := Closure.exists_isIndFiniteSemisimple h
  let := ha.abelian
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := M)
  have : HasFiniteCoproducts M := ⟨fun _ ↦ inferInstance⟩
  have := Canon.IsIndFiniteSemisimple.finite_simpleClass (k := k) (M := M)
  let Sh := Σ m : ℕ, Fin m → Canon.SimpleClass M
  let f : ∀ s : Sh, Fin s.1 → M := fun s i ↦ (s.2 i).rep
  have hmem : ∀ s : Sh, isCardinalPresentable M Cardinal.aleph0.{u} (∐ f s) := fun s ↦ by
    refine (Canon.IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan k _).2 ?_
    let e : ULift.{u} (Fin s.1) ≃ Fin s.1 := Equiv.ulift
    exact ⟨ULift.{u} (Fin s.1), inferInstance, f s ∘ e, Cofan.mk _ (Sigma.ι _),
      fun i ↦ inferInstanceAs (Simple (s.2 _).rep), ⟨coproductIsCoproduct _⟩,
      ⟨Sigma.reindex e (f s)⟩⟩
  have : Nonempty Sh := ⟨⟨0, Fin.elim0⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat Sh
  refine ⟨fun a ↦ ⟨_, hmem (g a)⟩, fun X ↦ ?_⟩
  obtain ⟨ι, _, t, c, ht, ⟨hc⟩, ⟨e⟩⟩ :=
    (Canon.IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan k X.obj).1 X.property
  let q : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  obtain ⟨a, hga⟩ := hg ⟨Nat.card ι, fun i ↦
    have := ht (q i)
    Canon.SimpleClass.mk (t (q i))⟩
  refine ⟨a, ⟨ObjectProperty.isoMk _ ?_⟩⟩
  change ∐ f (g a) ≅ X.obj
  rw [hga]
  exact Sigma.whiskerEquiv q (fun i ↦
      have := ht (q i)
      (Canon.IsIndFiniteSemisimple.nonempty_iso_rep (t (q i))).some.symm) ≪≫
    (coproductIsCoproduct t).coconePointUniqueUpToIso hc ≪≫ e

end BraidedDualizability.BrTensModel
