/-
Ore factors are two-sided Ore domains.
-/
import Canon.Lemmas.Algebra.DomainEnvelope
import Canon.Lemmas.RingTheory.OreDomain
import Canon.Other.Proofs.Lemmas.Algebra.OreGrowth

/-!
# Ore factors are two-sided Ore domains

`Algebra.IsOreFactor.isOreDomain`: an algebra over a domain that is an Ore factor over a field
containing the ring of coefficients is an Ore domain, and so is its opposite.  Over the field it
is a domain of polynomial growth, hence satisfies the Ore conditions, and common multiples over
the field give common multiples over the ring.
-/

open scoped TensorProduct nonZeroDivisors

universe u v

namespace Algebra

/-- An Ore factor over a field containing the coefficients is a two-sided Ore domain. -/
theorem IsOreFactor.isOreDomain {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    (hRK : Function.Injective (algebraMap R K)) {A : Type v} [Ring A] [Algebra R A]
    (h : IsOreFactor R K A) : IsOreDomain A ∧ IsOreDomain Aᵐᵒᵖ := by
  classical
  -- over the field: a subdomain of a domain of polynomial growth has common right multiples
  have key : ∀ {B : Type v} [Ring B] [Algebra R B], IsOreFactor R K B →
      RightOreCondition (K ⊗[R] B) := by
    intro B _ _ hB
    have := hB.envelope.noZeroDivisors
    have := hB.envelope.nontrivial
    have := NoZeroDivisors.to_isDomain (K ⊗[R] B)
    obtain ⟨T, Y, _, _, _, _, Λ, _, _, b, c, -, -, -, hgr, f, hf⟩ :=
      hB.envelope.op
    refine (isOreDomain_iff_nonempty_oreSet.2 ⟨‹_›, nonempty_oreSet_of_words_mem_span (R := K)
      (algebraMap K (K ⊗[R] B)ᵐᵒᵖ).injective fun x y => ?_⟩).2
    obtain ⟨n, S, hS, hle⟩ := hgr.exists_span_pow_le (f x) (f y)
    -- the words in `x` and `y` span a space of dimension at most the number of elements of `S`
    set V := (Submodule.span K ({x, y} : Set (K ⊗[R] B)ᵐᵒᵖ)) ^ n
    have hV : V.map f.toLinearMap ≤ Submodule.span K (S : Set (Y ⊗[K] T)) := by
      rw [Submodule.map_pow, Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
      exact hle
    let g : V →ₗ[K] Submodule.span K (S : Set (Y ⊗[K] T)) :=
      (f.toLinearMap.comp V.subtype).codRestrict _ fun z => hV ⟨z, z.2, rfl⟩
    have hg : Function.Injective g := fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab))
    have := Module.Finite.of_injective g hg
    let e := Module.finBasis K V
    refine ⟨n, Finset.univ.image fun i => (e i : (K ⊗[R] B)ᵐᵒᵖ), lt_of_le_of_lt ?_ hS, ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact (LinearMap.finrank_le_finrank_of_injective hg).trans (finrank_span_finset_le_card S)
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp']
      change V ≤ Submodule.span K (V.subtype '' Set.range e)
      rw [Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨⟨h.isDomain hRK, h.rightOreCondition hRK (key h)⟩,
    ⟨h.op.isDomain hRK, h.op.rightOreCondition hRK (key h.op)⟩⟩

end Algebra
