import Canon.Other.Proofs.Lemmas.Algebra.LeadingTerm.BoundedWeight
import Canon.Other.Proofs.Lemmas.Algebra.OreGrowth
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.ColourProduct

/-!
# Algebras spanned by chord diagrams have polynomial growth

The colours of chord diagrams with at most `n` strands are polynomially many, and the product of
two of them lies among those with at most as many strands. So a domain spanned by chord diagrams
on finitely many bands satisfies both Ore conditions.

## Main results

* `Canon.ChordCalculus.Rules.nonempty_oreSet`
-/

open scoped nonZeroDivisors
open Canon.Skein.LeadTerm

namespace Canon.ChordCalculus.Rules

variable {β : Type*} [Fintype β] {R K : Type*} [CommRing R] [Ring K] [Algebra R K]
  (C : Rules β R K)

/-- A domain spanned by chord diagrams on finitely many bands satisfies both Ore conditions,
whatever the kernel of the coefficients in it. -/
theorem nonempty_oreSet [IsDomain K] (h : Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤) :
    Nonempty (OreLocalization.OreSet K⁰) ∧ Nonempty (OreLocalization.OreSet Kᵐᵒᵖ⁰) := by
  classical
  let I := RingHom.ker (algebraMap R K)
  let φ : R ⧸ I →+* K := Ideal.Quotient.lift I (algebraMap R K) fun _ hr => hr
  let _ : Algebra (R ⧸ I) K := φ.toAlgebra' fun c x => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Algebra.commutes r x
  have : IsScalarTower R (R ⧸ I) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Nontrivial (R ⧸ I) := φ.domain_nontrivial
  have hI : Function.Injective (algebraMap (R ⧸ I) K) := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  let Λ := colours C.pos_injective C.disc
  have hsub : ∀ t : Set K, (Submodule.span R t : Set K) ⊆ Submodule.span (R ⧸ I) t :=
    fun t => Submodule.span_le_restrictScalars R (R ⧸ I) t
  refine Algebra.nonempty_oreSet_of_polynomial_growth hI (fun c : Λ => C.colourVal c)
    (fun c => ∑ b, (c : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ) (.inl b)) ?_ (fun s t => ?_)
    _ _ (Λ.exists_finset_card_le_of_weight _ (Fintype.card (β × Bool) + 1) fun c i =>
      colouring_apply_le (bandAt C.pos_injective) ⟨c, c.2.1⟩ i)
  · refine eq_top_iff.2 fun x _ => hsub _ ?_
    have hx : x ∈ Submodule.span R (C.colourVal '' (Λ : Set _)) :=
      C.span_colourVal_eq_top h ▸ Submodule.mem_top
    rwa [Set.image_eq_range] at hx
  · obtain ⟨u, hu⟩ := C.colourVal_mul s.2 t.2
    refine hsub _ ((Submodule.sub_mem_iff_left _ ?_).1 (Submodule.span_mono ?_ hu))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, add_mem s.2 t.2⟩,
        (show ∑ b, (s.1 + t.1) (.inl b) ≤ ∑ b, s.1 (.inl b) + ∑ b, t.1 (.inl b) from
          Finset.sum_add_distrib.le), rfl⟩)
    · rintro _ ⟨q, ⟨hq, hlt⟩, rfl⟩
      exact ⟨⟨q, hq⟩, show ∑ b, q (.inl b) ≤ ∑ b, s.1 (.inl b) + ∑ b, t.1 (.inl b) from
        (Finset.sum_le_sum fun b _ => hlt.le (.inl b)).trans_eq Finset.sum_add_distrib, rfl⟩

end Canon.ChordCalculus.Rules
