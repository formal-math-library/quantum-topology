/-
The SO(3) quantum representation acts by mapping cylinders.
-/
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.CylinderRepresentation
import Canon.Lemmas.WRT.SO3Representation
import Canon.WRT.LarsenWang.Proofs.ColouredCurves

/-!
# The `SO(3)` quantum representation and mapping cylinders

The `SO(3)` quantum representation of index `r` is defined by its action on coloured curves.  At a
primitive `2r`-th root of unity it is the representation of the theory of Blanchet, Habegger,
Masbaum and Vogel, in which a mapping class acts by the operator of its mapping cylinder.  The
representation at `A` gives the one at `-A`, and so it exists and is unique at the primitive `r`-th
roots of unity as well.

## Main results

* `WRT.isSO3Representation_iff_isBHMVRepresentation`: the action by mapping cylinders.
* `WRT.existsUnique_isSO3Representation`: existence and uniqueness.
-/

noncomputable section

open FurtherNotions Skein
open scoped Manifold ContDiff

namespace WRT

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  (s : HeegaardSplitting o g) {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) {A : ℂˣ}

include hr h3

/-- **The `SO(3)` representation is the one by mapping cylinders.**  Let `r ≥ 3` be odd and `A` a
primitive `2r`-th root of unity.  A homomorphism from the mapping class group is the representation
determined by coloured curves exactly when it sends every mapping class to the class of the operator
of its mapping cylinder. -/
theorem isSO3Representation_iff_isBHMVRepresentation (hA : IsPrimitiveRoot A (2 * r))
    {ρ : Surface.Mod o (∅ : Set S) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)} :
    IsSO3Representation s r A ρ ↔ IsBHMVRepresentation s r A ρ := by
  obtain ⟨hc, -⟩ := compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero
  obtain ⟨κ, hκ⟩ := s.exists_algHom_skeinOperator ℂ A
  obtain ⟨m, rfl⟩ := id hr
  have hcar := carriesColouredCurves_iff_intertwines s hκ (by omega)
    (IsPrimitiveRoot.coe_units_iff.2 hA)
  rw [QuantumAction.isBHMVRepresentation_iff s h3 hr]
  refine ⟨fun h => ⟨hA, fun f T hT => (hcar f T).1 ((h.2.2.2 f T).1 hT)⟩, fun h =>
    ⟨hr, h3, hA.pow (by omega) rfl, fun f T => ⟨fun hT => (hcar f T).2 (h.2 f T hT), fun hT => ?_⟩⟩⟩
  obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
  rw [← hU]
  refine QuantumAction.mk_eq_mk_of_comp_skeinOperator s
    (QuantumAction.span_range_skeinOperator_eq_top s h3 hA.eq_orderOf.symm) f ?_
  rintro V (rfl | rfl)
  exacts [(hcar f _).1 hT, h.2 f _ hU]

/-- **Existence and uniqueness.**  Let `r ≥ 3` be odd and `A²` a primitive `r`-th root of unity.
Every Heegaard splitting has exactly one `SO(3)` representation. -/
theorem existsUnique_isSO3Representation (hA : IsPrimitiveRoot (A ^ 2) r) :
    ∃! ρ, IsSO3Representation s r A ρ := by
  have key {B : ℂˣ} (hB : IsPrimitiveRoot B (2 * r)) : ∃ ρ, IsSO3Representation s r B ρ :=
    (QuantumAction.existsUnique_isBHMVRepresentation s h3 hr hB).exists.imp fun _ =>
      (isSO3Representation_iff_isBHMVRepresentation s hr h3 hB).2
  suffices h : ∃ ρ, IsSO3Representation s r A ρ from h.imp fun ρ hρ => ⟨hρ, fun _ h' => h'.eq hρ⟩
  rcases isPrimitiveRoot_or_neg hr (IsPrimitiveRoot.coe_units_iff.2 hA) with h | h
  · exact key (IsPrimitiveRoot.coe_units_iff.1 h)
  · obtain ⟨ρ, hρ⟩ := key (B := -A) (IsPrimitiveRoot.coe_units_iff.1 h)
    exact neg_neg A ▸ hρ.exists_neg

end WRT

end
