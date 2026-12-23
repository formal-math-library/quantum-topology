import Canon.Lemmas.Soergel.Singular.Outer.EulerResult
import Canon.Lemmas.Soergel.Singular.Outer.UnknotColumn
import Canon.Lemmas.Soergel.Singular.Uncoloured
import Canon.Soergel.Singular.Hochschild.Statements

/-!
# Euler characteristic of coloured triply graded homology: proof

The graded Euler characteristic of Webster and Williamson's homology is the coloured HOMFLY-PT
invariant.
-/

noncomputable section

namespace Soergel.Singular

open scoped Manifold

/-- **The Euler characteristic of coloured triply graded homology is the coloured HOMFLY-PT
invariant.**

Route: the lemma on cables is `Soergel.Singular.isCableModel`, and
`Soergel.Singular.hasCabledSeries` divides by the Poincaré polynomial of the blocks.  The lemma on
the projection is `Soergel.eulerCharacteristic_blockBimodule_tensor`; the classical fact in its
proof, that the class of the whole group is a multiple of the projection to the exterior power, is
`Homfly.ColumnColoured.crossClass_mirrorComb`.  The Euler characteristic is the trace of Jones and
Ocneanu by `Homfly.ColumnColoured.skeinTrace_ofBraid_eq_braidEuler_of_any`.  The projection and
cabling formula of Lin and Zheng is `Homfly.ColumnColoured.sum_skeinTrace_cable_mirror`.
Departures: Euler characteristics are taken of complexes of bimodules and not in the Grothendieck
group of sheaves; the sum over the permutations of the blocks replaces the projection; the value on
the unknot is computed by `Soergel.Singular.isColouredHomfly_unknot_column`. -/
theorem exists_substitution_colouredEulerSeries_eq_colouredHomfly_proved :
    (∃ qImage aImage : ℤˣ × ℤ × ℤ, ∀ (n m : ℕ) (μ : Fin n → ℕ),
      (∀ s, 1 ≤ μ s) → ∀ (w : List (Fin (n - 1) × Bool)) (h : endColours w μ = μ)
        (f : Fin m → Fin n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        Braid.IsLabelledClosure w f L →
          ∃ (W : (Fin m → YoungDiagram) → Homfly.AQField)
            (χ : LaurentSeries (LaurentPolynomial ℤ)) (S : LaurentSeries (RatFunc ℚ)),
            Homfly.IsColouredHomfly L W ∧ IsColouredEulerSeries ℚ μ w h χ ∧
              Homfly.IsMonomialSubstitution qImage aImage χ S ∧
              ∃ (ε : ℤˣ) (s t : ℤ),
                S = HahnSeries.single t (((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ s) *
                  Homfly.halfPowerExpansion
                    (W fun c => YoungDiagram.ofRowLens (List.replicate (μ (f c)) 1)
                      (List.pairwise_replicate_of_refl).sortedGE)) ∧
    ∀ (r₀ : ℕ) (U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      1 ≤ r₀ → Braid.IsLabelledClosure (n := 1) [] id U →
        ∀ W : (Fin 1 → YoungDiagram) → Homfly.AQField, Homfly.IsColouredHomfly U W →
          W (fun _ => YoungDiagram.ofRowLens (List.replicate r₀ 1)
              (List.pairwise_replicate_of_refl).sortedGE) =
            ∏ r ∈ Finset.Icc 1 r₀,
              ((Homfly.AQField.a : Homfly.AQField) *
                    (Homfly.AQField.q : Homfly.AQField) ^ (1 - (r : ℤ)) -
                  (Homfly.AQField.a : Homfly.AQField)⁻¹ *
                    (Homfly.AQField.q : Homfly.AQField) ^ ((r : ℤ) - 1)) /
                ((Homfly.AQField.q : Homfly.AQField) ^ (r : ℤ) -
                  (Homfly.AQField.q : Homfly.AQField) ^ (-(r : ℤ))) :=
  ⟨exists_substitution_of_forall_hasCabledSeries fun _ μ hμ w h => hasCabledSeries ℚ μ hμ w h,
    fun r _ _ hU _ hW => isColouredHomfly_unknot_column r hU hW⟩

end Soergel.Singular
