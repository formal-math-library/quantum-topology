import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.FurtherTheory.Soergel.PoincareSeries
import Canon.Lemmas.FurtherTheory.Soergel.SymmetricPiece
import Canon.Lemmas.Soergel.Yified.Lefschetz.Assembly
import Canon.Lemmas.Soergel.Yified.Lefschetz.Descent
import Canon.Lemmas.Soergel.Yified.Lefschetz.Symmetry
import Canon.Lemmas.Soergel.Yified.TautologicalInvariance
import Canon.Soergel.YifiedHomology.Statements

/-!
# Hard Lefschetz and the symmetry of reduced HOMFLY-PT homology of knots

The operator `F 2` on the reduced homology of a word closing to a knot is Lefschetz, so the part
of quantum degree `-2 m` is mapped isomorphically onto that of `2 m` by its `m`-th power; the
normalised reduced homology depends only on the knot.

## Main results

* `Soergel.hard_lefschetz_reduced_proved`.
* `Soergel.reduced_homology_qt_symmetry_proved`.
-/

open scoped Manifold TensorProduct

noncomputable section

namespace Soergel

open BimoduleComplex

/-- The permutation of a word closing to a knot is one cycle. -/
theorem sameCycle_of_isClosure_knot {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) (r i : Fin n) :
    (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i :=
  Braid.strandPerm_eq_toPerm_inv _ ▸ h.sameCycle_strandPerm r i

/-- Proof of `Soergel.hard_lefschetz_reduced`.

Route: the Lefschetz theorem of Gorsky, Hogancamp and Mellit for y-ified homology and their
deduction for knots, with departures. The cited reduction to basic objects is replaced by an
induction on words, `Braid.word_induction` in `Soergel.isLefschetz_rouquierAction`. The two signs of
a crossing are compared by the cone of the crossing change
(`Soergel.isLefschetz_rouquierAction_skein`), with `Soergel.isLefschetz_cone` for the cited five
lemma; the resolution of the crossing (`Soergel.isLefschetz_resolution`) and split strands
(`Soergel.IsLefschetz.of_components`) replace the basic objects with their Jacobson–Morozov and
tensor product lemmas. The cited invariance under Markov moves is
`Soergel.tautologicalRel_of_isClosure`, which refines the shift to the normalised degrees
(`Soergel.exists_reducedPieceEquiv_of_tautologicalRel`). The cited splitting of the homology of a
knot as reduced homology times `k[x, y]` is replaced by the descent to the quotient by `x` and `y`
(`Soergel.IsLefschetz.descent`, `Soergel.isLefschetz_basepointClass`), and finite dimensionality
is `Soergel.moduleFinite_reducedHomology`. -/
theorem hard_lefschetz_reduced_proved :
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (β : List (Fin (n - 1) × Bool))
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk β)) L →
      ∀ r : Fin n, ∃ hσ : ∀ i, (Braid.BraidGroup.toPerm n
        (Braid.BraidGroup.mk n (FreeGroup.mk β)))⁻¹.SameCycle r i,
      let F := (rouquierAction k n β).basepointClass r (Finset.Subset.refl _) hσ 2 le_rfl
      let P := reducedPiece k n β r
      let H : ℤ → ℤ → ℤ → Submodule k (ReducedHomology k n β r) := fun a i j =>
        P (2 * a) (2 * (i - j)) (a - 2 * j) ⊔ P (2 * a) (2 * (i - j)) (a - 2 * j + 1)
      Module.Finite k (ReducedHomology k n β r) ∧
      DirectSum.IsInternal (fun d : ℤ × ℤ × ℤ => P d.1 d.2.1 d.2.2) ∧
      DirectSum.IsInternal (fun d : ℤ × ℤ × ℤ => H d.1 d.2.1 d.2.2) ∧
      (∀ a q t : ℤ, ∀ z ∈ P a q t, F z ∈ P a (q + 4) (t + 2)) ∧
      (∀ a i j : ℤ, ∀ z ∈ H a i j, F z ∈ H a (i + 1) (j - 1)) ∧
      (∀ a i j : ℤ, i ≤ j → Set.BijOn ⇑(F ^ (j - i).toNat) (H a i j) (H a j i)) ∧
      (∀ (a t : ℤ) (m : ℕ), Set.BijOn ⇑(F ^ m) (P a (-2 * m) t) (P a (2 * m) (t + 2 * m))) ∧
      ∀ (n' : ℕ) (β' : List (Fin (n' - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk β')) L →
        ∀ r' : Fin n', ∃ hσ' : ∀ i, (Braid.BraidGroup.toPerm n'
          (Braid.BraidGroup.mk n' (FreeGroup.mk β')))⁻¹.SameCycle r' i,
        ∃ e : ReducedHomology k n β r ≃ₗ[k] ReducedHomology k n' β' r',
          (∀ z, e (F z) = (rouquierAction k n' β').basepointClass r'
            (Finset.Subset.refl _) hσ' 2 le_rfl (e z)) ∧
          ∀ a q t : ℤ, (P a q t).map e.toLinearMap = reducedPiece k n' β' r' a q t := by
  intro k _ _ n β L hL r
  refine ⟨sameCycle_of_isClosure_knot hL r, ?_⟩
  intro F P H
  have hσ := sameCycle_of_isClosure_knot hL r
  have hF : ∀ a q t : ℤ, ∀ z ∈ P a q t, F z ∈ P a (q + 4) (t + 2) := fun a q t z hz =>
    basepointClass_mem_reducedPiece k n β r hσ le_rfl hz
  have hL' := isLefschetz_basepointClass β r hσ (isLefschetz_rouquierAction k n β)
  refine ⟨moduleFinite_reducedHomology k n β r hσ, isInternal_reducedPiece k n β r,
    FurtherTheory.isInternal_reducedPiece_pair hσ, hF,
    fun a i j z hz => FurtherTheory.mem_reducedPiece_pair_succ hF hz, fun a i j hij => ?_,
    fun a t m => neg_mul (2 : ℤ) m ▸ bijOn_pow_reducedPiece hL' a t m, fun n' β' hβ' r' =>
      ⟨sameCycle_of_isClosure_knot hβ' r', ?_⟩⟩
  · obtain ⟨m, rfl⟩ := Int.le.dest hij
    have h := bijOn_pow_reducedPiece_pair hL' (2 * a) (a - 2 * (i + m)) m
    simp only [H, show (i + m - i).toNat = m by omega,
      show 2 * (i - (i + m)) = -(2 * (m : ℤ)) by ring,
      show 2 * (i + m - i) = 2 * (m : ℤ) by ring, show a - 2 * i = a - 2 * (i + m) + 2 * m by ring]
    exact h
  obtain ⟨e, heF, heP⟩ := exists_reducedPieceEquiv_of_tautologicalRel k _ _
    (tautologicalRel_of_isClosure k hL hβ') r hσ r' (sameCycle_of_isClosure_knot hβ' r')
  exact ⟨e, fun z => heF 2 le_rfl z, heP⟩

/-- Proof of `Soergel.reduced_homology_qt_symmetry`.

Route: the deduction of Gorsky, Hogancamp and Mellit from hard Lefschetz. The latter is
`Soergel.isLefschetz_rouquierAction`, carried to reduced homology by
`Soergel.isLefschetz_basepointClass`, with the departures listed at the theorem before. The powers
of `F 2` give `Soergel.nonempty_reducedPiece_equiv_neg`, odd quantum degrees vanishing by
`Soergel.reducedPiece_eq_bot_of_odd`; that the homology depends only on the knot is
`Soergel.tautologicalRel_of_isClosure` with `Soergel.exists_reducedPieceEquiv_of_tautologicalRel`.
The coefficients of the Poincaré series are compared in
`FurtherTheory.reducedPoincareSeries_coeff_neg`. The values are computed directly, in
`Soergel.finrank_reducedPiece_unknot` and `Soergel.finrank_reducedPiece_trefoil`. -/
theorem reduced_homology_qt_symmetry_proved :
    (∀ (n : ℕ) (β : List (Fin (n - 1) × Bool))
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk β)) L → ∀ r : Fin n,
      let P := reducedPiece ℚ n β r
      Module.Finite ℚ (ReducedHomology ℚ n β r) ∧
      DirectSum.IsInternal (fun d : ℤ × ℤ × ℤ => P d.1 d.2.1 d.2.2) ∧
      (∀ a q t : ℤ, Nonempty (↥(P a q t) ≃ₗ[ℚ] ↥(P a (-q) (t - q)))) ∧
      (∀ m : ℤ, (reducedPoincareSeries ℚ n β r).coeff m =
        (reducedPoincareSeries ℚ n β r).coeff (-m) * LaurentPolynomial.T m) ∧
      (∀ a i j ε : ℤ, Module.finrank ℚ ↥(P a (2 * (i - j)) (2 * i - ε)) =
        Module.finrank ℚ ↥(P a (2 * (j - i)) (2 * j - ε))) ∧
      ∀ (n' : ℕ) (β' : List (Fin (n' - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk β')) L → ∀ r' : Fin n',
        ∃ e : ReducedHomology ℚ n β r ≃ₗ[ℚ] ReducedHomology ℚ n' β' r',
          ∀ a q t : ℤ, (P a q t).map e.toLinearMap = reducedPiece ℚ n' β' r' a q t) ∧
    (∀ a q t : ℤ, Module.finrank ℚ ↥(reducedPiece ℚ 1 [] 0 a q t) =
      if (a, q, t) = (0, 0, 0) then 1 else 0) ∧
    (∀ a q t : ℤ, Module.finrank ℚ ↥(reducedPiece ℚ 2 (List.replicate 3 (0, true)) 0 a q t) =
      if (a, q, t) = (2, -2, 0) ∨ (a, q, t) = (2, 2, 2) ∨ (a, q, t) = (4, 0, 3) then 1 else 0) ∧
    reducedPoincareSeries ℚ 2 (List.replicate 3 (0, true)) 0 =
      HahnSeries.single (-2) (LaurentPolynomial.C (LaurentPolynomial.T 2)) +
        HahnSeries.single 2
          (LaurentPolynomial.C (LaurentPolynomial.T 2) * LaurentPolynomial.T 2) +
        HahnSeries.single 0
          (LaurentPolynomial.C (LaurentPolynomial.T 4) * LaurentPolynomial.T 3) := by
  refine ⟨?_, finrank_reducedPiece_unknot ℚ, finrank_reducedPiece_trefoil ℚ,
    FurtherTheory.reducedPoincareSeries_trefoil⟩
  intro n β L hL r P
  have hσ := sameCycle_of_isClosure_knot hL r
  have hL' := isLefschetz_basepointClass β r hσ (isLefschetz_rouquierAction ℚ n β)
  refine ⟨moduleFinite_reducedHomology ℚ n β r hσ, isInternal_reducedPiece ℚ n β r,
    nonempty_reducedPiece_equiv_neg hL' hσ, ?_, fun a i j ε => ?_,
    fun n' β' hβ' r' => ?_⟩
  · refine FurtherTheory.reducedPoincareSeries_coeff_neg fun a q t => ?_
    obtain ⟨e⟩ := nonempty_reducedPiece_equiv_neg hL' hσ a q t
    exact e.finrank_eq
  · obtain ⟨e⟩ := nonempty_reducedPiece_equiv_neg hL' hσ a (2 * (i - j)) (2 * i - ε)
    rw [e.finrank_eq, show -(2 * (i - j)) = 2 * (j - i) by ring,
      show 2 * i - ε - 2 * (i - j) = 2 * j - ε by ring]
  · obtain ⟨e, -, heP⟩ := exists_reducedPieceEquiv_of_tautologicalRel ℚ _ _
      (tautologicalRel_of_isClosure ℚ hL hβ') r hσ r' (sameCycle_of_isClosure_knot hβ' r')
    exact ⟨e, heP⟩

end Soergel
