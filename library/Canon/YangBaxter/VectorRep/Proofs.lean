/-
The Kauffman polynomial and the quantum invariants of the orthogonal series: proof.
-/
import Canon.YangBaxter.VectorRep.Statements
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.YangBaxter.VectorKauffman

/-!
# The Kauffman polynomial and the quantum invariants of `so_N`: proof
-/

open scoped Manifold

open LaurentPolynomial

namespace YangBaxter

/- The statements are elaborated with a normed space charted by itself. The lemmas imported here
also bring the charts of a bundled topological space, so the former instance is preferred in
this file, and the types below are the types of the statements. -/
attribute [local instance 2000] chartedSpaceSelf

/-- The Kauffman polynomial of oriented link diagrams exists, and for every function `F` with
its defining properties the quantum invariant `Q_N` of `so_N` and its vector representation is
the quantum dimension times the Dubrovnik form `(-1) ^ (m + 1) F (i a, -i z)` at
`a = q ^ (N - 1)`, `z = q - q⁻¹`, and two links with at least one component have the same
Kauffman polynomial if and only if they have the same invariants `Q_N` for all `N ≥ 3`.

Route: the source states the result with a reference to Turaev and no proof; the proof here is
the comparison through closed braids. The polynomial exists (`LinkPoly.exists_isKauffmanLambda`).
A function with its properties does not depend on the diagram of the link
(`Diagram.PD.IsDiagramOf.planarChain`, `LinkPoly.IsKauffmanF.eq_of_planarChain`), so it is
computed on the closure diagram of a word of the braid (`Braid.IsClosure.exists_isDiagramOf`). On
closure diagrams Kauffman's invariant of regular isotopy is a Markov family on the
Birman–Murakami–Wenzl algebras
(`BMWAlgebraB.exists_isMarkovFamily_of_isKauffmanLambda`); a Markov family is unique
(`BMWAlgebraB.IsMarkovFamily.ext_of_isUnit`), and the weighted traces of the braiding of the vector
representation form one (`BMW.exists_isVector`, `BMW.Datum.isMarkovFamily`), so that the
invariant of a closed braid is the state sum
(`YangBaxter.apply_closureDiagram_eq_vectorFramedInvariant`); where the quantum dimension is zero
the state sum is zero (`YangBaxter.vectorFramedInvariant_eq_zero`). The sign `(-1) ^ (m + 1)` is
the parity of the exponent sum of the word (`YangBaxter.neg_one_zpow_wordExponent`). Together
these give the first part (`YangBaxter.orthogonalInvariant_eq_of_isKauffmanF`). For the second
part every link is a closed braid (`Knot.Link.exists_isotopic_braided`,
`Braid.IsBraided.exists_isClosure`), the number of components is read off the invariant at
`q = 1` (`YangBaxter.vectorFramedInvariant_one`), and a Laurent polynomial in two variables is
determined by its values at the points `(i q ^ (N - 1), -i (q - q⁻¹))`
(`YangBaxter.laurent_eq_of_forall_eval₂_eq`); the assembly is
`YangBaxter.orthogonalInvariant_eq_kauffman_of`.
Departure: at `q = 1` and `q = -1`, where the variable `z` is zero and the first part says
nothing, the equality of the invariants of two links with the same Kauffman polynomial is
obtained by continuity in `q` (`YangBaxter.continuousAt_orthogonalInvariant`). -/
theorem orthogonalInvariant_eq_kauffman_proved :
    (∃ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F) ∧
    ∀ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F →
      (∀ (N : ℕ) (q a z : ℂˣ), 3 ≤ N → (a : ℂ) = Complex.I * (q : ℂ) ^ (N - 1) →
        (z : ℂ) = -Complex.I * ((q : ℂ) - (q : ℂ)⁻¹) →
        ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
          (P : Diagram.PD) (o : P.Orientation) (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          1 ≤ m → P.IsDiagramOf o L →
          Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L →
          orthogonalInvariant N (q : ℂ) n w =
            (1 + ((q : ℂ) ^ (N - 1) - ((q : ℂ) ^ (N - 1))⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹)) *
              ((-1) ^ (m + 1) * eval₂ (eval₂ (Int.castRingHom ℂ) z) a (F ⟨P, o⟩))) ∧
      ∀ (m m' : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m')
        (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
        1 ≤ m → 1 ≤ m' → P.IsDiagramOf o L → P'.IsDiagramOf o' L' →
        (F ⟨P, o⟩ = F ⟨P', o'⟩ ↔
          ∀ (N : ℕ) (q : ℂˣ) (n n' : ℕ) (w : List (Fin (n - 1) × Bool))
            (w' : List (Fin (n' - 1) × Bool)), 3 ≤ N →
            Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L →
            Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L' →
            orthogonalInvariant N (q : ℂ) n w = orthogonalInvariant N (q : ℂ) n' w') := by
  have h1 : (((isUnit_T 1).unit : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = T 1 := rfl
  have h2 : ((((isUnit_T 1).unit)⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [h1, ← T_add]
    simp
  have h3 : (C (T 1) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]
    simp
  have hz : (C (T 1) : ℤ[T;T⁻¹][T;T⁻¹]) *
      (((T 1 + T (-1) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T (-1)) - 1) + 1) =
      (((isUnit_T 1).unit : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) +
        ((((isUnit_T 1).unit)⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) := by
    rw [h1, h2, sub_add_cancel, mul_comm (T 1 + T (-1) : ℤ[T;T⁻¹][T;T⁻¹]), ← mul_assoc, h3,
      one_mul]
  obtain ⟨Λ, hΛ⟩ := LinkPoly.exists_isKauffmanLambda
    ((isUnit_T 1).unit : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) (C (T 1))
    ((T 1 + T (-1) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T (-1)) - 1) hz
  exact ⟨⟨fun X => (((isUnit_T 1).unit ^ (-X.1.writhe X.2) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) :
      ℤ[T;T⁻¹][T;T⁻¹]) * Λ X.1, Λ, hΛ, fun _ _ _ => rfl⟩,
    fun _ hF => orthogonalInvariant_eq_kauffman_of hF⟩

end YangBaxter
