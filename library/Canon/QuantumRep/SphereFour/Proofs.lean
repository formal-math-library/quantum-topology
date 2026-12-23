/-
The theorem of Andersen, Masbaum and Ueno for the sphere with four punctures: proof.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.PseudoAnosov
import Canon.Lemmas.QuantumRep.Colour
import Canon.QuantumRep.SphereFour.Statements

/-!
# The theorem of Andersen, Masbaum and Ueno for the four-punctured sphere: proof
-/

open scoped Manifold ContDiff

namespace QuantumRep

namespace SphereFour

/-- A pseudo-Anosov mapping class of the sphere with four punctures has infinite order in the
quantum representation of every large enough level, at the colour `1` and, for odd levels `p`, at
the even colour `p - 3`.

Route: Andersen, Masbaum and Ueno observe that the representation is defined over the Laurent
polynomials in `A`, that at a special root of unity it is, up to scalars, the action on the first
homology of the double cover torus, where a pseudo-Anosov class acts by a hyperbolic matrix, and
they conclude by continuity in `A` near that root and by Galois conjugation at the others.  The same
route is followed here.  The classification of mapping classes that they cite is proved for this
surface: a power of a class reads in a plane chart as a word in the twists about two circles that is
not parabolic, or the class has finite order, or it keeps one of the circles
(`Export.SphereFour.exists_word_or_keeps`), and the last two make it periodic
(`Export.SphereFour.isPeriodic_of_other_isOfFinOrder`) or reducible
(`Export.SphereFour.isReducible_of_image_circle`).  The representation is computed by a matrix
valued functional on skeins that turns the two twists into matrices over the Laurent polynomials
(`Canon.FourPuncturedSphere.exists_isTwistFunctional`), and a word that is not parabolic has a
matrix without scalar powers at every primitive root of large order
(`Canon.TwistMonodromy.exists_forall_pow_ne_smul`; Galois conjugation is
`Canon.TwistMonodromy.pow_eq_smul_of_isPrimitiveRoot`); this gives
`Export.SphereFour.exists_forall_not_isOfFinOrder_rep_of_isPseudoAnosov`.  Departure: the square of
the trace over the determinant takes the place of the spectral radius, and the representation is
followed on operators, not on the state space.  The colour `p - 3` acts as the colour `1` does
(`QuantumRep.peripheralValue_mirror`). -/
theorem rep_pow_ne_one_of_isPseudoAnosov_proved
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] (Sg : Surface.ClosedOriented S 0) {P : Finset S}
    (hP : P.card = 4) (φ : Surface.Mod Sg.orientation (P : Set S))
    (hφ : Surface.Mod.IsPseudoAnosov φ) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ A : ℂˣ, IsPrimitiveRoot A (2 * p) →
      (∀ n : ℕ, 0 < n →
        QuantumRep.rep Sg.orientation (P : Set S) A 0 (fun _ => 1) φ ^ n ≠ 1) ∧
      (Even p → 1 ∈ colours (p / 2)) ∧
      (Odd p → p - 3 ∈ evenColours p ∧ ∀ n : ℕ, 0 < n →
        QuantumRep.rep Sg.orientation (P : Set S) A 0 (fun _ => p - 3) φ ^ n ≠ 1) := by
  obtain ⟨r₀, hr₀⟩ := Export.SphereFour.exists_forall_not_isOfFinOrder_rep_of_isPseudoAnosov
    Sg.orientation Sg.isOfType hP hφ
  refine ⟨max (2 * r₀) 6, fun p hp A hA => ?_⟩
  rw [ge_iff_le, max_le_iff] at hp
  -- at the level `r` of `A ^ 4`, every colour that acts as the colour one does
  have key : ∀ r ≥ r₀, IsPrimitiveRoot (A ^ 4) r → ∀ c ∈ colours r,
      peripheralValue (A : ℂ) c = peripheralValue (A : ℂ) 1 → ∀ n : ℕ, 0 < n →
        QuantumRep.rep Sg.orientation (P : Set S) A 0 (fun _ => c) φ ^ n ≠ 1 :=
    fun r hr hA4 c hc hval n hn h =>
      hr₀ r hr A hA4 c hc hval _ (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩)
  rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
  · have hA4 : IsPrimitiveRoot (A ^ 4) r := hA.pow (by omega) (by ring)
    exact ⟨key r (by omega) hA4 1 (mem_colours.2 (by omega)) rfl,
      fun _ => mem_colours.2 (by omega), fun h => absurd h (by simp)⟩
  · have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
    have hA4 : IsPrimitiveRoot (A ^ 4) (2 * r + 1) := by
      have hA2 : IsPrimitiveRoot (A ^ 2) (2 * r + 1) := hA.pow (by omega) rfl
      rw [show A ^ 4 = (A ^ 2) ^ 2 by rw [← pow_mul]]
      exact hA2.pow_of_coprime 2 (by simp)
    refine ⟨key _ (by omega) hA4 1 (mem_colours.2 (by omega)) rfl,
      fun h => absurd h (Nat.not_even_iff_odd.2 hodd), fun _ =>
        ⟨(mem_evenColours_of_odd hodd).2 ⟨⟨r - 1, by omega⟩, by omega⟩,
          key _ (by omega) hA4 _ (mem_colours.2 (by omega)) ?_⟩⟩
    exact peripheralValue_mirror (c := 1)
      (by rw [← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]) (by omega)

end SphereFour

end QuantumRep
