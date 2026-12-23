/-
The standard form of the associator independence of the combinatorial Kontsevich integral.
-/
import Canon.StandardForms.AssociatorIndependence
import Canon.Kontsevich.FramedLink

/-!
# Associator independence of the combinatorial Kontsevich integral: statement

* `StandardForms.AssociatorIndependence.tangleIntegral_associator_conjugate`: the integrals of a
  tangle for two associators are conjugate by elements of the two outer words, and those of links
  coincide.
-/

open StrandChord
open scoped Manifold

namespace StandardForms.AssociatorIndependence

/-- **Associator independence of the combinatorial Kontsevich integral.**  For two associators
`Φ`, `Φ'` over a field of characteristic zero there is, for every bracketed word of signs `w`, an
invertible `F w` in the completed algebra on `|w|` strands, `1` for the empty word, such that
`Z_Φ'(T) = F u · Z_Φ(T) · (F v)⁻¹` for every decomposed diagram of every tangle from `u` to `v`.
For every framed oriented link `L` there is a diagram, and on each diagram of `L` the two
integrals coincide, as do the values at the unknot `ν`, the integrals with `ν⁻¹` joined once to
every component and those with `ν⁻¹` joined once for each maximum; the latter agree on any two
diagrams of `L`.

Catalogue: qt-thm-w-std-associator-independence-of-the-combinatorial-kon

See more: cdm-vassiliev-book p.315
Convention: associators are non-degenerate (deleting a strand gives 1), as in the book (p.311), else the statement, as we formalise it, fails in Lean: twisting each strand by a two-chord exponential changes only Z; tangles are decomposed blackboard diagrams; ν is the hump's value; one ν⁻¹ per component differs, as we read it, from the pages' ν^{s_i}. -/
theorem tangleIntegral_associator_conjugate {K : Type*} [Field K] [CharZero K]
    (Φ Φ' : CompletedChordAlgebra K (Fin 3)) (hΦ : IsGroupLikeAssociator K Φ)
    (hΦ' : IsGroupLikeAssociator K Φ') :
    ∃ F : (w : NonAssocWord Bool) → (CompletedChordAlgebra K (Fin (NonAssocWord.length w)))ˣ,
      F 1 = 1 ∧
      (∀ (u v : NonAssocWord Bool) (a c : ℕ) (T : TangleDiagram u v a c),
        T.integral Φ' =
          T.stackTop (F u).val (T.stackBottom ((F v)⁻¹).val (T.integral Φ))) ∧
      ∀ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
        (∃ D : Kontsevich.ParenthesizedDiagram k, D.Presents L) ∧
        ∀ D : Kontsevich.ParenthesizedDiagram k, D.Presents L →
          D.combinatorialIntegral Φ = D.combinatorialIntegral Φ' ∧
          Kontsevich.ParenthesizedDiagram.humpValue Φ =
            Kontsevich.ParenthesizedDiagram.humpValue Φ' ∧
          connectedSumEach (fun _ => Ring.inverse (Kontsevich.ParenthesizedDiagram.humpValue Φ))
              (D.combinatorialIntegral Φ) =
            connectedSumEach (fun _ => Ring.inverse (Kontsevich.ParenthesizedDiagram.humpValue Φ'))
              (D.combinatorialIntegral Φ') ∧
          unknotNormalizedIntegral D Φ = unknotNormalizedIntegral D Φ' ∧
          ∀ D' : Kontsevich.ParenthesizedDiagram k, D'.Presents L →
            D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ' := by
  sorry

end StandardForms.AssociatorIndependence
