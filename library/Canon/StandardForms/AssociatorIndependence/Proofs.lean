/-
Proof of the standard form of the associator independence of the combinatorial Kontsevich
integral.
-/
import Canon.StandardForms.AssociatorIndependence.Statements
import Canon.StandardForms.AssociatorIndependence.Proofs.Links
import Canon.Lemmas.StandardForms.AssociatorIndependence.Conjugation
import Canon.Lemmas.StandardForms.AssociatorIndependence.Bead
import Canon.Lemmas.StandardForms.AssociatorIndependence.Reading
import Canon.Lemmas.StrandChord.TwistInduction

/-!
# Associator independence of the combinatorial Kontsevich integral: proof

* `StandardForms.AssociatorIndependence.tangleIntegral_associator_conjugate_proved`.
-/

open StrandChord
open scoped Manifold

-- The statement is elaborated without `TopCat.of.chartedSpace` in scope; with it the space
-- `ℝ³` gets its structure of a manifold over itself by another path.
attribute [local instance 2000] chartedSpaceSelf

namespace StandardForms.AssociatorIndependence

/-- The gluing in any reading of the components is the gluing along the walks. -/
theorem TangleDiagram.glueClass_reading {R : Type*} [CommRing R] {u v : NonAssocWord Bool}
    {a c : ℕ} (T : TangleDiagram u v a c) {w : Fin a ⊕ Fin c → List (ℕ × ℕ)}
    (hw : T.IsReading w) :
    T.glueClass w =
      (T.glueClass T.walk : CompletedChordAlgebra R T.Strand →ₗ[R] TangleSeries R a c) :=
  (mk_glue_eq_of_isRotated Subtype.val_injective T.nodup_walk T.mem_walk_componentAt hw.arc
    hw.circle T.turnAt).symm

/-- Two associators differ by a twist whose element has a bead at a cap with an inverse square
root. -/
theorem exists_bundle_twist {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ Φ' : CompletedChordAlgebra R (Fin 3)} (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ') :
    ∃ (P : Bundle R) (φ : (CompletedChordAlgebra R (Fin 3))ˣ),
      φ.val = Φ ∧ (P.twisted φ).val = Φ' := by
  obtain ⟨F, hsym, h₀, h₁, hF⟩ := exists_symmetric_twist R hΦ hΦ'
  obtain ⟨g, -, hg₁, hg₂⟩ := exists_bead F hsym h₀
  refine ⟨⟨F, g, hsym, h₀, h₁, hg₁, hg₂⟩, ⟨Φ, _, hΦ.mul_permute, hΦ.permute_mul⟩, rfl, ?_⟩
  rw [Bundle.val_twisted, hF]

/-- **Associator independence of the combinatorial Kontsevich integral**, proved.

Route: two associators differ by a symmetric twist `F` with both deletions `1`
(`StrandChord.exists_symmetric_twist`).  The element of a bracketed word is the inverse of the
product of cabled copies of `F` along the brackets, corrected on every strand by an inverse
square root of the bead of `F` at a cap.  Where the source only says that the statement is easy
on the building blocks, this product is carried down level by level
(`TangleDiagram.map_levels`), every circle being cut outside the level.  For links the integral
of tangles is not used: the two integrals agree without framing and have the same degree-one
term, as an associator has none (`link_integrals_eq`). -/
theorem tangleIntegral_associator_conjugate_proved {K : Type*} [Field K] [CharZero K]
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
  obtain ⟨P, φ, rfl, rfl⟩ := exists_bundle_twist hΦ.toIsAssociator hΦ'.toIsAssociator
  exact ⟨P.wordUnit, P.wordUnit_one,
    fun _ _ _ _ T => T.integral_twisted P φ fun _ hw => T.glueClass_reading hw,
    fun k L => link_integrals_eq hΦ hΦ' k L⟩

end StandardForms.AssociatorIndependence
