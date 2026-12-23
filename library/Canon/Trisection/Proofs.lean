/-
Proofs of the theorems of Chaidez, Cotler and Cui on Hopf triplets and 4-manifolds.
-/
import Canon.HandleCalculus.Trisection.Proofs
import Canon.Lemmas.HandleCalculus.Cosemisimple
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Extending.Proved
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Main
import Canon.Lemmas.HandleCalculus.Triplets.TraceIntegrals
import Canon.Trisection.Proofs.Loose.RegularInput
import Canon.Trisection.Proofs.Move.Determines
import Canon.Trisection.Proofs.Move.Uniqueness
import Canon.Trisection.Statements

/-!
# Invariants of 4-manifolds from Hopf triplets: proofs

## Main results

* `Trisection.exists_normalisation_isMove_invariant_proved`
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Trisection

section Invariance

open HandleCalculus

/-- **Hopf triplet state sums on trisection diagrams give 4-manifold invariants**, proved.

Route: involutive and cosemisimple algebras by the theorems of Larson and Radford
(`Hopf.isInvolutory_of_isSemisimpleRing`, `HandleCalculus.isSemisimpleRing_dual`).  The properties
of the bracket are `HandleCalculus.contraction_eq_of_isDiffeomorphic`,
`HandleCalculus.contraction_eq_of_isIsotopic` (in place of the lemma on two- and three-point moves,
any two markings of one system are related, `HandleCalculus.HasLooseValue.unique`),
`HandleCalculus.contraction_eq_of_isHandleSlide` and
`HandleCalculus.contraction_eq_mul_of_isSumMaps`.  The existence of trisections and their stable
uniqueness of Gay and Kirby are `HandleCalculus.exists_isTrisection_and_stably_unique_proved`,
with balanced diagrams by `HandleCalculus.exists_balanced_diagram`; that a diagram determines its
manifold, for which Laudenbach and Poénaru are cited, is
`HandleCalculus.diffeomorphic_of_isDiagramOf`, over the rigidity
`HandleCalculus.diffeomorphic_of_areSlideRelated` and the extension
`HandleCalculus.boundaryMapsExtend`; balanced diagrams of one manifold are related by moves
(`HandleCalculus.eqvGen_of_isDiagramOf`).  Departures: no cube root of the stabilising number is
taken; instead each of its three blocks is charged to one parameter
(`HandleCalculus.normalisation`), so that all diagrams, also those with unequal parameters, compare
through stabilisations of trisections (`HandleCalculus.normalisation_mul_eq_of_isDiagramOf`), and
moves are seen to change the parameters as they must by a sign bracket
(`HandleCalculus.pairKernel_eq`). -/
theorem exists_normalisation_isMove_invariant_proved {A B C : Type} [Ring A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ A] [Ring B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ B] [Ring C]
    [HopfAlgebra ℂ C] [FiniteDimensional ℂ C] [IsSemisimpleRing A] [IsSemisimpleRing B]
    [IsSemisimpleRing C] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ)
    (R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ) (h : Hopf.IsTriplet P Q R) :
    (Hopf.IsInvolutory ℂ A ∧ Hopf.IsInvolutory ℂ B ∧ Hopf.IsInvolutory ℂ C) ∧
    (HandleCalculus.IsCosemisimple ℂ A ∧ HandleCalculus.IsCosemisimple ℂ B ∧
      HandleCalculus.IsCosemisimple ℂ C) ∧
    ((∃! Λ : A, FurtherTheory.IsTwoSidedIntegral ℂ Λ ∧
        Coalgebra.counit (R := ℂ) Λ = 1) ∧
      (∃! Λ : B, FurtherTheory.IsTwoSidedIntegral ℂ Λ ∧
        Coalgebra.counit (R := ℂ) Λ = 1) ∧
      ∃! Λ : C, FurtherTheory.IsTwoSidedIntegral ℂ Λ ∧
        Coalgebra.counit (R := ℂ) Λ = 1) ∧
    (∀ T : Diagram, ∃ D : Code T.genus, IsCode T D) ∧
    (∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
      ConnectedSpace X.carrier →
        ∃ T : Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ IsDiagramOf T X) ∧
    (∀ (T : Diagram) (X X' : Manifold.OrientedManifold.{0} (𝓡 4)),
      IsDiagramOf T X → IsDiagramOf T X' →
        ∃ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier, X.orientation.Preserves X'.orientation ψ) ∧
    (∀ (T T' : Diagram) (X X' : Manifold.OrientedManifold.{0} (𝓡 4)),
      CompactSpace X.carrier → ConnectedSpace X.carrier →
      CompactSpace X'.carrier → ConnectedSpace X'.carrier →
      (∃ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier, X.orientation.Preserves X'.orientation ψ) →
      IsDiagramOf T X → IsDiagramOf T' X' →
      T.k 0 = T.k 1 → T.k 1 = T.k 2 → T'.k 0 = T'.k 1 → T'.k 1 = T'.k 2 →
        Relation.EqvGen (fun S S' => IsDiffeomorphic S S' ∨ IsIsotopic S S' ∨ IsMove S S') T T') ∧
    (∀ (T T' : Diagram) (D : Code T.genus) (D' : Code T'.genus),
      IsDiffeomorphic T T' → IsCode T D → IsCode T' D' → D.bracket P Q R = D'.bracket P Q R) ∧
    (Code.stabilising.bracket P Q R ≠ 0 →
      ∃ N : ℕ → (Fin 3 → ℕ) → ℂ, (∀ g k, N g k ≠ 0) ∧
        (∀ (T T' : Diagram) (D : Code T.genus) (D' : Code T'.genus),
          IsDiffeomorphic T T' ∨ IsIsotopic T T' ∨ IsMove T T' → IsCode T D → IsCode T' D' →
            N T.genus T.k * D.bracket P Q R = N T'.genus T'.k * D'.bracket P Q R) ∧
        ∀ (T T' : Diagram) (X X' : Manifold.OrientedManifold.{0} (𝓡 4)),
          CompactSpace X.carrier → ConnectedSpace X.carrier →
          CompactSpace X'.carrier → ConnectedSpace X'.carrier →
          (∃ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier,
            X.orientation.Preserves X'.orientation ψ) →
          IsDiagramOf T X → IsDiagramOf T' X' →
          T.k 0 = T.k 1 → T.k 1 = T.k 2 → T'.k 0 = T'.k 1 → T'.k 1 = T'.k 2 →
          ∀ (D : Code T.genus) (D' : Code T'.genus), IsCode T D → IsCode T' D' →
            N T.genus T.k * D.bracket P Q R = N T'.genus T'.k * D'.bracket P Q R) := by
  have hrig : ∀ (S : Diagram) (Y Y' : Manifold.OrientedManifold.{0} (𝓡 4)),
      IsDiagramOf S Y → IsDiagramOf S Y' →
        ∃ ψ : Y.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y'.carrier, Y.orientation.Preserves Y'.orientation ψ :=
    fun _ _ _ => diffeomorphic_of_isDiagramOf
      (fun _ _ => diffeomorphic_of_areSlideRelated boundaryMapsExtend)
  have hU : ∀ (Y : Manifold.OrientedManifold.{0} (𝓡 4)), CompactSpace Y.carrier →
      ConnectedSpace Y.carrier → StablyUnique Y :=
    fun Y _ _ => (exists_isTrisection_and_stably_unique_proved Y).2
  refine ⟨⟨Hopf.isInvolutory_of_isSemisimpleRing ℂ A, Hopf.isInvolutory_of_isSemisimpleRing ℂ B,
      Hopf.isInvolutory_of_isSemisimpleRing ℂ C⟩,
    ⟨Coalg.isSemisimpleRing_dual_iff.1 (isSemisimpleRing_dual ℂ A),
      Coalg.isSemisimpleRing_dual_iff.1 (isSemisimpleRing_dual ℂ B),
      Coalg.isSemisimpleRing_dual_iff.1 (isSemisimpleRing_dual ℂ C)⟩,
    ⟨(existsUnique_congr fun _ => and_assoc).2 (existsUnique_integral ℂ A),
      (existsUnique_congr fun _ => and_assoc).2 (existsUnique_integral ℂ B),
      (existsUnique_congr fun _ => and_assoc).2 (existsUnique_integral ℂ C)⟩,
    fun T => HandleCalculus.exists_isCode T, fun X _ _ => HandleCalculus.exists_balanced_diagram X,
    hrig, fun T T' X X' hc hx _ _ ⟨ψ, hψ⟩ hT hT' h₀ h₁ h₀' h₁' =>
      eqvGen_of_isDiagramOf (hU X hc hx) ψ hψ hT hT' fun i j => by
        fin_cases i <;> fin_cases j <;> simp_all, ?_⟩
  have hS := Hopf.isInvolutory_of_isSemisimpleRing ℂ A
  have hS' := Hopf.isInvolutory_of_isSemisimpleRing ℂ B
  have hS'' := Hopf.isInvolutory_of_isSemisimpleRing ℂ C
  simp only [Code.bracket_eq_stateSum]
  have hb := isBracketInput_regularElement h
  have hf := colourFactor_regularElement_ne_zero hS hS' hS''
  refine ⟨fun T T' D D' hT hD hD' => contraction_eq_of_isDiffeomorphic hb hT hD hD', fun hs =>
    ⟨fun _ n => normalisation P Q R _ _ _ n, fun _ n => normalisation_ne_zero hs n,
      fun T T' D D' hT hD hD' => normalisation_mul_eq_of_isMove hb hf hs hT hD hD',
      fun T T' X X' hc hx _ _ ⟨ψ, hψ⟩ hT hT' _ _ _ _ D D' hD hD' =>
        normalisation_mul_eq_of_isDiagramOf (hU X hc hx) hb hf hs ψ hψ hT hT' hD hD'⟩⟩

end Invariance

end Trisection

end
