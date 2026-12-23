import Canon.Jacobi.StringLinkAlgebra
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.ConnectedGenerate
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Published3.Jacobi.StrandCoproduct
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Tests for the coproduct of the algebra of Jacobi diagrams on strands

* Values: a connected diagram is primitive, and the coproduct of a stack of two connected diagrams
  has four terms, in which the order of the stack is kept.
* Properties: the coproduct is coassociative and cocommutative, and it is the only homomorphism of
  algebras for which the connected diagrams are primitive.
* Link: it is the coproduct of diagrams on a skeleton.
-/

noncomputable section

namespace Published3.StrandCoproductSanity

open Jacobi TensorProduct TangleSpace TangleDiagram

variable (k : Type*) [CommRing k] {S : Type}

/-- Link. As a linear map this is the coproduct of diagrams on the skeleton of the strands `S`. -/
theorem strandCoproduct_eq (x : TangleSpace k (fun _ : S => SiteKind.interval)) :
    strandCoproduct k S x = tangleCoproduct k _ (fun _ => by decide) x :=
  rfl

/-- Value. A connected diagram is primitive. -/
theorem strandCoproduct_of_connected (D : TangleDiagram S) (hD : D.graph.Connected) :
    strandCoproduct k S (of k _ D) = of k _ D ⊗ₜ 1 + 1 ⊗ₜ of k _ D :=
  (splitMap_of (fun _ => by decide) _ D).trans (splitSum_of_connected _ D hD)

/-- Value. The coproduct of a connected diagram `D` on top of a connected diagram `E` has one term
for each of the four sets of components. -/
theorem strandCoproduct_of_mul_of (D E : TangleDiagram S) (hD : D.graph.Connected)
    (hE : E.graph.Connected) :
    strandCoproduct k S (of k _ D * of k _ E) =
      (of k _ D * of k _ E) ⊗ₜ 1 + of k _ D ⊗ₜ of k _ E + of k _ E ⊗ₜ of k _ D +
        1 ⊗ₜ (of k _ D * of k _ E) := by
  rw [map_mul, strandCoproduct_of_connected k D hD, strandCoproduct_of_connected k E hE, add_mul,
    mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- Value. On one strand two chords side by side are not primitive: their coproduct has the further
term `2 (θ ⊗ θ)` for the chord `θ`, which is not zero. -/
theorem strandCoproduct_two_chords_ne :
    strandCoproduct ℚ Unit (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) ≠
      (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) ⊗ₜ 1 +
        1 ⊗ₜ (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) := by
  rw [strandCoproduct_of_mul_of ℚ _ _ SmallDiagram.connected_strut SmallDiagram.connected_strut,
    Ne, add_left_inj, add_assoc, add_eq_left, ← two_smul ℚ]
  exact smul_ne_zero two_ne_zero (SmallDiagram.of_strut_tmul_of_strut_ne_zero ℚ _)

/-- Value. On three strands the tripod is the difference of the two orders in which the chords
`0 — 1` and `1 — 2` can be stacked, and the mixed terms of their coproducts cancel. -/
theorem strandCoproduct_sub_chords :
    strandCoproduct ℚ (Fin 3)
        (of ℚ _ ((SmallDiagram.strandChord (0 : Fin 3) 1).stack (SmallDiagram.strandChord 1 2)) -
          of ℚ _ ((SmallDiagram.strandChord (1 : Fin 3) 2).stack (SmallDiagram.strandChord 0 1))) =
      of ℚ _ (SmallDiagram.strandTripod (1 : Fin 3) 2 0) ⊗ₜ 1 +
        1 ⊗ₜ of ℚ _ (SmallDiagram.strandTripod (1 : Fin 3) 2 0) := by
  have h1 : (SmallDiagram.strandChord (0 : Fin 3) 1).graph.Connected := SmallDiagram.connected_strut
  have h2 : (SmallDiagram.strandChord (1 : Fin 3) 2).graph.Connected := SmallDiagram.connected_strut
  have hmul : ∀ D E : TangleDiagram (Fin 3), of ℚ (fun _ : Fin 3 => SiteKind.interval) (D.stack E) =
      of ℚ _ D * of ℚ _ E := fun D E => (stack_of_of ℚ _ _ D E).symm
  rw [← SmallDiagram.of_stack_chord_sub_of_stack_chord ℚ, hmul, hmul, map_sub,
    strandCoproduct_of_mul_of ℚ _ _ h1 h2, strandCoproduct_of_mul_of ℚ _ _ h2 h1,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

section Finite

variable [Finite S]

/-- Property. The coproduct is the only homomorphism of algebras to the tensor square for which the
connected diagrams are primitive. -/
theorem eq_strandCoproduct
    {f : TangleSpace k (fun _ : S => SiteKind.interval) →ₐ[k]
      TangleSpace k (fun _ : S => SiteKind.interval) ⊗[k]
        TangleSpace k (fun _ : S => SiteKind.interval)}
    (hf : ∀ D : TangleDiagram S, D.graph.Connected → f (of k _ D) = of k _ D ⊗ₜ 1 + 1 ⊗ₜ of k _ D) :
    f = strandCoproduct k S := by
  classical
  have := Fintype.ofFinite S
  refine AlgHom.ext_of_adjoin_eq_top (FurtherTheory.StringLinkIntegral.adjoin_connected k S) ?_
  rintro _ ⟨D, hD, rfl⟩
  exact (hf D hD).trans (strandCoproduct_of_connected k D hD).symm

/-- Property. The coproduct is coassociative. -/
theorem strandCoproduct_coassoc (x : TangleSpace k (fun _ : S => SiteKind.interval)) :
    Algebra.TensorProduct.assoc k k k _ _ _
        (Algebra.TensorProduct.map (strandCoproduct k S) (AlgHom.id k _) (strandCoproduct k S x)) =
      Algebra.TensorProduct.map (AlgHom.id k _) (strandCoproduct k S) (strandCoproduct k S x) := by
  classical
  have := Fintype.ofFinite S
  refine AlgHom.congr_fun (φ₁ := (Algebra.TensorProduct.assoc k k k _ _ _).toAlgHom.comp
      ((Algebra.TensorProduct.map (strandCoproduct k S) (AlgHom.id k _)).comp
        (strandCoproduct k S)))
    (φ₂ := (Algebra.TensorProduct.map (AlgHom.id k _) (strandCoproduct k S)).comp
      (strandCoproduct k S))
    (AlgHom.ext_of_adjoin_eq_top (FurtherTheory.StringLinkIntegral.adjoin_connected k S) ?_) x
  rintro _ ⟨D, hD, rfl⟩
  simp [strandCoproduct_of_connected k D hD, TensorProduct.add_tmul, TensorProduct.tmul_add,
    Algebra.TensorProduct.one_def, add_assoc]

/-- Property. The coproduct is cocommutative. -/
theorem strandCoproduct_comm (x : TangleSpace k (fun _ : S => SiteKind.interval)) :
    Algebra.TensorProduct.comm k _ _ (strandCoproduct k S x) = strandCoproduct k S x := by
  classical
  have := Fintype.ofFinite S
  refine AlgHom.congr_fun (φ₁ := (Algebra.TensorProduct.comm k _ _).toAlgHom.comp
      (strandCoproduct k S)) (φ₂ := strandCoproduct k S)
    (AlgHom.ext_of_adjoin_eq_top (FurtherTheory.StringLinkIntegral.adjoin_connected k S) ?_) x
  rintro _ ⟨D, hD, rfl⟩
  simp [strandCoproduct_of_connected k D hD, add_comm]

end Finite

end Published3.StrandCoproductSanity

end
