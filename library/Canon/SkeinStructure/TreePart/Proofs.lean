/-
Proof that the Kontsevich integral of a zero-framed knot has no tree part.
-/
import Canon.SkeinStructure.TreePart.Statements
import Canon.Lemmas.Jacobi.OneLoop.LoopPart
import Canon.Lemmas.SkeinStructure.TreePart.Strut
import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral

/-!
# Proof: the part without loops

The logarithm of the preimage of the integral is a series of connected diagrams without a term of
degree one, and a connected diagram with one colour, a vertex and more legs than vertices has a
vertex carrying two legs, hence vanishes.

## Main results

* `SkeinStructure.openIntegral_treePart_eq_zero_proved`
-/

open scoped Manifold
open Jacobi

noncomputable section

-- The statement is elaborated without `TopCat.of.chartedSpace` in scope; with it the space
-- `ℝ³` gets its structure of a manifold over itself by another path.
attribute [local instance 2000] chartedSpaceSelf

namespace SkeinStructure

/-- A series of open diagrams with one colour has no part without loops in degree two or more. -/
theorem component_loopPart_zero_eq_zero {k : Type*} [Field k] [CharZero k] [Invertible (2 : k)]
    (x : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.asterisk))
    {d : ℕ} (hd : 2 ≤ d) : GradedCompletion.component _ d (loopPart k 0 x) = 0 := by
  rw [loopPart, GradedCompletion.component_mapL]
  refine LinearMap.mem_ker.mp (Submodule.span_le.mpr ?_ (GradedCompletion.component_mem d x))
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, loopComponent_of]
  split_ifs with h
  · have hV := h.2
    obtain ⟨v⟩ : Nonempty D.V :=
      Fintype.card_pos_iff.mp (by unfold TangleDiagram.degree at hD; omega)
    exact of_eq_zero_of_card_lt D h.1 v (by omega)
  · rfl

/-- **A zero-framed knot has no tree part**, proved.

Route: the integral is group-like, so the logarithm of its preimage is a series of connected
diagrams (`Kontsevich.component_log_symmetrizationInverse_mem_connectedSpan`); a connected tree of
degree at least two vanishes by antisymmetry at a vertex with two legs
(`Jacobi.of_eq_zero_of_card_lt`), and the term of degree one is half the framing times the strut
(`SkeinStructure.component_one_eq_smul_strut`), the symmetrization being bijective
(`Jacobi.completedSymmetrization_bijective`).
Departure: none.
Catalogue: qt-thm-w-step-tree-part-knot-vanishes -/
theorem openIntegral_treePart_eq_zero_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) :
    GradedCompletion.component _ 0 (Kontsevich.openIntegral K) = 1 ∧
      loopPart ℂ 0 (GradedCompletion.log (Kontsevich.openIntegral K)) = 0 ∧
      (∀ (k : Type) [Field k] [CharZero k] [Invertible (2 : k)]
        (x : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.asterisk))
        (d : ℕ), 2 ≤ d → GradedCompletion.component _ d (loopPart k 0 x) = 0) ∧
      GradedCompletion.component _ 1 (GradedCompletion.log (Kontsevich.openIntegral K)) = 0 ∧
      ∀ (w : Fin 1 → ℤ),
        (∃! Y : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk),
          completedSymmetrization ℂ Y =
            ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K w)) ∧
        ∀ Y : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk),
          completedSymmetrization ℂ Y =
              ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K w) →
            GradedCompletion.component _ 1 Y = ((w 0 : ℂ) / 2) • strut ℂ := by
  have h1 : GradedCompletion.component _ 1
      (GradedCompletion.log (Kontsevich.openIntegral K)) = 0 := by
    rw [GradedCompletion.component_one_log, component_one_eq_smul_strut K 0
      (Y := Kontsevich.openIntegral K) (completedSymmetrization_openIntegral K hK)
      SmallDiagram.strut rfl rfl]
    simp
  simp only [openIntegral_eq K hK] at h1 ⊢
  refine ⟨Kontsevich.component_zero_symmetrizationInverse
    (Kontsevich.finalFramedIntegral_apply_zero K 0),
    loopPart_zero_eq_zero (Kontsevich.component_log_symmetrizationInverse_mem_connectedSpan
      (Kontsevich.finalFramedIntegral_apply_zero K 0)
      (Kontsevich.isComulSquare_finalFramedIntegral hK 0)) h1,
    fun k _ _ _ x d hd => component_loopPart_zero_eq_zero x hd, h1, fun w => ?_⟩
  exact ⟨(completedSymmetrization_bijective ℂ).existsUnique _,
    fun Y hY => component_one_eq_smul_strut K w hY _ rfl rfl⟩

end SkeinStructure

end
