import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Reversal
import Canon.Other.Proofs.Lemmas.Skein.Slide.AffineBands
import Canon.Other.Proofs.Lemmas.Skein.Slide.ThreadValue

/-!
# Decorated brackets as threaded brackets in space

The cables of a diagram of a framed link have the brackets of its parallel copies in space, since
both represent the shifts along the framings and have the same writhe. So a decorated bracket is
the bracket of the link in space threaded with the decorations.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold

namespace Canon.LinkDiagram

open Skein.SpaceBracket Skein.WritheForm

variable {R : Type*} [CommRing R] (A : Rˣ) {D : LinkDiagram} {F : SpatialFramedLink}

/-- A matching of the components that carries the linking matrix and for which the cables
represent the parallels makes the bracket of each cable that of the parallel copies. -/
theorem RepresentsFramed.evalAt_cable_eq (hD : D.RepresentsFramed F)
    (κ : D.Component ≃ Fin F.numComponents)
    (hlk : ∀ x y, D.doubledLinkingMatrix x y = 2 * F.linkingMatrix (κ x) (κ y))
    (hκ : ∀ j : Fin F.numComponents → ℕ,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ N, F.IsParallelLink j ε N → (D.cable (j ∘ κ)).Represents N)
    (j : Fin F.numComponents → ℕ) {P : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hP : F.toFramedLink.IsParallelCopies j P) :
    evalAt A (D.cable (j ∘ κ)).kauffmanBracket = linkValue A P := by
  classical
  obtain ⟨L, hL, -⟩ := hD
  obtain ⟨W⟩ := hL.nonempty_drawing
  obtain ⟨ε, ⟨Q, hQ, hN, hfr⟩, hrep⟩ := ((F.exists_straight_copies j).and (hκ j)).exists
  rw [linkValue_eq_of_isIsotopic A (hP.isIsotopic hQ)]
  obtain ⟨M, hM, hp⟩ := hrep _ hN
  obtain ⟨E, hE⟩ := (toSpatial Q).exists_representsFramed
  have hre : (D.cable (j ∘ κ)).ReidemeisterEquiv E :=
    (show (D.cable (j ∘ κ)).Represents (toSpatial Q).toLink from ⟨M, hM, hp⟩).reidemeisterEquiv
      hE.represents (toSpatial Q).toLink.isIsotopic_refl
  have hw : (D.cable (j ∘ κ)).writhe = E.writhe := by
    have h₁ := W.writhe_cable_sub_sum_mixedSign (j ∘ κ)
    have h₂ : ∀ x, D.selfWrithe x = F.framingNumber (κ x) := fun x =>
      mul_left_cancel₀ (two_ne_zero (α := ℤ))
        (by rw [← doubledLinkingMatrix_self, hlk, SpatialFramedLink.linkingMatrix, dif_pos rfl])
    have h₃ : ∑ x, D.selfWrithe x * (j ∘ κ) x = ∑ i, (j i : ℤ) * F.framingNumber i :=
      Fintype.sum_equiv κ _ _ fun x => by simp [h₂, mul_comm]
    have h₄ := hp.two_mul_totalLinkingNumber
    have h₅ : (toSpatial Q).toLink.totalLinkingNumber = M.totalLinkingNumber :=
      hM.totalLinkingNumber_eq
    have h₆ := hE.writhe_eq
    linarith
  have hb := hre.writheFactor_mul_kauffmanBracket_eq
  rw [hw] at hb
  have hU := UnorientedDiagram.RepresentsFramed.of_linkDiagram hE (UnorientedDiagram.isIso_refl _)
  rw [linkValue_eq A hU, diagramValue_eq A hU.isPlanar,
    (((Units.isUnit _).map LaurentPolynomial.C).mul
      (LaurentPolynomial.isUnit_T _)).mul_left_cancel hb]

/-- A diagram of a framed link has its components matched with those of the link so that the
bracket of each cable is that of the parallel copies of the link. -/
theorem RepresentsFramed.exists_evalAt_cable_eq (hD : D.RepresentsFramed F) :
    ∃ κ : D.Component ≃ Fin F.numComponents,
      (∀ x y, D.doubledLinkingMatrix x y = 2 * F.linkingMatrix (κ x) (κ y)) ∧
      ∀ (j : Fin F.numComponents → ℕ) (P : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        F.toFramedLink.IsParallelCopies j P →
          evalAt A (D.cable (j ∘ κ)).kauffmanBracket = linkValue A P := by
  obtain ⟨κ, hlk, hκ⟩ := hD.exists_cable_represents
  exact ⟨κ, hlk, fun j _ hP => hD.evalAt_cable_eq A κ hlk hκ j hP⟩

/-- A matching for which the brackets of the cables are those of the parallel copies carries
decorated brackets to threaded brackets. -/
theorem evalAt_decoratedBracket_eq_threadValue (κ : D.Component ≃ Fin F.numComponents)
    (hκ : ∀ (j : Fin F.numComponents → ℕ) (P : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      F.toFramedLink.IsParallelCopies j P →
        evalAt A (D.cable (j ∘ κ)).kauffmanBracket = linkValue A P)
    (P : Fin F.numComponents → Polynomial ℤ) :
    evalAt A (D.decoratedBracket (P ∘ κ)) =
      threadValue A F.toFramedLink fun c => (P c).map (Int.castRingHom R) := by
  classical
  refine Eq.trans ?_ (threadValue_eq_sum_of_subset A F.toFramedLink
    (fun c => (P c).map (Int.castRingHom R)) (s := fun c => (P c).support)
    fun c => Polynomial.support_map_subset _ _).symm
  rw [decoratedBracket, map_sum]
  refine Finset.sum_nbij' (fun i (c : Fin F.numComponents) => i (κ.symm c))
    (fun i x => i (κ x)) (fun i hi => ?_) (fun i hi => ?_)
    (fun i _ => funext fun x => congrArg i (κ.symm_apply_apply x))
    (fun i _ => funext fun c => congrArg i (κ.apply_symm_apply c)) fun i _ => ?_
  · exact Fintype.mem_piFinset.2 fun (c : Fin F.numComponents) => by
      simpa using Fintype.mem_piFinset.1 hi (κ.symm c)
  · exact Fintype.mem_piFinset.2 fun x => Fintype.mem_piFinset.1 hi (κ x)
  · refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_
      ((congrArg (fun k => evalAt A (D.cable k).kauffmanBracket)
        (funext fun x => (congrArg i (κ.symm_apply_apply x)).symm)).trans
          (hκ (i ∘ κ.symm) _ (F.toFramedLink.isParallelCopies_parallel _))))
    rw [evalAt, LaurentPolynomial.eval₂_C, map_prod]
    exact Fintype.prod_equiv κ _ _ fun x => by simp

/-- A decorated bracket is the bracket of the link in space threaded with the decorations. -/
theorem RepresentsFramed.exists_evalAt_decoratedBracket_eq (hD : D.RepresentsFramed F) :
    ∃ κ : D.Component ≃ Fin F.numComponents,
      (∀ x y, D.doubledLinkingMatrix x y = 2 * F.linkingMatrix (κ x) (κ y)) ∧
      ∀ P : Fin F.numComponents → Polynomial ℤ,
        evalAt A (D.decoratedBracket (P ∘ κ)) =
          threadValue A F.toFramedLink fun c => (P c).map (Int.castRingHom R) := by
  obtain ⟨κ, hlk, hκ⟩ := hD.exists_evalAt_cable_eq A
  exact ⟨κ, hlk, evalAt_decoratedBracket_eq_threadValue A κ hκ⟩

/-- A coloured bracket is the bracket of the link in space threaded with Chebyshev polynomials. -/
theorem RepresentsFramed.exists_evalAt_coloredBracket_eq (hD : D.RepresentsFramed F) :
    ∃ κ : D.Component ≃ Fin F.numComponents,
      (∀ x y, D.doubledLinkingMatrix x y = 2 * F.linkingMatrix (κ x) (κ y)) ∧
      ∀ c : Fin F.numComponents → ℤ,
        evalAt A (D.coloredBracket (c ∘ κ)) =
          threadValue A F.toFramedLink fun i => Polynomial.Chebyshev.S R (c i) := by
  obtain ⟨κ, hlk, h⟩ := hD.exists_evalAt_decoratedBracket_eq A
  refine ⟨κ, hlk, fun c => (h fun i => Polynomial.Chebyshev.S ℤ (c i)).trans ?_⟩
  simp [Polynomial.Chebyshev.map_S]

end Canon.LinkDiagram
