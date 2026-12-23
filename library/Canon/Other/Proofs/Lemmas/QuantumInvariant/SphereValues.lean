import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyCircleValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentationExamples
import Canon.Other.Proofs.QuantumInvariant.WRT.Pair

/-!
# The invariants of the three-sphere and of the product of the circle and the sphere

Crossingless circles presenting both manifolds with the empty link give `η` and one.

## Main results

* `Canon.orientedSphereThree_isPairValue_empty`
* `Canon.circleTimesSphereManifold_isPairValue_empty`
-/

noncomputable section

open Finset
open scoped Manifold ContDiff

namespace Canon

namespace LinkDiagram

/-- The Kirby colour on crossingless circles, all of them marked. -/
theorem pairBracket_circles_univ (n p : ℕ) :
    (circles n).pairBracket p univ =
      (∑ i ∈ range ((p - 1) / 2), unknotColourValue (bhmvColour p i) ^ 2) ^
        Fintype.card (circles n).Component := by
  have h : ∀ c : {x // x ∈ (univ : Finset (circles n).Component)} → Fin ((p - 1) / 2),
      (∏ x, unknotColourValue (bhmvColour p (c x))) *
          (circles n).coloredBracket
            (fun x => if h : x ∈ univ then (bhmvColour p (c ⟨x, h⟩) : ℤ) else 1) =
        ∏ x, unknotColourValue (bhmvColour p (c x)) ^ 2 := fun c => by
    rw [coloredBracket_of_numCrossings_eq_zero (circles n) rfl,
      ← (Equiv.subtypeUnivEquiv (α := (circles n).Component) mem_univ).prod_comp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [unknotColourValue, sq, ← Polynomial.eval_map, Polynomial.Chebyshev.map_S,
      Equiv.subtypeUnivEquiv]
  rw [pairBracket, Finset.sum_congr rfl fun c _ => h c, ← Fintype.prod_sum
    (fun _ (j : Fin ((p - 1) / 2)) => unknotColourValue (bhmvColour p j) ^ 2),
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_univ,
    Fin.sum_univ_eq_sum_range (fun i => unknotColourValue (bhmvColour p i) ^ 2)]

/-- `η² ⟨ω⟩` of the flat unknot is one. -/
theorem so3Eta_sq_mul_sum_sq {p : ℕ} (hp : 3 ≤ p) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) :
    so3Eta p a ^ 2 * bracketEval a
      (∑ i ∈ range ((p - 1) / 2), unknotColourValue (bhmvColour p i) ^ 2) = 1 := by
  have hsum : ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) ^ 2 * bracketEval a
      (∑ i ∈ range ((p - 1) / 2), unknotColourValue (bhmvColour p i) ^ 2) = -(p : ℂ) := by
    rcases Nat.even_or_odd p with he | ho
    · simp only [bhmvColour, if_pos he]
      exact sq_mul_sum_unknotColourValue_sq ha hp
    · simp only [bhmvColour, if_neg (Nat.not_even_iff_odd.2 ho)]
      exact sq_mul_sum_even_unknotColourValue_sq ha ho (by omega)
  have hd : (Complex.I * ((Real.sqrt (p : ℝ) : ℝ) : ℂ)) ^ 2 = -(p : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt p.cast_nonneg]
    simp
  rw [so3Eta, div_pow, hd, div_mul_eq_mul_div, hsum,
    div_self (neg_ne_zero.2 (Nat.cast_ne_zero.2 (by omega)))]

/-- Crossingless circles have signature zero. -/
theorem subSignature_eq_zero (D : LinkDiagram) (S : Finset D.Component)
    (h : D.doubledLinkingMatrix = 0) : D.subSignature S = 0 := by
  have hr : IntegralForm.realForm (D.doubledLinkingMatrix.submatrix
      (fun x : S => x.1) fun x => x.1) = 0 := by
    rw [h]
    ext v
    simp [IntegralForm.realForm, Matrix.toQuadraticForm']
  rw [subSignature, IntegralForm.signature, hr, ← sigPos_neg, neg_zero, sub_self]

end LinkDiagram

open LinkDiagram

variable {p : ℕ} {a : ℂˣ}

/-- The three-sphere with the empty link has the value `η`. -/
theorem orientedSphereThree_isPairValue_empty (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) :
    ∃ L : FramedLink (𝓡 3) orientedSphereThree.carrier, L.support = ∅ ∧
      orientedSphereThree.IsPairValue p a L (so3Eta p a) := by
  obtain ⟨hF, strand, hv⟩ := KnotExample.circles_isProjectionOf_unlink 0
  have := isEmpty_component_circles_zero
  refine ⟨_, Set.iUnion_eq_empty.2 fun i => i.elim0, ⟨hp, ha⟩, circles 0, ∅,
    LinkPresentationExamples.threeSphere_isLinkPresentedBy hF hv
      (LinkPresentationExamples.circlesEquiv 0) (fun v => v.1.elim0), ?_⟩
  rw [pairValue, subSignature_eq_zero _ _ (Matrix.ext fun i => isEmptyElim i),
    ← Subsingleton.elim univ ∅, pairBracket_circles_univ, Finset.card_univ, Fintype.card_eq_zero]
  simp

/-- The product of the circle and the sphere with the empty link has the value one. -/
theorem circleTimesSphereManifold_isPairValue_empty (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) :
    CircleSurgery.circleTimesSphereManifold.IsPairValue p a (.emptyLink (𝓡 3) _) 1 := by
  have hc : Fintype.card (circles 1).Component = 1 := by decide +kernel
  refine ⟨⟨hp, ha⟩, circles 1, univ,
    LinkPresentationExamples.circleTimesSphere_isLinkPresentedBy, ?_⟩
  rw [pairValue, subSignature_eq_zero _ _ (by decide +kernel), Finset.card_univ,
    pairBracket_circles_univ, hc, neg_zero, zpow_zero, mul_one, pow_one]
  exact (so3Eta_sq_mul_sum_sq hp ha).symm

end Canon

end
