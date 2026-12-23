import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.KirbyShell
import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour

/-!
# Kirby brackets as threaded brackets in space

The bracket of a diagram coloured by the Kirby colour, of all or of the even colours, is at a unit
of `ℂ` the bracket of the framed link in space threaded with that colour.
-/

noncomputable section

open scoped Manifold

namespace Canon.LinkDiagram.RepresentsFramed

open Skein.SpaceBracket

variable {D : LinkDiagram} {F : SpatialFramedLink} (hD : D.RepresentsFramed F) (a : ℂˣ)
include hD

/-- The Kirby bracket is the bracket threaded with `∑_{i<N} ⟨e_i⟩ e_i`. -/
theorem bracketEval_kirbyBracket_eq (N : ℕ) :
    bracketEval a (D.kirbyBracket N) = threadValue a F.toFramedLink fun _ =>
      ∑ i : Fin N, bracketEval a (unknotColourValue i) •
        Polynomial.Chebyshev.S ℂ ((i : ℕ) : ℤ) := by
  obtain ⟨κ, -, h⟩ := hD.exists_evalAt_coloredBracket_eq a
  rw [threadValue_sum, kirbyBracket, map_sum]
  refine Fintype.sum_equiv (κ.arrowCongr (Equiv.refl _)) _ _ fun c => ?_
  rw [map_mul, map_prod, ← κ.symm.prod_comp]
  congr 1
  exact ((congrArg (evalAt a) (congrArg D.coloredBracket (funext fun x => by simp))).trans
    (h fun i => ((c (κ.symm i) : ℕ) : ℤ)))

/-- The bracket of even colours is the bracket threaded with the Kirby colour of even colours. -/
theorem bracketEval_evenKirbyBracket_eq (r : ℕ) :
    bracketEval a (D.evenKirbyBracket r) = threadValue a F.toFramedLink fun _ =>
      ProductToSum.evenKirbyColour a ((r - 1) / 2) := by
  have hw : ∀ i : ℕ, bracketEval a (unknotColourValue i) = ProductToSum.circleWeight a i :=
      fun i => by
    rw [unknotColourValue, ProductToSum.circleWeight, ← Polynomial.eval₂_at_apply,
      ← Polynomial.eval_map, Polynomial.Chebyshev.map_S]
    congr 1
    simp [circleValue, bracketEval, LaurentPolynomial.eval₂_T]
  obtain ⟨κ, -, h⟩ := hD.exists_evalAt_coloredBracket_eq a
  have hΩ : ProductToSum.evenKirbyColour a ((r - 1) / 2) = ∑ i : Fin ((r - 1) / 2),
      bracketEval a (unknotColourValue (2 * (i : ℕ))) •
        Polynomial.Chebyshev.S ℂ (2 * ((i : ℕ) : ℤ)) := by
    simp only [ProductToSum.evenKirbyColour, ← Polynomial.smul_eq_C_mul, hw, Nat.cast_mul,
      Nat.cast_ofNat, ← Fin.sum_univ_eq_sum_range]
  rw [hΩ, threadValue_sum, evenKirbyBracket, map_sum]
  refine Fintype.sum_equiv (κ.arrowCongr (Equiv.refl _)) _ _ fun c => ?_
  rw [map_mul, map_prod, ← κ.symm.prod_comp]
  congr 1
  exact ((congrArg (evalAt a) (congrArg D.coloredBracket (funext fun x => by simp))).trans
    (h fun i => 2 * ((c (κ.symm i) : ℕ) : ℤ)))

end Canon.LinkDiagram.RepresentsFramed
