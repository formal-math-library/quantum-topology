import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.StateSum
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour

/-!
# The Kirby coloured bracket of a mirror image

Mirroring twice gives the diagram back, and the Kirby coloured bracket of a mirror image is that
of the diagram with `A` and `A⁻¹` exchanged.
-/

noncomputable section

open LaurentPolynomial

namespace Canon

/-- Evaluating an inverted polynomial evaluates at the inverse. -/
theorem bracketEval_invert (a : ℂˣ) (P : ℤ[T;T⁻¹]) :
    bracketEval a (invert P) = bracketEval a⁻¹ P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n c => simp [bracketEval, LaurentPolynomial.invert_T]

/-- The value of a coloured unknot is symmetric in `A` and `A⁻¹`. -/
theorem invert_unknotColourValue (i : ℕ) : invert (unknotColourValue i) = unknotColourValue i := by
  have e := (Polynomial.eval₂_hom (invert (R := ℤ)).toRingHom circleValue
    (p := Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ))).symm
  rw [← Polynomial.eval_map, Polynomial.Chebyshev.map_S] at e
  simpa [unknotColourValue, UnorientedDiagram.invert_circleValue] using e

namespace LinkDiagram

/-- The mirror image of the mirror image is the diagram. -/
theorem mirror_mirror (D : LinkDiagram) : D.mirror.mirror = D := by
  obtain ⟨⟨n, f, e, he, hne⟩, pos, hout⟩ := D
  simp only [mirror, UnorientedDiagram.rotate, LinkDiagram.mk.injEq, UnorientedDiagram.mk.injEq,
    Bool.not_not, heq_eq_eq, true_and, and_true]
  refine Equiv.ext fun x => ?_
  obtain ⟨c, s⟩ := x
  simp only [UnorientedDiagram.rotateSlots, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.symm,
    Equiv.toFun_as_coe]
  have h : ∀ p : Bool,
      (if p = false then (3 : Fin 4) else 1) + (if p = true then 3 else 1) = 0 := by decide
  have h' : ∀ p : Bool,
      (if p = true then (3 : Fin 4) else 1) + (if p = false then 3 else 1) = 0 := by decide
  simp [add_assoc, sub_sub, h, h']

/-- The Kirby coloured bracket of the mirror image is that of the diagram at `A⁻¹`. -/
theorem kirbyBracket_mirror (D : LinkDiagram) (N : ℕ) :
    D.mirror.kirbyBracket N = invert (D.kirbyBracket N) := by
  obtain ⟨κ, h⟩ := D.exists_coloredBracket_mirror
  rw [kirbyBracket, kirbyBracket, map_sum]
  refine (Fintype.sum_equiv (κ.arrowCongr (Equiv.refl (Fin N))) _ _ fun c => ?_).symm
  rw [map_mul, map_prod, ← h, ← κ.prod_comp]
  simp [Equiv.arrowCongr, Function.comp_def, invert_unknotColourValue]

end LinkDiagram

end Canon

end
