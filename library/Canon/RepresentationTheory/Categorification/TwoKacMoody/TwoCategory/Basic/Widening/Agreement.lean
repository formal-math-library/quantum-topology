import Canon.RepresentationTheory.Categorification.TwoKacMoody.TwoCategory.Basic

namespace Matrix.RootDatum

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}

/-- The weight morphism sends the generator `E_s = (s, 1)` to `α_s` (in `Multiplicative X`):
the printed ⸢`Es ↦ αs`⸣.
See more: Rouquier, *2-Kac–Moody algebras*, §4.1.3, prose, p. 34. -/
theorem weightHom_of_one (D : C.RootDatum X Y) (s : I) :
    D.weightHom (FreeMonoid.of (s, 1)) = Multiplicative.ofAdd (D.simpleRoot s) := by
  rw [weightHom, FreeMonoid.lift_eval_of]
  simp [signedRoot]

/-- The weight morphism sends the generator `F_s = (s, -1)` to `-α_s` (in `Multiplicative X`):
the printed ⸢`Fs ↦ −αs`⸣.
See more: Rouquier, *2-Kac–Moody algebras*, §4.1.3, prose, p. 34. -/
theorem weightHom_of_neg_one (D : C.RootDatum X Y) (s : I) :
    D.weightHom (FreeMonoid.of (s, -1)) = Multiplicative.ofAdd (-D.simpleRoot s) := by
  rw [weightHom, FreeMonoid.lift_eval_of]
  simp [signedRoot]

/-- For every word `w` in the letters `E_s = (s, 1)`, `F_s = (s, -1)`, the weight morphism `h`
of the source takes the value `wordWeight w`, the sum of the signed simple roots of the letters
of `w`.
See more: Rouquier, *2-Kac–Moody algebras*, §4.1.3, prose, p. 34. -/
theorem toAdd_weightHom_ofList (D : C.RootDatum X Y) (w : List (I × ℤˣ)) :
    Multiplicative.toAdd (D.weightHom (FreeMonoid.ofList w)) = D.wordWeight w := by
  induction w with
  | nil => simp [wordWeight, FreeMonoid.ofList_nil]
  | cons a w ih =>
    rw [FreeMonoid.ofList_cons, map_mul, toAdd_mul, ih, weightHom, FreeMonoid.lift_eval_of]
    simp [wordWeight]

/-- The source's condition on words, stated via the weight morphism `h`, and the condition
`μ + wordWeight w = ν` that cuts the 1-morphisms from `μ` to `ν` select the same words:
`h(w) = ν − μ` if and only if `μ + wordWeight w = ν`.
See more: Rouquier, *2-Kac–Moody algebras*, §4.1.3, prose, p. 34. -/
theorem toAdd_weightHom_ofList_eq_sub_iff (D : C.RootDatum X Y) (w : List (I × ℤˣ)) (μ ν : X) :
    Multiplicative.toAdd (D.weightHom (FreeMonoid.ofList w)) = ν - μ ↔
      μ + D.wordWeight w = ν := by
  rw [toAdd_weightHom_ofList, eq_sub_iff_add_eq, add_comm]

end Matrix.RootDatum
