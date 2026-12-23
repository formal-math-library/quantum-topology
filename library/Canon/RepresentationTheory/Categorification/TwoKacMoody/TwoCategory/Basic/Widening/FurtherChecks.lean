import Canon.RepresentationTheory.Categorification.TwoKacMoody.TwoCategory.Basic

namespace TwoKacMoody.BasicFurtherChecks

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}

/-- The weight of the word `F_s^n = (s, -1)^n` is `-(n • α_s)`: each letter `F_s` has
`h(F_s) = -α_s`, so `F_s^n` is a 1-morphism from `μ` to `μ - n α_s`.
See more: Rouquier, *2-Kac–Moody algebras*, §4.1.3, prose, p. 34.
Catalogue: qt-con-divided-powers-in-a-categorified-quantum-group. -/
theorem wordWeight_replicate_neg_one (D : C.RootDatum X Y) (s : I) (n : ℕ) :
    D.wordWeight (List.replicate n (s, -1)) = -(n • D.simpleRoot s) := by
  simp only [Matrix.RootDatum.wordWeight, List.map_replicate, List.sum_replicate,
    Matrix.RootDatum.signedRoot, Units.val_neg, Units.val_one, neg_smul, one_smul, smul_neg]

end TwoKacMoody.BasicFurtherChecks
