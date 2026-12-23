import Canon.VerlindeSL.Category

/-!
# The vector object of the Verlinde category of `SL_n`

## Main definition

* `Published2.OqSL.vectorObject q n`: the image of the vector comodule in the Verlinde category.
-/

namespace Published2.OqSL

/-- The **vector object** of the Verlinde fusion category of `SL_n`: the image of the vector
comodule of `O_q(SL_n)`, which is tilting, in the quotient of the category of tilting comodules by
the negligible morphisms. Its tensor powers generate the category.

See more: standard textbooks -/
noncomputable def vectorObject (q : ℂˣ) (n : ℕ) : (VerlindeSL.Ver q n).1 :=
  (VerlindeSL.negligibleIdeal q n).quotientFunctor.obj
    ⟨QuantumGroup.OqSL.vectorComodule q n, fun _ _ _ _ hV => hV⟩

end Published2.OqSL
