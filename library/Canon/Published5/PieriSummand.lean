/-
The simple comodules of quantum `SL_n` as summands of the tensor powers of the vector comodule.
-/
import Canon.Lemmas.Published5.PieriUnique
import Canon.Lemmas.Published5.VectorPieri

/-!
# Simple comodules as summands of tensor powers

Let `V` be the vector comodule of `O_q(SL_n)`, with `q²` generic. The simple comodules in the tensor
powers of `V` are labelled by the Young diagrams with at most `n` rows such that tensoring with `V`
adds one box. By quantum Schur–Weyl duality the comodule of a Young diagram with `m` boxes is the
summand of `V^{⊗m}` that is cut out by any standard tableau of this shape.

## Main definition

* `Published5.OqSL.pieriIso n hq hX hμ hμn T`: the isomorphism between the comodule with the label
  `μ` and the summand of a standard tableau `T` of the shape `μ`.
-/

universe u

namespace Published5.OqSL

open CategoryTheory QuantumGroup QuantumGroup.OqSL HeckeAlgebraB.Seminormal

variable {k : Type u} [Field k] {q : kˣ} {m : ℕ} {μ : YoungDiagram}

/-- If the family `X` obeys the Pieri rule, then the comodule `X μ` is isomorphic to the summand of
the row reading tableau of `μ`. -/
theorem nonempty_iso_tableauSummand (n : ℕ) (hq : IsGeneric ((q : k) ^ 2))
    {X : YoungDiagram → FDComod k (OqSL k q n).1}
    (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} (vectorComodule q n) X) (hμ : μ.card = m)
    (hμn : μ.colLen 0 ≤ n) : Nonempty (X μ ≅ tableauSummand n hq hμ μ.rowReadingTableau) := by
  subst hμ
  exact hX.nonempty_iso (isPieriLabelling_tableauSummand n hq)
    (fun _ _ h h' hc e => eq_of_tableauSummand_iso hq rfl rfl hc h h' _ _ e.some) hμn

/-- The **isomorphism between a simple comodule of `O_q(SL_n)` and a summand of a tensor power of
the vector comodule** `V`: if the family `X` obeys the Pieri rule for tensoring with `V`, then the
comodule `X μ` of a Young diagram `μ` with `m` boxes and at most `n` rows is the image of the path
idempotent of any standard tableau `T` of the shape `μ` on `V^{⊗m}`.

See more: liu-peng-proof-labastida-marino p.14
Convention: the source's irreducible modules of `U_q(sl_N)` are comodules of `O_q(SL_n)` here, with their labels given by the Pieri rule; the isomorphism onto the summand of the row reading tableau is chosen, which only leaves a nonzero scalar free, and the matrix units carry it to the other tableaux. -/
noncomputable def pieriIso (n : ℕ) (hq : IsGeneric ((q : k) ^ 2))
    {X : YoungDiagram → FDComod k (OqSL k q n).1}
    (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} (vectorComodule q n) X) (hμ : μ.card = m)
    (hμn : μ.colLen 0 ≤ n) (T : StandardYoungTableau μ) : X μ ≅ tableauSummand n hq hμ T :=
  (nonempty_iso_tableauSummand n hq hX hμ hμn).some ≪≫
    tableauSummandIso n hq hμ μ.rowReadingTableau T

end Published5.OqSL
