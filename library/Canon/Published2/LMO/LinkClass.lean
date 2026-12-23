import Canon.Published2.LMO.IotaClass

/-!
# The class `[ι_n(Ž(L))]` of a framed link

The map `ι_n` of Le, Murakami and Ohtsuki turns the modified framed Kontsevich integral `Ž(L)` of a
framed link `L` into trivalent graphs. The class of the result modulo the graphs of degree greater
than `n` depends neither on the orientation of `L` nor on the choice among links that differ by
handle slides; the invariant `Ω_n` of the 3-manifold obtained by surgery on `L` is this class,
corrected for the signature of the linking matrix.

## Main definitions

* `Published2.LMO.linkClass n L`: the class `[ι_n(Ž(L))]` in `A(∅)/D_{>n}`.
-/

open scoped Manifold

noncomputable section

namespace Published2.LMO

/-- The class `[ι_n(Ž(L))]` of a framed link `L` in `ℝ³` with `k` components, in the algebra
`A(∅)/D_{>n}` of trivalent graphs modulo the graphs of degree greater than `n`: the modified framed
Kontsevich integral `Ž(L)`, a formal series of chord diagrams on the `k` circles of `L`, is taken
to trivalent graphs by the map `ι_n` of Le, Murakami and Ohtsuki, and these to their class.

See more: le-murakami-ohtsuki p.26 ; le-murakami-ohtsuki p.27
Convention: `L` is meant to be in Morse position; for other links the formula of the modified integral is kept as a default. Coefficients are complex, as the source's; `A(∅)/D_{>n}` stands for its quotient by the relations `O_n` and `P_{n+1}`, with which the source identifies it; `n = 0`, outside the source, is allowed. -/
def linkClass (n : ℕ) {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    Jacobi.Space.Truncated ℂ n :=
  iotaClass ℂ n k (_root_.LMO.modifiedIntegral L)

end Published2.LMO

end
