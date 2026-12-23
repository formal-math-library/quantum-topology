/-
The operator of a coloured loop on the colours of a theta graph.
-/
import Canon.TuraevViro.Coefficient

/-!
# The operator of a coloured loop on the colours of a theta graph

A theta graph in the plane, its edges coloured, is a skein in a handlebody of genus two. A loop that
runs around one of the faces can be fused into the two edges of that face, so that it turns the
theta graph into a sum of theta graphs with other colours on these edges. The loop acts on the
functions of the three colours by this rule.

## Main definition

* `Published3.loopOperator r A j p f`: the function `f` after the loop of colour `p` around the face
  that does not touch the edge `j`.
-/

noncomputable section

open QuantumGroup TuraevViro

namespace Published3

variable {K : Type*} [Field K]

/-- The **curve operator of a loop of colour `p`** on the functions of the colours of the three
edges of a planar theta graph, at the level `r`. The loop runs around the face between the two
edges other than `j`. If it is fused into these edges, the theta graph with the colours `x` becomes
a sum of theta graphs that have the colour `x j` on the edge `j` and new colours `b` and `c` on the
next two, with the coefficient
`Δ_b Δ_c / (θ(x_{j+1}, p, b) θ(x_{j+2}, p, c)) · (Tet / θ(x_j, b, c))²`, where `Δ_b = (-1)^b [b+1]`,
and the operator gives the value of `f` on this sum. The colours `b` and `c` are those for which all
triples are admissible.

See more: standard textbooks
Convention: edges are numbered by `0, 1, 2`, cyclically; the operator acts on functions of the colours, so it is the transpose of the action on skeins. -/
def loopOperator (r : ℕ) (A : Kˣ) (j : Fin 3) (p : ℕ) (f : (Fin 3 → ℕ) → K) (x : Fin 3 → ℕ) : K :=
  ∑ b ∈ Finset.range r, ∑ c ∈ Finset.range r,
    if Admissible r (x j) b c ∧ Admissible r (x (j + 1)) p b ∧ Admissible r (x (j + 2)) p c then
      (-1) ^ b * qInt (A ^ 2) (b + 1) * ((-1) ^ c * qInt (A ^ 2) (c + 1)) /
          (theta A (x (j + 1)) p b * theta A (x (j + 2)) p c) *
        (tet A (x j) (x (j + 1)) (x (j + 2)) p c b / theta A (x j) b c) ^ 2 *
        f (Function.update (Function.update x (j + 1) b) (j + 2) c)
    else 0

/-- The **twist expansion of the Hopf link** with the colours `a` and `p`, for any function `t` in
the place of the twist: the sum over the colours `e` of the product of `a` and `p` of
`Δ_e t(e) / (t(a) t(p))`, where `Δ_e = (-1)^e [e+1]` is the quantum dimension. For the twist of the
category this is the entry of the `S`-matrix, by the balancing equation.

See more: egno-tensor-categories p.242
Convention: the category is that of `sl₂` at the level `r`, where `e` has the multiplicity `1` in the product of `a` and `p` if the triple is admissible and `0` otherwise; the sum is `0` for a colour above `r - 2` and, by division by zero, where `t` vanishes at `a` or `p`, as no twist does. -/
def hopfTwistSum (r : ℕ) (A : Kˣ) (t : ℕ → K) (a p : ℕ) : K :=
  ∑ e ∈ Finset.range r with Admissible r a p e,
    (-1) ^ e * qInt (A ^ 2) (e + 1) * (t e / (t a * t p))

end Published3
