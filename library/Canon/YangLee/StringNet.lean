/-
The golden string-net model on honeycomb tori.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Fibonacci and Yang-Lee string nets on honeycomb tori

The Levin-Wen model of the two labels `1` (`false`) and `τ` (`true`) with `τ × τ = 1 + τ`, in the
symmetric normalization with a parameter `s`: the dimension of `τ` is `d = s²` and the only
F-symbol block that is not trivial is `[[1/d, 1/s], [1/s, -1/d]]`.  For `s = √φ` this is the
doubled Fibonacci model and for `s = i/√φ` the doubled Yang-Lee model.

The torus of `L × L` hexagons has the vertices `A(i, j)` and `B(i, j)` and the three edges
`(0, i, j)`, `(1, i, j)`, `(2, i, j)` from `A(i, j)` to `B(i, j)`, to `B(i - 1, j)` and to
`B(i, j - 1)`.

## Main definitions

* `YangLee.StringNet.fSymbol`: the F-symbols.
* `YangLee.StringNet.IsAdmissible`, `YangLee.StringNet.Labelling`: the admissible labellings of
  the edges, for `L ≥ 1` the orthonormal basis of the space `EuclideanSpace ℂ (Labelling L)` of
  the model.
* `YangLee.StringNet.loopOperator`: fusing a labelled loop into the boundary of a plaquette.
* `YangLee.StringNet.plaquetteOperator`, `YangLee.StringNet.hamiltonian`: `B_p` and
  `J ∑ (1 - B_p)`, the penalty `J` on every flux `τ`.
-/

noncomputable section

namespace YangLee.StringNet

/-- Whether three labels may meet at a vertex: the number of `τ` among them is not one. -/
def vertexAllowed (a b c : Bool) : Bool :=
  decide (a.toNat + b.toNat + c.toNat ≠ 1)

/-- The dimension of a label: `1` for `1` and `d = s²` for `τ`. -/
def labelDim (s : ℂ) (a : Bool) : ℂ :=
  if a then s ^ 2 else 1

/-- The F-symbol `(F^{abc}_e)_m^n` in the symmetric normalization: zero unless the four vertices
`(a, b, m)`, `(m, c, e)`, `(b, c, n)` and `(a, n, e)` are admissible, then the `(m, n)` entry of
`[[1/d, 1/s], [1/s, -1/d]]` with `d = s²` when the four outer labels are `τ`, and `1` otherwise.

See more: fghttw-galois-conjugates-topological p.5
See more: fghttw-galois-conjugates-topological p.6
Convention: `false` is `1`, `true` is `τ`; the symmetric normalization `c = 1`, with `φ` replaced by `d = s²` for a choice `s` of square root: `s = √φ` gives the Fibonacci matrix and `s = -i/√φ` exactly the Yang-Lee matrix `[[-φ, i√φ], [i√φ, φ]]`; the other root `-s` is the same symbol in the gauge of the vertex factor `i` at `τττ`; for `s = 0` the block is zero. -/
def fSymbol (s : ℂ) (a b c e m n : Bool) : ℂ :=
  if vertexAllowed a b m && vertexAllowed m c e && vertexAllowed b c n && vertexAllowed a n e then
    if a && b && c && e then
      if m then (if n then -1 / s ^ 2 else 1 / s) else (if n then 1 / s else 1 / s ^ 2)
    else 1
  else 0

/-- The edges of the honeycomb lattice on the torus of `L × L` hexagons: `(0, i, j)`, `(1, i, j)`
and `(2, i, j)` leave the vertex `A(i, j)` for `B(i, j)`, `B(i - 1, j)` and `B(i, j - 1)`.

See more: fghttw-galois-conjugates-topological p.4 ; fghttw-galois-conjugates-topological p.5
Convention: the lattice with periodic boundary conditions in both directions; for `L = 0` it is the infinite lattice. -/
abbrev Edge (L : ℕ) : Type :=
  Fin 3 × ZMod L × ZMod L

variable {L : ℕ}

/-- The six sides of the plaquette `(i, j)`, in cyclic order: it runs through `A(i, j)`,
`B(i, j)`, `A(i + 1, j)`, `B(i + 1, j - 1)`, `A(i + 1, j - 1)` and `B(i, j - 1)`. -/
def plaquetteSide (p : ZMod L × ZMod L) : Fin 6 → Edge L :=
  ![(0, p.1, p.2), (1, p.1 + 1, p.2), (2, p.1 + 1, p.2), (0, p.1 + 1, p.2 - 1),
    (1, p.1 + 1, p.2 - 1), (2, p.1, p.2)]

/-- The legs of the plaquette `(i, j)`: the `k`-th is the third edge at the vertex between the
sides `k` and `k + 1`. -/
def plaquetteLeg (p : ZMod L × ZMod L) : Fin 6 → Edge L :=
  ![(2, p.1, p.2 + 1), (0, p.1 + 1, p.2), (1, p.1 + 2, p.2 - 1), (2, p.1 + 1, p.2 - 1),
    (0, p.1, p.2 - 1), (1, p.1, p.2)]

/-- A labelling of the edges of the honeycomb torus is **admissible** when at no vertex exactly
one of the three edges carries `τ`.

See more: fghttw-galois-conjugates-topological p.4
Convention: the vertices are `A(i, j)`, with the edges `(0, i, j)`, `(1, i, j)`, `(2, i, j)`, and `B(i, j)`, with the edges `(0, i, j)`, `(1, i + 1, j)`, `(2, i, j + 1)`. -/
def IsAdmissible (c : Edge L → Bool) : Prop :=
  ∀ i j, vertexAllowed (c (0, i, j)) (c (1, i, j)) (c (2, i, j)) = true ∧
    vertexAllowed (c (0, i, j)) (c (1, i + 1, j)) (c (2, i, j + 1)) = true

instance instDecidablePredIsAdmissible [NeZero L] : DecidablePred (IsAdmissible (L := L)) :=
  fun _ => by
    unfold IsAdmissible
    infer_instance

/-- The admissible labellings of the edges of the honeycomb torus; for `L ≥ 1` the orthonormal
basis of the Hilbert space `EuclideanSpace ℂ (Labelling L)` of the model.

See more: fghttw-galois-conjugates-topological p.4
Convention: the source's Hilbert space, where the fusion rule is a constraint on the labellings; the torus has `L ≥ 1`, and for `L = 0` these are only the configurations on the infinite lattice, with no space or operator of the model on them. -/
abbrev Labelling (L : ℕ) : Type :=
  {c : Edge L → Bool // IsAdmissible c}

/-- The operator that fuses a loop labelled `a` into the boundary of the plaquette `p`: its
matrix element from the labelling `c` to `c'` is zero unless the two agree off the six sides,
and then the product over the corners, with the sides `x = c`, `x' = c'` and the leg `l`, of
`(F^{x'_k a x_{k+1}}_{l})_{x_k}^{x'_{k+1}}`.

See more: fghttw-galois-conjugates-topological p.5
Convention: the sides are taken in the cyclic order of `plaquetteSide`, the product for self-dual labels not depending on the direction; for `L ≤ 1` the sides are not distinct and the same formula is used. -/
def loopOperator [NeZero L] (s : ℂ) (a : Bool) (p : ZMod L × ZMod L) :
    EuclideanSpace ℂ (Labelling L) →ₗ[ℂ] EuclideanSpace ℂ (Labelling L) :=
  Matrix.toEuclideanLin (Matrix.of fun c' c : Labelling L =>
    if ∀ e, (∀ k, plaquetteSide p k ≠ e) → c'.1 e = c.1 e then
      ∏ k, fSymbol s (c'.1 (plaquetteSide p k)) a (c.1 (plaquetteSide p (k + 1)))
        (c.1 (plaquetteLeg p k)) (c.1 (plaquetteSide p k)) (c'.1 (plaquetteSide p (k + 1)))
    else 0)

/-- The plaquette operator `B_p = ∑ₐ (d_a / D²) B_p^a`, with `d = s²` and `D² = 1 + d²`.

See more: fghttw-galois-conjugates-topological p.5
See more: fghttw-galois-conjugates-topological p.6
Convention: this is the trivial-flux term, the source's `δ_{φ(p),τ}` being `1 - B_p`; as for the conjugate theory `φ` is replaced by `d = s²`, the source's domain being the two roots of `d² = d + 1`, that is `s⁴ = s² + 1`, where `d = φ` gives `D² = 2 + φ`; elsewhere the same formula is kept by default, and it is zero for `1 + s⁴ = 0`. -/
def plaquetteOperator [NeZero L] (s : ℂ) (p : ZMod L × ZMod L) :
    EuclideanSpace ℂ (Labelling L) →ₗ[ℂ] EuclideanSpace ℂ (Labelling L) :=
  ∑ a : Bool, (labelDim s a / (1 + s ^ 4)) • loopOperator s a p

/-- The Hamiltonian `H = J ∑_p δ_{φ(p),τ}` of the string-net model with parameter `s`, which
gives the energy `J` to each plaquette with the flux `τ`; here `δ_{φ(p),τ} = 1 - B_p`.

See more: fghttw-galois-conjugates-topological p.5
See more: koenig-kuperberg-reichardt-tv-codes p.17
See more: fghttw-galois-conjugates-topological p.6
Convention: any complex `J`; `φ` is replaced by `d = s²` as in `plaquetteOperator`: `s = √φ` is Fibonacci, `s = ±i/√φ` Yang-Lee, the same formula by default at other `s`; citation 2's display (`-∑ B_p`, unit coupling) differs at `J = 1` by constants: vertex projections are `1`, so `-Q_v` is left out. -/
def hamiltonian [NeZero L] (J s : ℂ) :
    EuclideanSpace ℂ (Labelling L) →ₗ[ℂ] EuclideanSpace ℂ (Labelling L) :=
  J • ∑ p : ZMod L × ZMod L, (1 - plaquetteOperator s p)

end YangLee.StringNet

end
