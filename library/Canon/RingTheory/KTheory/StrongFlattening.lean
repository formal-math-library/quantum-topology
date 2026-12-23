/-
Strong flattenings of glued tetrahedra.
-/
import Canon.RingTheory.KTheory.FlattenedBloch
import Canon.Topology.Triangulation.NormalPath

/-!
# Strong flattenings

Flattenings of the tetrahedra of an oriented ordered gluing form a strong flattening when the
signed log-parameters vanish around every edge and along every closed normal path in the link of
a vertex and the parities vanish along every closed normal path that never turns back.

## Main definitions

* `FlattenedBloch.edgePair`, `Flattening.edgeParam`, `Flattening.edgeParity`.
* `FlattenedBloch.IsStrongFlattening`: strong flattenings.
* `FlattenedBloch.flatteningClass`: the sum `∑ εⱼ (zⱼ; pⱼ, qⱼ)`.
-/

noncomputable section

namespace FlattenedBloch

/-- The place of the log-parameter of an edge: `0` for the edges `01` and `23`, `1` for `03` and
`12`, `2` for `02` and `13`. -/
def edgePair : Fin 4 → Fin 4 → Fin 3 :=
  ![![0, 0, 2, 1], ![0, 0, 1, 2], ![2, 1, 0, 0], ![1, 2, 0, 0]]

/-- The log-parameter at the edge from `a` to `b`: `w₀` at `01` and `23`, `w₁` at `03` and `12`,
`w₂` at `02` and `13`.

See more: neumann-extended-bloch-group p.8 ; neumann-extended-bloch-group p.7
Convention: the edge from a vertex to itself, outside the domain, is given `w₀`. -/
def Flattening.edgeParam (F : Flattening) (a b : Fin 4) : ℂ :=
  F.logParam (edgePair a b)

/-- The parity parameter at the edge from `a` to `b`; opposite edges have the same one.

See more: neumann-extended-bloch-group p.13
Convention: the edge from a vertex to itself, outside the domain, is given the first one. -/
def Flattening.edgeParity (F : Flattening) (a b : Fin 4) : ZMod 2 :=
  F.parity (edgePair a b)

open Classical in
/-- A strong flattening of the ordered gluing `K`, oriented by the signs `ε`, for the shapes that
the flattenings `F` carry: the signs `εⱼ = ±1` tell whether the vertex order of each tetrahedron
agrees with one orientation of `K`; around each edge of `K` the sum of `ε` times the log-parameters
of the tetrahedron edges identified with it is `0`; along each closed normal path in the link of a
vertex the sum of `ε` times the log-parameters of the edges passed, each with the sign of the side
on which it is passed, is `0`, a passage returning by its entry triangle having sign `0`; along
each closed normal path in which no passage so returns the sum of the parities of the edges passed
is `0`. A flattening of `K` labelled in `PSL(2, ℂ)`, read at a point `z` at infinity, is such a
family whose shapes are the cross ratios of the labelled points.

See more: neumann-extended-bloch-group p.13 ; neumann-extended-bloch-group p.42 ; neumann-extended-bloch-group p.45
Convention: a generalisation: shapes are the flattenings' own (p.13: from a G-labelling and z; pp.42, 45: others); parity is read at the edge joining the omitted vertices and only on paths with no passage back through its entry triangle, else it fails for every flattening (sum 1 at a vertex). -/
def IsStrongFlattening (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (F : Fin K.numTet → Flattening) : Prop :=
  K.IsOrientation ε ∧
  (∀ e : Fin K.numTet × Fin 4 × Fin 4, e.2.1 < e.2.2 →
    ∑ e' with K.EdgeGlued e e',
      ε e'.1 • (F e'.1).edgeParam e'.2.1 e'.2.2 = 0) ∧
  (∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4) (a : Fin (m + 1) → Fin 4),
    K.IsLinkCurve γ a →
      ∑ k, OrderedGluing.cornerSign (ε (γ k).1) (a k) (γ k).2.1 (γ k).2.2 • ε (γ k).1 •
        (F (γ k).1).edgeParam (a k) (OrderedGluing.fourth (a k) (γ k).2.1 (γ k).2.2) = 0) ∧
  ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4), K.IsNormalPath γ →
    (∀ k, (γ k).2.1 ≠ (γ k).2.2) → ∑ k, (F (γ k).1).edgeParity (γ k).2.1 (γ k).2.2 = 0

/-- The element `∑ⱼ εⱼ [zⱼ; pⱼ, qⱼ]` of a family of flattenings with integer coefficients. Where
`ε` are the signs of an ordered cycle and the family a flattening of it, this is the element that
Neumann attaches to them.

See more: neumann-extended-bloch-group p.13 ; neumann-extended-bloch-group p.42
Convention: a generalisation: the sum for any finite family and integers, the default outside the source's domain (a flattening of a cycle, signs `±1`); the element alone, in p.5's group with both relations; that it depends only on a homology class is a theorem about it and no part of it. -/
def flatteningClass {n : ℕ} (ε : Fin n → ℤ) (F : Fin n → Flattening) : PreBlochGroup :=
  ∑ t, ε t • PreBlochGroup.symbol (F t)

end FlattenedBloch

end
