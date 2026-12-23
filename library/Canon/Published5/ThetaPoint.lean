/-
The intersection points that represent the top generators of the surgery triangle.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.HeegaardFloer.TwoHandleTriple

/-!
# The intersection points `Θ`

In the Heegaard quadruple `(α, β, γ, δ)` of the surgery exact triangle any two of the families `β`,
`γ`, `δ` consist of translates of the same circles, one circle apart, which changes from family to
family.  A circle and its translate cross in a cancelling pair of points, the two exceptional
circles in one point.  The positive crossings and the single one make up an intersection point of
the two tori: `Θ_{β,γ}`, `Θ_{γ,δ}` and `Θ_{β,δ}` for the three pairs.

## Main definition

* `Published5.IsThetaPoint z b c x`: the point `x` of `Sym^d(S)` is the point `Θ` of the families
  `b` and `c`.
-/

open Set FloerAnalysis

namespace Published5

variable {S : Type*} [TopologicalSpace S]

/-- The closed curve `γ'` is homotopic to the closed curve `γ` off the set `z`, as a parametrised
curve: so it runs in the same direction. -/
def IsParallelOff (z : Set S) (γ γ' : Circle → S) : Prop :=
  ∃ F : unitInterval × Circle → S, Continuous F ∧ (∀ u, F (0, u) = γ u ∧ F (1, u) = γ' u) ∧
    ∀ v, F v ∉ z

variable [ChartedSpace ℂ S]

/-- The circles `γ` and `γ'`, of which the second is a translate of the first off `z`, cross at the
point `p` with the sign `ε`, when `γ'` is given the direction in which it is homotopic to `γ`:
this is the direction of its parameter or the opposite one, for which the sign is the opposite
one. -/
def HasTranslateSign (z : Set S) (γ γ' : Circle → S) (p : S) (ε : ℤ) : Prop :=
  ∃ s t, γ s = p ∧ γ' t = p ∧
    (IsParallelOff z γ γ' ∧ crossingSign γ γ' s t = ε ∨
      IsParallelOff z γ (γ' ∘ Inv.inv) ∧ crossingSign γ γ' s t = -ε)

/-- The point `x` of the symmetric product is the *intersection point* `Θ` of the tori of the
families `b` and `c` of circles: it consists of one crossing of `b i` and `c i` for every `i`, which
is their only common point, or the positive one of two, where `c i` is a translate of `b i` off
the basepoints `z` that crosses it once positively and once negatively.

For the families `β`, `γ`, `δ` of the surgery exact triangle this defines the points `Θ_{β,γ}`,
`Θ_{γ,δ}` and `Θ_{β,δ}`, which represent the generators of highest degree.  The point is unique
there, since no attaching circle is homotopic to its own reverse off the basepoints.

See more: ozsvath-szabo-holomorphic-disks-three p.51 ; ozsvath-szabo-holomorphic-disks-three p.50
Convention: signs are for the complex orientation, a translate directed like its circle; homotopy off the basepoints stands for isotopy; any closed curves are allowed, and any number of pairs may cross once, the source having one; circles of one index belong together, however they are directed. -/
def IsThetaPoint [RiemannSurface S] {d : ℕ} (z : Set S) (b c : Fin d → Circle → S)
    (x : SymmetricProductSpace S d) : Prop :=
  ∃ p : Fin d → S, x = SymmetricProductSpace.mk p ∧ ∀ i,
    range (b i) ∩ range (c i) = {p i} ∨
      ∃ q, range (b i) ∩ range (c i) = {p i, q} ∧ HasTranslateSign z (b i) (c i) (p i) 1 ∧
        HasTranslateSign z (b i) (c i) q (-1)

end Published5
