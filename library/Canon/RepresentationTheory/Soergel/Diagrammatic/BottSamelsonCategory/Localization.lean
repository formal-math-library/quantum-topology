import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Graph
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The localization matrix of a graph

Over the fraction field `Q` of `R = Sym(𝔥^*)` the Bott–Samelson object of a colour sequence
`x₁ ⋯ x_d` splits as the sum, over the subexpressions `e ∈ {0, 1}^d`, of the standard objects of
the elements `x^e = x₁^{e₁} ⋯ x_d^{e_d}` of `W`. A graph therefore has a matrix with entries in
`Q`, indexed by the subexpressions of its bottom and of its top; the matrix of a stack of layers
is the product of theirs, and a strand on the left twists the entries by the action of `W`.

The coordinates are those in which `f₀ ⊗ f₁ ⊗ ⋯ ⊗ f_d` has the `e`-th coordinate
`f₀ · x₁^{e₁}(f₁ · x₂^{e₂}(f₂ ⋯))`, so the element `1 ⊗ ⋯ ⊗ 1` has all coordinates `1`; the
entry at `(e, f)` is the contribution of the `e`-th coordinate below to the `f`-th above.

## Main definitions

* `CoxeterMatrix.Realization.Generator.entry`: the matrices of the generators.
* `CoxeterMatrix.Realization.matrixEntry`: the entries of the localization matrix of a linear
  combination of graphs.
-/

noncomputable section

open Module
open CoxeterSystem (braidWord)

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

omit [IsDomain k] in
theorem polyAction_mul_apply (w w' : W) (f : (SymmetricAlgebra k (Dual k h))) :
    P.polyAction cs (w * w') f = P.polyAction cs w (P.polyAction cs w' f) := by
  have h : P.polyAction cs (w * w') = (P.polyAction cs w).comp (P.polyAction cs w') := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => ?_)
    show P.polyAction cs (w * w') (SymmetricAlgebra.ι k _ x) =
      P.polyAction cs w (P.polyAction cs w' (SymmetricAlgebra.ι k _ x))
    simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
    congr 1
    refine LinearMap.ext fun v => ?_
    simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, End.mul_apply]
  simp [h]

omit [IsDomain k] in
theorem polyAction_one_apply (f : (SymmetricAlgebra k (Dual k h))) : P.polyAction cs 1 f = f := by
  have h : P.polyAction cs 1 = AlgHom.id k (SymmetricAlgebra k (Dual k h)) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => by
      simp [polyAction, Module.End.one_eq_id])
  simp [h]

omit [IsDomain k] in
theorem polyAction_injective (w : W) : Function.Injective (P.polyAction cs w) :=
  Function.LeftInverse.injective (g := P.polyAction cs w⁻¹) fun f => by
    rw [← polyAction_mul_apply, inv_mul_cancel, polyAction_one_apply]

/-- The action of an element of `W` on the fraction field `Q` of `R`. -/
def fractionAction (w : W) : (FractionRing (SymmetricAlgebra k (Dual k h))) →+* (FractionRing
    (SymmetricAlgebra k (Dual k h))) :=
  IsFractionRing.lift
    (g := (algebraMap (SymmetricAlgebra k (Dual k h)) (FractionRing (SymmetricAlgebra k (Dual k
        h)))).comp (P.polyAction cs w).toRingHom)
    ((IsFractionRing.injective (SymmetricAlgebra k (Dual k h)) (FractionRing (SymmetricAlgebra k
        (Dual k h)))).comp (P.polyAction_injective cs w))

/-- The image in `Q` of the simple root of a colour. -/
def fractionRoot (s : B) : (FractionRing (SymmetricAlgebra k (Dual k h))) := algebraMap
    (SymmetricAlgebra k (Dual k h)) (FractionRing (SymmetricAlgebra k (Dual k h)))
    (SymmetricAlgebra.ι k _ (P.root s))

/-- The element of `W` expressed by a subexpression `e` of the sequence `x`: the product of the
simple reflections `x_i` with `e_i = true`. -/
def subexpression : List B → List Bool → W
  | s :: x, b :: e => (bif b then cs.simple s else 1) * subexpression x e
  | [], _ => 1
  | _ :: _, [] => 1

/-- The product of the roots met along a subexpression `e` of `x`, the `i`-th one being the
simple root of `x_i` moved by `x₁^{e₁} ⋯ x_i^{e_i}`. -/
def subexpressionProduct : List B → List Bool → (FractionRing (SymmetricAlgebra k (Dual k h)))
  | s :: x, b :: e =>
    P.fractionAction cs (bif b then cs.simple s else 1)
      (P.fractionRoot s * subexpressionProduct x e)
  | [], _ => 1
  | _ :: _, [] => 1

/-- The product of the roots `x₁ ⋯ x_{i-1}(α_{x_i})`; for a reduced expression of the longest
element of a finite dihedral parabolic subgroup, the product of its positive roots. -/
def rootProduct : List B → (FractionRing (SymmetricAlgebra k (Dual k h)))
  | [] => 1
  | s :: x => P.fractionRoot s * P.fractionAction cs (cs.simple s) (rootProduct x)

variable {P}

open Classical in
/-- The localization matrix of a generator. The start dot sends `1` to `(α_s, 0)`, the end dot
reads off the coordinate at `0`, the split vertex copies the coordinate at `c` to the pairs with
sum `c` modulo `2`, and the merge vertex is the divided difference by `α_s` of the coordinates of
such pairs. The entry of a `2m`-valent vertex at `(e, f)`, where `e` and `f` express one element
`x`, is `x(π) / ρ_e`, for `π` the product of the positive roots of the dihedral subgroup and
`ρ_e` that of the roots along `e`; so the vertex sends `1 ⊗ ⋯ ⊗ 1` to `1 ⊗ ⋯ ⊗ 1`. A box
multiplies by its polynomial. -/
def Generator.entry : P.Generator → List Bool → List Bool → (FractionRing (SymmetricAlgebra k (Dual
    k h)))
  | .startDot s, [], [c] => bif c then 0 else P.fractionRoot s
  | .endDot _, [c], [] => bif c then 0 else 1
  | .merge s, [a, b], [c] =>
    if xor a b = c then (bif a then -(P.fractionRoot s)⁻¹ else (P.fractionRoot s)⁻¹) else 0
  | .split _, [c], [a, b] => if xor a b = c then 1 else 0
  | .vertex s t _ _, e, f =>
    if e.length = (braidWord M s t).length ∧ f.length = (braidWord M t s).length ∧
        subexpression cs (braidWord M s t) e = subexpression cs (braidWord M t s) f then
      P.fractionAction cs (subexpression cs (braidWord M s t) e)
          (P.rootProduct cs (braidWord M s t)) /
        P.subexpressionProduct cs (braidWord M s t) e
    else 0
  | .box _ f, [], [] => algebraMap (SymmetricAlgebra k (Dual k h)) (FractionRing (SymmetricAlgebra
      k (Dual k h))) f.1
  | _, _, _ => 0

/-- The localization matrix of a layer: the strands at the sides keep their coordinates, and
those on the left twist the entry of the generator. -/
def Layer.entry (a : P.Layer) (e g : List Bool) : (FractionRing (SymmetricAlgebra k (Dual k h))) :=
  if e.take a.left.length = g.take a.left.length ∧
      e.drop (a.left.length + a.gen.bottom.length) =
        g.drop (a.left.length + a.gen.top.length) then
    P.fractionAction cs (subexpression cs a.left (e.take a.left.length))
      (a.gen.entry cs ((e.drop a.left.length).take a.gen.bottom.length)
        ((g.drop a.left.length).take a.gen.top.length))
  else 0

/-- The subexpressions of a sequence of length `n`. -/
def bitLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (bitLists n).image (List.cons false) ∪ (bitLists n).image (List.cons true)

/-- The localization matrix of a word of layers: the product of the matrices of the layers. -/
def wordEntry : List P.Layer → List Bool → List Bool → (FractionRing (SymmetricAlgebra k (Dual k
    h)))
  | [], e, f => if e = f then 1 else 0
  | a :: ls, e, f => ∑ g ∈ bitLists a.top.length, a.entry cs e g * wordEntry ls g f

/-- The entry at `(e, f)` of the localization matrix of a linear combination of graphs. -/
def matrixEntry (e f : List Bool) : P.LayerAlgebra →ₗ[k] (FractionRing (SymmetricAlgebra k (Dual k
    h))) :=
  Finsupp.linearCombination k (fun ls : FreeMonoid P.Layer => wordEntry cs ls.toList e f) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem matrixEntry_word (ls : List P.Layer) (e f : List Bool) :
    matrixEntry cs e f (word ls) = wordEntry cs ls e f := by
  simp [matrixEntry, word, MonoidAlgebra.of_apply]

end CoxeterMatrix.Realization
