/-
Factors of the unit object of a linear monoidal category, their Gauss sums and anomalies, and
modular categories whose unit object is not simple.
-/
import Canon.TensorCat.Modular
import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Factors of the unit object, their Gauss sums and anomalies

In a multifusion category the unit object need not be simple: it is a direct sum of simple
objects, its factors.  A braided multifusion category is the direct sum of the fusion
categories cut out by its factors, a simple object `X` belonging to the factor `s` with
`s ⊗ X ≅ X`.  Twists, dimensions and S-matrices are read factor by factor: the trace of an
endomorphism is an endomorphism of the unit object, and on each factor it acts by a scalar.

## Main definitions

* `TensorCat.UnitFactor C`: the factors of `C`, the simple subobjects of its unit object.
* `TensorCat.UnitFactor.simples s`: the classes of simple objects that the factor `s` preserves.
* `TensorCat.UnitFactor.scalar k s f`: the scalar by which an endomorphism `f` of the unit
  object acts on the factor `s`.
* `TensorCat.UnitFactor.gaussSum k θ s ε`: the two Gauss sums of a factor.
* `TensorCat.UnitFactor.anomaly k θ s`: the anomaly of a factor, the quotient of its Gauss sums.
* `TensorCat.IsMultimodular k θ`: a modular category whose unit object need not be simple.
* `TensorCat.IsAnomalyFree k θ`: such a category in which every factor has equal Gauss sums.

As in `Canon.TensorCat.Modular` the twist is an explicit argument `θ : 𝟭 C ≅ 𝟭 C`, classes of
simple objects are the elements of `SimpleClass C`, and the twist of a simple object is the
scalar `twistScalar k θ X`.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- A factor of a monoidal category `C`: a simple subobject of the unit object.  It is a
subobject of `𝟙_ C`, that is an isomorphism class of monomorphisms into `𝟙_ C` with its chosen
representative, whose underlying object is a simple object of `C`.  When the unit object is a
direct sum of simple objects, the factors are the summands.

Convention: a factor is not required to be a proper subobject, so that a simple unit object is itself a factor, the only one; factors are equal when they are isomorphic as subobjects of the unit object, and the hypotheses of the source on `C` (a modular category over an algebraically closed field) are dropped.

See more: bdsv-modular-categories-bordism p.2
See more: bdsv-modular-categories-bordism p.45
See more: bdsv-modular-categories-bordism p.33
See more: bdsv-modular-categories-bordism p.45
See more: bdsv-modular-categories-bordism p.2 -/
@[ext]
structure UnitFactor (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C] where
  /-- The subobject of the unit object. -/
  subobject : Subobject (𝟙_ C)
  /-- The underlying object of the subobject is simple. -/
  simple : Simple (subobject : C)

namespace UnitFactor

section Simples

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The set `[s]` of the isomorphism classes of simple objects that the factor `s` preserves:
a class `i` belongs to it when `s ⊗ X ≅ X` for its chosen representative `X`, the first factor
of the tensor product being the underlying object of `s`. -/
def simples (s : UnitFactor C) : Set (SimpleClass C) :=
  {i | Nonempty ((s.subobject : C) ⊗ i.out ≅ i.out)}

end Simples

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

open Classical in
/-- The scalar by which an endomorphism `f` of the unit object acts on the factor `s`: the
`a : k` with `ι ≫ f = a • ι`, where `ι` is the inclusion of `s` into the unit object.  There is
at most one such `a`, the inclusion of a simple object not being zero; the value is `0` when
there is none. -/
noncomputable def scalar (s : UnitFactor C) (f : End (𝟙_ C)) : k :=
  if h : ∃ a : k, s.subobject.arrow ≫ f = a • s.subobject.arrow then h.choose else 0

variable [BraidedCategory C] [RightRigidCategory C]

/-- The Gauss sum `p_s^ε = ∑ θ_i^ε · d_i^2` of a factor `s`, for an automorphism `θ` of the
identity functor (in use: a ribbon structure) and a sign `ε = ±1`.  Any maximal set of
non-isomorphic simple objects preserved by `s` gives this sum: `gaussSum_eq_sum_of_preserved`.
Here it runs over the set `[s]` of their classes; the twist `θ_i` of a class is the scalar of `θ`
on its chosen representative, and its dimension `d_i` is the scalar by which the trace of the
identity of that representative, an endomorphism of the unit object, acts on `s`.
So `s.gaussSum k θ 1` is `p_s^+` and `s.gaussSum k θ (-1)` is `p_s^-`.

Convention: the hypotheses of the source (a modular category over an algebraically closed field) are dropped and the same sum is taken; it is the sum of the non-zero terms when these are finitely many and `0` otherwise, a twist or a dimension that is not a scalar counts as `0`, and for `ε = -1` the inverse of a twist scalar `0` is `0`.

See more: standard textbooks
See more: bdsv-modular-categories-bordism p.45
See more: bdsv-modular-categories-bordism p.2 -/
noncomputable def gaussSum (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C) (ε : ℤˣ) : k :=
  ∑ᶠ i ∈ s.simples, twistScalar k θ i.out ^ (ε : ℤ) * s.scalar k (ribbonDim θ i.out) ^ 2

/-- The anomaly `p_s^+ / p_s^-` of a factor `s`: the quotient of its Gauss sum for the sign
`+1` by its Gauss sum for the sign `-1`.

Convention: the hypotheses of the source on the category are dropped; the quotient is `0` when `p_s^-` is `0`.

See more: bdsv-modular-categories-bordism p.2
See more: bdsv-modular-categories-bordism p.45
See more: bdsv-modular-categories-bordism p.45
See more: bdsv-modular-categories-bordism p.2 -/
noncomputable def anomaly (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C) : k :=
  s.gaussSum k θ 1 / s.gaussSum k θ (-1)

/-- The S-matrix of a factor `s`: the square matrix indexed by the set `[s]` of the classes of
simple objects preserved by `s`, whose entry at two classes is the scalar by which the trace
of the double braiding of their chosen representatives acts on `s`. -/
noncomputable def sMatrix (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C) : Matrix s.simples s.simples k :=
  fun i j => s.scalar k (sPairing θ i.1.out j.1.out)

end UnitFactor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A braided monoidal `k`-linear category with duals and an automorphism `θ` of the identity
functor is a modular category whose unit object need not be simple when it is a multifusion
category over `k`, `θ` is a ribbon structure, and for every factor `s` the endomorphisms of
`s` are the scalars and the S-matrix of `s` is non-degenerate: the set `[s]` of the classes of
simple objects preserved by `s` is finite and the matrix of the scalars on `s` of the traces
of the double braidings, indexed by `[s]`, has trivial left and right kernels as a bilinear
form.

With a simple unit object this is a modular category (`TensorCat.isMultimodular_iff_isModular`).
In general, over an algebraically closed field, it says that the category with its twist is
ribbon equivalent to the direct sum of finitely many modular categories with simple unit object;
both directions are proved (`TensorCat.isMultimodular_iff_exists_isRibbonEquivalent`).

Convention: the source defines modularity for a simple unit object and extends it to direct sums; here the condition is stated factor by factor, and over a field that is not algebraically closed each factor is required to have the scalars as its only endomorphisms.

See more: bdsv-modular-categories-bordism p.45
See more: bdsv-modular-categories-bordism p.38
See more: bdsv-modular-categories-bordism p.33 -/
def IsMultimodular (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsMultifusion k C ∧ IsRibbon θ ∧ ∀ s : UnitFactor C,
    Function.Bijective (algebraMap k (End (s.subobject : C))) ∧
      ∃ _ : Finite s.simples, (s.sMatrix k θ).Nondegenerate

/-- A modular category, whose unit object need not be simple, is anomaly-free when the two
Gauss sums of each of its factors are equal, `p_s^+ = p_s^-`: the anomaly of every factor is
trivial.  With a simple unit object there is one factor, and the condition is the equality
`p^+ = p^-` of the two Gauss sums of the category
(`TensorCat.isAnomalyFree_iff_isModular_and_gaussSum_eq`).

Convention: the notion is stated for a unit object that need not be simple, as the equality of the two Gauss sums of every factor; that the category is modular is part of the notion.

See more: standard textbooks
See more: bdsv-modular-categories-bordism p.46
See more: bdsv-modular-categories-bordism p.40 -/
def IsAnomalyFree (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsMultimodular k θ ∧ ∀ s : UnitFactor C, s.gaussSum k θ 1 = s.gaussSum k θ (-1)

end TensorCat
