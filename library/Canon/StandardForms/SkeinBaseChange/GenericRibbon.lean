import Canon.QuantumGroup.LusztigRepRibbon
import Canon.Lemmas.StandardForms.SkeinBaseChange.GenericPair
import Canon.StandardForms.SkeinBaseChange.ExtendScalars

/-!
# The ribbon category `Rep_q^fd(G)` at generic `q`

For a connected reductive group `G` and data over `ℤ[T, T⁻¹]` with root of `q` the variable `T`,
the generic value of the parameter is its image in the field of fractions `ℚ(T)`.  Over this
field the objects of `Rep_q(G)` of finite dimension form a ribbon category.

## Main definitions

* `StandardForms.SkeinBaseChange.mapDatum f D`: the data carried along a ring homomorphism.
* `StandardForms.SkeinBaseChange.genericRibbon D hD`: the ribbon category over `ℚ(T)`.
* `StandardForms.SkeinBaseChange.genericExtension D hD`: extension of scalars to it.
-/

open CategoryTheory QuantumGroup
open scoped LaurentPolynomial

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- The data of a braiding and a ribbon structure carried along a homomorphism `f : k → L`: the
same integer `d`, form and parity, and the image of the root of `q` as root of the image of
`q`. -/
def mapDatum {k L : Type*} [CommRing k] [CommRing L] (f : k →+* L) {q : kˣ}
    (D : RibbonDatum G k q) : RibbonDatum G L (Units.map (f : k →* L) q) where
  denom := D.denom
  denom_ne_zero := D.denom_ne_zero
  form := D.form
  form_symm := D.form_symm
  form_root := D.form_root
  qRoot := Units.map (f : k →* L) D.qRoot
  qRoot_zpow := by rw [← map_zpow, D.qRoot_zpow]
  parity := D.parity
  parity_root := D.parity_root

/-- The parameter at generic `q`: the image of `q` in the field of fractions of the Laurent
polynomials. -/
abbrev genericParam (q : ℤ[T;T⁻¹]ˣ) : (FractionRing ℤ[T;T⁻¹])ˣ :=
  Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) :
    ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹]) q

/-- The **ribbon category `Rep_q^fd(G)` at generic `q`**, over the field `F = ℚ(T)` of fractions
of `ℤ[T, T⁻¹]`, `T = q^(1/d)`, for a connected reductive group `G` and data `D` over
`ℤ[T, T⁻¹]` whose root of `q` is `T`.

* Its objects are the finite-dimensional `F`-vector spaces graded by the character lattice with
  an action of the quantum group over `F` for which the degree is the weight: the
  finite-dimensional modules of type one with weights in that lattice.  Its morphisms, tensor
  product and duals are those of `Rep_q(G)`.
* Its braiding and twist are those of the data carried to `F`: on a highest weight vector `v` of
  degree `x` and a vector `w` of degree `y`, `c (v ⊗ w) = q^B (x, y) • w ⊗ v` and
  `θ v = ((-1) ^ φ(x) * q^B (x, x + 2ρ)) • v`.  There is exactly one such pair.

See more: gjs-finiteness-skein-modules p.9
See more: gjs-finiteness-skein-modules p.16
Convention: the quantum group over F is Lusztig's integral form with scalars extended to F; a type one module is recorded with its grading by weights, which is unique as q is not a root of unity; braiding and twist are the unique pair with the values of the data on highest weight vectors. -/
def genericRibbon {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    TensorCat.LinearRibbonCat (FractionRing ℤ[T;T⁻¹]) where
  Obj := FreeLusztigRep G (FractionRing ℤ[T;T⁻¹]) (genericParam q)
  braided := (existsUnique_ribbonPair (mapDatum (algebraMap _ (FractionRing ℤ[T;T⁻¹])) D)
    fractionRing_two_ne_zero (fractionRing_parameter_pow_ne_one D hD)).exists.choose.1
  twist := (existsUnique_ribbonPair (mapDatum (algebraMap _ (FractionRing ℤ[T;T⁻¹])) D)
    fractionRing_two_ne_zero (fractionRing_parameter_pow_ne_one D hD)).exists.choose.2
  isRibbon := (existsUnique_ribbonPair (mapDatum (algebraMap _ (FractionRing ℤ[T;T⁻¹])) D)
    fractionRing_two_ne_zero (fractionRing_parameter_pow_ne_one D hD)).exists.choose_spec.2.1

/-- **Extension of scalars** from `Rep_q^fd(G)` over `ℤ[T, T⁻¹]` to the category at generic `q`:
the functor `V ↦ F ⊗ V`, `f ↦ 1 ⊗ f`, for `F = ℚ(T)`.  An element `1 ⊗ u` of the quantum group
over `F` acts on `F ⊗ V` by the scalar extension of the action of `u`, and `1 ⊗ v` keeps the
degree of `v`.  The definition is the functor alone; its comparisons with tensor products and
units are the datum `genericExtensionMonoidal`.

See more: gjs-finiteness-skein-modules p.33
Convention: the page extends scalars of the skein module; on the category this is the standard extension of scalars as a plain functor, its canonical monoidal comparisons being the separate datum `genericExtensionMonoidal`. -/
def genericExtension {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    (D.laurentRibbon hD).Obj ⥤ (genericRibbon D hD).Obj :=
  extendScalars G q (FractionRing ℤ[T;T⁻¹])

/-- **The monoidal structure of extension of scalars** to the category at generic `q`: the unit
comparison `F ≅ F ⊗ k`, `a ↦ a ⊗ 1`, and the tensor comparison sending
`(a ⊗ v) ⊗ (b ⊗ w)` to `(a * b) ⊗ (v ⊗ w)`, both morphisms of the category.

See more: standard textbooks -/
instance genericExtensionMonoidal {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    (genericExtension D hD).Monoidal :=
  extendScalarsMonoidal (FractionRing ℤ[T;T⁻¹])

end StandardForms.SkeinBaseChange

end
