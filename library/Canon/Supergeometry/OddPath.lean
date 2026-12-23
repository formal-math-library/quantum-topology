/-
Families of maps from the odd line to a manifold, and the Euclidean isometries of the odd line.
-/
import Canon.Supergeometry.Supermanifold
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The odd line over a supermanifold

For a supermanifold `S` the product `S × ℝ^{0|1}` has the space of `S`, and as functions on an
open set the elements `a + θ b`, with `a` and `b` functions on `S` and `θ` odd. A smooth map of
this product into a manifold `X` is an `S`-point of the mapping supermanifold `SM(ℝ^{0|1}, X)`.

## Main definitions

* `SuperCommAlgebra.OddExtension`: the algebra `A[θ]` obtained by adjoining an odd variable, also
  called `SuperCommAlgebra.adjoinOdd`.
* `SuperCommAlgebra.OddIsometry`: the group of points of `Iso(ℝ^{0|1})`, a semidirect product.
* `Supermanifold.OddPath`: smooth maps `S × ℝ^{0|1} → X`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SuperCommAlgebra

variable (A B C : SuperCommAlgebra.{u})

/-- The pairs `(a, b)` of elements of `A`, which stand for `a + θ b`. -/
def ThetaPair : Type u :=
  A × A

namespace ThetaPair

variable {A}

/-- The element `a + θ b`. -/
def mk (a b : A) : ThetaPair A :=
  (a, b)

/-- The part free of `θ`. -/
def const (x : ThetaPair A) : A :=
  x.1

/-- The coefficient of `θ`, written to its right. -/
def coeff (x : ThetaPair A) : A :=
  x.2

@[simp] theorem mk_const (a b : A) : (mk a b).const = a := rfl
@[simp] theorem mk_coeff (a b : A) : (mk a b).coeff = b := rfl

@[ext]
theorem ext {x y : ThetaPair A} (h₁ : x.const = y.const) (h₂ : x.coeff = y.coeff) : x = y :=
  Prod.ext h₁ h₂

/-- The product of pairs, by `θ² = 0` and `a θ = θ σ(a)` for the parity involution `σ`. -/
instance : Ring (ThetaPair A) where
  __ := Prod.instAddCommGroup
  one := (1, 0)
  mul x y := (x.1 * y.1, x.2 * y.1 + A.parity x.1 * y.2)
  zero_mul x := Prod.ext (zero_mul x.1) <| show 0 * x.1 + A.parity 0 * x.2 = 0 by simp
  mul_zero x := Prod.ext (mul_zero x.1) <| show x.2 * 0 + A.parity x.1 * 0 = 0 by simp
  one_mul x := Prod.ext (one_mul x.1) <| show 0 * x.1 + A.parity 1 * x.2 = x.2 by simp
  mul_one x := Prod.ext (mul_one x.1) <| show x.2 * 1 + A.parity x.1 * 0 = x.2 by simp
  left_distrib x y z := Prod.ext (mul_add x.1 y.1 z.1) <|
    show x.2 * (y.1 + z.1) + A.parity x.1 * (y.2 + z.2) =
      x.2 * y.1 + A.parity x.1 * y.2 + (x.2 * z.1 + A.parity x.1 * z.2) by
    rw [mul_add, mul_add, add_add_add_comm]
  right_distrib x y z := Prod.ext (add_mul x.1 y.1 z.1) <|
    show (x.2 + y.2) * z.1 + A.parity (x.1 + y.1) * z.2 =
      x.2 * z.1 + A.parity x.1 * z.2 + (y.2 * z.1 + A.parity y.1 * z.2) by
    rw [map_add, add_mul, add_mul, add_add_add_comm]
  mul_assoc x y z := Prod.ext (mul_assoc x.1 y.1 z.1) <|
    show (x.2 * y.1 + A.parity x.1 * y.2) * z.1 + A.parity (x.1 * y.1) * z.2 =
      x.2 * (y.1 * z.1) + A.parity x.1 * (y.2 * z.1 + A.parity y.1 * z.2) by
    simp only [map_mul, add_mul, mul_add, mul_assoc, add_assoc]

/-- The product by a constant from the left. -/
theorem constant_mul (r : ℝ) (x : ThetaPair A) :
    (show ThetaPair A from (algebraMap ℝ A r, 0)) * x =
      (algebraMap ℝ A r * x.1, algebraMap ℝ A r * x.2) :=
  Prod.ext rfl <|
    show 0 * x.1 + A.parity (algebraMap ℝ A r) * x.2 = algebraMap ℝ A r * x.2 by simp

/-- The product by a constant from the right. -/
theorem mul_constant (x : ThetaPair A) (r : ℝ) :
    x * (show ThetaPair A from (algebraMap ℝ A r, 0)) =
      (x.1 * algebraMap ℝ A r, x.2 * algebraMap ℝ A r) :=
  Prod.ext rfl <|
    show x.2 * algebraMap ℝ A r + A.parity x.1 * 0 = x.2 * algebraMap ℝ A r by simp

/-- The constants `r + θ 0`. -/
def constants : ℝ →+* ThetaPair A where
  toFun r := (algebraMap ℝ A r, 0)
  map_one' := Prod.ext (map_one _) rfl
  map_mul' r s := (Prod.ext (map_mul _ r s) (mul_zero _).symm).trans (constant_mul r _).symm
  map_zero' := Prod.ext (map_zero _) rfl
  map_add' r s := Prod.ext (map_add _ r s) (add_zero (0 : A)).symm

instance : Algebra ℝ (ThetaPair A) :=
  constants.toAlgebra' fun r x => (constant_mul r x).trans <|
    (Prod.ext (Algebra.commutes r x.1) (Algebra.commutes r x.2)).trans (mul_constant x r).symm

@[simp] theorem zero_const : (0 : ThetaPair A).const = 0 := rfl
@[simp] theorem zero_coeff : (0 : ThetaPair A).coeff = 0 := rfl
@[simp] theorem one_const : (1 : ThetaPair A).const = 1 := rfl
@[simp] theorem one_coeff : (1 : ThetaPair A).coeff = 0 := rfl
@[simp] theorem add_const (x y : ThetaPair A) : (x + y).const = x.const + y.const := rfl
@[simp] theorem add_coeff (x y : ThetaPair A) : (x + y).coeff = x.coeff + y.coeff := rfl
@[simp] theorem neg_const (x : ThetaPair A) : (-x).const = -x.const := rfl
@[simp] theorem neg_coeff (x : ThetaPair A) : (-x).coeff = -x.coeff := rfl
@[simp] theorem mul_const (x y : ThetaPair A) : (x * y).const = x.const * y.const := rfl
@[simp] theorem mul_coeff (x y : ThetaPair A) :
    (x * y).coeff = x.coeff * y.const + A.parity x.const * y.coeff := rfl

@[simp] theorem algebraMap_const (r : ℝ) :
    (algebraMap ℝ (ThetaPair A) r).const = algebraMap ℝ A r := rfl
@[simp] theorem algebraMap_coeff (r : ℝ) : (algebraMap ℝ (ThetaPair A) r).coeff = 0 := rfl

end ThetaPair

/-- The supercommutative algebra `A[θ] = A ⊗ Λ[θ]`, the functions on the product with the odd line.
Since `Λ[θ]` is free on `1` and `θ`, an element `a + θ b` is the pair of its coefficients; `θ` is odd,
`θ² = 0`, and `a θ = θ σ(a)` for the parity `σ` of `A`.

See more: stolz-teichner-supersymmetric-field-theories p.45
Convention: the coefficients stand to the right of `θ`; the ground field is `ℝ`, and several variables are adjoined one by one. -/
def OddExtension : SuperCommAlgebra.{u} where
  carrier := ThetaPair A
  parity := AlgEquiv.ofBijective
    { toFun := fun x => (A.parity x.1, -A.parity x.2)
      map_one' := Prod.ext (map_one _) <| show -A.parity 0 = 0 by simp
      map_mul' := fun x y => Prod.ext (map_mul _ _ _) <|
        show -A.parity (x.2 * y.1 + A.parity x.1 * y.2) =
          -A.parity x.2 * A.parity y.1 + A.parity (A.parity x.1) * -A.parity y.2 by
        simp only [map_add, map_mul, neg_add, neg_mul, mul_neg]
      map_zero' := Prod.ext (map_zero _) <| show -A.parity 0 = 0 by simp
      map_add' := fun x y => Prod.ext (map_add _ _ _) <|
        show -A.parity (x.2 + y.2) = -A.parity x.2 + -A.parity y.2 by rw [map_add, neg_add]
      commutes' := fun r => Prod.ext (AlgEquiv.commutes _ r) <| show -A.parity 0 = 0 by simp }
    (Function.Involutive.bijective fun x => Prod.ext (A.parity_parity x.1) <|
      show -A.parity (-A.parity x.2) = x.2 by simp [A.parity_parity])
  parity_parity x := Prod.ext (A.parity_parity x.1) <|
    show -A.parity (-A.parity x.2) = x.2 by simp [A.parity_parity]
  even_comm x y h := by
    have hc : A.parity x.1 = x.1 := congrArg Prod.fst h
    have ho : A.parity x.2 = -x.2 := neg_eq_iff_eq_neg.mp (congrArg Prod.snd h)
    refine Prod.ext (A.even_comm _ _ hc) ?_
    change x.2 * y.1 + A.parity x.1 * y.2 = y.2 * x.1 + A.parity y.1 * x.2
    rw [hc, A.even_comm _ y.2 hc, A.odd_comm _ y.1 ho, add_comm]
  odd_comm x y h := by
    have hc : A.parity x.1 = -x.1 := congrArg Prod.fst h
    have ho : A.parity x.2 = x.2 := neg_injective (congrArg Prod.snd h)
    refine Prod.ext (A.odd_comm _ _ hc) ?_
    change x.2 * y.1 + A.parity x.1 * y.2 = -A.parity y.2 * x.1 + A.parity (A.parity y.1) * x.2
    rw [hc, A.parity_parity, A.even_comm _ y.1 ho, neg_mul, neg_mul, A.odd_comm _ y.2 hc, add_comm]

/-- The supercommutative algebra `A[θ]` of functions on the product of a superspace with the odd
line: elements `a + θ b`, with `θ` odd and `θ² = 0`.  It is `OddExtension` by another name.

See more: stolz-teichner-supersymmetric-field-theories p.45
Convention: coefficients are written to the right of `θ`, so `a θ = θ σ(a)` for the parity `σ`; the ground field is `ℝ`, and several variables are adjoined one by one. -/
abbrev adjoinOdd : SuperCommAlgebra.{u} :=
  A.OddExtension

variable {A B C}

/-- The parity of `A[θ]` negates `θ`. -/
theorem adjoinOdd_parity_coeff (x : A.adjoinOdd) : (A.adjoinOdd.parity x).coeff = -A.parity x.coeff :=
  rfl

/-- A homomorphism applied to both coefficients. -/
def Hom.adjoinOdd (f : Hom A B) : Hom A.adjoinOdd B.adjoinOdd where
  toFun x := ThetaPair.mk (f (ThetaPair.const x)) (f (ThetaPair.coeff x))
  map_one' := ThetaPair.ext (map_one f.toAlgHom) (map_zero f.toAlgHom)
  map_mul' x y := ThetaPair.ext (map_mul f.toAlgHom _ _)
    ((map_add f.toAlgHom _ _).trans (by simp only [map_mul, f.map_parity]; rfl))
  map_zero' := ThetaPair.ext (map_zero f.toAlgHom) (map_zero f.toAlgHom)
  map_add' x y := ThetaPair.ext (map_add f.toAlgHom _ _) (map_add f.toAlgHom _ _)
  commutes' r := ThetaPair.ext (AlgHom.commutes f.toAlgHom r) (map_zero f.toAlgHom)
  map_parity x := ThetaPair.ext (f.map_parity _)
    (by
    refine (congrArg f.toAlgHom (adjoinOdd_parity_coeff x)).trans ?_
    exact Eq.trans (by simp [f.map_parity]; rfl) (adjoinOdd_parity_coeff _).symm)

variable (A) in
/-- The odd elements, the translations of the odd line over `A`. -/
def oddPart : AddSubgroup A where
  carrier := {a | A.parity a = -a}
  add_mem' {a b} ha hb := by
    change A.parity (a + b) = -(a + b)
    rw [map_add, ha, hb, neg_add]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change A.parity (-a) = - -a
    rw [map_neg, ha]

variable (A) in
/-- The even square roots of one, the reflections of the odd line over `A`. -/
def reflections : Subgroup Aˣ where
  carrier := {u | A.parity (u : A) = u ∧ (u : A) * u = 1}
  mul_mem' {u v} hu hv := by
    refine ⟨by rw [Units.val_mul, map_mul, hu.1, hv.1], ?_⟩
    rw [Units.val_mul, mul_assoc, ← mul_assoc (v : A), A.even_comm _ (u : A) hv.1, mul_assoc,
      hv.2, mul_one, hu.2]
  one_mem' := by simp
  inv_mem' {u} hu := by
    change A.parity ((u⁻¹ : Aˣ) : A) = ((u⁻¹ : Aˣ) : A) ∧ _ * _ = (1 : A)
    rw [Units.inv_eq_of_mul_eq_one_right hu.2]
    exact hu

variable (A) in
/-- A reflection acts on the translations by multiplication. -/
def reflectionAction : A.reflections →* MulAut (Multiplicative A.oddPart) where
  toFun s := AddEquiv.toMultiplicative
    { toFun := fun t => ⟨(s : Aˣ) * t, by
        change A.parity _ = -_
        rw [map_mul, s.2.1, t.2, mul_neg]⟩
      invFun := fun t => ⟨((s⁻¹ : A.reflections) : Aˣ) * t, by
        change A.parity _ = -_
        rw [map_mul, (s⁻¹).2.1, t.2, mul_neg]⟩
      left_inv := fun t => Subtype.ext (by simp [← mul_assoc])
      right_inv := fun t => Subtype.ext (by simp [← mul_assoc])
      map_add' := fun t t' => Subtype.ext (mul_add _ (t : A) t') }
  map_one' := MulEquiv.ext fun t =>
    congrArg Multiplicative.ofAdd (Subtype.ext (one_mul ((Multiplicative.toAdd t : A.oddPart) : A)))
  map_mul' s s' := MulEquiv.ext fun t =>
    congrArg Multiplicative.ofAdd (Subtype.ext (mul_assoc ((s : Aˣ) : A) _ _))

variable (A) in
/-- The group of the points over `A` of the super Euclidean group
`Iso(ℝ^{0|1}) = ℝ^{0|1} ⋊ {±1}`: the semidirect product of the group of odd elements, the
translations, by the group of even square roots of one, the reflections, which act on the
translations by multiplication.

See more: stolz-teichner-supersymmetric-field-theories p.47
See more: stolz-teichner-supersymmetric-field-theories p.48
Convention: `Δ = ℝ` and `Γ = 0` in dimension `0|1`; the supergroup is given by its group of points over each superalgebra, natural in it; the points of `Spin(0) = {±1}` over a base are the even square roots of one; the element `(t, s)` stands for `θ ↦ s θ + t`. -/
abbrev OddIsometry : Type u :=
  Multiplicative A.oddPart ⋊[A.reflectionAction] A.reflections

namespace OddIsometry

/-- The reflection part. -/
def sign (g : OddIsometry A) : A :=
  ((g.right : Aˣ) : A)

/-- The translation part. -/
def translation (g : OddIsometry A) : A :=
  (Multiplicative.toAdd g.left : A.oddPart)

theorem parity_sign (g : OddIsometry A) : A.parity g.sign = g.sign :=
  g.right.2.1

theorem sign_mul_sign (g : OddIsometry A) : g.sign * g.sign = 1 :=
  g.right.2.2

theorem parity_translation (g : OddIsometry A) : A.parity g.translation = -g.translation :=
  (Multiplicative.toAdd g.left).2

/-- The isometry `θ ↦ s θ + t`. -/
def ofParts (s t : A) (hs : A.parity s = s) (hss : s * s = 1) (ht : A.parity t = -t) :
    OddIsometry A :=
  ⟨Multiplicative.ofAdd ⟨t, ht⟩, ⟨⟨s, s, hss, hss⟩, hs, by simp [hss]⟩⟩

@[simp] theorem sign_ofParts (s t : A) (hs hss ht) : (ofParts s t hs hss ht).sign = s := rfl

@[simp] theorem translation_ofParts (s t : A) (hs hss ht) :
    (ofParts s t hs hss ht).translation = t := rfl

@[ext]
theorem ext {g h : OddIsometry A} (h₁ : g.sign = h.sign) (h₂ : g.translation = h.translation) :
    g = h :=
  SemidirectProduct.ext (congrArg Multiplicative.ofAdd (Subtype.ext h₂))
    (Subtype.ext (Units.ext h₁))

@[simp] theorem sign_one : (1 : OddIsometry A).sign = 1 := rfl

@[simp] theorem translation_one : (1 : OddIsometry A).translation = 0 := rfl

@[simp] theorem sign_mul (g h : OddIsometry A) : (g * h).sign = g.sign * h.sign := rfl

@[simp] theorem translation_mul (g h : OddIsometry A) :
    (g * h).translation = g.translation + g.sign * h.translation := rfl

end OddIsometry

end SuperCommAlgebra

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y]

/-- The smooth real functions on an open set, restricted to a smaller one. -/
def restrictFunction (I : ModelWithCorners ℝ E H) {U V : Opens X} (h : U ≤ V) :
    C^∞⟮I, V; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] C^∞⟮I, U; 𝓘(ℝ), ℝ⟯ :=
  { ContMDiffMap.restrictRingHom I 𝓘(ℝ) ℝ h with commutes' := fun _ => rfl }

/-- A smooth map `S × ℝ^{0|1} → X` into a manifold, that is, an `S`-point of the mapping
supermanifold `SM(ℝ^{0|1}, X)`: a morphism of spaces with sheaves of superalgebras, from the
space of `S` with the functions `a + θ b` to `X` with its smooth real functions, which are even.

See more: stolz-teichner-supersymmetric-field-theories p.9
See more: stolz-teichner-supersymmetric-field-theories p.45
Convention: real supermanifolds, as in the Remark on p.48 for dimension `0|1`; no compatibility of map and pullback is asked, since the body of the pullback of `f` is then `f` composed with the map; the manifold `X` may also be non-Hausdorff, not second countable, of infinite dimension or with boundary. In full: as for morphisms of ringed spaces no compatibility of the map with the pullback is asked, since the body of the pullback of `f` is then `f` composed with the map; `X` is a smooth manifold, for which neither being Hausdorff nor second countable is used, the source's case being the one with both. -/
structure OddPath (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (S : Supermanifold.{u}) where
  /-- The map of the reduced spaces. -/
  toContinuousMap : C(S.space, X)
  /-- The pullback of functions. -/
  pullback : ∀ V : Opens X, C^∞⟮I, V; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ]
    (S.functions (Opens.comap toContinuousMap V)).adjoinOdd
  parity_pullback : ∀ V f, (S.functions _).adjoinOdd.parity (pullback V f) = pullback V f
  pullback_restrict : ∀ {U V : Opens X} (h : U ≤ V) f,
    pullback U (restrictFunction I h f) =
      (S.restrict (OrderHomClass.mono (Opens.comap toContinuousMap) h)).adjoinOdd (pullback V f)

end Supermanifold

end
