/-
The data of the braiding and of the ribbon structure of the category `Rep_q(G)` of a connected
reductive group, and the braided monoidal and ribbon structure that belongs to them.
-/
import Canon.QuantumGroup.LusztigRepDual
import Canon.QuantumGroup.QuasiRFamily
import Canon.QuantumInvariant.WeightForm
import Canon.TensorCat.Ribbon
import Canon.Lemmas.QuantumGroup.RestrictedOfRootLattice
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braided monoidal and ribbon structure of `Rep_q(G)`

Let `G` be a connected reductive group with weight lattice `Λ`, `k` a commutative ring and `q` a
unit of `k`.  The braiding of the monoidal category `Rep_q(G)` depends on a symmetric bilinear
form `B` on `Λ` with values in `(1/d)ℤ` and on a `d`-th root `s` of `q` in `k`, through the
bilinear map `q^B (x, y) = s ^ (d B(x, y))` with values in the units of `k`; the ribbon structure
depends moreover on a homomorphism `φ : Λ → ℤ/2` that vanishes on the simple roots.

The tensor product of `Rep_q(G)` is that of the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, the opposite of Lusztig's.  Lusztig's quasi-R-matrix
`Θ = ∑ Θ_ν`, `Θ_ν` in `U⁻_ν ⊗ U⁺_ν`, acts on it with its legs exchanged, as the operator
`Θ (v ⊗ w) = ∑ (b v) ⊗ (a w)` for `a ⊗ b` running over the terms of `Θ`; on integrable
modules only finitely many `ν` count for each vector.  The braiding `c` of `q^B` is given
through its inverse, Lusztig's formula `Θ Π τ`, with `Π` the multiplication by `q^(-B(x, y))` in
the degrees `x`, `y`:
`c⁻¹ (w ⊗ v) = q^(-B(x, y)) • Θ (v ⊗ w)`.  The ribbon structure of `φ` is the automorphism `θ`
of the identity functor whose composite with the Drinfeld morphism of `c` is the action of
`(-1)^φ K_2ρ`: the inverse of the Drinfeld element times `(-1)^φ K_2ρ`.

## Main definitions

* `QuantumGroup.RibbonDatum G k q`: the data `d`, `B`, `s`, `φ`.
* `QuantumGroup.RibbonDatum.bicharacter`: the bilinear map `q^B`.
* `QuantumGroup.LusztigRibbonData D`: Lusztig's braiding of `Rep_q(G)` for `q^B` and the
  ribbon structure of `φ` on its objects that are free of finite rank.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- The sum `2ρ` of the positive roots of `G`, as an element of the weight lattice: the
combination of the simple roots whose coefficients are those of the sum of the positive roots of
the Cartan datum of `G` (`CartanDatum.twoRho`). -/
def ReductiveDatum.twoRho (G : ReductiveDatum I Λ) : Λ :=
  ∑ i, G.cartan.twoRho i • G.root i

/-- The **further data on which the braiding and the ribbon structure of `Rep_q(G)` depend**,
for a connected reductive group `G` with weight lattice `Λ`, a commutative ring `k` and a unit
`q` of `k`:

* a nonzero integer `d = denom` and a symmetric bilinear form `B` on `Λ` with values in
  `(1/d)ℤ` such that `B(x, α_i) = (α_i · α_i / 2) ⟨x, α_i^∨⟩` for every weight `x` and every
  simple root `α_i`, so that `B(α_j, α_i) = α_i · α_j`; the form is carried by its multiple
  `form = d B`, which has integer values, and the law reads
  `form x α_i = d * (d_i * ⟨x, α_i^∨⟩)`, where `d_i = α_i · α_i / 2` is the symmetrizer;
* a ring homomorphism `ℤ[q^(1/d), q^(-1/d)] → k` that extends `ℤ[q, q⁻¹] → k`, carried by the
  image `qRoot` of `q^(1/d)`: a unit of `k` whose `d`-th power is `q`;
* a homomorphism `parity = φ` from `Λ` to `ℤ/2` that vanishes on the simple roots.

The first two give the symmetric bilinear map `q^B : Λ × Λ → kˣ`, `(x, y) ↦ qRoot ^ form x y`
(`RibbonDatum.bicharacter`), with `q^B (α_i, α_j) = q ^ (α_i · α_j)`.

See more: gjs-finiteness-skein-modules p.9
Convention: the value of `B` is prescribed on every pair of a weight and a simple root, `B(x, α_i) = (α_i · α_i / 2) ⟨x, α_i^∨⟩`, and not only on pairs of simple roots: for a group that is not semisimple the condition on the simple roots alone does not give a braiding, since the braiding has to commute with `E_i` and `F_i` on vectors of every degree `x`. The form with values in `(1/d)ℤ` is given by the integer-valued form `d B`, and the homomorphism from `ℤ[q^(1/d), q^(-1/d)]` by the image of `q^(1/d)`. -/
structure RibbonDatum (G : ReductiveDatum I Λ) (k : Type*) [CommRing k] (q : kˣ) where
  /-- The nonzero integer `d`. -/
  denom : ℤ
  /-- The integer `d` is not zero. -/
  denom_ne_zero : denom ≠ 0
  /-- The form `d B`, with integer values. -/
  form : Λ →+ Λ →+ ℤ
  /-- The form is symmetric. -/
  form_symm : ∀ x y, form x y = form y x
  /-- `B(x, α_i) = (α_i · α_i / 2) ⟨x, α_i^∨⟩`, multiplied by `d`. -/
  form_root : ∀ (x : Λ) (i : I), form x (G.root i) = denom * G.rootPairing i x
  /-- The image of `q^(1/d)` in `k`. -/
  qRoot : kˣ
  /-- The `d`-th power of the image of `q^(1/d)` is `q`. -/
  qRoot_zpow : qRoot ^ denom = q
  /-- The homomorphism `φ : Λ → ℤ/2`. -/
  parity : Λ →+ ZMod 2
  /-- `φ` vanishes on the simple roots. -/
  parity_root : ∀ i, parity (G.root i) = 0

namespace RibbonDatum

variable {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- The bilinear map `q^B : Λ × Λ → kˣ` of the data `D`: `q^B (x, y) = qRoot ^ form x y`, the
power of the image of `q^(1/d)` with exponent `d B(x, y)`. -/
def bicharacter (D : RibbonDatum G k q) (x y : Λ) : kˣ :=
  D.qRoot ^ D.form x y

/-- The linear map `c : X ⊗ Y → Y ⊗ X` takes the values of the braiding of `q^B` on the tensors
`v ⊗ w` of a highest weight vector `v` of `X` with a vector `w` of `Y`: if `v` has degree `x` and
is killed by all divided powers `E_i^(n)` with `n ≥ 1`, and `w` has degree `y`, then
`c (v ⊗ w) = q^B (x, y) • w ⊗ v`. -/
def IsBraidingAt (D : RibbonDatum G k q) (X Y : LusztigRep G k q)
    (c : X.V ⊗[k] Y.V →ₗ[k] Y.V ⊗[k] X.V) : Prop :=
  ∀ (x y : Λ) (v : X.V) (w : Y.V), v ∈ X.weight x → w ∈ Y.weight y →
    (∀ (i : I) (n : ℕ), n ≠ 0 → X.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
    c (v ⊗ₜ[k] w) = ((D.bicharacter x y : kˣ) : k) • w ⊗ₜ[k] v

/-- The linear map `t : X → X` takes the values of the ribbon structure of `φ` on the highest
weight vectors of `X`: if `v` has degree `x` and is killed by all divided powers `E_i^(n)` with
`n ≥ 1`, then `t v = ((-1) ^ φ(x) * q^B (x, x + 2ρ)) • v`, where `2ρ` is the sum of the positive
roots and the sign is `1` if `φ(x) = 0` and `-1` if `φ(x) = 1`. -/
def IsTwistAt (D : RibbonDatum G k q) (X : LusztigRep G k q) (t : X.V →ₗ[k] X.V) : Prop :=
  ∀ (x : Λ) (v : X.V), v ∈ X.weight x →
    (∀ (i : I) (n : ℕ), n ≠ 0 → X.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
    t v = (((-1) ^ (D.parity x).val * D.bicharacter x (x + G.twoRho) : kˣ) : k) • v

end RibbonDatum

namespace LusztigRep

variable {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- The action on the tensor product of two objects of `Rep_q(G)` of the tensor square of the
quantum group of the root lattice of `G`, with the legs exchanged: `a ⊗ b` sends `v ⊗ w` to
`(b v) ⊗ (a w)`, the `E_i`, `F_i` of the root lattice acting as those of `G` and `K_ν` as the
`K` of the coweight of `ν`. -/
def flipAction (X Y : LusztigRep G k q) :
    RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
        RestrictedUq (RootDatum.rootLattice G.cartan) k q →ₐ[k]
      Module.End k (X.V ⊗[k] Y.V) :=
  Module.endTensorEndAlgHom.comp
    ((Algebra.TensorProduct.map (X.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q))
        (Y.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q))).comp
      (Algebra.TensorProduct.comm k (RestrictedUq (RootDatum.rootLattice G.cartan) k q)
        (RestrictedUq (RootDatum.rootLattice G.cartan) k q)).toAlgHom)

/-- The linear map `c : Y ⊗ X → X ⊗ Y` has the values of the inverse of the braiding of `q^B`
that the family `Θ = (Θ_ν)` gives: for every vector `v` of `X` of degree `x` and every vector `w`
of `Y` of degree `y`, `c (w ⊗ v) = q^(-B(x, y)) • ∑_ν Θ_ν (v ⊗ w)`, the legs of `Θ_ν` exchanged
as in `LusztigRep.flipAction`. -/
def IsLusztigBraidingInvAt (D : RibbonDatum G k q)
    (Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q)
    (X Y : LusztigRep G k q) (c : Y.V ⊗[k] X.V →ₗ[k] X.V ⊗[k] Y.V) : Prop :=
  ∀ (x y : Λ) (v : X.V) (w : Y.V), v ∈ X.weight x → w ∈ Y.weight y →
    c (w ⊗ₜ[k] v) =
      (((D.bicharacter x y)⁻¹ : kˣ) : k) • ∑ᶠ ν, flipAction X Y (Θ ν) (v ⊗ₜ[k] w)

/-- A braiding `c` of the monoidal category `Rep_q(G)` is Lusztig's braiding of `q^B`: with `Θ`
the quasi-R-matrix at `q`, for all objects `X`, `Y`, the inverse of `c_(X,Y)` sends `w ⊗ v`, for
`v` of degree `x` and `w` of degree `y`, to `q^(-B(x, y)) • Θ (v ⊗ w)`. -/
def IsLusztigBraiding (D : RibbonDatum G k q) [BraidedCategory (LusztigRep G k q)] : Prop :=
  ∃ Θ, RestrictedUq.IsQuasiRMatrix G.cartan k q Θ ∧
    ∀ X Y : LusztigRep G k q, IsLusztigBraidingInvAt D Θ X Y (β_ X Y).inv.1

end LusztigRep

namespace FreeLusztigRep

variable {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- A braiding of the monoidal category of the objects of `Rep_q(G)` that are free of finite
rank has the values of the braiding of the form `q^B` of the data `D` on highest weight vectors:
for all objects `X`, `Y`, every vector `v` of `X` of degree `x` that is killed by all divided
powers `E_i^(n)` with `n ≥ 1` and every vector `w` of `Y` of degree `y`,
`c_(X,Y) (v ⊗ w) = q^B (x, y) • w ⊗ v`. -/
def IsRMatrixBraiding (D : RibbonDatum G k q) [BraidedCategory (FreeLusztigRep G k q)] : Prop :=
  ∀ X Y : FreeLusztigRep G k q, D.IsBraidingAt X.obj Y.obj (β_ X Y).hom.hom.1

/-- A natural automorphism `θ` of the identity functor of the braided monoidal category with
duals of the objects of `Rep_q(G)` that are free of finite rank is a ribbon structure,
`θ_(X ⊗ Y) = (θ_X ⊗ θ_Y) ∘ c_(Y,X) ∘ c_(X,Y)` and `(θ_X)^* = θ_(X^*)`, with the values of the
ribbon structure of `φ` on highest weight vectors: on every object `X` it multiplies a vector
`v` of degree `x` that is killed by all divided powers `E_i^(n)` with `n ≥ 1` by
`(-1) ^ φ(x) * q^B (x, x + 2ρ)`. -/
def IsRibbonTwist (D : RibbonDatum G k q) [BraidedCategory (FreeLusztigRep G k q)]
    [RightRigidCategory (FreeLusztigRep G k q)] (θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 _) : Prop :=
  TensorCat.IsRibbon θ ∧ ∀ X : FreeLusztigRep G k q, D.IsTwistAt X.obj (θ.hom.app X).hom.1

/-- An automorphism `θ` of the identity functor of the braided category of the objects of
`Rep_q(G)` that are free of finite rank is the one of `φ`: followed by the Drinfeld morphism
`X → X**`, `v ↦ (f ↦ ev (c (v ⊗ f)))`, it is the action of `(-1) ^ φ K_2ρ`, so that for `v` of
degree `x` and `f` in the dual of `X`,
`ev (c_(X,X*) (θ_X v ⊗ f)) = (-1) ^ φ(x) * q^B (x, 2ρ) * f v`. -/
def IsDrinfeldTwist (D : RibbonDatum G k q) [BraidedCategory (FreeLusztigRep G k q)]
    (θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 _) : Prop :=
  ∀ (X : FreeLusztigRep G k q) (x : Λ) (v : X.obj.V) (f : Module.Dual k X.obj.V),
    v ∈ X.obj.weight x →
      (ε_ X (Xᘁ : FreeLusztigRep G k q)).hom.1
          ((β_ X (Xᘁ : FreeLusztigRep G k q)).hom.hom.1 ((θ.hom.app X).hom.1 v ⊗ₜ[k] f)) =
        (((-1) ^ (D.parity x).val * D.bicharacter x G.twoRho : kˣ) : k) * f v

end FreeLusztigRep

/-- The **braided monoidal and ribbon structure of `Rep_q(G)`** for the data `D`: the integer
`d`, the form `B`, the root of `q` and the homomorphism `φ : Λ → ℤ/2`.  It consists of

* a braiding `c` of the monoidal category `Rep_q(G)`, the one that Lusztig's construction assigns
  to `q^B`: if `v` in `X` has degree `x` and `w` in `Y` has degree `y`, then
  `c_(X,Y)⁻¹ (w ⊗ v) = q^(-B(x, y)) • Θ (v ⊗ w)`, where `Θ = ∑_ν Θ_ν` is Lusztig's quasi-R-matrix
  at `q`, an element of the completed `U⁻ ⊗ U⁺` acting with its legs exchanged,
  `a ⊗ b : v ⊗ w ↦ (b v) ⊗ (a w)`;
* the ribbon structure `θ` of `φ` for this braiding, on the braided subcategory of the objects
  that are free of finite rank, which have duals: `θ_(X ⊗ Y) = (θ_X ⊗ θ_Y) ∘ c_(Y,X) ∘ c_(X,Y)`,
  `(θ_X)^* = θ_(X^*)`, and `θ_X` followed by the Drinfeld morphism `v ↦ (f ↦ ev (c (v ⊗ f)))` of
  `X` is the action of `(-1) ^ φ K_2ρ`, multiplication by `(-1) ^ φ(x) * q^B (x, 2ρ)` in the
  degree `x`, where `2ρ` is the sum of the positive roots.

Thus `c (v ⊗ w) = τ (Π Θ⁻¹ (v ⊗ w))` with `Π` the multiplication by `q^B`; on a highest weight
vector `v` it is `q^B (x, y) • w ⊗ v`, and `θ` multiplies such a vector by
`(-1) ^ φ(x) * q^B (x, x + 2ρ)`.

`Θ` is the specialisation at `q` of the universal quasi-R-matrix over `ℚ(X)`, of which there is
exactly one for every ring and unit, and `Θ (v ⊗ w)` is a finite sum for integrable modules. A
ribbon structure needs duals, so `θ` lives on the objects that are free of finite rank, with the
restricted braiding. The coproduct `E ⊗ 1 + K ⊗ E` of Lusztig's formula is turned into the opposite
one `E ⊗ K + 1 ⊗ E` of the tensor product, so that `c` has the R-matrix of Example 1.19 of the
source on the module of `SL₂` of dimension two.

See more: gjs-finiteness-skein-modules p.9
See more: gjs-finiteness-skein-modules p.9
Convention: on all of `Rep_q(G)`; `Θ` is finite on integrable modules, specialised from the one over `ℚ(X)`; `θ` only on finite free objects; `Θ Π τ` is imposed on `c⁻¹`, coproduct `E⊗K+1⊗E`, so `c` carries `q^B` and Example 1.19's R-matrix; `θ` = (Drinfeld element of `c`)⁻¹·(-1)^φ K_2ρ, sign making it a twist. -/
structure LusztigRibbonData {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
    (D : RibbonDatum G k q) where
  /-- The braiding of `Rep_q(G)`. -/
  [braided : BraidedCategory (LusztigRep G k q)]
  /-- The braiding is the one of Lusztig's construction for `q^B`. -/
  isLusztigBraiding : LusztigRep.IsLusztigBraiding D
  /-- The twist `θ` of the objects that are free of finite rank. -/
  twist : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q)
  /-- The twist is a ribbon structure for the restriction of the braiding. -/
  isRibbon : TensorCat.IsRibbon twist
  /-- The twist is the one of `φ`: the inverse of the Drinfeld element times `(-1) ^ φ K_2ρ`. -/
  isDrinfeldTwist : FreeLusztigRep.IsDrinfeldTwist D twist

end QuantumGroup

end
