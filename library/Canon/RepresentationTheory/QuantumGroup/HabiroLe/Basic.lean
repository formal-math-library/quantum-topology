import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Canon.RingTheory.HopfAlgebra.Topological.Quasitriangular
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.GradingGroup
import Canon.RepresentationTheory.QuantumGroup.Forms
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.QPochhammer
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Drinfeld–Jimbo quantum groups of semisimple type

Let `k` be a field and `v` the variable of `k(v)`. For a Gram matrix `A` of simple roots, a matrix
`P` of pairings and a matrix `C` of exponents, `QuantumGroup.DrinfeldJimbo k A P C` is the algebra
on `E i`, `F i` and a torus `K μ`, `μ : κ → ℤ`, with the Drinfeld–Jimbo relations. The torus is a
lattice with a chosen finite basis `κ`, whose rank may exceed the number of simple roots, as for the
coweight lattice of a reductive group with central torus. `P` pairs that basis with the simple roots
and row `i` of `C` holds the coordinates of the element whose `K` stands in the commutator of `E i`
and `F i`: the root `i`, or `d i` times its coroot in a coweight lattice; `d i = A i i / 2`.

## Main definitions

* `QuantumGroup.DrinfeldJimbo`: the algebra, with generators `E`, `F`, `K`, on a lattice of any
  finite rank.
* `QuantumGroup.UqRoot`: the torus is the root lattice.
* `QuantumGroup.UqSimplyConnected`: the torus is the weight lattice, in fundamental weights.
-/

noncomputable section

open TensorProduct
open scoped Matrix

namespace QuantumGroup

variable (k : Type*) [Field k] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (A : Matrix ι ι ℤ)
  (P : Matrix κ ι ℤ) (C : Matrix ι κ ℤ)

/-- The balanced divided power `x ^ n / [n]!` at the parameter `v ^ d`; it is `0` where that
factorial vanishes. -/
def balancedDividedPower {K B : Type*} [Field K] [Ring B] [Algebra K B] (v : Kˣ) (d : ℤ) (x : B)
    (n : ℕ) : B :=
  (balancedFactorial (v ^ d) n)⁻¹ • x ^ n

namespace DrinfeldJimbo

/-- The quantum Serre element of `X i`, `X j` in degree `1 - 2 A i j / A i i`, at the parameter
`v ^ (A i i / 2)`. -/
def serre {B : Type*} [Ring B] [Algebra (RatFunc k) B] (X : ι → B) (i j : ι) : B :=
  let n := (1 - 2 * A i j / A i i).toNat
  ∑ r ∈ Finset.range (n + 1), ((-1) ^ r * balancedBinomial (ratParam k ^ (A i i / 2)) n r) •
    (X i ^ (n - r) * X j * X i ^ r)

/-- The symbols which generate a Drinfeld–Jimbo quantum group of semisimple type: `E i` and `F i`
for a simple root `i`, and `K μ` for an element `μ` of the lattice `κ → ℤ`.

See more: habiro-le-unified-simple-lie p.37
Convention: a torus element is named by its coordinates in a free lattice of finite rank, which need not be the number of simple roots: `K μ` stands for the `K` of `∑ μ j b j` in a basis `b` indexed by `κ`, such as the simple roots of `U_q`, the fundamental weights of its simply connected form, or a basis of the coweight lattice of a reductive group. -/
inductive Generator (ι κ : Type*) | E (i : ι) | F (i : ι) | K (μ : κ → ℤ)

end DrinfeldJimbo

/-- The defining relations of the quantum group of semisimple type, with `v i = v ^ (A i i / 2)`:
`K 0 = 1`, `K μ K ν = K (μ + ν)`, `K μ` scales `E i` by `v ^ (μ ᵥ* P) i` and `F i` by the inverse,
`[E i, F j]` is `δ i j (K (C i) - K (-C i)) / (v i - (v i)⁻¹)`, and the quantum Serre relations
hold in degree `1 - 2 A i j / A i i`.

See more: habiro-le-unified-simple-lie p.37
Convention: `A` is the Gram matrix; `P` pairs a lattice basis with the roots and row `i` of `C` writes in it the element of `Kᵢ`, the root, or `dᵢ` times the coroot in a coweight lattice; so `U_q` is `P = A`, `C = 1`. For any integer matrices: quotients are rounded, the Serre degree is cut at `0`, `0⁻¹ = 0`. (55), as we read and formalise it, has `F` in place of the printed `E` on its right. -/
inductive DrinfeldJimbo.Rel :
    FreeAlgebra (RatFunc k) (Generator ι κ) → FreeAlgebra (RatFunc k) (Generator ι κ) → Prop
  | K_zero : Rel (FreeAlgebra.ι (RatFunc k) (Generator.K 0)) 1
  | K_add (μ ν : κ → ℤ) : Rel ((FreeAlgebra.ι (RatFunc k) (Generator.K μ)) * (FreeAlgebra.ι (RatFunc k) (Generator.K ν))) (FreeAlgebra.ι (RatFunc k) (Generator.K (μ + ν)))
  | K_E (μ : κ → ℤ) (i : ι) :
      Rel ((FreeAlgebra.ι (RatFunc k) (Generator.K μ)) * (FreeAlgebra.ι (RatFunc k) (Generator.E i))) ((↑((ratParam k) ^ (μ ᵥ* P) i) : RatFunc k) • ((FreeAlgebra.ι (RatFunc k) (Generator.E i)) * (FreeAlgebra.ι (RatFunc k) (Generator.K μ))))
  | K_F (μ : κ → ℤ) (i : ι) :
      Rel ((FreeAlgebra.ι (RatFunc k) (Generator.K μ)) * (FreeAlgebra.ι (RatFunc k) (Generator.F i)))
        ((↑((ratParam k) ^ (-(μ ᵥ* P) i)) : RatFunc k) • ((FreeAlgebra.ι (RatFunc k) (Generator.F i)) * (FreeAlgebra.ι (RatFunc k) (Generator.K μ))))
  | E_F (i j : ι) : Rel ((FreeAlgebra.ι (RatFunc k) (Generator.E i)) * (FreeAlgebra.ι (RatFunc k) (Generator.F j)) - (FreeAlgebra.ι (RatFunc k) (Generator.F j)) * (FreeAlgebra.ι (RatFunc k) (Generator.E i))) (if i = j then
      ((↑((ratParam k) ^ (A i i / 2)) : RatFunc k) - ↑((ratParam k) ^ (-(A i i / 2))))⁻¹ •
        ((FreeAlgebra.ι (RatFunc k) (Generator.K (C i))) - (FreeAlgebra.ι (RatFunc k) (Generator.K (-C i))))
      else 0)
  | serre_E (i j : ι) (h : i ≠ j) : Rel (serre k A (fun i => (FreeAlgebra.ι (RatFunc k) (Generator.E i))) i j) 0
  | serre_F (i j : ι) (h : i ≠ j) : Rel (serre k A (fun i => (FreeAlgebra.ι (RatFunc k) (Generator.F i))) i j) 0

/-- The Drinfeld–Jimbo quantum group of semisimple type over `k(v)`: the algebra on `E i`, `F i`,
`K μ` with the relations `DrinfeldJimbo.Rel`.

See more: habiro-le-unified-simple-lie p.37
Convention: the torus is a free lattice of any finite rank in a basis indexed by `κ`: a lattice between roots and weights, or the coweight lattice of a reductive group. `A` is the Gram matrix, `P` the pairing of the basis with the roots, row `i` of `C` the element of `Kᵢ` in it (the root, or `dᵢ` times the coroot); `U_q` is `P = A`, `C = 1`. `k` is any field, `ℂ` in the sources; the definition is written for all integer matrices. -/
abbrev DrinfeldJimbo : Type _ := RingQuot (DrinfeldJimbo.Rel k A P C)

namespace DrinfeldJimbo

variable {k A P C}
/-- In a Drinfeld–Jimbo quantum group of semisimple type, the Serre generator `E i` of the simple root `i`.

See more: habiro-le-unified-simple-lie p.37
Convention: torus elements by coordinates in a lattice basis, as in `QuantumGroup.DrinfeldJimbo`. -/
abbrev E (i : ι) : DrinfeldJimbo k A P C :=
  RingQuot.mkAlgHom (RatFunc k) _ (FreeAlgebra.ι (RatFunc k) (Generator.E i))
/-- In a Drinfeld–Jimbo quantum group of semisimple type, the Serre generator `F i` of the simple root `i`.

See more: habiro-le-unified-simple-lie p.37
Convention: torus elements by coordinates in a lattice basis, as in `QuantumGroup.DrinfeldJimbo`. -/
abbrev F (i : ι) : DrinfeldJimbo k A P C :=
  RingQuot.mkAlgHom (RatFunc k) _ (FreeAlgebra.ι (RatFunc k) (Generator.F i))
/-- In a Drinfeld–Jimbo quantum group of semisimple type, the element `K μ` of the quantum Cartan part at the lattice element `μ`.

See more: habiro-le-unified-simple-lie p.37
Convention: torus elements by coordinates in a lattice basis, as in `QuantumGroup.DrinfeldJimbo`. -/
abbrev K (μ : κ → ℤ) : DrinfeldJimbo k A P C :=
  RingQuot.mkAlgHom (RatFunc k) _ (FreeAlgebra.ι (RatFunc k) (Generator.K μ))

variable (k A P C)
/-- A Hopf algebra structure on the quantum group with the standard values on generators:
`K μ` grouplike, `Δ(E i) = E i ⊗ 1 + Kᵢ ⊗ E i` and `Δ(F i) = F i ⊗ Kᵢ⁻¹ + 1 ⊗ F i`, where
`Kᵢ = K (C i)`. -/
structure HopfStructure where
  comul : DrinfeldJimbo k A P C →ₐ[RatFunc k]
    DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C
  counit : DrinfeldJimbo k A P C →ₐ[RatFunc k] RatFunc k
  antipode : DrinfeldJimbo k A P C →ₗ[RatFunc k] DrinfeldJimbo k A P C
  coassoc : (TensorProduct.assoc _ _ _ _).toLinearMap ∘ₗ
      comul.toLinearMap.rTensor _ ∘ₗ comul.toLinearMap =
    comul.toLinearMap.lTensor _ ∘ₗ comul.toLinearMap
  rTensor_counit : counit.toLinearMap.rTensor _ ∘ₗ comul.toLinearMap = TensorProduct.mk _ _ _ 1
  lTensor_counit : counit.toLinearMap.lTensor _ ∘ₗ comul.toLinearMap =
    (TensorProduct.mk _ _ _).flip 1
  mul_antipode_rTensor : LinearMap.mul' _ _ ∘ₗ antipode.rTensor _ ∘ₗ comul.toLinearMap =
    Algebra.linearMap _ _ ∘ₗ counit.toLinearMap
  mul_antipode_lTensor : LinearMap.mul' _ _ ∘ₗ antipode.lTensor _ ∘ₗ comul.toLinearMap =
    Algebra.linearMap _ _ ∘ₗ counit.toLinearMap
  comul_K (μ : κ → ℤ) : comul (K μ) = K μ ⊗ₜ K μ
  comul_E (i : ι) : comul (E i) = E i ⊗ₜ 1 + K (C i) ⊗ₜ E i
  comul_F (i : ι) : comul (F i) = F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i
  counit_K (μ : κ → ℤ) : counit (K μ) = 1
  counit_E (i : ι) : counit (E i) = 0
  counit_F (i : ι) : counit (F i) = 0

variable {k A P C} in
@[reducible] def HopfStructure.toHopfAlgebra (H : HopfStructure k A P C) :
    HopfAlgebra (RatFunc k) (DrinfeldJimbo k A P C) :=
  letI : Coalgebra (RatFunc k) (DrinfeldJimbo k A P C) :=
    { comul := H.comul.toLinearMap
      counit := H.counit.toLinearMap
      coassoc := H.coassoc
      rTensor_counit_comp_comul := H.rTensor_counit
      lTensor_counit_comp_comul := H.lTensor_counit }
  letI : Bialgebra (RatFunc k) (DrinfeldJimbo k A P C) :=
    .mk' _ _ (map_one H.counit) (map_mul H.counit _ _) (map_one H.comul) (map_mul H.comul _ _)
  { antipode := H.antipode
    mul_antipode_rTensor_comul := H.mul_antipode_rTensor
    mul_antipode_lTensor_comul := H.mul_antipode_lTensor }

/-- An anti-automorphism of the quantum group fixing every `E i` and `F i` and inverting every
`K μ`. -/
structure CartanAntiAutomorphism extends
    DrinfeldJimbo k A P C ≃ₐ[RatFunc k] (DrinfeldJimbo k A P C)ᵐᵒᵖ where
  map_E (i : ι) : toFun (E i) = MulOpposite.op (E i)
  map_F (i : ι) : toFun (F i) = MulOpposite.op (F i)
  map_K (μ : κ → ℤ) : toFun (K μ) = MulOpposite.op (K (-μ))

/-- An automorphism of the quantum group exchanging `E i` with `F i` and inverting every `K μ`,
the Chevalley involution. -/
structure ChevalleyInvolution extends
    DrinfeldJimbo k A P C ≃ₐ[RatFunc k] DrinfeldJimbo k A P C where
  map_E (i : ι) : toFun (E i) = F i
  map_F (i : ι) : toFun (F i) = E i
  map_K (μ : κ → ℤ) : toFun (K μ) = K (-μ)

/-- A semilinear automorphism of the quantum group over `v ↦ v⁻¹` with `E i ↦ -F i Kᵢ`,
`F i ↦ -Kᵢ⁻¹ E i`, fixing the torus, where `Kᵢ = K (C i)`. -/
structure MirrorAutomorphism extends DrinfeldJimbo k A P C ≃+* DrinfeldJimbo k A P C where
  scalarMap : RatFunc k ≃+* RatFunc k
  scalarMap_C (c : k) : scalarMap (RatFunc.C c) = RatFunc.C c
  scalarMap_X : scalarMap RatFunc.X = RatFunc.X⁻¹
  map_smul' (c : RatFunc k) (x : DrinfeldJimbo k A P C) : toFun (c • x) = scalarMap c • toFun x
  map_E (i : ι) : toFun (E i) = -(F i * K (C i))
  map_F (i : ι) : toFun (F i) = -(K (-C i) * E i)
  map_K (μ : κ → ℤ) : toFun (K μ) = K μ

/-- The degree of a generator in the root lattice: `αᵢ` for `E i`, `-αᵢ` for `F i`, `0` for a
torus element. -/
def Generator.degree : Generator ι κ → ι → ℤ
  | .E i => Pi.single i 1 | .F i => -Pi.single i 1 | .K _ => 0

/-- The subalgebra generated by the elements `E i`. -/
def positivePart : Subalgebra (RatFunc k) (DrinfeldJimbo k A P C) :=
  Algebra.adjoin _ (Set.range E)
/-- The subalgebra generated by the elements `F i`. -/
def negativePart : Subalgebra (RatFunc k) (DrinfeldJimbo k A P C) :=
  Algebra.adjoin _ (Set.range F)
end DrinfeldJimbo

/-- The quantum group of a Gram matrix with the torus on the root lattice: `P = A` and `C = 1`. -/
abbrev UqRoot : Type _ := DrinfeldJimbo k A A (1 : Matrix ι ι ℤ)

/-- The Cartan integers `2 (αᵢ, αⱼ) / (αⱼ, αⱼ)` of a Gram matrix: row `i` lists the coordinates
of the simple root `αᵢ` in the fundamental weights.

See more: habiro-le-unified-simple-lie p.38
See more: habiro-le-unified-simple-lie p.37; habiro-le-unified-simple-lie p.38
Convention: the entry in row `i`, column `j` divides by the square length of the root `j`, so it is the value at `αᵢ` of the coroot of `αⱼ` (the indexing of Humphreys, the transpose of that of Kac) and row `i` is `αᵢ` in fundamental weights. It is the integer quotient, for any integer matrix: exact on the Gram matrix of simple roots, and `0` where the diagonal entry is `0`. -/
def cartanOfGram : Matrix ι ι ℤ := Matrix.of fun i j => 2 * A i j / A j j

/-- The pairing of the fundamental weights with the simple roots: `(ϖ j, αᵢ) = δ i j dᵢ`. -/
abbrev fundamentalPairing : Matrix ι ι ℤ := Matrix.diagonal fun i => A i i / 2

/-- The simply connected quantum group of a simple Lie algebra with Gram matrix `A`: the torus
is the weight lattice in the basis of fundamental weights `ϖ j`, so that
`(ϖ j, αᵢ) = δ i j dᵢ` and `αᵢ` has the coordinates `cartanOfGram A i`.

See more: habiro-le-unified-simple-lie p.38
See more: habiro-le-unified-simple-lie p.37; habiro-le-unified-simple-lie p.38
Convention: given by generators and relations, a standard form of the subalgebra of `U_h[h⁻¹]` generated by `E`, `F` and the `K` of fundamental weights; `A` is the Gram matrix of the simple roots, and the definition is written for all integer matrices over any field. -/
abbrev UqSimplyConnected : Type _ :=
  DrinfeldJimbo k A (fundamentalPairing A) (cartanOfGram A)

end QuantumGroup
