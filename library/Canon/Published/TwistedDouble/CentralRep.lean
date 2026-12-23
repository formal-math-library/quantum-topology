/-
Representations of a group as objects of the Drinfeld centre of twisted graded vector spaces.
-/
import Canon.Lemmas.Links.TwistedDouble.Exchange
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Basic

/-!
# Representations as central objects of twisted graded vector spaces

A representation `π` of a group `G` on a space `V` turns the direct sum `V ⊗ 1` of copies of the
unit object of `Vec_G^ω` into an object of the Drinfeld centre: `V ⊗ 1` is exchanged with an object
of degree `g` by means of `π g`. In the matrix model `TensorCat.VecG k ω` the space `V` comes with a
finite basis.

* `Published.TwistedDouble.repHalfBraiding ω π b`: this half-braiding.
* `Published.TwistedDouble.centralRep ω π b`: the object of the Drinfeld centre.
-/

universe u v w

open CategoryTheory MonoidalCategory TensorCat groupCohomology Module

noncomputable section

namespace Published.TwistedDouble

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)
  {V : Type w} [AddCommGroup V] [Module k V] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix of the operator `π g` in the basis `b`, with one row for each basis vector: the entry
at `(i, j)` is the coefficient of `b j` in `π g (b i)`. -/
def repMatrix (π : Representation k G V) (b : Basis ι k V) (g : G) : Matrix ι ι k :=
  (LinearMap.toMatrix b b (π g)).transpose

/-- The matrix of a product of two elements. -/
theorem repMatrix_mul (π : Representation k G V) (b : Basis ι k V) (g h : G) :
    repMatrix π b (g * h) = repMatrix π b h * repMatrix π b g := by
  rw [repMatrix, map_mul, LinearMap.toMatrix_mul, Matrix.transpose_mul]
  rfl

/-- The matrix of the identity. -/
theorem repMatrix_one (π : Representation k G V) (b : Basis ι k V) : repMatrix π b 1 = 1 := by
  rw [repMatrix, map_one, LinearMap.toMatrix_one, Matrix.transpose_one]

/-- The *half-braiding of a representation* `π` of `G` on a module `V` with a finite basis `b`. It
lives on the object `V ⊗ 1` of `Vec_G^ω`, the direct sum of one copy of the unit object for each
vector of `b`, and exchanges `V ⊗ 1` with an object `U` by `v ⊗ u ↦ u ⊗ (π g)⁻¹ v` for `u` of
degree `g`, up to the unit constraints `1 ⊗ U ≅ U ≅ U ⊗ 1`, which are trivial for normalized `ω`.

See more: egno-tensor-categories p.269
Convention: the source's half-braidings `U ⊗ Y ≅ Y ⊗ U` (Definition 7.13.1) are inverse to those used here; with them `u ⊗ v` goes to `π g v ⊗ u`. Read the other way, formula (8.103) would not respect tensor products. -/
def repHalfBraiding (π : Representation k G V) (b : Basis ι k V) :
    HalfBraiding (VecG.Obj.of k ω ι fun _ => 1) :=
  halfBraidingOfExchange (E := fun g => (unitScalar ω g : k) • repMatrix π b g⁻¹)
    (F := fun g => (((unitScalar ω g)⁻¹ : kˣ) : k) • repMatrix π b g)
    (fun g _ _ h => absurd ((one_mul g).trans (mul_one g).symm) h)
    (fun g _ _ h => absurd ((mul_one g).trans (one_mul g).symm) h)
    (fun g => by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, ← repMatrix_mul,
        mul_inv_cancel, repMatrix_one])
    (fun g h i l => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [unitScalar_mul, mul_inv_rev, repMatrix_mul, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring)

/-- The *central object of a representation* `π` of `G` on a module `V` with a finite basis: the
object `V ⊗ 1` of `Vec_G^ω`, all of degree `1`, with the half-braiding given by `π`.

See more: egno-tensor-categories p.269
Convention: `V` is given with a basis, as the objects of the matrix model of `Vec_G^ω` are; another basis gives an isomorphic object. -/
def centralRep (π : Representation k G V) (b : Basis ι k V) : DrinfeldCenter (VecG k ω) :=
  DrinfeldCenter.mk (VecG.Obj.of k ω ι fun _ => 1) (repHalfBraiding ω π b)

end Published.TwistedDouble
