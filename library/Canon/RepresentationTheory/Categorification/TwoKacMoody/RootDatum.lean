import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Root data of the type of a Cartan matrix, and quivers with an automorphism

A generalized Cartan matrix `C = (aᵢⱼ)` indexed by `I` fixes the integers `⟨αᵢ^∨, αⱼ⟩`.  A root
datum of type `C` realises them by simple roots in a weight lattice `X` and simple coroots in a
coweight lattice `Y`, the two lattices being in perfect duality.  This file holds the root data
and the notions attached to one of them, and the quivers with a compatible automorphism, whose
orbits of vertices index a symmetrizable Cartan matrix.

## Main definitions

* `Matrix.RootDatum C X Y`: the root data of type `C` on the lattices `X` and `Y`.
* `Matrix.RootDatum.dominantWeights`: the weights pairing to a natural number with every simple
  coroot.
* `Matrix.RootDatum.IsDualWeylVector`: the rational coweights `ρ^∨` with `ρ^∨(αᵢ) = 1` for all
  `i`.
* `Matrix.RootDatum.SymmetrizedForm`: a symmetric form on `X` with
  `(αᵢ, μ) = dᵢ ⟨αᵢ^∨, μ⟩`, where `(αᵢ, αᵢ) = 2 dᵢ` and `dᵢ` is a positive integer.
* `Quiver.WithAutomorphism`: a compatible automorphism of a quiver, with its Cartan datum
  `Quiver.WithAutomorphism.cartanPairing` and Cartan matrix `Quiver.WithAutomorphism.cartanMatrix`.
* `AddShiftQuiver`, `MulShiftQuiver`: the quivers of type `A` on a set of scalars, with an arrow
  from `i` to `i + 1`, respectively from `i` to `q i`.
-/

noncomputable section

namespace Matrix

variable {I : Type*} (C : Matrix I I ℤ)

/-- A root datum of type `C` on the abelian groups `X`, of weights, and `Y`, of coweights, for a
matrix of integers `C = (aᵢⱼ)` indexed by `I`.  It asks that `C` is a generalized Cartan matrix
and that `X` and `Y` are free of finite rank, and consists of a perfect pairing
`⟨-, -⟩ : Y × X → ℤ` and of two injective maps `i ↦ αᵢ` from `I` to `X` and `i ↦ αᵢ^∨` from `I`
to `Y`, the simple roots and the simple coroots, such that `⟨αᵢ^∨, αⱼ⟩ = aᵢⱼ`.

See more: standard; rouquier-2-kac-moody p.33
Convention: the type is given by the matrix `C` of the integers `⟨i, j_X⟩`, which for a Cartan datum `(I, ·)` is `C i j = 2 (i · j) / (i · i)`; every generalized Cartan matrix on every index type is admitted, symmetrizable or not. -/
structure RootDatum (X Y : Type*) [AddCommGroup X] [AddCommGroup Y] where
  /-- The matrix `C` is a generalized Cartan matrix. -/
  isGeneralizedCartan : C.IsGeneralizedCartan
  /-- The group of weights is free. -/
  free_X : Module.Free ℤ X
  /-- The group of weights is finitely generated. -/
  finite_X : Module.Finite ℤ X
  /-- The group of coweights is free. -/
  free_Y : Module.Free ℤ Y
  /-- The group of coweights is finitely generated. -/
  finite_Y : Module.Finite ℤ Y
  /-- The pairing `⟨-, -⟩ : Y × X → ℤ` of coweights with weights. -/
  pairing : Y →ₗ[ℤ] X →ₗ[ℤ] ℤ
  /-- The pairing identifies each of `X` and `Y` with the dual of the other. -/
  isPerfPair : pairing.IsPerfPair
  /-- The simple root `αᵢ`. -/
  simpleRoot : I → X
  /-- The simple coroot `αᵢ^∨`. -/
  simpleCoroot : I → Y
  /-- Distinct indices have distinct simple roots. -/
  injective_simpleRoot : Function.Injective simpleRoot
  /-- Distinct indices have distinct simple coroots. -/
  injective_simpleCoroot : Function.Injective simpleCoroot
  /-- The simple coroot of `i` pairs with the simple root of `j` to the entry `aᵢⱼ` of `C`. -/
  pairing_simpleCoroot_simpleRoot : ∀ i j, pairing (simpleCoroot i) (simpleRoot j) = C i j

/-- The graph of the matrix `C` on its index set: two distinct indices `i` and `j` are joined by
an edge when `aᵢⱼ ≠ 0` or `aⱼᵢ ≠ 0`.  For a generalized Cartan matrix the two conditions agree,
and this is the graph under the Dynkin diagram of `C`.

See more: rouquier-2-kac-moody p.33
Convention: only the simple graph under the Dynkin diagram is kept; the multiplicities and the arrows of its edges are the entries of `C` itself. -/
def dynkinGraph : SimpleGraph I := SimpleGraph.fromRel fun i j => C i j ≠ 0

namespace RootDatum

variable {C} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : C.RootDatum X Y)

/-- A root datum is `Y`-regular when its simple coroots are linearly independent in `Y`. -/
def IsYRegular : Prop := LinearIndependent ℤ D.simpleCoroot

/-- The dominance relation on weights: `μ` is below `ν` when `ν - μ` is a sum of simple roots,
with repetitions allowed. -/
def DominanceLE (μ ν : X) : Prop := ν - μ ∈ AddSubmonoid.closure (Set.range D.simpleRoot)

/-- The dominant weights of a root datum: the weights `λ` in `X` whose pairing `⟨αᵢ^∨, λ⟩` with
every simple coroot is a natural number.

See more: rouquier-2-kac-moody p.47; rouquier-2-kac-moody p.47 -/
def dominantWeights : Set X := {μ | ∀ i, 0 ≤ D.pairing (D.simpleCoroot i) μ}

/-- An additive map `ρ^∨ : X → ℚ`, a rational coweight, is a dual Weyl vector of a root datum
when `ρ^∨(αᵢ) = 1` for every index `i`.

See more: rouquier-2-kac-moody p.33 -/
def IsDualWeylVector (ρv : X →ₗ[ℤ] ℚ) : Prop := ∀ i, ρv (D.simpleRoot i) = 1

/-- A symmetrized form of a root datum: a symmetric bilinear form `(-, -)` on the weights, with
rational values, such that every simple root has `(αᵢ, αᵢ) = 2 dᵢ` for a positive integer `dᵢ`
and `(αᵢ, μ) = dᵢ ⟨αᵢ^∨, μ⟩` for every weight `μ`.  On the simple roots it is the symmetric matrix
`(dᵢ aᵢⱼ)`, so the integers `dᵢ` symmetrize `C`.

See more: rouquier-2-kac-moody p.33
Convention: the form is not normalised, so all positive multiples by which the `dᵢ` stay integers occur; its values off the span of the simple roots are part of the datum. -/
structure SymmetrizedForm where
  /-- The form `(-, -)` on the weights. -/
  form : X →ₗ[ℤ] X →ₗ[ℤ] ℚ
  /-- The form is symmetric. -/
  symm : ∀ μ ν, form μ ν = form ν μ
  /-- Pairing with a simple root is `dᵢ = (αᵢ, αᵢ) / 2` times pairing with its coroot. -/
  form_simpleRoot : ∀ i μ, form (D.simpleRoot i) μ =
    form (D.simpleRoot i) (D.simpleRoot i) / 2 * D.pairing (D.simpleCoroot i) μ
  /-- The square length of a simple root is a positive even integer. -/
  exists_form_simpleRoot_self : ∀ i, ∃ d : ℕ, 0 < d ∧
    form (D.simpleRoot i) (D.simpleRoot i) = 2 * d

/-- The square length of a simple root in a symmetrized form is at least `2`. -/
theorem SymmetrizedForm.two_le {D : C.RootDatum X Y} (S : D.SymmetrizedForm) (i : I) :
    2 ≤ S.form (D.simpleRoot i) (D.simpleRoot i) := by
  obtain ⟨d, hd, h⟩ := S.exists_form_simpleRoot_self i
  have h1 : 1 ≤ d := by omega
  have h2 : (1 : ℚ) ≤ d := by exact_mod_cast h1
  rw [h]
  linarith

end RootDatum

end Matrix

namespace Quiver

variable (V : Type*) [Quiver V]

/-- A compatible automorphism of the quiver `V`: a permutation `a` of the vertices and a
permutation `a` of the arrows that commute with source and target, where any two vertices are
joined by finitely many arrows and no arrow joins two vertices of one orbit of `a`.

See more: standard; rouquier-2-kac-moody p.28 -/
structure WithAutomorphism where
  /-- The permutation of the vertices. -/
  vertexAut : Equiv.Perm V
  /-- The permutation of the arrows. -/
  arrowAut : Equiv.Perm (Quiver.Total V)
  /-- The source of the image of an arrow is the image of its source. -/
  left_arrowAut : ∀ h, (arrowAut h).left = vertexAut h.left
  /-- The target of the image of an arrow is the image of its target. -/
  right_arrowAut : ∀ h, (arrowAut h).right = vertexAut h.right
  /-- There are finitely many arrows from one vertex to another. -/
  finite_hom : ∀ i j : V, Finite (i ⟶ j)
  /-- The source and the target of an arrow lie in different orbits of the vertices. -/
  not_sameCycle : ∀ h : Quiver.Total V, ¬ vertexAut.SameCycle h.left h.right

namespace WithAutomorphism

variable {V} (Q : WithAutomorphism V)

/-- The orbits of the vertices of a quiver under its automorphism. -/
abbrev Orbit := Quotient (Equiv.Perm.SameCycle.setoid Q.vertexAut)

open scoped Classical in
/-- The Cartan datum of a quiver with automorphism whose orbits of vertices are finite:
`i · i` is twice the number of vertices of the orbit `i`, and for `i ≠ j` the integer `i · j`
is minus the number of arrows with one end in `i` and the other in `j`. -/
def cartanPairing (hQ : ∀ i : Q.Orbit, {x : V | Quotient.mk'' x = i}.Finite) (i j : Q.Orbit) :
    ℤ :=
  if i = j then 2 * (hQ i).toFinset.card else -(Nat.card {h : Quiver.Total V //
    (Quotient.mk'' h.left = i ∧ Quotient.mk'' h.right = j) ∨
      (Quotient.mk'' h.left = j ∧ Quotient.mk'' h.right = i)} : ℤ)

/-- The Cartan matrix of a quiver with automorphism, with entries `2 (i · j) / (i · i)`. -/
def cartanMatrix (hQ : ∀ i : Q.Orbit, {x : V | Quotient.mk'' x = i}.Finite) :
    Matrix Q.Orbit Q.Orbit ℤ :=
  fun i j => 2 * Q.cartanPairing hQ i j / Q.cartanPairing hQ i i

/-- The number `dᵢⱼ` of orbits of arrows, under the automorphism, that consist of arrows from a
vertex of the orbit `i` to a vertex of the orbit `j`. -/
def arrowOrbitCount (i j : Q.Orbit) : ℕ :=
  Nat.card {o : Quotient (Equiv.Perm.SameCycle.setoid Q.arrowAut) //
    ∃ h : Quiver.Total V, Quotient.mk'' h = o ∧ Quotient.mk'' h.left = i ∧
      Quotient.mk'' h.right = j}

end WithAutomorphism

open scoped Classical in
/-- The Cartan matrix of a quiver: `2` on the diagonal, and off the diagonal minus the number of
arrows between the two vertices, in either direction. -/
def cartanMatrix : Matrix V V ℤ :=
  fun i j => if i = j then 2 else -(Nat.card (i ⟶ j) + Nat.card (j ⟶ i) : ℤ)

end Quiver

variable {k : Type*} [Field k]

/-- The vertices of the quiver on a set `I` of scalars that has an arrow from `i` to `i + 1`
whenever both lie in `I`. -/
def AddShiftQuiver (I : Set k) : Type _ := I

instance (I : Set k) : Quiver.{0} (AddShiftQuiver I) :=
  ⟨fun i j => PLift.{0} ((j : I).1 = (i : I).1 + 1)⟩

/-- The vertices of the quiver on a set `I` of units that has an arrow from `i` to `q i`
whenever both lie in `I`, for a unit `q ≠ 1`. -/
def MulShiftQuiver (q : {q : kˣ // q ≠ 1}) (I : Set kˣ) : Type _ := I

instance (q : {q : kˣ // q ≠ 1}) (I : Set kˣ) : Quiver.{0} (MulShiftQuiver q I) :=
  ⟨fun i j => PLift.{0} ((j : I).1 = q.1 * (i : I).1)⟩

open scoped Classical in
/-- The Lie algebra over `R` of the Cartan matrix of the quiver `MulShiftQuiver q I`. -/
abbrev MulShiftQuiver.lieAlgebra (R : Type*) [CommRing R] (q : {q : kˣ // q ≠ 1}) (I : Set kˣ) :=
  Matrix.ToLieAlgebra R (Quiver.cartanMatrix (MulShiftQuiver q I))

open scoped Classical in
/-- The Lie algebra over `R` of the Cartan matrix of the quiver `AddShiftQuiver I`. -/
abbrev AddShiftQuiver.lieAlgebra (R : Type*) [CommRing R] (I : Set k) :=
  Matrix.ToLieAlgebra R (Quiver.cartanMatrix (AddShiftQuiver I))
