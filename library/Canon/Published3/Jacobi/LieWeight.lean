/-
The weight system of a Lie algebra on Jacobi diagrams on intervals and circles.
-/
import Canon.Lemmas.Jacobi.SO3Weight
import Canon.Lemmas.Links3.Jacobi.LieWeight

/-!
# Lie algebra weight systems on Jacobi diagrams

A Lie algebra with an invariant form and a representation at every component of the skeleton make
a tensor of a Jacobi diagram: the edges stand for the inverse of the form, the trivalent vertices
for the bracket and the legs for the representations.

## Main definitions

* `Published3.lieWeight`: the weight system on the space of Jacobi diagrams whose skeleton consists
  of intervals and circles.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3

open Jacobi

section component

variable (K : Type*) [CommRing K] {S : Type} {κ : S → SiteKind} {n : S → Type*}
  [∀ s, Fintype (n s)]

/-- What is read off from the product of the matrices along the component `s` of the skeleton: the
entry in the row `i s` and the column `j s` on an interval, the trace on a circle. -/
def skeletonValue (i j : ∀ s : {s // κ s = .interval}, n s) (s : S) :
    Matrix (n s) (n s) K →ₗ[K] K :=
  if h : κ s = .interval then Matrix.entryLinearMap K K (i ⟨s, h⟩) (j ⟨s, h⟩)
  else Matrix.traceLinearMap (n s) K K

theorem skeletonValue_congr [∀ s, DecidableEq (n s)] (i j : ∀ s : {s // κ s = .interval}, n s)
    {s : S} (hs : κ s = .interval ∨ κ s = .circle) {ι : Type*} (f : ι → Matrix (n s) (n s) K)
    {l l' : List ι} (h : (κ s).SameLegs l l') :
    skeletonValue K i j s (l.map f).prod = skeletonValue K i j s (l'.map f).prod := by
  rcases hs with hs | hs <;> rw [hs] at h
  · rw [show l = l' from h]
  · obtain ⟨k, rfl⟩ := h
    rw [skeletonValue, dif_neg (by rw [hs]; decide), List.map_rotate]
    exact (trace_prod_rotate K _ k).symm

end component

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  {S : Type} [Fintype S] {κ : S → SiteKind} (hκ : ∀ s, κ s = .interval ∨ κ s = .circle)
  {n : S → Type*} [∀ s, Fintype (n s)] [∀ s, DecidableEq (n s)]
  (ρ : ∀ s, L →ₗ⁅K⁆ Matrix (n s) (n s) K)

/-- The **weight system** of a Lie algebra `L` with an invariant form `B` on the space of Jacobi
diagrams whose skeleton consists of intervals and circles, for a representation `ρ s` of `L` by
matrices at every component `s`.  The value is a matrix for the tensor product of the
representations at the intervals, with one entry if there is no interval.

A state gives an element of the orthonormal basis `b` to every edge of a diagram.  A trivalent
vertex with the elements `x`, `y`, `z` in its cyclic order contributes the factor `-B ⁅x, y⁆ z`,
and a component of the skeleton the product of the matrices of the elements at its legs, in the
order in which they are met; on a circle one takes the trace.  The products of all factors are
summed over the states.

See more: bar-natan-vassiliev-invariants p.13
See more: bar-natan-vassiliev-invariants p.14
See more: cdm-vassiliev-book p.182
Convention: any invariant form with an orthonormal basis over a commutative ring; over the complex numbers every nondegenerate symmetric form has one. The sources have one representation for all components. The sign at a vertex is that of the relation `S = T - U` of `Jacobi.TangleSpace`. -/
def lieWeight : TangleSpace K κ →ₗ[K]
    Matrix (∀ s : {s // κ s = .interval}, n s) (∀ s : {s // κ s = .interval}, n s) K :=
  (Matrix.ofLinearEquiv K).toLinearMap ∘ₗ LinearMap.pi fun i => LinearMap.pi fun j =>
    TangleSpace.tensorLift K κ (f := fun x y z => -B ⁅b x, b y⁆ (b z))
      (LieWeight.isStructureTensor b hB hb)
      (fun s l => skeletonValue K i j s (l.map fun a => ρ s (b a)).prod)
      (fun s h => by rcases hκ s with h' | h' <;> cases h.symm.trans h')
      (fun s _ _ => skeletonValue_congr K i j (hκ s) _)
      fun s _ => LieWeight.sum_mul_functional b hB hb (ρ s) (skeletonValue K i j s)

end Published3
