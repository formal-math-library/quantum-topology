import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Topology.Connected.Basic

namespace RootPairing

section Wall

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The P-wall `W_P = {λ | ⟨λ, α̌⟩ = 0 for every α ∈ L}`, where `L` is the Levi root subsystem of
the partial flag variety `P`. It is a linear subspace of the weight space. `L = ∅` (`P = B`)
gives the whole space.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, §3, unnumbered, p. 39.
Catalogue: rt-def-p-wall. -/
def pWall (L : Set ι) : Submodule R M where
  carrier := {x | ∀ i ∈ L, P.coroot' i x = 0}
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c x hx i hi := by rw [map_smul, hx i hi, smul_zero]

/-- Membership in the P-wall: `λ ∈ W_P` iff `⟨λ, α̌⟩ = 0` for every Levi root `α ∈ L`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, §3, unnumbered, p. 39.
Catalogue: rt-def-p-wall. -/
@[simp] theorem mem_pWall (L : Set ι) (x : M) :
    x ∈ P.pWall L ↔ ∀ i ∈ L, P.coroot' i x = 0 :=
  Iff.rfl

end Wall

section Real

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

/-- The complement, inside the P-wall `W_P`, of the affine coroot hyperplanes
`H_{α̌,n} = {λ | ⟨λ, α̌⟩ = n}` (`α` a root, `n ∈ ℤ`) that do not contain `W_P`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, §3, unnumbered, p. 39.
Catalogue: rt-def-p-alcove. -/
def pAlcoveComplement (L : Set ι) : Set M :=
  {x | x ∈ P.pWall L ∧ ∀ i (n : ℤ),
    ¬ ((P.pWall L : Set M) ⊆ {y | P.coroot' i y = n}) → P.coroot' i x ≠ n}

/-- Auxiliary: the connected components of `W_P` minus the affine coroot hyperplanes `H_{α̌,n}`
that do not contain `W_P`, in the topology that `M` carries. The instance is unconstrained: with
the discrete topology on `M = ℝ` the components are points, not intervals. The printed P-alcoves
take the Euclidean topology of the finite-dimensional `Λ_ℝ`; they are
`RootPairing.euclideanPAlcoves`, declared in the leaf
`Canon.RepresentationTheory.Modular.PAlcove.Euclidean`, which imports this module and is not
seen from here.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, §3, unnumbered, p. 39 (auxiliary; the printed notion is
`RootPairing.euclideanPAlcoves`).
Catalogue: rt-def-p-alcove. -/
def pAlcoves [TopologicalSpace M] (L : Set ι) : Set (Set M) :=
  {A | ∃ x ∈ P.pAlcoveComplement L, A = connectedComponentIn (P.pAlcoveComplement L) x}

/-- The complement, inside the P-wall `W_P`, of the linear coroot hyperplanes
`H_{α̌,0} = {λ | ⟨λ, α̌⟩ = 0}` that do not contain `W_P`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, proof of Lemma 4.3.1, unnumbered, p. 45.
Catalogue: rt-def-p-chamber. -/
def pChamberComplement (L : Set ι) : Set M :=
  {x | x ∈ P.pWall L ∧ ∀ i,
    ¬ ((P.pWall L : Set M) ⊆ {y | P.coroot' i y = 0}) → P.coroot' i x ≠ 0}

/-- Auxiliary: the connected components of `W_P` minus its intersections with the coroot
hyperplanes not containing `W_P`, in the topology that `M` carries. The instance is unconstrained:
with the discrete topology on `M = ℝ` and `L = ∅` the components are points, not the two
half-lines (discrete gives singletons). For `L = ∅`
these are the Weyl chambers.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, proof of Lemma 4.3.1, unnumbered, p. 45 (auxiliary; the
printed notion is `RootPairing.euclideanPChambers`).
Catalogue: rt-def-p-chamber. -/
def pChambers [TopologicalSpace M] (L : Set ι) : Set (Set M) :=
  {D | ∃ x ∈ P.pChamberComplement L, D = connectedComponentIn (P.pChamberComplement L) x}

/-- Auxiliary: a Weyl chamber `C` (a P-chamber for `L = ∅`, i.e. a component of the complement
of the coroot hyperplanes) is near the P-wall if its closure contains a P-chamber, chambers and
closure in the topology that `M` carries. The instance is unconstrained: with the discrete
topology on `M = ℝ` and `L = ∅` the chambers are points, not the two half-lines (discrete gives
singletons).
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, proof of Lemma 4.3.1, unnumbered, p. 45 (auxiliary; the
printed notion is `RootPairing.IsNearPWallEuclidean`).
Catalogue: rt-def-weyl-chamber-near-p-wall. -/
def IsNearPWall [TopologicalSpace M] (L : Set ι) (C : Set M) : Prop :=
  C ∈ P.pChambers ∅ ∧ ∃ D ∈ P.pChambers L, D ⊆ closure C

end Real

namespace Base

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} (b : P.Base)

/-- `A₁` lies above `A₂` (for alcoves `A₁, A₂`): for every positive coroot `α̌` and `n ∈ ℤ` such
that `H_{α̌,n}` separates `A₁` and `A₂`, `A₁` lies above `H_{α̌,n}` and `A₂` below it:
`⟨α̌, λ₂⟩ < n < ⟨α̌, λ₁⟩` for all `λ₁ ∈ A₁`, `λ₂ ∈ A₂`.
The source defines the relation for alcoves only; here `A₁` and `A₂` are any subsets of `M`. It
is meaningful only when `A₁ ∈ P.pAlcoves ∅` and `A₂ ∈ P.pAlcoves ∅`, for the Euclidean topology,
and every user must carry these memberships: off the alcoves it says nothing printed (`∅` lies
above and below every set). `b` must be the source's positive system: the opposite base reverses
the relation. A coroot is positive if it is the coroot of a `b`-positive root; for finite `ι`
these are the positive roots of `P.flip` for the base `b.flip`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, §1.8, unnumbered (before Lemma 1.8.1), p. 25.
Catalogue: rt-def-partial-order-alcoves. -/
def LiesAbove (A₁ A₂ : Set M) : Prop :=
  ∀ i, b.IsPos i → ∀ n : ℤ,
    (∀ x ∈ A₁, ∀ y ∈ A₂, (P.coroot' i x - n) * (P.coroot' i y - n) < 0) →
      ∀ x ∈ A₁, ∀ y ∈ A₂, P.coroot' i y < n ∧ (n : ℝ) < P.coroot' i x

end Base

end RootPairing
