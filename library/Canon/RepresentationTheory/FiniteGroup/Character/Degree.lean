import Canon.RepresentationTheory.FiniteGroup.Constructions
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Induced
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

open scoped Pointwise

universe u v

namespace Representation

variable (k : Type u) [Field k] {G : Type v} [Group G]

variable (G) in
/-- `Irr(G)`, the irreducible characters of `G` over `k`: the characters of the irreducible
finite-dimensional representations of `G` over `k` (the sources take `k = ℂ`).
See more: malle-spath-odd-degree, §2.A, unnumbered.
Catalogue: rt-not-restriction-induction-characters. -/
def irr : Set (G → k) :=
  {χ | ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
    (ρ : Representation k G V), ρ.IsIrreducible ∧ ρ.character = χ}

/-- `Irr(N | χ)`, the irreducible constituents of the restriction `χ⌉_N`: the characters `θ` of
irreducible representations `W` of `N` admitting a nonzero `N`-map `W → V⌉_N`, where `V` is a
finite-dimensional representation of `G` with character `χ`.
See more: malle-spath-odd-degree, §2.A, unnumbered.
Catalogue: rt-not-restriction-induction-characters. -/
def irrUnder (N : Subgroup G) (χ : G → k) : Set (N → k) :=
  {θ | ∃ (V W : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
    (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W) (ρ : Representation k G V)
    (σ : Representation k N W), ρ.character = χ ∧ σ.IsIrreducible ∧ σ.character = θ ∧
      ∃ f : σ.IntertwiningMap (ρ.comp N.subtype), f ≠ 0}

/-- `Irr(G | ψ)`, the irreducible constituents of the induced character `ψ^G`: the characters `χ`
of irreducible representations `V` of `G` admitting a nonzero `G`-map `V → W↑G_H`, where `W` is a
finite-dimensional representation of `H` with character `ψ`.
See more: malle-spath-odd-degree, §2.A, unnumbered.
Catalogue: rt-not-restriction-induction-characters. -/
def irrOver (H : Subgroup G) (ψ : H → k) : Set (G → k) :=
  {χ | ∃ (V W : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
    (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W) (ρ : Representation k G V)
    (σ : Representation k H W), ρ.IsIrreducible ∧ ρ.character = χ ∧ σ.character = ψ ∧
      ∃ f : ρ.IntertwiningMap (ind H.subtype σ), f ≠ 0}

/-- `Irr(G | 𝒩) = ⋃_{ψ ∈ 𝒩} Irr(G | ψ)` for a set `𝒩` of characters of `H`.
See more: malle-spath-odd-degree, §2.A, unnumbered.
Catalogue: rt-not-restriction-induction-characters. -/
def irrOverSet (H : Subgroup G) (𝒩 : Set (H → k)) : Set (G → k) :=
  ⋃ ψ ∈ 𝒩, irrOver k H ψ

open scoped Classical in
/-- The stabiliser `A_{P,χ}` of a character `χ` of `H ≤ G` in `A_P`, for a group `A` acting on `G`
by automorphisms: the `a ∈ A` with `a • P = P`, `a • H = H` and `a · χ = χ`, where `χ` is extended
by zero to `G` and `A` acts on functions on `G` by `arrowAction`, `(a · χ)(g) = χ(a⁻¹ • g)`. The
source writes `g^a` for `a⁻¹ • g`. When `H` is `A_P`-stable the condition `a • H = H` is automatic.
See more: malle-spath-odd-degree, §2.A, unnumbered.
Catalogue: rt-not-action-aut-irreducible-characters. -/
def charStabilizer (A : Type*) [Group A] [MulDistribMulAction A G] (P H : Subgroup G)
    (χ : H → k) : Subgroup A :=
  letI : MulAction A (G → k) := arrowAction
  MulAction.stabilizer A P ⊓ MulAction.stabilizer A H ⊓
    MulAction.stabilizer A (fun g : G => if h : g ∈ H then χ ⟨g, h⟩ else 0)

variable (G) in
/-- `Irr_ℓ'(G)`, the irreducible characters of `G` over `k` whose degree is prime to `ℓ`: the
characters of the irreducible finite-dimensional representations `V` with `gcd(dim V, ℓ) = 1`
(the sources take `k = ℂ`, where the degree is `χ(1)`).
See more: cabanes-spath-mckay, §1, unnumbered, p. 2.
See more: malle-spath-odd-degree, §2.A, unnumbered.
Catalogue: rt-not-irr-irreducible-characters-degree-prime. -/
def irrDegreeCoprime (ℓ : ℕ) : Set (G → k) :=
  {χ | ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
    (ρ : Representation k G V), ρ.IsIrreducible ∧ ρ.character = χ ∧
      (Module.finrank k V).Coprime ℓ}

variable (G) in
/-- `m₂(G)`, the number of complex irreducible characters of `G` of odd degree, the cardinality of
`Irr_{2'}(G)` over `ℂ` (`Nat.card`, so `0` if that set were infinite; it is finite for `G` finite).
See more: malle-spath-odd-degree, §1, unnumbered.
Catalogue: rt-not-number-odd-degree-irreducible-characters-m-2. -/
def numOddDegreeIrr : ℕ :=
  Nat.card (irrDegreeCoprime ℂ G 2)

variable {k} in
/-- A representation `ρ` of `G` over a field `k` is monomial when it is isomorphic to an induced
representation `U↑G_H` of a `1`-dimensional representation `U` of a subgroup `H`. Every
`1`-dimensional representation is isomorphic to one on `k` itself, which is the `U` used here.
See more: webb-finite-group-rep-theory, §5.3, unnumbered, p. 81.
Catalogue: rt-def-monomial-representation. -/
def IsMonomial {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k G V) : Prop :=
  ∃ (H : Subgroup G) (σ : Representation k H k), Nonempty (ρ.Equiv (ind H.subtype σ))

end Representation

/-- An M-group is a group `G` all of whose irreducible complex representations are monomial
(the finite-dimensional ones, which for finite `G` are all of them).
See more: webb-finite-group-rep-theory, §5.3, unnumbered, p. 81.
Catalogue: rt-def-m-group. -/
def IsMGroup (G : Type*) [Group G] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), ρ.IsIrreducible → ρ.IsMonomial

/-- A group `G` is `p`-solvable if it has a chain `1 = Gₙ ⊴ ⋯ ⊴ G₁ ⊴ G₀ = G` in which each factor
`Gᵢ/Gᵢ₊₁` is either a `p`-group or of order prime to `p`. The chain is `H : ℕ → Subgroup G`, with
`Gᵢ₊₁` normal in `Gᵢ`. The source takes `G` finite and `p` prime.
See more: webb-finite-group-rep-theory, p. 156, prose (before Theorem 9.4.12).
Catalogue: rt-def-p-solvable-group. -/
def IsPSolvable (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (H : ℕ → Subgroup G), H 0 = ⊤ ∧ H n = ⊥ ∧ ∀ i < n, H (i + 1) ≤ H i ∧
    ∃ _ : ((H (i + 1)).subgroupOf (H i)).Normal,
      IsPGroup p (H i ⧸ (H (i + 1)).subgroupOf (H i)) ∨
        (Nat.card (H i ⧸ (H (i + 1)).subgroupOf (H i))).Coprime p

namespace Subgroup

variable (p : ℕ) (G : Type*) [Group G]

/-- `O_p(G)`, the largest normal `p`-subgroup of `G`: the subgroup generated by all normal
`p`-subgroups. For `G` finite and `p` prime it is itself a normal `p`-subgroup.
See more: webb-finite-group-rep-theory, p. 88, prose.
Catalogue: rt-def-o-p. -/
def pCore : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

end Subgroup
