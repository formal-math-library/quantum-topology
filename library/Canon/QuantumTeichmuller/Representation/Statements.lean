/-
The irreducible representations of the Chekhov–Fock algebra at an odd root of unity.
-/
import Canon.QuantumTeichmuller.Representation
import Canon.Surface.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Representations of the Chekhov–Fock algebra

The results of Bonahon and Liu on the finite-dimensional representations of the Chekhov–Fock
algebra of an ideal triangulation when `q ^ 2` is a primitive root of unity of odd order `N`: the
dimension of the irreducible representations, and their classification by the scalars by which
central elements act.

The surface `S` is the complement of the `p` points `v j` in a closed surface `Sbar` of genus
`g`, and it is oriented by the triangulation: the sides of every triangle are listed
counterclockwise.  The edges are indexed by `Fin n`.
-/

open Surface

universe u w

namespace QuantumTeichmuller

variable {Sbar : Type*} [TopologicalSpace Sbar] {F : Type*} [Fintype F] {g p n : ℕ}

/-- **Dimension of the irreducible representations at odd roots of unity** (Bonahon–Liu,
Theorem 20).  Let `p ≥ 1` points `v j` be removed from a closed oriented surface of genus `g`,
with `2 g - 2 + p > 0`, and let `T` be an ideal triangulation of the punctured surface, with
edges indexed by `Fin n`.  It has `n = 6 g - 6 + 3 p` edges, and the exponents `σ i j` of its
Chekhov–Fock algebra, in which `X i * X j = q ^ (2 σ i j) • (X j * X i)`, lie between `-2` and
`2`.  If `q ^ 2` is a primitive `N`-th root of unity, `N` odd, then every irreducible
representation of this algebra on a finite-dimensional complex vector space has dimension
`N ^ (3 g - 3 + p)`.

Catalogue: qt-thm-w-dimension-of-irreducible-representations-of-the
Convention: the surface is oriented by the triangulation, whose triangles list their sides counterclockwise; irreducibility includes that the space is not zero.
First proved or stated (we believe): Bonahon, Liu (2007), Representations of the quantum Teichmüller space and invariants of surface diffeomorphisms. -/
theorem finrank_eq_pow_of_isIrreducible (hS : IsOfType Sbar g 0 0) (hp : 1 ≤ p)
    (hgp : 2 < 2 * g + p) (v : Fin p → Sbar) (hv : Function.Injective v)
    (T : PuncturedIdealTriangulation Sbar (Set.range v) F (Fin n)) (q : ℂˣ) {N : ℕ}
    (hN : Odd N) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) N) :
    n = 6 * g + 3 * p - 6 ∧
      (∀ i j : Fin n, edgeForm T.side (Pi.single i 1) (Pi.single j 1) ∈ Set.Icc (-2 : ℤ) 2) ∧
      ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Skein.ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V),
        Representation.IsIrreducible
            (ρ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ V) →
          Module.finrank ℂ V = N ^ (3 * g + p - 3) :=
  sorry

/-- **Classification of the irreducible representations at odd roots of unity** (Bonahon–Liu,
Theorem 21).  In the setting of `QuantumTeichmuller.finrank_eq_pow_of_isIrreducible`, number
the punctures by `Fin p` and write `P j` for the element of the puncture `v j` and `H` for the
total element.  With `k j l` the number of ends of the edge `l` at `v j`, put
`ε j = q ^ (-N² ∑ l < l', k j l k j l' σ l l')` and `ε₀ = q ^ (-N² ∑ l < l', σ l l')`.

* The `X i ^ N`, the `P j` and `H` are central, and `ε j` and `ε₀` are `1` or `-1`.
* For an irreducible finite-dimensional representation `ρ` there are unique non-zero numbers
  `x i`, `c j` (`j` over the punctures but the last) and `h` with `ρ (X i ^ N) = x i`,
  `ρ (P j) = c j` and `ρ H = h`, all times the identity.
* These numbers satisfy `c j ^ N = ε j ∏ l, x l ^ k j l` and `h ^ N = ε₀ ∏ l, x l`.
* Two such representations are isomorphic exactly when they have the same numbers.
* All non-zero numbers with these two properties are the numbers of an irreducible
  representation.

Catalogue: qt-thm-w-bonahonliu-classification-of-irreducible-represe
Convention: the surface is oriented by the triangulation, whose triangles list their sides counterclockwise; an isomorphism of representations is `Representation.Equiv`.
First proved or stated (we believe): Bonahon, Liu (2007), Representations of the quantum Teichmüller space and invariants of surface diffeomorphisms. -/
theorem irreducible_representations_classification (hS : IsOfType Sbar g 0 0) (hp : 1 ≤ p)
    (hgp : 2 < 2 * g + p) (v : Fin p → Sbar) (hv : Function.Injective v)
    (T : PuncturedIdealTriangulation Sbar (Set.range v) F (Fin n)) (q : ℂˣ) {N : ℕ}
    (hN : Odd N) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) N) :
    n = 6 * g + 3 * p - 6 ∧
    ((∀ i, (Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N ∈
        Subalgebra.center ℂ (Skein.ChekhovFock ℂ q T.side)) ∧
      (∀ j : Fin p, T.punctureElement q (v j) ∈
        Subalgebra.center ℂ (Skein.ChekhovFock ℂ q T.side)) ∧
      T.totalElement q ∈ Subalgebra.center ℂ (Skein.ChekhovFock ℂ q T.side)) ∧
    ((∀ j : Fin p, (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
          (T.endCount (v j) l : ℤ) * (T.endCount (v j) l' : ℤ) *
            edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) ∈ ({1, -1} : Set ℂ)) ∧
      (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
          edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) ∈ ({1, -1} : Set ℂ)) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Skein.ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V),
      Representation.IsIrreducible (ρ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ V) →
        (∃! d : (Fin n → ℂˣ) × (Fin (p - 1) → ℂˣ) × ℂˣ,
          (∀ i, ρ ((Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N) =
            (d.1 i : ℂ) • 1) ∧
          (∀ j, ρ (T.punctureElement q (v (j.castLE (Nat.sub_le p 1)))) = (d.2.1 j : ℂ) • 1) ∧
          ρ (T.totalElement q) = (d.2.2 : ℂ) • 1) ∧
        ∀ (x : Fin n → ℂˣ) (c : Fin (p - 1) → ℂˣ) (h : ℂˣ),
          (∀ i, ρ ((Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N) =
            (x i : ℂ) • 1) →
          (∀ j, ρ (T.punctureElement q (v (j.castLE (Nat.sub_le p 1)))) = (c j : ℂ) • 1) →
          ρ (T.totalElement q) = (h : ℂ) • 1 →
          (∀ j, (c j : ℂ) ^ N = (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
              (T.endCount (v (j.castLE (Nat.sub_le p 1))) l : ℤ) *
                (T.endCount (v (j.castLE (Nat.sub_le p 1))) l' : ℤ) *
                edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) *
              ∏ l, (x l : ℂ) ^ T.endCount (v (j.castLE (Nat.sub_le p 1))) l) ∧
          (h : ℂ) ^ N = (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
              edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) * ∏ l, (x l : ℂ)) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρ : Skein.ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V)
      (τ : Skein.ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ W),
      Representation.IsIrreducible (ρ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ V) →
      Representation.IsIrreducible (τ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ W) →
        (Nonempty (Representation.Equiv (ρ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ V)
            (τ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ W)) ↔
          ∃ (x : Fin n → ℂˣ) (c : Fin (p - 1) → ℂˣ) (h : ℂˣ),
            ((∀ i, ρ ((Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N) =
              (x i : ℂ) • 1) ∧
            (∀ j, ρ (T.punctureElement q (v (j.castLE (Nat.sub_le p 1)))) = (c j : ℂ) • 1) ∧
            ρ (T.totalElement q) = (h : ℂ) • 1) ∧
            (∀ i, τ ((Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N) =
              (x i : ℂ) • 1) ∧
            (∀ j, τ (T.punctureElement q (v (j.castLE (Nat.sub_le p 1)))) = (c j : ℂ) • 1) ∧
            τ (T.totalElement q) = (h : ℂ) • 1)) ∧
    ∀ (x : Fin n → ℂˣ) (c : Fin (p - 1) → ℂˣ) (h : ℂˣ),
      (∀ j, (c j : ℂ) ^ N = (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
          (T.endCount (v (j.castLE (Nat.sub_le p 1))) l : ℤ) *
            (T.endCount (v (j.castLE (Nat.sub_le p 1))) l' : ℤ) *
            edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) *
          ∏ l, (x l : ℂ) ^ T.endCount (v (j.castLE (Nat.sub_le p 1))) l) →
      (h : ℂ) ^ N = (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
          edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) * ∏ l, (x l : ℂ) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : Skein.ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V),
        Representation.IsIrreducible (ρ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ V) ∧
          (∀ i, ρ ((Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N) =
            (x i : ℂ) • 1) ∧
          (∀ j, ρ (T.punctureElement q (v (j.castLE (Nat.sub_le p 1)))) = (c j : ℂ) • 1) ∧
          ρ (T.totalElement q) = (h : ℂ) • 1 :=
  sorry

end QuantumTeichmuller
