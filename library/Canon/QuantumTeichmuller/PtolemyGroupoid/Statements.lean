/-
Quantum Teichmüller flip operators satisfy the Ptolemy groupoid relations up to scalars.
-/
import Canon.Cluster.ExchangeMatrix
import Canon.QuantumTeichmuller.PtolemyGroupoid
import Canon.Surface.Punctured

/-!
# The projective unitary representation of the Ptolemy groupoid

The surface `S` is a closed surface of genus `g` with `n` points removed, given with its
universal cover and Farey set; it is oriented by the counterclockwise order of the cusps.  Its
labelled ideal triangulations have `6 g - 6 + 3 n` edges.
-/

noncomputable section

open CategoryTheory

namespace QuantumTeichmuller

open FareySet FareySet.IdealTriangulation

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- **The quantum Teichmüller flip operators satisfy the Ptolemy groupoid relations up to
scalars** (Fock–Goncharov, Theorem 6.1 for `m = 2`).  Let `n ≥ 1` points be removed from a closed
oriented surface of genus `g`, `2 g - 2 + n > 0`, let `N = 6 g - 6 + 3 n` and `ħ > 0`.

* An edge can be flipped exactly when it is not the inner edge of a self-folded triangle, then
  in one way, and the flip is the mutation of `B(T)` there; flips are symmetric, flips at edges
  in no common triangle close up to a square, those of a pentagon to a pentagon, and relabellings
  carry flips to flips, so that every relation of the Ptolemy groupoid occurs.
* The operators of composites are unitary, the two sides of each relation have operators that
  differ by a scalar of modulus one, and so do composites that are equal in the groupoid: the
  operators, each from the space of the target to that of the source and so composed in the
  reversed order, are a projective unitary representation of it.

Catalogue: qt-thm-w-quantum-teichmuller-flip-operators-satisfy-the-p
Convention: operators run target to source and compose reversed, as FG p.35's K_c: text's K_{T',T} is the flip back's, its inverse up to phase; cusps anticlockwise; no common triangle = no corner between; diagonals of a pentagon of three distinct triangles = two unfolded edges with exactly one corner between.
First proved or stated (we believe): Fock, Goncharov (2009), The quantum dilogarithm and representations of quantum cluster varieties. -/
theorem ptolemyOperator_projective_unitary_representation {ι₀ : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι₀ g n) (hn : 1 ≤ n) (hgn : 2 < 2 * g + n) {ħ : ℝ}
    (hħ : 0 < ħ) :
    (∀ (T : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
        (k : Fin (6 * g + 3 * n - 6)),
      (¬ T.IsFoldedEdge k ↔ ∃! T', T.IsFlip T' k) ∧
        (T.IsFoldedEdge k → ∀ T', ¬ T.IsFlip T' k) ∧
        ∀ T', T.IsFlip T' k → T'.IsFlip T k ∧
          T'.signedAdjacency = Cluster.matrixMutation id T.signedAdjacency k ∧
          ∀ σ : Equiv.Perm (Fin (6 * g + 3 * n - 6)),
            (T.reindex σ.symm).IsFlip (T'.reindex σ.symm) (σ k)) ∧
    (∀ (T : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
        (i j : Fin (6 * g + 3 * n - 6)),
      i ≠ j → ¬ T.IsFoldedEdge i → ¬ T.IsFoldedEdge j →
        (T.cornerCount i j = 0 → T.cornerCount j i = 0 →
          ∃ T₁ T₂ T₃, T.IsFlip T₁ i ∧ T₁.IsFlip T₃ j ∧ T.IsFlip T₂ j ∧ T₂.IsFlip T₃ i) ∧
        (T.cornerCount i j + T.cornerCount j i = 1 →
          ∃ T₁ T₂ T₃ T₄, T.IsFlip T₁ i ∧ T₁.IsFlip T₂ j ∧ T₂.IsFlip T₃ i ∧ T₃.IsFlip T₄ j ∧
            T₄.IsFlip (T.reindex (Equiv.swap i j).symm) i)) ∧
    (∀ (T T' : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
        (c : Quiver.Path T T'),
      Function.Bijective (ptolemyOperator ħ c) ∧ ∀ h, ‖ptolemyOperator ħ c h‖ = ‖h‖) ∧
    (∀ (T T' : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
        (c c' : (Paths.of _).obj T ⟶ (Paths.of _).obj T'),
      PtolemyRel c c' → ∃ l : Circle, ptolemyOperator ħ c = (l : ℂ) • ptolemyOperator ħ c') ∧
    (∀ (T T' : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
        (c c' : (Paths.of _).obj T ⟶ (Paths.of _).obj T'),
      (Quotient.functor PtolemyRel).map c = (Quotient.functor PtolemyRel).map c' →
        ∃ l : Circle, ptolemyOperator ħ c = (l : ℂ) • ptolemyOperator ħ c') ∧
    ∀ (T T' T'' : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
      (c₁ : (Paths.of _).obj T ⟶ (Paths.of _).obj T')
      (c₂ : (Paths.of _).obj T' ⟶ (Paths.of _).obj T'')
      (c : (Paths.of _).obj T ⟶ (Paths.of _).obj T''),
      (Quotient.functor PtolemyRel).map c =
          (Quotient.functor PtolemyRel).map c₁ ≫ (Quotient.functor PtolemyRel).map c₂ →
        ∃ l : Circle, ptolemyOperator ħ c =
          (l : ℂ) • (ptolemyOperator ħ c₁ ∘L ptolemyOperator ħ c₂) :=
  sorry

end QuantumTeichmuller
