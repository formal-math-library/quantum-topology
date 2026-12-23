import Canon.Other.Proofs.Subfactor.Index
import Canon.Other.Proofs.Subfactor.LambdaLattice
import Canon.Other.Proofs.Lemmas.Subfactor.SelfSubfactor

/-!
# Amenable tunnels

A tunnel of a subfactor is a decreasing sequence `M = S 0 ⊇ N = S 1 ⊇ S 2 ⊇ ⋯` of subfactors with
Jones projections `e j ∈ S j`. This file records the properties of the tunnel of a strongly
amenable subfactor from which the classification is deduced: the relative commutants
`S j′ ∩ S i`, hyperfiniteness, the Følner covering and the packing of projections.

## Main definitions

* `Canon.Subfactor.PopaClassification.relComm`
* `Canon.Subfactor.PopaClassification.IsTunnel`
* `Canon.Subfactor.PopaClassification.IsAmenableTunnel`
* `Canon.Subfactor.PopaClassification.IsPiece`
-/

noncomputable section

universe u

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- The algebra `S j′ ∩ S i` of a sequence of subfactors. -/
def relComm (S : ℕ → Subfactor M) (i j : ℕ) : StarSubalgebra ℂ M :=
  (S i).toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ (S j : Set M)

theorem mem_relComm_iff {S : ℕ → Subfactor M} {i j : ℕ} {x : M} :
    x ∈ relComm S i j ↔ x ∈ S i ∧ ∀ y ∈ S j, y * x = x * y := by
  rw [relComm, StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff]
  refine and_congr Iff.rfl ⟨fun h y hy => (h y hy).1, fun h y hy => ⟨h y hy, ?_⟩⟩
  exact h (star y) (star_mem hy)

/-- A tunnel below `M`: a decreasing sequence of subfactors starting at `M`, with projections
`e j ∈ S j` that commute with `S (j + 2)`, have expectation `λ` on `S (j + 1)`, compress
`S (j + 1)` to `S (j + 2)` and generate `S j` over `S (j + 1)`, and finite dimensional relative
commutants. -/
structure IsTunnel (S : ℕ → Subfactor M) (e : ℕ → M) (lam : ℝ) : Prop where
  antitone : ∀ j, (S (j + 1) : Set M) ⊆ S j
  top : ∀ x : M, x ∈ S 0
  lam_pos : 0 < lam
  lam_lt_one : lam < 1
  isStarProjection : ∀ j, IsStarProjection (e j)
  mem : ∀ j, e j ∈ S j
  commute : ∀ j, ∀ y ∈ S (j + 2), y * e j = e j * y
  condExp_proj : ∀ j, ((S (j + 1)).condExp (e j) : M) = (lam : ℂ) • 1
  corner : ∀ j, ∀ a ∈ S (j + 1), e j * a * e j = ((S (j + 2)).condExp a : M) * e j
  span : ∀ j, ∀ x ∈ S j,
    x ∈ Submodule.span ℂ {y | ∃ a ∈ S (j + 1), ∃ b ∈ S (j + 1), y = a * e j * b}
  finiteDimensional : ∀ i j, i ≤ j → FiniteDimensional ℂ (relComm S i j)

/-- The properties of the tunnel of a strongly amenable subfactor of hyperfinite II₁ factors that
the classification uses. The levels are hyperfinite, each algebra has finite frames over the later
ones whose average multiplies the trace, at every positive even level there are Følner sets of vertices
whose minimal projections cover, projections can be packed in the odd rows, and the relative
commutants contain fine partitions of the unit. -/
structure IsAmenableTunnel (S : ℕ → Subfactor M) (e : ℕ → M) (lam : ℝ) : Prop
    extends IsTunnel S e lam where
  approx : ∀ j (F : Finset M), (∀ x ∈ F, x ∈ S j) → ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ n ≥ K, n ≠ 0 →
    ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M, (∀ X, φ X ∈ S j) ∧
      ∀ x ∈ F, ∃ X, twoNorm (x - φ X) < ε
  frame : ∀ i n, i ≤ n → ∃ (r : ℕ) (b : Fin r → M), (∀ k, b k ∈ S i) ∧
    (∀ y ∈ S i, y = ∑ k, b k * ((S n).condExp (star (b k) * y) : M)) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ relComm S i n, ∑ k, tr (b k * x * star (b k)) = (κ : ℂ) * tr x
  cover : ∀ i, Even i → 2 ≤ i → ∀ δ > (0 : ℝ), ∃ (n m : ℕ) (p : Fin m → M) (K : Finset (Fin m)),
    i + 1 ≤ n ∧ K.Nonempty ∧
    (∀ k, p k ∈ relComm S (i + 1) n ∧ IsStarProjection (p k) ∧ p k ≠ 0 ∧
      ∀ a ∈ relComm S (i + 1) n, ∃ c : ℂ, p k * a * p k = c • p k) ∧
    (∀ k k', k ≠ k' → ∀ a ∈ relComm S (i + 1) n, p k * a * p k' = 0) ∧
    (∑ k ∈ Kᶜ, (tr (p k)).re ^ 2 ≤ δ * ∑ k ∈ K, (tr (p k)).re ^ 2) ∧
    ∀ k ∈ K, ∀ y ∈ S i, ∃ (r : ℕ) (l : Fin r → Fin m) (z a : Fin r → M),
      (∀ s, z s ∈ S (i + 1) ∧ z s * p (l s) = z s ∧ a s ∈ relComm S i n ∧
        p (l s) * a s = a s ∧ a s * p k = a s) ∧ y * p k = ∑ s, z s * a s
  packing : ∀ i, Even i → 2 ≤ i → ∀ n, i + 1 ≤ n → ∀ (r : ℕ) (P : Fin r → M),
    (∀ k, P k ∈ relComm S (i + 1) n ∧ IsStarProjection (P k)) → ∑ k, (tr (P k)).re ≤ 1 →
    ∀ δ > (0 : ℝ), ∃ N' ≥ n, ∃ w : Fin r → M,
      (∀ k, w k ∈ relComm S (i + 1) N' ∧ IsStarProjection (star (w k) * w k) ∧
        P k * (star (w k) * w k) = star (w k) * w k ∧
        (tr (P k)).re - (tr (star (w k) * w k)).re ≤ δ) ∧
      ∀ k k', k ≠ k' → star (w k) * w k' = 0
  small : ∀ i, ∀ δ > (0 : ℝ), ∃ n ≥ i, ∃ (r : ℕ) (q : Fin r → M),
    (∀ k, q k ∈ relComm S i n ∧ IsStarProjection (q k) ∧ (tr (q k)).re < δ) ∧
      (∀ k k', k ≠ k' → q k * q k' = 0) ∧ ∑ k, q k = 1

/-- A piece of a finite set `F` at level `i`: a partial isometry `V` of `S (i + 1)` whose range
projection lies in a relative commutant and whose support almost commutes with `F`, such that `V`
carries the compression of `F` to its support almost into that relative commutant, all relative
to the trace of the range. -/
def IsPiece (S : ℕ → Subfactor M) (i : ℕ) (F : Finset M) (δ : ℝ) (V : M) : Prop :=
  V ∈ S (i + 1) ∧ ∃ n, i + 1 ≤ n ∧ V * star V ∈ relComm S (i + 1) n ∧
    IsStarProjection (V * star V) ∧
    ∀ x ∈ F, twoNorm (x * (star V * V) - star V * V * x) ^ 2 ≤ δ * (tr (V * star V)).re ∧
      ∃ a ∈ relComm S i n, twoNorm (V * x * star V - a) ^ 2 ≤ δ * (tr (V * star V)).re

end Canon.Subfactor.PopaClassification

end
