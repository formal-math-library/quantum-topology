/-
The derivations `∂_a` of the nilHecke algebras: statement.
-/
import Canon.Algebra.PDG.Basic
import Canon.RingTheory.NilHecke.Strands
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The family of p-DG structures on the nilHecke algebras

For every residue `a` modulo the prime `p`, the nilHecke algebras over a field of characteristic
`p` carry a derivation `∂_a` of degree two whose `p`-th iterate vanishes, and these derivations
commute with the inclusions of `NH_n ⊗ NH_m` into `NH_(n + m)`.

## Main statements

* `StandardForms.NilHeckePDG.pdg_structure`: the theorem of Khovanov and Qi.
-/

open scoped TensorProduct

namespace StandardForms.NilHeckePDG

universe u

/-- **The p-DG structures `∂_a` on the nilHecke algebras** (Khovanov–Qi). Let `k` be a field of
characteristic `p` and let `a` be a residue modulo `p`, read in `k`.

1. For every `n` exactly one `k`-linear derivation of `NH_n` takes `x_i` to `x_i²` and `δ_j` to
   `a - (a + 1) x_j δ_j + (a - 1) x_(j+1) δ_j`.
2. At `a = 1` the value at `δ_j` is `-x_j δ_j - δ_j x_(j+1)`.
3. For every `n`, `m` exactly one algebra map `ι : NH_n ⊗ NH_m → NH_(n+m)` keeps the generators of
   the first factor on their strands and moves those of the second `n` strands to the right; it is
   injective.
4. If `D n` is the derivation of (1) on `NH_n` for every `n`, then `D n` makes `NH_n`, with
   `deg x_i = 2` and `deg δ_j = -2`, a p-DG algebra with differential of degree `2`, so it is
   homogeneous of degree `2` and its `p`-th iterate is zero; and `ι` of (3) carries
   `D n ⊗ 1 + 1 ⊗ D m` to `D (n + m)`.

Catalogue: qt-thm-w-std-p-dg-structure-on-the-nilhecke-algebras

Convention: strands are numbered from `0`, so `δ_j` crosses the strands `j` and `j + 1`. -/
theorem pdg_structure (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (a : ZMod p) :
    (∀ n : ℕ, ∃! D : NilHecke.StrandAlgebra k n →ₗ[k] NilHecke.StrandAlgebra k n,
      PDG.IsLeibniz D ∧ (∀ i, D (NilHecke.dot k i) = NilHecke.dot k i ^ 2) ∧
        ∀ j : Fin (n - 1), D (NilHecke.crossing k j) =
          algebraMap k _ (ZMod.castHom (dvd_refl p) k a) -
            (ZMod.castHom (dvd_refl p) k a + 1) •
              (NilHecke.dot k (Fin.castLE (Nat.sub_le n 1) j) * NilHecke.crossing k j) +
            (ZMod.castHom (dvd_refl p) k a - 1) •
              (NilHecke.dot k ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩ * NilHecke.crossing k j)) ∧
    (a = 1 → ∀ (n : ℕ) (j : Fin (n - 1)),
      algebraMap k (NilHecke.StrandAlgebra k n) (ZMod.castHom (dvd_refl p) k a) -
          (ZMod.castHom (dvd_refl p) k a + 1) •
            (NilHecke.dot k (Fin.castLE (Nat.sub_le n 1) j) * NilHecke.crossing k j) +
          (ZMod.castHom (dvd_refl p) k a - 1) •
            (NilHecke.dot k ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩ * NilHecke.crossing k j) =
        -(NilHecke.dot k (Fin.castLE (Nat.sub_le n 1) j) * NilHecke.crossing k j) -
          NilHecke.crossing k j * NilHecke.dot k ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩) ∧
    (∀ n m : ℕ, ∃! ι : NilHecke.StrandAlgebra k n ⊗[k] NilHecke.StrandAlgebra k m →ₐ[k]
        NilHecke.StrandAlgebra k (n + m),
      (∀ i : Fin n, ι (NilHecke.dot k i ⊗ₜ 1) = NilHecke.dot k (Fin.castAdd m i)) ∧
      (∀ j : Fin (n - 1), ι (NilHecke.crossing k j ⊗ₜ 1) =
        NilHecke.crossing k (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n m) 1) j)) ∧
      (∀ i : Fin m, ι (1 ⊗ₜ NilHecke.dot k i) = NilHecke.dot k (Fin.natAdd n i)) ∧
      ∀ j : Fin (m - 1), ι (1 ⊗ₜ NilHecke.crossing k j) =
        NilHecke.crossing k ⟨n + j,
          Nat.lt_sub_of_add_lt (Nat.add_lt_add_left (Nat.add_lt_of_lt_sub j.isLt) n)⟩) ∧
    ∀ D : (n : ℕ) → NilHecke.StrandAlgebra k n →ₗ[k] NilHecke.StrandAlgebra k n,
      (∀ n, PDG.IsLeibniz (D n) ∧ (∀ i, D n (NilHecke.dot k i) = NilHecke.dot k i ^ 2) ∧
        ∀ j : Fin (n - 1), D n (NilHecke.crossing k j) =
          algebraMap k _ (ZMod.castHom (dvd_refl p) k a) -
            (ZMod.castHom (dvd_refl p) k a + 1) •
              (NilHecke.dot k (Fin.castLE (Nat.sub_le n 1) j) * NilHecke.crossing k j) +
            (ZMod.castHom (dvd_refl p) k a - 1) •
              (NilHecke.dot k ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩ * NilHecke.crossing k j)) →
      (∀ n, PDG.IsPDGAlgebra p 2 (NilHecke.strandGrading k n) (D n)) ∧
      ∀ (n m : ℕ) (ι : NilHecke.StrandAlgebra k n ⊗[k] NilHecke.StrandAlgebra k m →ₐ[k]
          NilHecke.StrandAlgebra k (n + m)),
        (∀ i : Fin n, ι (NilHecke.dot k i ⊗ₜ 1) = NilHecke.dot k (Fin.castAdd m i)) →
        (∀ j : Fin (n - 1), ι (NilHecke.crossing k j ⊗ₜ 1) =
          NilHecke.crossing k (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n m) 1) j)) →
        (∀ i : Fin m, ι (1 ⊗ₜ NilHecke.dot k i) = NilHecke.dot k (Fin.natAdd n i)) →
        (∀ j : Fin (m - 1), ι (1 ⊗ₜ NilHecke.crossing k j) =
          NilHecke.crossing k ⟨n + j,
            Nat.lt_sub_of_add_lt (Nat.add_lt_add_left (Nat.add_lt_of_lt_sub j.isLt) n)⟩) →
        Function.Injective ι ∧
          D (n + m) ∘ₗ ι.toLinearMap =
            ι.toLinearMap ∘ₗ
              ((D n).rTensor (NilHecke.StrandAlgebra k m) +
                (D m).lTensor (NilHecke.StrandAlgebra k n)) :=
  sorry

end StandardForms.NilHeckePDG
