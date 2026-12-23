import Canon.RepresentationTheory.Modular.Block
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Bool
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Subrepresentation

open Equiv MonoidAlgebra
open scoped MonoidAlgebra TensorProduct

/-- The place-permutation representation of `Sₙ` on `k[Fin n → X]`: `σ • {f} = {f ∘ σ⁻¹}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.4.
Catalogue: rt-con-specht-module. -/
noncomputable def Representation.placePermutationFun (k : Type*) [CommRing k] (n : ℕ) (X : Type*) :
    Representation k (Perm (Fin n)) k[Fin n → X] :=
  letI := arrowAction (G := Perm (Fin n)) (A := Fin n) (B := X)
  Representation.ofMulAction k (Perm (Fin n)) (Fin n → X)

/-- `Λ⁺(N,r)`: partitions of `r` into at most `N` parts, as Young diagrams with `r` cells, all in
rows `0, …, N - 1`. Ordered by dominance (the `PartialOrder` instance below).
See more: Williamson, *Schubert calculus and torsion explosion*, §8, p. 16, prose.
Catalogue: rt-def-dominance-order-partitions. -/
structure BoundedPartition (N r : ℕ) where
  /-- The Young diagram of the partition. -/
  diagram : YoungDiagram
  card_cells : diagram.cells.card = r
  fst_lt : ∀ c ∈ diagram.cells, c.1 < N

/-- `λ₀ + ⋯ + λ_{k-1}`: the number of cells in the first `k` rows.
See more: Williamson, *Schubert calculus and torsion explosion*, §8, p. 16, prose.
Catalogue: rt-def-dominance-order-partitions. -/
def YoungDiagram.rowLenSum (μ : YoungDiagram) (k : ℕ) : ℕ := (μ.cells.filter (·.1 < k)).card

/-- The dominance order: `λ ⊴ μ` iff `λ₀ + ⋯ + λ_{k-1} ≤ μ₀ + ⋯ + μ_{k-1}` for every `k`.
See more: Williamson, *Schubert calculus and torsion explosion*, §8, p. 16, prose.
Catalogue: rt-def-dominance-order-partitions. -/
instance (N r : ℕ) : PartialOrder (BoundedPartition N r) where
  le μ ν := ∀ k, μ.diagram.rowLenSum k ≤ ν.diagram.rowLenSum k
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' k := (h k).trans (h' k)
  le_antisymm μ ν h h' := by
    have hr (ρ : YoungDiagram) (i : ℕ) : ρ.rowLen i = ρ.rowLenSum (i + 1) - ρ.rowLenSum i := by
      rw [YoungDiagram.rowLen_eq_card, YoungDiagram.rowLenSum, YoungDiagram.rowLenSum,
        ← Finset.card_sdiff_of_subset fun c => by
          simp only [Finset.mem_filter]; exact And.imp_right (by omega)]
      congr 1; ext ⟨a, b⟩
      by_cases hc : (a, b) ∈ ρ.cells <;>
        simp only [YoungDiagram.row, Finset.mem_filter, hc, true_and, false_and,
          Order.lt_add_one_iff, Finset.mem_sdiff, not_lt, not_false_eq_true, and_true]
      omega
    have hs : ∀ k, μ.diagram.rowLenSum k = ν.diagram.rowLenSum k := fun k => (h k).antisymm (h' k)
    obtain ⟨μ, _, _⟩ := μ; obtain ⟨ν, _, _⟩ := ν
    obtain rfl : μ = ν := SetLike.ext fun ⟨i, j⟩ => by
      simp only [YoungDiagram.mem_iff_lt_rowLen, hr]; simp only at hs; rw [hs, hs]
    rfl

namespace YoungDiagram
variable (k : Type*) [CommRing k] (μ : YoungDiagram)

/-- The tabloid `{t}` of a numbering `t` of the cells of `μ` by `Fin n`, as its row function.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.4.
Catalogue: rt-con-specht-module. -/
def tabloid (t : μ.cells ≃ Fin μ.cells.card) : Fin μ.cells.card → ℕ := fun a => (t.symm a).1.1

/-- The polytabloid `e_t = Σ_{π ∈ C_t} sgn(π) {π t}`, `C_t` the column stabiliser of `t`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.4.
Catalogue: rt-con-specht-module. -/
noncomputable def polytabloid (t : μ.cells ≃ Fin μ.cells.card) : k[Fin μ.cells.card → ℕ] :=
  ∑ π ∈ Finset.univ.filter fun π : Perm (Fin μ.cells.card) =>
      ∀ a, (t.symm (π a)).1.2 = (t.symm a).1.2,
    (Perm.sign π : ℤ) • single (μ.tabloid (t.trans π)) 1

/-- The Specht module `S^μ` (Lusztig's `π_μ` over a field of characteristic `0`): the span of the
polytabloids, a subrepresentation of the tabloid permutation module, over any commutative ring.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.4.
Catalogue: rt-con-specht-module. -/
noncomputable def spechtSubrep :
    Subrepresentation (Representation.placePermutationFun k μ.cells.card ℕ) where
  toSubmodule := Submodule.span k (Set.range (polytabloid k μ))
  apply_mem_toSubmodule σ v hv := by
    have key (t : μ.cells ≃ Fin μ.cells.card) : Representation.placePermutationFun k _ ℕ σ
        (polytabloid k μ t) = polytabloid k μ (t.trans σ) := by
      simp only [polytabloid, map_sum, map_zsmul, Representation.placePermutationFun,
        Representation.ofMulAction_single]
      refine Finset.sum_nbij' (fun π => σ * π * σ⁻¹) (fun π => σ⁻¹ * π * σ) ?_ ?_ ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun π h a => by
          simpa only [symm_trans, Perm.mul_apply, Perm.coe_inv, trans_apply, symm_apply_apply] using
            h (σ.symm a)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun π h a => by
          simpa only [Perm.mul_apply, Perm.coe_inv, symm_trans, trans_apply, symm_apply_apply] using
            h (σ a)
      · intro π _; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      · intro π _; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      · intro π _
        rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, mul_right_comm, Int.units_mul_self,
          one_mul]
        congr 2; funext a
        show (t.symm (π.symm (σ.symm a))).1.1 = (t.symm (σ.symm ((σ * π * σ⁻¹).symm a))).1.1
        simp only [← Perm.inv_def]
        simp only [Perm.coe_inv, mul_inv_rev, inv_inv, Perm.coe_mul, Function.comp_apply,
          symm_apply_apply]
    have := Submodule.mem_map_of_mem (f := Representation.placePermutationFun k _ ℕ σ) hv
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t.trans σ, (key t).symm⟩

end YoungDiagram

/-- The Schur algebra `S_k(N,r) = End_{kSᵣ}((kᴺ)^{⊗r})` (`S(N,r)` for `k = ℤ`).
See more: Williamson, *Schubert calculus and torsion explosion*, §8, p. 16, prose.
Catalogue: rt-def-schur-algebra. -/
noncomputable def schurAlgebra (k : Type*) [CommRing k] (N r : ℕ) :
    Subalgebra k (Module.End k k[Fin r → Fin N]) :=
  Subalgebra.centralizer k (Set.range (Representation.placePermutationFun k r (Fin N)))

namespace Representation
variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The map `G̃ = G × 𝔾ₘ → G × 𝔾ₘ`, `(g, t) ↦ (g, t²)` (on points with values in `R`).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution*, §5.2, unnumbered.
Catalogue: rt-con-group-g-g-g-m-squaring-map-action-g. -/
def squaringMap (G R : Type*) [Group G] [CommRing R] : G × Rˣ →* G × Rˣ :=
  (MonoidHom.id G).prodMap (powMonoidHom 2)

/-- The action of `G × 𝔾ₘ` on `𝔤` (given `G` acting by `ρ`): `(g, t) : x ↦ t · g x`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution*, §5.2, unnumbered.
Catalogue: rt-con-group-g-g-g-m-squaring-map-action-g. -/
def scaleAction (ρ : Representation R G V) : Representation R (G × Rˣ) V where
  toFun p := (p.2 : R) • ρ p.1
  map_one' := by simp only [Prod.snd_one, Units.val_one, Prod.fst_one, map_one, one_smul]
  map_mul' p q := by simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul,
    smul_mul_smul_comm]

/-- The action of `G̃` on `𝔤` through the squaring map: `(g, t) : x ↦ t² · g x`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution*, §5.2, unnumbered.
Catalogue: rt-con-group-g-g-g-m-squaring-map-action-g. -/
def tildeAction (ρ : Representation R G V) : Representation R (G × Rˣ) V :=
  ρ.scaleAction.comp (squaringMap G R)

end Representation

/-- The group `Wₙ` of permutations of `{1, …, n, n', …, 1'}` commuting with `i ↦ i'`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.10.
Catalogue: rt-def-homomorphism-wn-sn-sign-character-n. -/
def hyperoctahedralGroup (n : ℕ) : Subgroup (Perm (Fin n × Bool)) :=
  Subgroup.centralizer {Equiv.prodCongr (Equiv.refl (Fin n)) Equiv.boolNot}

namespace hyperoctahedralGroup

/-- The natural surjection `Wₙ → Sₙ`: `σ` permutes the pairs `{i, i'}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.10.
Catalogue: rt-def-homomorphism-wn-sn-sign-character-n. -/
def toPerm (n : ℕ) : hyperoctahedralGroup n →* Perm (Fin n) :=
  have h (σ : hyperoctahedralGroup n) (i : Fin n) (b : Bool) :
      (σ.1 (i, b)).1 = (σ.1 (i, false)).1 := by
    cases b
    · rfl
    · have := congrArg Prod.fst
        (Perm.ext_iff.1 (Subgroup.mem_centralizer_singleton_iff.1 σ.2) (i, false))
      exact this
  { toFun σ := ⟨fun i => (σ.1 (i, false)).1, fun i => (σ⁻¹.1 (i, false)).1,
      fun i => by
        show (σ⁻¹.1 ((σ.1 (i, false)).1, false)).1 = i
        rw [← h σ⁻¹ _ (σ.1 (i, false)).2]
        simp only [InvMemClass.coe_inv, Prod.mk.eta, Perm.coe_inv, symm_apply_apply],
      fun i => by
        show (σ.1 ((σ⁻¹.1 (i, false)).1, false)).1 = i
        rw [← h σ _ (σ⁻¹.1 (i, false)).2]
        simp only [InvMemClass.coe_inv, Perm.coe_inv, Prod.mk.eta, apply_symm_apply]⟩
    map_one' := rfl
    map_mul' σ τ := by
      ext i : 1; change ((σ * τ).1 (i, false)).1 = (σ.1 ((τ.1 (i, false)).1, false)).1
      rw [← h σ _ (τ.1 (i, false)).2]; rfl }

/-- `χₙ : Wₙ → {±1}`, the sign of `σ` as a permutation of the `2n` points; it is `(-1)^m`, `m` the
number of primed points among `σ(1), …, σ(n)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.10.
Catalogue: rt-def-homomorphism-wn-sn-sign-character-n. -/
def signChar (n : ℕ) : hyperoctahedralGroup n →* ℤˣ :=
  Perm.sign.comp (hyperoctahedralGroup n).subtype

/-- `W_k × W_l ↪ W_{k+l}`: `W_k` on `{1, …, k, k', …, 1'}`, `W_l` on the remaining points.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.10.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
def prodEmbedding (k l : ℕ) :
    hyperoctahedralGroup k × hyperoctahedralGroup l →* hyperoctahedralGroup (k + l) :=
  let e : (Fin k × Bool) ⊕ (Fin l × Bool) ≃ Fin (k + l) × Bool :=
    (Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl Bool))
  have hι : e.permCongr (Perm.sumCongr (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot)
      (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot)) =
      Equiv.prodCongr (Equiv.refl _) Equiv.boolNot := by
    ext ⟨i, b⟩ : 1
    induction i using Fin.addCases <;>
      simp only [permCongr_apply, symm_trans, prodCongr_symm, refl_symm, symm_symm, trans_apply,
        prodCongr_apply, coe_refl, Prod.map_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, id_eq, sumProdDistrib_apply_left,
        sumProdDistrib_apply_right, sumCongr_apply, Sum.map_inl, Sum.map_inr, boolNot_apply,
        sumProdDistrib_symm_apply_left, sumProdDistrib_symm_apply_right,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, e]
  ((e.permCongrHom.toMonoidHom.comp (Perm.sumCongrHom _ _)).comp
    ((hyperoctahedralGroup k).subtype.prodMap (hyperoctahedralGroup l).subtype)).codRestrict _
    fun ⟨σ, τ⟩ => by
      rw [hyperoctahedralGroup, Subgroup.mem_centralizer_singleton_iff]
      show e.permCongr (Perm.sumCongr σ.1 τ.1) * _ = _ * e.permCongr (Perm.sumCongr σ.1 τ.1)
      rw [← hι, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul, Perm.sumCongr_mul, Perm.sumCongr_mul,
        Subgroup.mem_centralizer_singleton_iff.1 σ.2, Subgroup.mem_centralizer_singleton_iff.1 τ.2]

/-- The `W_{|α|} × W_{|β|}`-module `π_α ⊠ (π_β ⊗ χ_{|β|})`, `π` the Specht modules via `W → S`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.10.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
noncomputable def bipartitionInducing (k : Type*) [CommRing k] (α β : YoungDiagram) :
    Representation k (hyperoctahedralGroup α.cells.card × hyperoctahedralGroup β.cells.card)
      ((YoungDiagram.spechtSubrep k α).toSubmodule ⊗[k]
        (YoungDiagram.spechtSubrep k β).toSubmodule) :=
  Representation.tprod
    (((YoungDiagram.spechtSubrep k α).toRepresentation.comp (toPerm _)).comp (MonoidHom.fst _ _))
    (((YoungDiagram.spechtSubrep k β).toRepresentation.scaleAction.comp ((toPerm _).prod
      ((Units.map (Int.castRingHom k).toMonoidHom).comp (signChar _)))).comp (MonoidHom.snd _ _))

/-- The simple `Wₙ`-module `E^{α,β}`, `n = |α| + |β|`: `Ind_{W_{|α|} × W_{|β|}}^{Wₙ}` of
`π_α ⊠ (π_β ⊗ χ_{|β|})`, realised as the coinduced module (`= Ind`, the groups being finite).
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.10.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
noncomputable def bipartitionRep (k : Type*) [CommRing k] (α β : YoungDiagram) :
    Representation k (hyperoctahedralGroup (α.cells.card + β.cells.card))
      (Representation.coindV (prodEmbedding _ _) (bipartitionInducing k α β)) :=
  Representation.coind (prodEmbedding _ _) (bipartitionInducing k α β)

end hyperoctahedralGroup

namespace YoungDiagram
open LaurentPolynomial

/-- Lusztig's `H_α(q) = q^{-Σᵢ C(α'ᵢ,2)} Π_{cells} (q^{hook} - 1)/(q - 1)`, in `ℤ[v, v⁻¹]`,
`q = v²`. The sum in the exponent runs over all columns of `α`, `α'ᵢ` being the length of the
`i`-th one. Lusztig's `q` is an indeterminate; here it is `v²`, as in `lusztigG`, which needs `√q`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11.
Catalogue: rt-con-rational-functions-h-g. -/
noncomputable def lusztigH (α : YoungDiagram) : LaurentPolynomial ℤ :=
  T (-2 * ∑ j ∈ Finset.range (α.rowLen 0), ((α.colLen j).choose 2 : ℤ)) *
    ∏ c ∈ α.cells, ∑ m ∈ Finset.range (α.rowLen c.1 - c.2 + (α.colLen c.2 - c.1) - 1),
      T (2 * (m : ℤ))

/-- Lusztig's `G_{α,β}(q,y) = q^{-Σᵢ α'ᵢβ'ᵢ/2} Π_{(i,j) ∈ α} (q^{αᵢ+β'ⱼ-i-j+1} y + 1)`, in
`ℤ[v, v⁻¹][y]`, `q = v²`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11.
Catalogue: rt-con-rational-functions-h-g. -/
noncomputable def lusztigG (α β : YoungDiagram) : Polynomial (LaurentPolynomial ℤ) :=
  Polynomial.C (T (R := ℤ)
      (-∑ j ∈ Finset.range (α.rowLen 0), ((α.colLen j * β.colLen j : ℕ) : ℤ))) *
    ∏ c ∈ α.cells, (Polynomial.C (T (R := ℤ)
      (2 * ((α.rowLen c.1 + β.colLen c.2 : ℕ) - c.1 - c.2 - 1 : ℤ))) * Polynomial.X + 1)

end YoungDiagram
