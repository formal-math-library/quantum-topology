/-
The shuffle product of two simplices.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The shuffle product of simplices

A `p`-simplex of a simplicial set `K` and a `q`-simplex of `L` span a prism in `K × L`.  It is cut
into simplices of dimension `p + q`, one for each path of unit steps from corner to corner of the
grid of its vertices, and their signed sum is the product of the two simplices in the chains on
`K × L`.

## Main definitions

* `StatementNotions.shuffleChain R h σ τ`: the shuffle product of two simplices.
-/

open CategoryTheory MonoidalCategory Simplicial

universe u

namespace StatementNotions

/-- The monotone map `[n] → [p]` that starts at `0`, rises by one at each of the `p` steps in `S`
and rests at the others.  Step `i` leads from vertex `i` of `[n]` to vertex `i + 1`. -/
def climb {n p : ℕ} (S : Finset (Fin n)) (hS : S.card = p) : ⦋n⦌ ⟶ ⦋p⦌ :=
  SimplexCategory.mkHom
    { toFun k := ⟨{i ∈ S | i.castSucc < k}.card, Nat.lt_succ_of_le (hS ▸ S.card_filter_le _)⟩
      monotone' _ _ h := Finset.card_le_card
        (Finset.monotone_filter_right S fun _ _ hi => hi.trans_le h) }

/-- The sign of the shuffle whose first factor moves in the steps in `S`: `-1` for each pair of a
step of the second factor and a later step of the first. -/
def shuffleSign {n : ℕ} (S : Finset (Fin n)) : ℤ :=
  (-1) ^ {x ∈ Sᶜ ×ˢ S | x.1 < x.2}.card

/-- The steps that a shuffle leaves to its second factor. -/
theorem card_compl_shuffle {n p q : ℕ} (h : p + q = n) {S : Finset (Fin n)} (hS : S.card = p) :
    Sᶜ.card = q := by
  rw [Finset.card_compl, Fintype.card_fin]
  omega

/-- The simplex `(σ, τ)` of a product. -/
def prodSimplex {K L : SSet.{u}} {n : ℕ} (σ : K _⦋n⦌) (τ : L _⦋n⦌) : (K ⊗ L) _⦋n⦌ := (σ, τ)

/-- The **shuffle product** of a `p`-simplex `σ` of `K` and a `q`-simplex `τ` of `L`, a chain on
`K × L` of degree `n = p + q`.  It has a summand for each shuffle, that is for each way to give `p`
of `n` steps to `σ` and the others to `τ`: the simplex whose components move through `σ` and `τ` in
their own steps and rest in the steps of the other, with the sign of the shuffle.

See more: Pizzi, Salvatore, On the multisimplicial cup product, arXiv:2012.02060, Definitions 3.1 and
3.3 (after Eilenberg, Mac Lane, 1953); Miller, Lectures on Algebraic Topology; Lurie, Kerodon,
Construction 2.5.7.9 -/
noncomputable def shuffleChain (R : Type u) [CommRing R] {K L : SSet.{u}} {n p q : ℕ}
    (h : p + q = n) (σ : K _⦋p⦌) (τ : L _⦋q⦌) :
    ((K ⊗ L).chainComplex (ModuleCat.of R R)).X n :=
  ∑ S : {S : Finset (Fin n) // S.card = p}, shuffleSign S.1 •
    ((K ⊗ L).ιChainComplex (R := ModuleCat.of R R) (prodSimplex (K.map (climb S.1 S.2).op σ)
      (L.map (climb S.1ᶜ (card_compl_shuffle h S.2)).op τ))).hom 1

end StatementNotions
