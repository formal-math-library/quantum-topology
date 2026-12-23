/-
The models of index 3 + √5 and their duals.
-/
import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.Invariance
import Canon.Lemmas.SmallIndexSubfactors.CatalanWalks
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.GraphSeparation
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# Models of index `3 + √5`

An irreducible inclusion of factors of type II₁ of index `3 + √5` that is not Temperley–Lieb–Jones
has a model of the dual standard invariant on the same space, and the boxes `A 0 n` of an
invariant and of its dual have the same dimensions.

## Main definitions

* `FarTopology.Subfactor.IsModel`

## Main results

* `FarTopology.Subfactor.IsModel.exists_dual`
* `FarTopology.Subfactor.finrank_box_of_haveDual`
* `FarTopology.Subfactor.IsModel.sq_finrank_two_le`
-/

open VonNeumannAlgebra (jonesIndex)
open SmallIndexSubfactors
open Module

namespace FarTopology.Subfactor

open _root_.Subfactor

universe u v w x

/-- An irreducible inclusion of factors of type II₁ of index `3 + √5` that is not
Temperley–Lieb–Jones. -/
def IsModel {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) : Prop :=
  N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ IsIrreducible N M ∧
    jonesIndex N M = ENNReal.ofReal (3 + √5) ∧ ¬ IsTemperleyLiebJones N M

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- A model has finite index. -/
theorem IsModel.index_ne_top (h : IsModel N M) : jonesIndex N M ≠ ⊤ := by
  rw [h.2.2.2.1]
  exact ENNReal.ofReal_ne_top

/-- A model is extremal. -/
theorem IsModel.isExtremal (h : IsModel N M) : IsExtremal N M :=
  isExtremal_of_isIrreducible h.2.2.1 h.1 h.2.1 h.index_ne_top

/-- A model has a standard invariant. -/
theorem IsModel.exists_standardInvariant (h : IsModel N M) :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G :=
  SmallIndexSubfactors.exists_standardInvariant h.1 h.2.1 h.2.2.1.1 h.index_ne_top

/-- **The dual model.** -/
theorem IsModel.exists_dual (h : IsModel N M) :
    ∃ P Q : VonNeumannAlgebra H, IsModel P Q ∧ HaveDualStandardInvariants N M P Q ∧
      HaveDualStandardInvariants P Q N M := by
  obtain ⟨P, Q, hP, hQ, hirr, hidx, hd⟩ :=
    exists_haveDualStandardInvariants h.1 h.2.1 h.2.2.1 h.index_ne_top
  exact ⟨P, Q, ⟨hP, hQ, hirr, hidx.trans h.2.2.2.1, fun hT =>
    h.2.2.2.2 (isTemperleyLiebJones_of_haveDual (haveDual_symm hd h.isExtremal) hT)⟩, hd,
    haveDual_symm hd h.isExtremal⟩

/-- The boxes `A 0 n` of dual standard invariants have the same dimensions. -/
theorem finrank_box_of_haveDual {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {𝔅 : Type x} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {G : CommutingSquareLattice 𝔄} {G' : CommutingSquareLattice 𝔅}
    (hd : HaveDualStandardInvariants N M P Q) (hG : IsStandardInvariant N M G)
    (hG' : IsStandardInvariant P Q G') (n : ℕ) :
    finrank ℂ (G'.alg 0 n) = finrank ℂ (G.alg 0 n) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G₁, G₂, h₁, h₂, d⟩ := hd
  obtain ⟨f⟩ := boxEquiv_of_isDual
    (d.congr (standardInvariant_isomorphic h₁ hG) (standardInvariant_isomorphic h₂ hG')) 0 n
  exact f.toLinearEquiv.finrank_eq.trans (G.finrank_alg_succ 0 n (Nat.zero_le n)).symm

/-- The square of the dimension of `A 0 2` is at most that of `A 0 4`: the closed walks of length
eight that pass the base half way are pairs of closed walks of length four. -/
theorem IsModel.sq_finrank_two_le (h : IsModel N M) {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄}
    (hG : IsStandardInvariant N M G) :
    finrank ℂ (G.alg 0 2) ^ 2 ≤ finrank ℂ (G.alg 0 4) := by
  obtain ⟨V, Γ, hΓ⟩ :=
    exists_isPrincipalGraph_of_jonesIndex_ne_top h.1 h.2.1 h.2.2.1.1 h.index_ne_top
  have hfin := finite_neighbours_of_isPrincipalGraph h.1 h.2.1 h.2.2.1.1 h.index_ne_top hΓ.2.2.2.2
  rw [finrank_alg_eq_walkCount hG hΓ 2, finrank_alg_eq_walkCount hG hΓ 4,
    ← walkCount_add_eq_finsum Γ hfin 4 4, sq]
  refine single_le_finsum (f := fun v => Γ.walkCount 4 v * Γ.walkCount 4 v) Γ.base
    ((finite_support_walkCount Γ hfin 4).subset fun v hv => ?_)
    fun v => Nat.zero_le _
  exact left_ne_zero_of_mul hv

end FarTopology.Subfactor
