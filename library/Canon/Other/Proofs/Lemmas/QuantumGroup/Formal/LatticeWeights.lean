import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LatticeModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.WeightBasis

/-!
# Weights of the lattices in the simple modules of dominant weights

A lattice representation isomorphic over Laurent series to the simple module of dominant highest
weight `l` has all weights below `l`, and for `η` at most `l` as many basis vectors of weight
`l - η` as exponents of degree `η` of a reduced word of the longest element.
-/

noncomputable section

open Finsupp Matrix PowerSeries

namespace Canon.FormalQuantumGroup.LatticeRep

open QuantumGroup

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {c : k} {d : I → kˣ}
  {l : I → ℤ} {n : ℕ} (Λ : LatticeRep D c d n)
  (e : DominantModule D (laurentParam c) l ≃ₗ[LaurentSeries k] Fin n → LaurentSeries k)
  (he : ∀ (x : QuantumGroup D.rootLattice (laurentParam c)) v, e (x • v) = Λ.rep x *ᵥ e v)

include he

/-- The basis vector `a` has weight `Λ.weight a`. -/
lemma basis_mem_weightSpace (a : Fin n) :
    Module.Basis.ofEquivFun e a ∈
      weightSpace D (laurentParam c) (DominantModule D (laurentParam c) l) (Λ.weight a) := by
  classical
  refine mem_weightSpace_iff.2 fun i => e.injective ?_
  rw [Module.Basis.coe_ofEquivFun, he, map_smul, LinearEquiv.apply_symm_apply, Λ.rep_K]
  funext b
  rcases eq_or_ne b a with rfl | hb
  · simp [Matrix.mulVec_diagonal, D.weightPairing_single]
  · simp [Matrix.mulVec_diagonal, hb]

variable (hD : D.IsFiniteType) (hc : c ≠ 0) (hl : D.weightLattice.IsDominant l)

include hD hc hl

/-- The weights of a lattice in the simple module of highest weight `l` lie below `l`. -/
theorem exists_weight_eq_sub (t : Fin n) :
    ∃ η, 0 ≤ η ∧ Λ.weight t = l - D.weightLattice.rootHom η := by
  have hq : ∀ m : ℕ, 0 < m → laurentParam c ^ m ≠ 1 := laurentParam_pow_ne_one hc
  have := finiteDimensional_dominantModule (D := D) (q := laurentParam c) hl hq hD
  have := isSimpleModule_dominantModule hl hq hD
  obtain ⟨hv, hE, _⟩ := generator_spec (D := D) (q := laurentParam c) (l := l)
  exact QuantumGroup.exists_weight_eq_sub (Module.Basis.ofEquivFun e)
    (Λ.basis_mem_weightSpace e he) hq ⟨generator_ne_zero hl hq, hv, hE⟩ t

/-- A lattice in the simple module of highest weight `l` has, for `η` at most `l`, as many basis
vectors of weight `l - η` as there are exponents of degree `η`. -/
theorem card_weight_eq_sub {w : List I} (hw : D.IsLongestWord w) {η : I →₀ ℤ}
    (hη : ∀ i, η i ≤ l i) :
    Nat.card {t // Λ.weight t = l - D.weightLattice.rootHom η} =
      Nat.card {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η} := by
  have hq : ∀ m : ℕ, 0 < m → laurentParam c ^ m ≠ 1 := laurentParam_pow_ne_one hc
  have := finiteDimensional_dominantModule (D := D) (q := laurentParam c) hl hq hD
  have := isSimpleModule_dominantModule hl hq hD
  obtain ⟨hv, hE, _⟩ := generator_spec (D := D) (q := laurentParam c) (l := l)
  exact QuantumGroup.card_weight_eq_sub (Module.Basis.ofEquivFun e)
    (Λ.basis_mem_weightSpace e he) hq hD ⟨generator_ne_zero hl hq, hv, hE⟩ hw hη

end Canon.FormalQuantumGroup.LatticeRep

end
