/-
Tests for matrix representations: irreducibility, equivalence, central characters.
-/
import Canon.RepresentationTheory.MatrixRep
import Canon.Lemmas.MatrixRep.Basic
import Canon.Lemmas.MatrixRep.Kernel
import Canon.Lemmas.MatrixRep.Module
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Central.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for `MatrixRep.IsIrreducible`, `MatrixRep.IsEquivalent`, `MatrixRep.HasCentralCharacter`

The identity representation of a full matrix algebra is irreducible, as is every surjective
representation and every representation of dimension one; scalar representations of dimension two
and representations of dimension zero are not.  Equivalent representations have the same kernel,
trace and central characters.  A representation has central character `τ` exactly when it vanishes
on the kernel of `τ`; the two diagonal entries of the upper triangular `2 × 2` matrices are
inequivalent irreducible representations with the same central character; the product of `k` with
the endomorphism algebra of a vector space of countably infinite dimension has a character of its
centre that is no central character.
-/

namespace MatrixRepSanity

open MatrixRep Matrix

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]

/-- A surjective matrix representation of positive dimension is irreducible. -/
theorem isIrreducible_of_surjective {n : ℕ} (hn : 0 < n)
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (hρ : Function.Surjective ρ) : IsIrreducible ρ := by
  refine ⟨hn, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv0 (funext hcon)
    have hsingle : ∀ i, (Pi.single i (1 : k) : Fin n → k) ∈ W := by
      intro i
      obtain ⟨a, ha⟩ := hρ (Matrix.single i j (v j)⁻¹)
      have hmem := hW a v hv
      rw [ha, Matrix.single_mulVec_eq, inv_mul_cancel₀ hj, one_smul] at hmem
      exact hmem
    rw [Submodule.eq_top_iff']
    intro w
    rw [pi_eq_sum_univ w]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have h1 := W.smul_mem (w i) (hsingle i)
    convert h1 using 1
    ext l
    simp [Pi.single_apply, eq_comm]

/-- The identity representation of the algebra of `n × n` matrices, `n > 0`, is irreducible. -/
theorem isIrreducible_id (n : ℕ) (hn : 0 < n) :
    IsIrreducible (AlgHom.id k (Matrix (Fin n) (Fin n) k)) :=
  isIrreducible_of_surjective hn _ Function.surjective_id

/-- Every representation of dimension one is irreducible. -/
theorem isIrreducible_of_dim_one (ρ : R →ₐ[k] Matrix (Fin 1) (Fin 1) k) : IsIrreducible ρ := by
  refine ⟨Nat.one_pos, fun W _ => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv00 : v 0 ≠ 0 := by
      intro h0
      apply hv0
      funext i
      rw [Subsingleton.elim i 0, h0]
      rfl
    rw [Submodule.eq_top_iff']
    intro w
    have hw : w = (w 0 * (v 0)⁻¹) • v := by
      funext i
      rw [Subsingleton.elim i 0]
      simp [hv00]
    rw [hw]
    exact W.smul_mem _ hv

/-- No representation of dimension zero is irreducible. -/
theorem not_isIrreducible_dim_zero (ρ : R →ₐ[k] Matrix (Fin 0) (Fin 0) k) : ¬ IsIrreducible ρ :=
  fun h => Nat.lt_irrefl 0 h.1

/-- The scalar representation of `k` in dimension two is not irreducible: the first coordinate
axis is an invariant line. -/
theorem not_isIrreducible_scalar_two :
    ¬ IsIrreducible (Algebra.ofId k (Matrix (Fin 2) (Fin 2) k)) := by
  rintro ⟨-, h⟩
  have hinv : ∀ a : k, ∀ v ∈ Submodule.span k {(Pi.single 0 1 : Fin 2 → k)},
      (Algebra.ofId k (Matrix (Fin 2) (Fin 2) k) a).mulVec v ∈
        Submodule.span k {(Pi.single 0 1 : Fin 2 → k)} := by
    intro a v hv
    have : (Algebra.ofId k (Matrix (Fin 2) (Fin 2) k) a).mulVec v = a • v := by
      rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    rw [this]
    exact Submodule.smul_mem _ a hv
  rcases h _ hinv with h0 | h0
  · have hmem : (Pi.single 0 1 : Fin 2 → k) ∈ Submodule.span k {(Pi.single 0 1 : Fin 2 → k)} :=
      Submodule.subset_span rfl
    rw [h0, Submodule.mem_bot] at hmem
    have := congrFun hmem 0
    simp at this
  · have hmem : (Pi.single 1 1 : Fin 2 → k) ∈ Submodule.span k {(Pi.single 0 1 : Fin 2 → k)} := by
      rw [h0]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have := congrFun hc 1
    simp at this

/-- The identity representation of the `2 × 2` rational matrices is irreducible. -/
theorem isIrreducible_id_two_rat : IsIrreducible (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  isIrreducible_id 2 (by norm_num)

/-- The representation of `ℚ` of dimension zero is not irreducible. -/
theorem not_isIrreducible_zero_rat :
    ¬ IsIrreducible (Algebra.ofId ℚ (Matrix (Fin 0) (Fin 0) ℚ)) :=
  not_isIrreducible_dim_zero _

/-- The scalar representation of `ℚ` of dimension two is not irreducible. -/
theorem not_isIrreducible_scalar_two_rat :
    ¬ IsIrreducible (Algebra.ofId ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  not_isIrreducible_scalar_two

/-- An irreducible representation is a representation of positive dimension. -/
theorem IsIrreducible.dim_pos {n : ℕ} {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : IsIrreducible ρ) : 0 < n :=
  h.1

/-- Equivalent representations have the same kernel. -/
theorem IsEquivalent.ker_eq {n : ℕ} {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : IsEquivalent ρ₁ ρ₂) : RingHom.ker (ρ₁ : R →+* Matrix (Fin n) (Fin n) k) =
      RingHom.ker (ρ₂ : R →+* Matrix (Fin n) (Fin n) k) := by
  have key : ∀ {σ₁ σ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}, IsEquivalent σ₁ σ₂ →
      ∀ a, σ₂ a = 0 → σ₁ a = 0 := by
    intro σ₁ σ₂ hσ a ha
    obtain ⟨x, hx⟩ := hσ
    rw [hx a, ha, mul_zero, zero_mul]
  ext a
  simp only [RingHom.mem_ker, AlgHom.coe_toRingHom]
  exact ⟨key h.symm a, key h a⟩

/-- Equivalent representations have the same trace function. -/
theorem IsEquivalent.trace_eq {n : ℕ} {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : IsEquivalent ρ₁ ρ₂) (a : R) : Matrix.trace (ρ₁ a) = Matrix.trace (ρ₂ a) := by
  obtain ⟨x, hx⟩ := h
  rw [hx a]
  exact Matrix.trace_units_conj x (ρ₂ a)

/-- Irreducibility is invariant under equivalence. -/
theorem IsEquivalent.isIrreducible {n : ℕ} {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : IsEquivalent ρ₁ ρ₂) (h₂ : IsIrreducible ρ₂) : IsIrreducible ρ₁ := by
  obtain ⟨x, hx⟩ := h
  refine ⟨h₂.1, fun W hW => ?_⟩
  have hx1 : (x : Matrix (Fin n) (Fin n) k) * ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hx2 : ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * (x : Matrix (Fin n) (Fin n) k) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let e : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (x : Matrix (Fin n) (Fin n) k))
      (Matrix.toLin' ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
      (by rw [← Matrix.toLin'_mul, hx1, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hx2, Matrix.toLin'_one])
  have hW' : ∀ a : R, ∀ v ∈ W.comap e.toLinearMap, (ρ₂ a).mulVec v ∈ W.comap e.toLinearMap := by
    intro a v hv
    rw [Submodule.mem_comap] at hv ⊢
    have h1 := hW a _ hv
    have h2 : (ρ₁ a).mulVec (e.toLinearMap v) = e.toLinearMap ((ρ₂ a).mulVec v) := by
      change (ρ₁ a).mulVec ((x : Matrix (Fin n) (Fin n) k).mulVec v) =
        (x : Matrix (Fin n) (Fin n) k).mulVec ((ρ₂ a).mulVec v)
      rw [hx a, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        hx2, Matrix.mul_one]
    rw [← h2]
    exact h1
  rcases h₂.2 _ hW' with h0 | h0
  · left
    rw [← Submodule.map_comap_eq_of_surjective e.surjective W, h0, Submodule.map_bot]
  · right
    rw [← Submodule.map_comap_eq_of_surjective e.surjective W, h0, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]

/-- The two coordinate characters of `k × k`, as representations of dimension one. -/
def coordRep (i : Fin 2) : (k × k) →ₐ[k] Matrix (Fin 1) (Fin 1) k :=
  (Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp
    (if i = 0 then AlgHom.fst k k k else AlgHom.snd k k k)

/-- The two coordinate characters of `k × k` are irreducible representations that are not
equivalent. -/
theorem not_isEquivalent_coordRep :
    ¬ IsEquivalent (coordRep (k := k) 0) (coordRep (k := k) 1) := by
  intro h
  have ht := IsEquivalent.trace_eq h ((1, 0) : k × k)
  simp [coordRep, Algebra.ofId_apply, Matrix.trace] at ht

/-- Conjugating a representation by an invertible matrix gives an equivalent representation:
here the diagonal representation `(a, b) ↦ diag(a, b)` of `k × k` and its conjugate by the
transposition matrix, which is `(a, b) ↦ diag(b, a)`. -/
theorem isEquivalent_of_conj {n : ℕ} (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (x : Matrix (Fin n) (Fin n) k) (y : Matrix (Fin n) (Fin n) k) (hxy : x * y = 1)
    (h : ∀ a, ρ₁ a * x = x * ρ₂ a) : IsEquivalent ρ₁ ρ₂ := by
  have hyx : y * x = 1 := mul_eq_one_comm.mp hxy
  refine ⟨⟨x, y, hxy, hyx⟩, fun a => ?_⟩
  change ρ₁ a = x * ρ₂ a * y
  rw [← h a, Matrix.mul_assoc, hxy, Matrix.mul_one]

/-- The diagonal representation `a ↦ diag(a 0, a 1)` of the algebra of functions `Fin 2 → ℚ` is
equivalent to the one with the two coordinates exchanged, by the transposition matrix; the two
representations are different. -/
theorem isEquivalent_diagonal_swap :
    IsEquivalent
      ((Matrix.diagonalAlgHom ℚ).comp (AlgHom.pi
        (fun i => Pi.evalAlgHom ℚ (fun _ : Fin 2 => ℚ) (Equiv.swap 0 1 i))))
      (Matrix.diagonalAlgHom ℚ : (Fin 2 → ℚ) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  refine isEquivalent_of_conj _ _ !![0, 1; 1, 0] !![0, 1; 1, 0] ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro a
    have hd : ∀ b : Fin 2 → ℚ, (Matrix.diagonalAlgHom ℚ) b = Matrix.diagonal b := fun b => rfl
    rw [AlgHom.comp_apply, hd, hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]

/-- In a central algebra (one whose centre is `k`), every representation has the central character
given by the identification of the centre with `k`. -/
theorem hasCentralCharacter_of_isCentral [Nontrivial R] [Algebra.IsCentral k R] {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    HasCentralCharacter ρ ((Algebra.botEquiv k R).toAlgHom.comp
      (Subalgebra.inclusion (Algebra.IsCentral.out : Subalgebra.center k R ≤ ⊥))) := by
  intro z
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp ((Algebra.IsCentral.out : Subalgebra.center k R ≤ ⊥) z.2)
  have hτ : ((Algebra.botEquiv k R).toAlgHom.comp
      (Subalgebra.inclusion (Algebra.IsCentral.out : Subalgebra.center k R ≤ ⊥))) z = c := by
    have hz : Subalgebra.inclusion (Algebra.IsCentral.out : Subalgebra.center k R ≤ ⊥) z =
        algebraMap k (⊥ : Subalgebra k R) c := Subtype.ext hc.symm
    rw [AlgHom.comp_apply, hz]
    exact (Algebra.botEquiv k R).commutes c
  rw [hτ, ← hc, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

/-- The identity representation of the `2 × 2` rational matrices has a central character. -/
theorem exists_hasCentralCharacter_id_two_rat :
    ∃ τ, HasCentralCharacter (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) τ :=
  ⟨_, hasCentralCharacter_of_isCentral _⟩

/-- The central character of the identity representation of a matrix algebra sends a central
matrix to any of its diagonal entries. -/
theorem HasCentralCharacter.apply_eq_diag_id {n : ℕ}
    {τ : Subalgebra.center k (Matrix (Fin n) (Fin n) k) →ₐ[k] k}
    (h : HasCentralCharacter (AlgHom.id k (Matrix (Fin n) (Fin n) k)) τ)
    (z : Subalgebra.center k (Matrix (Fin n) (Fin n) k)) (i : Fin n) :
    τ z = (z : Matrix (Fin n) (Fin n) k) i i := by
  have e := congrFun (congrFun (h z) i) i
  simp only [AlgHom.id_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  exact e.symm

/-- A central character takes the value `c` on the central element `c • 1`. -/
theorem HasCentralCharacter.apply_algebraMap {n : ℕ} {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    {τ : Subalgebra.center k R →ₐ[k] k} (_h : HasCentralCharacter ρ τ) (c : k) :
    τ (algebraMap k (Subalgebra.center k R) c) = c :=
  τ.commutes c

/-- A representation of positive dimension has at most one central character. -/
theorem hasCentralCharacter_unique {n : ℕ} (hn : 0 < n) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (τ τ' : Subalgebra.center k R →ₐ[k] k) (h : HasCentralCharacter ρ τ)
    (h' : HasCentralCharacter ρ τ') : τ = τ' :=
  HasCentralCharacter.unique hn h h'

/-- Over an algebraically closed field every irreducible representation has a central character
(Schur's lemma). -/
theorem exists_hasCentralCharacter_of_isIrreducible [IsAlgClosed k] {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ) :
    ∃ τ : Subalgebra.center k R →ₐ[k] k, HasCentralCharacter ρ τ :=
  h.existsUnique_hasCentralCharacter.exists

/-- Equivalent representations have the same central characters. -/
theorem IsEquivalent.hasCentralCharacter {n : ℕ} {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : IsEquivalent ρ₁ ρ₂) {τ : Subalgebra.center k R →ₐ[k] k}
    (hτ : HasCentralCharacter ρ₂ τ) : HasCentralCharacter ρ₁ τ := by
  obtain ⟨x, hx⟩ := h
  intro z
  rw [hx (z : R), hτ z]
  simp

/-- A representation in which a central element acts by a non-scalar matrix has no central
character: the diagonal representation of the algebra of functions `Fin 2 → ℚ`. -/
theorem not_hasCentralCharacter_diagonal
    (τ : Subalgebra.center ℚ (Fin 2 → ℚ) →ₐ[ℚ] ℚ) :
    ¬ HasCentralCharacter
      (Matrix.diagonalAlgHom ℚ : (Fin 2 → ℚ) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) τ := by
  intro h
  have hz : (Pi.single 0 1 : Fin 2 → ℚ) ∈ Subalgebra.center ℚ (Fin 2 → ℚ) := by
    rw [Subalgebra.mem_center_iff]
    intro b
    exact mul_comm _ _
  have e := h ⟨Pi.single 0 1, hz⟩
  have e00 := congrFun (congrFun e 0) 0
  have e11 := congrFun (congrFun e 1) 1
  simp [Matrix.diagonalAlgHom] at e00 e11
  rw [← e00] at e11
  exact zero_ne_one e11

/-- Equivalence of matrix representations of a fixed dimension is an equivalence relation. -/
theorem isEquivalent_equivalence (n : ℕ) :
    Equivalence (fun ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k => IsEquivalent ρ₁ ρ₂) :=
  ⟨fun ρ => IsEquivalent.refl ρ, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Equivalent representations stay equivalent after composition with an algebra homomorphism. -/
theorem IsEquivalent.comp {S : Type*} [Ring S] [Algebra k S] {n : ℕ}
    {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (h : IsEquivalent ρ₁ ρ₂) (f : S →ₐ[k] R) :
    IsEquivalent (ρ₁.comp f) (ρ₂.comp f) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun a => hx (f a)⟩

/-- Along a surjective algebra homomorphism `f`, two representations are equivalent exactly when
their composites with `f` are. -/
theorem isEquivalent_comp_iff_of_surjective {S : Type*} [Ring S] [Algebra k S] {n : ℕ}
    (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (f : S →ₐ[k] R) (hf : Function.Surjective f) :
    IsEquivalent (ρ₁.comp f) (ρ₂.comp f) ↔ IsEquivalent ρ₁ ρ₂ :=
  MatrixRep.isEquivalent_comp_iff_of_surjective ρ₁ ρ₂ f hf

/-- Along a surjective algebra homomorphism `f`, a representation is irreducible exactly when its
composite with `f` is. -/
theorem isIrreducible_comp_iff_of_surjective {S : Type*} [Ring S] [Algebra k S] {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (f : S →ₐ[k] R) (hf : Function.Surjective f) :
    IsIrreducible (ρ.comp f) ↔ IsIrreducible ρ :=
  MatrixRep.isIrreducible_comp_iff_of_surjective ρ f hf

/-- Irreducibility in terms of modules: if an `R`-module `M` has coordinates `e : M ≃ (Fin n → k)`
in which each `a : R` acts by the matrix `ρ a`, then `ρ` is irreducible exactly when `M` is a
simple module. -/
theorem isIrreducible_iff_isSimpleModule {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (M : Type*) [AddCommGroup M] [Module k M] [Module R M] (e : M ≃ₗ[k] (Fin n → k))
    (he : ∀ (a : R) (m : M), e (a • m) = (ρ a).mulVec (e m)) :
    IsIrreducible ρ ↔ IsSimpleModule R M := by
  let f : M ≃ₗ[R] asModule ρ :=
    { toFun := fun m => e m
      invFun := fun v => e.symm v
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun a m => he a m }
  rw [MatrixRep.isIrreducible_iff_isSimpleModule ρ]
  exact ⟨fun _ => IsSimpleModule.congr f, fun _ => IsSimpleModule.congr f.symm⟩

/-- Equivalence in terms of modules: if `R`-modules `M₁`, `M₂` have coordinates in which each
`a : R` acts by the matrices `ρ₁ a`, `ρ₂ a`, then `ρ₁` and `ρ₂` are equivalent exactly when `M₁`
and `M₂` are isomorphic modules. -/
theorem isEquivalent_iff_nonempty_linearEquiv {n : ℕ}
    (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (M₁ : Type*) [AddCommGroup M₁] [Module k M₁] [Module R M₁] (e₁ : M₁ ≃ₗ[k] (Fin n → k))
    (he₁ : ∀ (a : R) (m : M₁), e₁ (a • m) = (ρ₁ a).mulVec (e₁ m))
    (M₂ : Type*) [AddCommGroup M₂] [Module k M₂] [Module R M₂] (e₂ : M₂ ≃ₗ[k] (Fin n → k))
    (he₂ : ∀ (a : R) (m : M₂), e₂ (a • m) = (ρ₂ a).mulVec (e₂ m)) :
    IsEquivalent ρ₁ ρ₂ ↔ Nonempty (M₁ ≃ₗ[R] M₂) := by
  let f₁ : M₁ ≃ₗ[R] asModule ρ₁ :=
    { toFun := fun m => e₁ m
      invFun := fun v => e₁.symm v
      left_inv := e₁.left_inv
      right_inv := e₁.right_inv
      map_add' := e₁.map_add
      map_smul' := fun a m => he₁ a m }
  let f₂ : M₂ ≃ₗ[R] asModule ρ₂ :=
    { toFun := fun m => e₂ m
      invFun := fun v => e₂.symm v
      left_inv := e₂.left_inv
      right_inv := e₂.right_inv
      map_add' := e₂.map_add
      map_smul' := fun a m => he₂ a m }
  rw [MatrixRep.isEquivalent_iff_nonempty_linearEquiv ρ₁ ρ₂]
  exact ⟨fun ⟨g⟩ => ⟨(f₁.trans g).trans f₂.symm⟩, fun ⟨g⟩ => ⟨(f₁.symm.trans g).trans f₂⟩⟩

/-- Burnside's theorem: over an algebraically closed field a matrix representation is irreducible
exactly when it has positive dimension and is surjective. -/
theorem isIrreducible_iff_surjective [IsAlgClosed k] {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    IsIrreducible ρ ↔ 0 < n ∧ Function.Surjective ρ :=
  MatrixRep.isIrreducible_iff_surjective ρ

/-- A representation with central character `τ` vanishes on the kernel of `τ`. -/
theorem HasCentralCharacter.apply_eq_zero {n : ℕ} {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    {τ : Subalgebra.center k R →ₐ[k] k} (h : HasCentralCharacter ρ τ)
    (z : Subalgebra.center k R) (hz : τ z = 0) : ρ (z : R) = 0 := by
  rw [h z, hz, zero_smul]

/-- A representation with central character `τ` vanishes on the ideal generated by the kernel of
`τ`: on every product `z * a` with `τ z = 0`. -/
theorem HasCentralCharacter.apply_mul_eq_zero {n : ℕ} {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    {τ : Subalgebra.center k R →ₐ[k] k} (h : HasCentralCharacter ρ τ)
    (z : Subalgebra.center k R) (hz : τ z = 0) (a : R) : ρ ((z : R) * a) = 0 := by
  rw [map_mul, HasCentralCharacter.apply_eq_zero h z hz, zero_mul]

/-- Proposition 2.2 for one representation: `ρ` has central character `τ` exactly when it
vanishes on the kernel of `τ`. -/
theorem hasCentralCharacter_iff_forall_apply_eq_zero {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (τ : Subalgebra.center k R →ₐ[k] k) :
    HasCentralCharacter ρ τ ↔ ∀ z : Subalgebra.center k R, τ z = 0 → ρ (z : R) = 0 :=
  MatrixRep.hasCentralCharacter_iff_forall_apply_eq_zero ρ τ

/-- Proposition 2.2 for one representation, with the ideal: `ρ` has central character `τ` exactly
when it vanishes on the ideal of `R` generated by the kernel of `τ`, that is, when it factors
through the quotient of `R` by that ideal. -/
theorem hasCentralCharacter_iff_map_ker_le_ker {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (τ : Subalgebra.center k R →ₐ[k] k) :
    HasCentralCharacter ρ τ ↔
      (RingHom.ker τ).map (Subalgebra.center k R).val ≤ RingHom.ker ρ :=
  MatrixRep.hasCentralCharacter_iff_map_ker_le_ker ρ τ

/-- In dimension zero the relation is degenerate: every algebra homomorphism from the centre is a
central character of a representation of dimension zero. -/
theorem hasCentralCharacter_of_dim_zero (ρ : R →ₐ[k] Matrix (Fin 0) (Fin 0) k)
    (τ : Subalgebra.center k R →ₐ[k] k) : HasCentralCharacter ρ τ :=
  fun _ => Subsingleton.elim _ _

/-- Central characters in terms of modules: if an `R`-module `M` has coordinates in which each
`a : R` acts by the matrix `ρ a`, then `ρ` has central character `τ` exactly when each central
element `z` acts on `M` as the scalar `τ z`. -/
theorem hasCentralCharacter_iff_smul {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (τ : Subalgebra.center k R →ₐ[k] k)
    (M : Type*) [AddCommGroup M] [Module k M] [Module R M] (e : M ≃ₗ[k] (Fin n → k))
    (he : ∀ (a : R) (m : M), e (a • m) = (ρ a).mulVec (e m)) :
    HasCentralCharacter ρ τ ↔ ∀ (z : Subalgebra.center k R) (m : M), (z : R) • m = τ z • m := by
  constructor
  · intro h z m
    apply e.injective
    rw [he, h z, map_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
  · intro h z
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have h1 := h z (e.symm v)
    have h2 := congrArg e h1
    rw [he, map_smul, LinearEquiv.apply_symm_apply] at h2
    rw [Matrix.toLin'_apply, h2, map_smul, Matrix.toLin'_one]
    rfl

/-- The coordinate character `(a, b) ↦ a` of `k × k` has exactly one central character: the first
coordinate. -/
theorem hasCentralCharacter_coordRep_zero_iff (τ : Subalgebra.center k (k × k) →ₐ[k] k) :
    HasCentralCharacter (coordRep (k := k) 0) τ ↔
      ∀ z : Subalgebra.center k (k × k), τ z = (z : k × k).1 := by
  constructor
  · intro h z
    have e := congrFun (congrFun (h z) 0) 0
    simp [coordRep, Algebra.ofId_apply, Matrix.algebraMap_matrix_apply] at e
    exact e.symm
  · intro h z
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h z]
    simp [coordRep, Algebra.ofId_apply, Matrix.algebraMap_matrix_apply]

section Characters

variable (k)

/-- The algebra of upper triangular `2 × 2` matrices over `k`. -/
def upperTriangular : Subalgebra k (Matrix (Fin 2) (Fin 2) k) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a * b) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha', hb']
  add_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a + b) 1 0 = 0
    simp [ha', hb']
  algebraMap_mem' := by
    intro c
    simp [Matrix.algebraMap_matrix_apply]

/-- The diagonal entry of index `i`, an algebra homomorphism from the upper triangular matrices
to `k`. -/
def diagonalChar (i : Fin 2) : upperTriangular k →ₐ[k] k where
  toFun M := (M : Matrix (Fin 2) (Fin 2) k) i i
  map_one' := by simp
  map_mul' := by
    intro a b
    have ha : (a : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := a.2
    have hb : (b : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := b.2
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  map_zero' := by simp
  map_add' := by
    intro a b
    simp
  commutes' := by
    intro c
    simp [Matrix.algebraMap_matrix_apply]

/-- The representation of dimension one of the upper triangular matrices by the diagonal entry
of index `i`. -/
def diagonalEntry (i : Fin 2) : upperTriangular k →ₐ[k] Matrix (Fin 1) (Fin 1) k :=
  (Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp (diagonalChar k i)

/-- An irreducible representation is not determined, up to equivalence, by its central character:
the two diagonal entries of the upper triangular `2 × 2` matrices are irreducible representations
that are not equivalent, and they have the same central character. -/
theorem exists_hasCentralCharacter_diagonalEntry :
    IsIrreducible (diagonalEntry k 0) ∧ IsIrreducible (diagonalEntry k 1) ∧
      ¬ IsEquivalent (diagonalEntry k 0) (diagonalEntry k 1) ∧
      ∃ τ : Subalgebra.center k (upperTriangular k) →ₐ[k] k,
        HasCentralCharacter (diagonalEntry k 0) τ ∧ HasCentralCharacter (diagonalEntry k 1) τ := by
  refine ⟨isIrreducible_of_dim_one _, isIrreducible_of_dim_one _, fun h => ?_, ?_⟩
  · have ht := IsEquivalent.trace_eq h ⟨Matrix.single 0 0 1, by simp [upperTriangular]⟩
    rw [Matrix.trace_fin_one, Matrix.trace_fin_one] at ht
    have ht' : algebraMap k (Matrix (Fin 1) (Fin 1) k)
          ((Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) k) 0 0) 0 0 =
        algebraMap k (Matrix (Fin 1) (Fin 1) k)
          ((Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) k) 1 1) 0 0 := ht
    simp [Matrix.algebraMap_matrix_apply] at ht'
  · -- a central upper triangular matrix has equal diagonal entries
    have hdiag : ∀ z : Subalgebra.center k (upperTriangular k),
        diagonalChar k 1 (z : upperTriangular k) = diagonalChar k 0 (z : upperTriangular k) := by
      intro z
      have hcomm := (Subalgebra.mem_center_iff (R := k)).mp z.2
        ⟨Matrix.single 0 1 1, by simp [upperTriangular]⟩
      have h01 := congrFun (congrFun (congrArg Subtype.val hcomm) 0) 1
      simp [Matrix.mul_apply, Matrix.single_apply] at h01
      exact h01
    refine ⟨(diagonalChar k 0).comp (Subalgebra.center k (upperTriangular k)).val,
      fun z => ?_, fun z => ?_⟩
    · show algebraMap k (Matrix (Fin 1) (Fin 1) k) (diagonalChar k 0 (z : upperTriangular k)) =
        diagonalChar k 0 (z : upperTriangular k) • 1
      exact Algebra.algebraMap_eq_smul_one _
    · show algebraMap k (Matrix (Fin 1) (Fin 1) k) (diagonalChar k 1 (z : upperTriangular k)) =
        diagonalChar k 0 (z : upperTriangular k) • 1
      rw [hdiag z]
      exact Algebra.algebraMap_eq_smul_one _

/-- Not every algebra homomorphism from the centre to the field is the central character of an
irreducible representation: the product of `k` with the algebra of all linear endomorphisms of a
vector space of countably infinite dimension has an irreducible representation, of dimension one,
and an algebra homomorphism from its centre that is the central character of no representation of
positive dimension. -/
theorem exists_forall_not_hasCentralCharacter_prod_end :
    (∃ ρ, IsIrreducible (k := k) (R := k × Module.End k (ℕ →₀ k)) (n := 1) ρ) ∧
      ∃ τ, ∀ (n : ℕ) ρ, 0 < n →
        ¬ HasCentralCharacter (k := k) (R := k × Module.End k (ℕ →₀ k)) (n := n) ρ τ :=
  ⟨⟨(Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp (AlgHom.fst k k _),
    isIrreducible_of_dim_one _⟩, exists_forall_not_hasCentralCharacter_prod_end_finsupp k⟩

end Characters

/-- The representation of the polynomial ring `k[X]` of dimension two that sends `X` to the Jordan
block with rows `(1, 1)` and `(0, 1)`. -/
noncomputable def jordanRep : Polynomial k →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  Polynomial.aeval (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) k)

/-- All matrices of the Jordan block representation are upper triangular. -/
theorem jordanRep_apply_one_zero (p : Polynomial k) : jordanRep (k := k) p 1 0 = 0 := by
  have hpow : ∀ m : ℕ, ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) k) ^ m) 1 0 = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]; simp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_apply, hp, hq, add_zero]
  | monomial n a =>
    rw [jordanRep, Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal]
    rw [Matrix.mul_apply, Fin.sum_univ_two, hpow]
    simp

/-- The Jordan block representation of `k[X]` is not irreducible, although it is not the direct
sum of two nonzero invariant subspaces: the first coordinate axis is an invariant line without
invariant complement. -/
theorem not_isIrreducible_jordanRep :
    ¬ IsIrreducible (jordanRep (k := k)) ∧
      ∀ W₁ W₂ : Submodule k (Fin 2 → k),
        (∀ a, ∀ v ∈ W₁, (jordanRep (k := k) a).mulVec v ∈ W₁) →
        (∀ a, ∀ v ∈ W₂, (jordanRep (k := k) a).mulVec v ∈ W₂) →
        IsCompl W₁ W₂ → W₁ = ⊥ ∨ W₁ = ⊤ := by
  constructor
  · rintro ⟨-, h⟩
    let W : Submodule k (Fin 2 → k) := LinearMap.ker (LinearMap.proj 1 : (Fin 2 → k) →ₗ[k] k)
    have hW : ∀ a, ∀ v ∈ W, (jordanRep (k := k) a).mulVec v ∈ W := by
      intro a v hv
      have hv1 : v 1 = 0 := hv
      show (jordanRep (k := k) a).mulVec v 1 = 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, jordanRep_apply_one_zero, hv1]
      simp
    rcases h W hW with h0 | h0
    · have hmem : (Pi.single 0 1 : Fin 2 → k) ∈ W := by
        show (Pi.single 0 1 : Fin 2 → k) 1 = 0
        simp
      rw [h0, Submodule.mem_bot] at hmem
      have := congrFun hmem 0
      simp at this
    · have hmem : (Pi.single 1 1 : Fin 2 → k) ∈ W := by rw [h0]; trivial
      have : (Pi.single 1 1 : Fin 2 → k) 1 = 0 := hmem
      simp at this
  · intro W₁ W₂ h₁ h₂ hc
    have key : ∀ W : Submodule k (Fin 2 → k),
        (∀ a, ∀ v ∈ W, (jordanRep (k := k) a).mulVec v ∈ W) → W ≠ ⊥ →
        (Pi.single 0 1 : Fin 2 → k) ∈ W := by
      intro W hW hne
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := by
          intro h0
          apply hv0
          funext i
          fin_cases i <;> simp [h0, h1]
        have : (Pi.single 0 1 : Fin 2 → k) = (v 0)⁻¹ • v := by
          funext i
          fin_cases i <;> simp [h0, h1]
        rw [this]
        exact W.smul_mem _ hv
      · have hN := W.sub_mem (hW Polynomial.X v hv) hv
        have : (Pi.single 0 1 : Fin 2 → k) =
            (v 1)⁻¹ • ((jordanRep (k := k) Polynomial.X).mulVec v - v) := by
          funext i
          fin_cases i <;>
            simp [jordanRep, dotProduct, Fin.sum_univ_two, h1, Matrix.vecHead, Matrix.vecTail]
        rw [this]
        exact W.smul_mem _ hN
    by_cases hb₁ : W₁ = ⊥
    · exact Or.inl hb₁
    · right
      by_cases hb₂ : W₂ = ⊥
      · have := hc.sup_eq_top
        rw [hb₂, sup_bot_eq] at this
        exact this
      · exfalso
        have h0 : (Pi.single 0 1 : Fin 2 → k) ∈ W₁ ⊓ W₂ :=
          ⟨key W₁ h₁ hb₁, key W₂ h₂ hb₂⟩
        rw [hc.inf_eq_bot, Submodule.mem_bot] at h0
        have := congrFun h0 0
        simp at this

/-- Over a field that is not algebraically closed an irreducible representation need not be
surjective: the complex numbers act irreducibly on the real plane by the matrices of
multiplication in the basis `1, i`, and these matrices commute. -/
theorem isIrreducible_complex_not_surjective :
    IsIrreducible (Algebra.leftMulMatrix Complex.basisOneI) ∧
      ¬ Function.Surjective (Algebra.leftMulMatrix Complex.basisOneI) := by
  constructor
  · refine ⟨by norm_num, fun W hW => ?_⟩
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      rw [Submodule.eq_top_iff']
      intro w
      obtain ⟨x, rfl⟩ := Complex.basisOneI.equivFun.surjective v
      obtain ⟨y, rfl⟩ := Complex.basisOneI.equivFun.surjective w
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hv0 (map_zero _)
      have key := Algebra.leftMulMatrix_mulVec_repr Complex.basisOneI (y / x) x
      rw [div_mul_cancel₀ y hx0] at key
      have := hW (y / x) _ hv
      simp only [Module.Basis.equivFun_apply] at this ⊢
      rw [key] at this
      exact this
  · intro hsurj
    obtain ⟨a, ha⟩ := hsurj !![0, 1; 0, 0]
    obtain ⟨b, hb⟩ := hsurj !![0, 0; 1, 0]
    have h1 : Algebra.leftMulMatrix Complex.basisOneI (a * b) =
        Algebra.leftMulMatrix Complex.basisOneI (b * a) := by rw [mul_comm]
    rw [map_mul, map_mul, ha, hb] at h1
    have := congrFun (congrFun h1 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- For a monoid `G`, a matrix representation of the monoid algebra is irreducible exactly when
the linear representation of `G` on column vectors that it induces is irreducible in the sense of
`Representation.IsIrreducible`. -/
theorem isIrreducible_iff_representation_isIrreducible {G : Type*} [Monoid G] {n : ℕ}
    (ρ : MonoidAlgebra k G →ₐ[k] Matrix (Fin n) (Fin n) k)
    (π : Representation k G (Fin n → k))
    (hπ : ∀ g : G, π g = Matrix.toLin' (ρ (MonoidAlgebra.of k G g))) :
    IsIrreducible ρ ↔ π.IsIrreducible := by
  have hinv : ∀ W : Submodule k (Fin n → k),
      (∀ a : MonoidAlgebra k G, ∀ v ∈ W, (ρ a).mulVec v ∈ W) ↔
        ∀ g : G, ∀ v ∈ W, π g v ∈ W := by
    intro W
    constructor
    · intro h g v hv
      rw [hπ g, Matrix.toLin'_apply]
      exact h _ v hv
    · intro h a v hv
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, Matrix.add_mulVec]; exact W.add_mem hx hy
      | single g c =>
        have h1 := h g v hv
        rw [hπ g, Matrix.toLin'_apply] at h1
        have h2 : MonoidAlgebra.single g c = c • MonoidAlgebra.of k G g := by
          simp [MonoidAlgebra.of_apply]
        rw [h2, map_smul, Matrix.smul_mulVec]
        exact W.smul_mem c h1
  constructor
  · rintro ⟨hn, h⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hnt : Nontrivial (Fin n → k) := Function.nontrivial
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
    · intro hbt
      have := congrArg Subrepresentation.toSubmodule hbt
      exact bot_ne_top this
    · rcases h S.toSubmodule ((hinv _).2 (fun g v hv => S.apply_mem_toSubmodule g hv)) with h0 | h0
      · left
        exact Subrepresentation.toSubmodule_injective h0
      · right
        exact Subrepresentation.toSubmodule_injective h0
  · intro hs
    have hnt : Nontrivial (Subrepresentation π) := hs.toNontrivial
    refine ⟨?_, fun W hW => ?_⟩
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exfalso
        obtain ⟨S, T, hST⟩ := hnt.exists_pair_ne
        apply hST
        apply Subrepresentation.toSubmodule_injective
        ext v
        have hv : v = 0 := Subsingleton.elim _ _
        rw [hv]
        exact ⟨fun _ => T.toSubmodule.zero_mem, fun _ => S.toSubmodule.zero_mem⟩
      · exact h0
    · let S : Subrepresentation π := ⟨W, fun g v hv => (hinv W).1 hW g v hv⟩
      rcases hs.eq_bot_or_eq_top S with h0 | h0
      · left
        exact congrArg Subrepresentation.toSubmodule h0
      · right
        exact congrArg Subrepresentation.toSubmodule h0

/-- For a monoid `G`, two matrix representations of the monoid algebra are equivalent exactly when
the linear representations of `G` on column vectors that they induce are equivalent in the sense of
`Representation.Equiv`. -/
theorem isEquivalent_iff_nonempty_representation_equiv {G : Type*} [Monoid G] {n : ℕ}
    (ρ₁ ρ₂ : MonoidAlgebra k G →ₐ[k] Matrix (Fin n) (Fin n) k)
    (π₁ π₂ : Representation k G (Fin n → k))
    (h₁ : ∀ g : G, π₁ g = Matrix.toLin' (ρ₁ (MonoidAlgebra.of k G g)))
    (h₂ : ∀ g : G, π₂ g = Matrix.toLin' (ρ₂ (MonoidAlgebra.of k G g))) :
    IsEquivalent ρ₁ ρ₂ ↔ Nonempty (π₁.Equiv π₂) := by
  rw [MatrixRep.isEquivalent_iff_nonempty_linearEquiv]
  refine ⟨fun ⟨f⟩ => ⟨.mk (f.restrictScalars k) fun g => LinearMap.ext fun v => ?_⟩,
    fun ⟨e⟩ => ?_⟩
  · rw [h₁, h₂]
    exact f.map_smul (MonoidAlgebra.of k G g) v
  · have he (a : MonoidAlgebra k G) (v : Fin n → k) : e (ρ₁ a *ᵥ v) = ρ₂ a *ᵥ e v := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_mulVec, hx, hy]
      | single g c =>
        have h := LinearMap.congr_fun (e.isIntertwining' g) v
        rw [h₁, h₂] at h
        rw [← mul_one c, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
        simp only [map_smul, smul_mulVec]
        exact congrArg (c • ·) h
    exact ⟨{ e.toLinearEquiv with map_smul' := he }⟩

/-- The representation of the free algebra on two generators, of dimension three, whose
generators act by the matrix units in positions `(0, 2)` and `(1, 2)`. -/
noncomputable def upperRep : FreeAlgebra k (Fin 2) →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  FreeAlgebra.lift k ![!![0, 0, 1; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]]

/-- The representation of the free algebra on two generators, of dimension three, whose
generators act by the matrix units in positions `(2, 0)` and `(2, 1)`: the transposes of the
matrices of `upperRep`. -/
noncomputable def lowerRep : FreeAlgebra k (Fin 2) →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  FreeAlgebra.lift k ![!![0, 0, 0; 0, 0, 0; 1, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]]

/-- The matrices of `upperRep` and `lowerRep` at one element have a common normal form. -/
theorem exists_upperRep_lowerRep (a : FreeAlgebra k (Fin 2)) : ∃ c α β : k,
    upperRep a = !![c, 0, α; 0, c, β; 0, 0, c] ∧ lowerRep a = !![c, 0, 0; 0, c, 0; α, β, c] := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨r, 0, 0, ?_, ?_⟩ <;>
    · rw [AlgHom.commutes]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]
  | grade1 x =>
    fin_cases x
    · refine ⟨0, 1, 0, ?_, ?_⟩ <;> simp [upperRep, lowerRep]
    · refine ⟨0, 0, 1, ?_, ?_⟩ <;> simp [upperRep, lowerRep]
  | mul a b ha hb =>
    obtain ⟨c, α, β, h1, h2⟩ := ha
    obtain ⟨c', α', β', h1', h2'⟩ := hb
    refine ⟨c * c', c * α' + α * c', c * β' + β * c', ?_, ?_⟩
    · rw [map_mul, h1, h1']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · rw [map_mul, h2, h2']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  | add a b ha hb =>
    obtain ⟨c, α, β, h1, h2⟩ := ha
    obtain ⟨c', α', β', h1', h2'⟩ := hb
    refine ⟨c + c', α + α', β + β', ?_, ?_⟩
    · rw [map_add, h1, h1']
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [map_add, h2, h2']
      ext i j
      fin_cases i <;> fin_cases j <;> simp

/-- Two representations that are not equivalent although, element by element, their matrices are
conjugate, have the same trace, and vanish together: `upperRep` and `lowerRep`.  The conjugating
matrix cannot be chosen independently of the element. -/
theorem not_isEquivalent_upperRep_lowerRep :
    (∀ a : FreeAlgebra k (Fin 2), ∃ x : GL (Fin 3) k, upperRep a =
      (x : Matrix (Fin 3) (Fin 3) k) * lowerRep a *
        ((x⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k)) ∧
    (∀ a : FreeAlgebra k (Fin 2), Matrix.trace (upperRep a) = Matrix.trace (lowerRep a)) ∧
    RingHom.ker (upperRep (k := k) : FreeAlgebra k (Fin 2) →+* Matrix (Fin 3) (Fin 3) k) =
      RingHom.ker (lowerRep (k := k) : FreeAlgebra k (Fin 2) →+* Matrix (Fin 3) (Fin 3) k) ∧
    ¬ IsEquivalent (upperRep (k := k)) lowerRep := by
  refine ⟨fun a => ?_, fun a => ?_, ?_, ?_⟩
  · obtain ⟨c, α, β, h1, h2⟩ := exists_upperRep_lowerRep a
    rw [h1, h2]
    have conj : ∀ A B g g' : Matrix (Fin 3) (Fin 3) k, g * g' = 1 → A * g = g * B →
        ∃ x : GL (Fin 3) k, A = (x : Matrix (Fin 3) (Fin 3) k) * B *
          ((x⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) := by
      intro A B g g' h hAB
      refine ⟨⟨g, g', h, mul_eq_one_comm.mp h⟩, ?_⟩
      show A = g * B * g'
      rw [← hAB, Matrix.mul_assoc, h, Matrix.mul_one]
    by_cases hα : α = 0
    · by_cases hβ : β = 0
      · subst hα hβ
        exact ⟨1, by simp⟩
      · subst hα
        refine conj _ _ !![1, 0, 0; 0, 0, β; 0, β, 0] !![1, 0, 0; 0, 0, β⁻¹; 0, β⁻¹, 0] ?_ ?_
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hβ]
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
    · refine conj _ _ !![0, 0, α; 0, 1, β; α, β, 0]
        !![β ^ 2 / α ^ 2, - β / α, α⁻¹; - β / α, 1, 0; α⁻¹, 0, 0] ?_ ?_
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hα] <;> field_simp <;> ring
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  · obtain ⟨c, α, β, h1, h2⟩ := exists_upperRep_lowerRep a
    rw [h1, h2]
    simp [Matrix.trace, Fin.sum_univ_three]
  · ext a
    obtain ⟨c, α, β, h1, h2⟩ := exists_upperRep_lowerRep a
    simp only [RingHom.mem_ker, AlgHom.coe_toRingHom]
    rw [h1, h2]
    constructor
    · intro h
      have hc := congrFun (congrFun h 0) 0
      have hα := congrFun (congrFun h 0) 2
      have hβ := congrFun (congrFun h 1) 2
      simp at hc hα hβ
      subst hc hα hβ
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro h
      have hc := congrFun (congrFun h 0) 0
      have hα := congrFun (congrFun h 2) 0
      have hβ := congrFun (congrFun h 2) 1
      simp at hc hα hβ
      subst hc hα hβ
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨x, hx⟩
    have hx1 : ((x : Matrix (Fin 3) (Fin 3) k) *
        ((x⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hx2 : (((x⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) *
        (x : Matrix (Fin 3) (Fin 3) k)) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hcomm : ∀ a, upperRep a * (x : Matrix (Fin 3) (Fin 3) k) =
        (x : Matrix (Fin 3) (Fin 3) k) * lowerRep a := by
      intro a
      rw [hx a, Matrix.mul_assoc, hx2, Matrix.mul_one]
    have h0 := hcomm (FreeAlgebra.ι k 0)
    have h1 := hcomm (FreeAlgebra.ι k 1)
    simp only [upperRep, lowerRep, FreeAlgebra.lift_ι_apply] at h0 h1
    have e01 := congrFun (congrFun h0 0) 1
    have e02 := congrFun (congrFun h0 0) 2
    have e10 := congrFun (congrFun h1 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at e01 e02 e10
    have e22 := congrFun (congrFun hx1 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, e01, e02, e10] at e22

/-- Over an algebraically closed field, two irreducible representations of the same dimension are
equivalent exactly when they have the same kernel. -/
theorem isEquivalent_iff_ker_eq [IsAlgClosed k] {n : ℕ}
    {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂) :
    IsEquivalent ρ₁ ρ₂ ↔ RingHom.ker (ρ₁ : R →+* Matrix (Fin n) (Fin n) k) =
      RingHom.ker (ρ₂ : R →+* Matrix (Fin n) (Fin n) k) :=
  MatrixRep.isEquivalent_iff_ker_eq h₁ h₂

/-- Every irreducible representation of the algebra of `n × n` matrices has dimension `n`. -/
theorem dim_eq_of_isIrreducible_matrix {n m : ℕ}
    (ρ : Matrix (Fin n) (Fin n) k →ₐ[k] Matrix (Fin m) (Fin m) k) (h : IsIrreducible ρ) :
    m = n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : Nonempty (Fin m) := ⟨⟨0, h.1⟩⟩
    have h1 : ρ 1 = ρ 0 := congrArg ρ (Subsingleton.elim 1 0)
    rw [map_one, map_zero] at h1
    exact absurd h1 one_ne_zero
  · refine (MatrixRep.dim_eq_of_surjective_of_ker_le (ρ₁ := AlgHom.id k _) hn
      Function.surjective_id h ?_).symm
    intro a ha
    have h0 : a = 0 := ha
    rw [h0]
    exact Ideal.zero_mem _

/-- Every irreducible representation of dimension `n` of the algebra of `n × n` matrices is
equivalent to the identity representation. -/
theorem isEquivalent_id_of_isIrreducible_matrix {n : ℕ}
    (ρ : Matrix (Fin n) (Fin n) k →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ) :
    IsEquivalent (AlgHom.id k (Matrix (Fin n) (Fin n) k)) ρ := by
  refine MatrixRep.isEquivalent_of_surjective_of_ker_le h.1 Function.surjective_id h ?_
  intro a ha
  have h0 : a = 0 := ha
  rw [h0]
  exact Ideal.zero_mem _

/-- Over an algebraically closed field, the kernel of an irreducible representation of dimension
`n` has codimension `n ^ 2`. -/
theorem finrank_quotient_ker_of_isIrreducible [IsAlgClosed k] {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ) :
    Module.finrank k (R ⧸ RingHom.ker (ρ : R →+* Matrix (Fin n) (Fin n) k)) = n ^ 2 :=
  h.finrank_quotient_ker

/-- Over an algebraically closed field, the kernel of an irreducible representation is a prime
ideal: if `ρ (a * r * b) = 0` for all `r`, then `ρ a = 0` or `ρ b = 0`. -/
theorem apply_eq_zero_or_apply_eq_zero_of_isIrreducible [IsAlgClosed k] {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ) (a b : R)
    (hab : ∀ r : R, ρ (a * r * b) = 0) : ρ a = 0 ∨ ρ b = 0 :=
  h.apply_eq_zero_or_apply_eq_zero a b hab

end MatrixRepSanity
