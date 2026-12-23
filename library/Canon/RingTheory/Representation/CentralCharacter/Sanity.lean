/-
Tests for matrix representations, their equivalence, `Algebra.Irrep` and central characters.
-/
import Canon.RingTheory.Representation.CentralCharacter
import Canon.RepresentationTheory.MatrixRep.Sanity
import Canon.RepresentationTheory.Irrep.Sanity
import Canon.RepresentationTheory.CentralCharacter.Sanity
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Tests for matrix representations and central characters

* `Algebra.MatrixRepresentation`: the identity of a matrix algebra, the representations of the
  field itself (all scalar, one in every positive dimension), none for the zero algebra; a
  representation on a vector space with a finite basis gives a matrix representation, and every
  matrix representation arises so from its action on column vectors; a prime algebra of finite
  dimension over an algebraically closed field has a bijective one (Wedderburn).
* `AlgHom.MatrixEquivalent` and `Algebra.MatrixRepresentation.Equivalent`: both are equivalence
  relations and agree in equal dimensions; equivalent representations have the same dimension,
  kernel, trace and central character; similar matrices give equivalent representations of the
  polynomial algebra; the two projections of `ℚ × ℚ` are not equivalent; irreducible
  representations over an algebraically closed field are equivalent exactly when their kernels
  agree.
* `Algebra.Irrep`: two irreducible representations have the same class exactly when they are
  equivalent; a matrix algebra has exactly one class and the zero algebra none; `k × k` has two;
  a bijection with `MatrixRep.Irrep` compatible with classes.
* `AlgHom.centralCharacter`: its defining equation and uniqueness, its values on matrix algebras,
  on `k × k` and on polynomials, invariance under equivalence, agreement with
  `MatrixRep.HasCentralCharacter`.
* `Algebra.centralCharacterMap`: its value on the class of a representation, agreement with
  `MatrixRep.Irrep.centralCharacter`; it is bijective for commutative algebras and surjective for
  algebras that are finite modules over their centre, and in general neither injective nor
  surjective.
* `AlgHom.toMaximalSpectrum`: the ideal of `toMaximalSpectrum k f` is the kernel of `f`, and the
  map is injective.
-/

namespace MatrixRepresentationSanity

open Algebra Matrix

section Representation

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]

/-- The identity of the algebra of rational `2 × 2` matrices is a matrix representation of
dimension two, and a bijective one. -/
theorem exists_dim_two_bijective :
    ∃ ρ : MatrixRepresentation ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      ρ.dim = 2 ∧ Function.Bijective ρ.toAlgHom :=
  ⟨⟨2, two_pos, AlgHom.id ℚ _⟩, rfl, Function.bijective_id⟩

/-- An algebra with a single element has no matrix representation: the dimension is positive, so
the unit matrix is not zero. -/
theorem isEmpty_of_subsingleton [Subsingleton R] : IsEmpty (MatrixRepresentation k R) := by
  refine ⟨fun ρ => ?_⟩
  have : Nonempty (Fin ρ.dim) := ⟨⟨0, ρ.dim_pos⟩⟩
  have h1 := ρ.toAlgHom.map_one
  rw [Subsingleton.elim (1 : R) 0, map_zero] at h1
  exact zero_ne_one h1

/-- The zero algebra over the rationals has no matrix representation. -/
theorem isEmpty_punit : IsEmpty (MatrixRepresentation ℚ PUnit) :=
  isEmpty_of_subsingleton

/-- Every matrix representation of the field `k` itself sends `c` to the scalar matrix `c`. -/
theorem toAlgHom_self_apply (ρ : MatrixRepresentation k k) (c : k) :
    ρ.toAlgHom c = c • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) k) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact ρ.toAlgHom.commutes c

/-- The field `k` has a matrix representation of every positive dimension. -/
theorem exists_dim_eq (n : ℕ) (hn : 0 < n) : ∃ ρ : MatrixRepresentation k k, ρ.dim = n :=
  ⟨⟨n, hn, Algebra.ofId k _⟩, rfl⟩

/-- The matrix representation of a representation `π` of `R` on a vector space `V` with a basis
indexed by `Fin n`, `n > 0`: an element goes to the matrix of its endomorphism in the basis. -/
noncomputable def ofBasis {V : Type*} [AddCommGroup V] [Module k V] {n : ℕ} (hn : 0 < n)
    (b : Module.Basis (Fin n) k V) (π : R →ₐ[k] Module.End k V) : MatrixRepresentation k R :=
  ⟨n, hn, (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp π⟩

/-- The matrix representation of `π` in a basis acts on coordinates as `π` acts on vectors. -/
theorem ofBasis_toAlgHom_mulVec_repr {V : Type*} [AddCommGroup V] [Module k V] {n : ℕ}
    (hn : 0 < n) (b : Module.Basis (Fin n) k V) (π : R →ₐ[k] Module.End k V) (r : R) (v : V) :
    (ofBasis hn b π).toAlgHom r *ᵥ b.repr v = b.repr (π r v) :=
  LinearMap.toMatrix_mulVec_repr b b (π r) v

/-- A matrix representation as a representation on the space of column vectors. -/
noncomputable def toEnd (ρ : MatrixRepresentation k R) : R →ₐ[k] Module.End k (Fin ρ.dim → k) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin ρ.dim) (Fin ρ.dim) k ≃ₐ[k] _).toAlgHom.comp ρ.toAlgHom

/-- Every matrix representation is the matrix representation, in the standard basis, of its
action on column vectors. -/
theorem ofBasis_basisFun_toEnd (ρ : MatrixRepresentation k R) :
    ofBasis ρ.dim_pos (Pi.basisFun k (Fin ρ.dim)) (toEnd ρ) = ρ := by
  obtain ⟨n, hn, f⟩ := ρ
  simp only [ofBasis, toEnd]
  congr 1
  ext r : 1
  simp only [LinearMap.toMatrixAlgEquiv, LinearMap.toMatrix_eq_toMatrix', AlgHom.coe_comp,
    Function.comp_apply]
  exact LinearMap.toMatrix'_toLin' (f r)

/-- Wedderburn's theorem: a prime algebra of finite dimension over an algebraically closed field
has a bijective matrix representation, and the square of its dimension is the dimension of the
algebra. -/
theorem exists_bijective_of_prime_of_finiteDimensional [IsAlgClosed k] [FiniteDimensional k R]
    [Nontrivial R] (hR : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) :
    ∃ ρ : MatrixRepresentation k R,
      Function.Bijective ρ.toAlgHom ∧ ρ.dim ^ 2 = Module.finrank k R := by
  have hsimple : IsSimpleRing R := Unicity.isSimpleRing_of_prime_of_finiteDimensional k hR
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k R
  refine ⟨⟨n, Nat.pos_of_ne_zero hn.out, e⟩, e.bijective, ?_⟩
  show n ^ 2 = Module.finrank k R
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]
  ring

end Representation

section Equivalence

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]

/-- `AlgHom.MatrixEquivalent` is the relation `MatrixRep.IsEquivalent`. -/
theorem matrixEquivalent_iff_isEquivalent {n : ℕ} (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    ρ₁.MatrixEquivalent ρ₂ ↔ MatrixRep.IsEquivalent ρ₁ ρ₂ :=
  Iff.rfl

/-- `AlgHom.IsIrreducibleMatrix` is the property `MatrixRep.IsIrreducible`. -/
theorem isIrreducibleMatrix_iff_isIrreducible {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    ρ.IsIrreducibleMatrix ↔ MatrixRep.IsIrreducible ρ :=
  AlgHom.isIrreducibleMatrix_iff ρ

/-- Equivalence of representations of a given dimension is an equivalence relation. -/
theorem matrixEquivalent_equivalence (n : ℕ) :
    Equivalence (AlgHom.MatrixEquivalent (k := k) (R := R) (n := n)) :=
  MatrixRepSanity.isEquivalent_equivalence n

/-- Conjugation by an invertible matrix, as an endomorphism of the matrix algebra. -/
def conjAlgHom {n : ℕ} (u : GL (Fin n) k) :
    Matrix (Fin n) (Fin n) k →ₐ[k] Matrix (Fin n) (Fin n) k where
  toFun r := (u : Matrix (Fin n) (Fin n) k) * r * ((u⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)
  map_one' := by simp
  map_mul' a b := by simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- Similar matrices give equivalent representations of the polynomial algebra: evaluation at
`u * A * u⁻¹` is equivalent to evaluation at `A`. -/
theorem matrixEquivalent_aeval_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (u : GL (Fin n) k) :
    (Polynomial.aeval ((u : Matrix (Fin n) (Fin n) k) * A *
      ((u⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))).MatrixEquivalent (Polynomial.aeval A) :=
  ⟨u, fun p => (Polynomial.aeval_algHom_apply (conjAlgHom u) A p)⟩

/-- Similar rational `2 × 2` matrices give equivalent representations of `ℚ[X]`. -/
theorem matrixEquivalent_aeval_conj_rat :
    ∀ (A : Matrix (Fin 2) (Fin 2) ℚ) (u : GL (Fin 2) ℚ),
      (Polynomial.aeval ((u : Matrix (Fin 2) (Fin 2) ℚ) * A *
        ((u⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ))).MatrixEquivalent
          (Polynomial.aeval A) :=
  matrixEquivalent_aeval_conj

/-- The two projections of `ℚ × ℚ`, as representations of dimension one, are not equivalent. -/
theorem not_matrixEquivalent_fst_snd_rat :
    ¬ ((Algebra.ofId ℚ (Matrix (Fin 1) (Fin 1) ℚ)).comp (AlgHom.fst ℚ ℚ ℚ)).MatrixEquivalent
      ((Algebra.ofId ℚ (Matrix (Fin 1) (Fin 1) ℚ)).comp (AlgHom.snd ℚ ℚ ℚ)) := by
  rintro ⟨x, hx⟩
  have h := hx (1, 0)
  simp [Algebra.ofId_apply] at h

/-- Equivalent representations vanish on the same elements. -/
theorem MatrixEquivalent.apply_eq_zero_iff {n : ℕ} {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : ρ₁.MatrixEquivalent ρ₂) (r : R) : ρ₁ r = 0 ↔ ρ₂ r = 0 := by
  obtain ⟨x, hx⟩ := h
  rw [hx r]
  constructor
  · intro h0
    have := congrArg (fun m => ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * m * x) h0
    simpa [Matrix.mul_assoc] using this
  · intro h0
    rw [h0]
    simp

/-- Equivalent representations have the same trace. -/
theorem MatrixEquivalent.trace_eq {n : ℕ} {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : ρ₁.MatrixEquivalent ρ₂) (r : R) : (ρ₁ r).trace = (ρ₂ r).trace :=
  MatrixRepSanity.IsEquivalent.trace_eq h r

/-- Two representations of dimension one are equivalent only if they are equal. -/
theorem matrixEquivalent_iff_eq_of_dim_one (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin 1) (Fin 1) k) :
    ρ₁.MatrixEquivalent ρ₂ ↔ ρ₁ = ρ₂ :=
  MatrixRep.isEquivalent_iff_eq_of_dim_one ρ₁ ρ₂

/-- A representation equivalent to an irreducible one is irreducible. -/
theorem MatrixEquivalent.isIrreducibleMatrix {n : ℕ} {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h : ρ₁.MatrixEquivalent ρ₂) (h₂ : ρ₂.IsIrreducibleMatrix) : ρ₁.IsIrreducibleMatrix :=
  (isIrreducibleMatrix_iff_isIrreducible ρ₁).mpr
    (MatrixRepSanity.IsEquivalent.isIrreducible h ((isIrreducibleMatrix_iff_isIrreducible ρ₂).mp h₂))

/-- Over an algebraically closed field, two irreducible representations of the same dimension
are equivalent exactly when they have the same kernel (Skolem–Noether). -/
theorem matrixEquivalent_iff_ker_eq [IsAlgClosed k] {n : ℕ}
    {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (h₁ : ρ₁.IsIrreducibleMatrix)
    (h₂ : ρ₂.IsIrreducibleMatrix) :
    ρ₁.MatrixEquivalent ρ₂ ↔ RingHom.ker (ρ₁ : R →+* Matrix (Fin n) (Fin n) k) =
      RingHom.ker (ρ₂ : R →+* Matrix (Fin n) (Fin n) k) :=
  MatrixRepSanity.isEquivalent_iff_ker_eq ((isIrreducibleMatrix_iff_isIrreducible ρ₁).mp h₁)
    ((isIrreducibleMatrix_iff_isIrreducible ρ₂).mp h₂)

/-- Over an algebraically closed field, a homomorphism to the `n × n` matrices is irreducible
exactly when `n` is positive and it is surjective (Burnside): the source's second description of
irreducibility. -/
theorem isIrreducibleMatrix_iff_surjective [IsAlgClosed k] {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    ρ.IsIrreducibleMatrix ↔ 0 < n ∧ Function.Surjective ρ :=
  (isIrreducibleMatrix_iff_isIrreducible ρ).trans (MatrixRepSanity.isIrreducible_iff_surjective ρ)

/-- Every representation of dimension one is irreducible. -/
theorem isIrreducibleMatrix_of_dim_one (ρ : R →ₐ[k] Matrix (Fin 1) (Fin 1) k) :
    ρ.IsIrreducibleMatrix :=
  (isIrreducibleMatrix_iff_isIrreducible ρ).mpr (MatrixRep.isIrreducible_of_dim_one ρ)

/-- A surjective homomorphism to matrices of positive size is irreducible. -/
theorem isIrreducibleMatrix_of_surjective {n : ℕ} (hn : 0 < n)
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (hρ : Function.Surjective ρ) :
    ρ.IsIrreducibleMatrix :=
  (isIrreducibleMatrix_iff_isIrreducible ρ).mpr (MatrixRepSanity.isIrreducible_of_surjective hn ρ hρ)

/-- The scalar representation of `ℚ` of dimension two is not irreducible. -/
theorem not_isIrreducibleMatrix_scalar_two_rat :
    ¬ (Algebra.ofId ℚ (Matrix (Fin 2) (Fin 2) ℚ)).IsIrreducibleMatrix :=
  fun h => MatrixRepSanity.not_isIrreducible_scalar_two_rat
    ((isIrreducibleMatrix_iff_isIrreducible _).mp h)

end Equivalence

section Bundled

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]

/-- Equivalent matrix representations have the same dimension: a matrix with a two-sided inverse
is square. -/
theorem Equivalent.dim_eq {ρ σ : MatrixRepresentation k R} (h : ρ.Equivalent σ) :
    ρ.dim = σ.dim := by
  obtain ⟨x, y, hxy, hyx, -⟩ := h
  simpa using Matrix.square_of_invertible x y hxy hyx

/-- Equivalent matrix representations of the rationals have the same dimension. -/
theorem dim_eq_of_equivalent_rat :
    ∀ ρ σ : MatrixRepresentation ℚ ℚ, ρ.Equivalent σ → ρ.dim = σ.dim :=
  fun _ _ h => Equivalent.dim_eq h

/-- Matrix representations of different dimensions are not equivalent. -/
theorem not_equivalent_of_dim_ne {ρ σ : MatrixRepresentation k R} (h : ρ.dim ≠ σ.dim) :
    ¬ ρ.Equivalent σ :=
  fun he => h (Equivalent.dim_eq he)

/-- For two homomorphisms to the `n × n` matrices, equivalence of the matrix representations is
the relation `AlgHom.MatrixEquivalent`: conjugacy by an invertible `n × n` matrix. -/
theorem equivalent_iff_matrixEquivalent {n : ℕ} (h₁ h₂ : 0 < n)
    (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    (⟨n, h₁, ρ₁⟩ : MatrixRepresentation k R).Equivalent ⟨n, h₂, ρ₂⟩ ↔ ρ₁.MatrixEquivalent ρ₂ := by
  constructor
  · rintro ⟨x, y, hxy, hyx, h⟩
    exact ⟨⟨x, y, hxy, hyx⟩, h⟩
  · rintro ⟨x, h⟩
    exact ⟨x, ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k), by simp, by simp, h⟩

/-- Every matrix representation is equivalent to itself. -/
theorem Equivalent.refl (ρ : MatrixRepresentation k R) : ρ.Equivalent ρ :=
  ⟨1, 1, by simp, by simp, fun r => by simp⟩

/-- Equivalence of matrix representations is symmetric. -/
theorem Equivalent.symm {ρ σ : MatrixRepresentation k R} (h : ρ.Equivalent σ) :
    σ.Equivalent ρ := by
  obtain ⟨x, y, hxy, hyx, h⟩ := h
  refine ⟨y, x, hyx, hxy, fun r => ?_⟩
  rw [h r, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hyx, Matrix.one_mul, Matrix.mul_assoc, hyx,
    Matrix.mul_one]

/-- Equivalence of matrix representations is transitive. -/
theorem Equivalent.trans {ρ σ τ : MatrixRepresentation k R} (h : ρ.Equivalent σ)
    (h' : σ.Equivalent τ) : ρ.Equivalent τ := by
  obtain ⟨x, y, hxy, hyx, h⟩ := h
  obtain ⟨x', y', hxy', hyx', h'⟩ := h'
  refine ⟨x * x', y' * y, ?_, ?_, fun r => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc x', hxy', Matrix.one_mul, hxy]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc y, hyx, Matrix.one_mul, hyx']
  · rw [h r, h' r]
    simp only [Matrix.mul_assoc]

/-- Equivalence of matrix representations is an equivalence relation. -/
theorem equivalent_equivalence :
    Equivalence (MatrixRepresentation.Equivalent (k := k) (R := R)) :=
  ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

/-- Equivalent matrix representations vanish on the same elements. -/
theorem Equivalent.apply_eq_zero_iff {ρ σ : MatrixRepresentation k R} (h : ρ.Equivalent σ)
    (r : R) : ρ.toAlgHom r = 0 ↔ σ.toAlgHom r = 0 := by
  have key : ∀ {ρ σ : MatrixRepresentation k R}, ρ.Equivalent σ → σ.toAlgHom r = 0 →
      ρ.toAlgHom r = 0 := by
    rintro ρ σ ⟨x, y, -, -, h⟩ h0
    rw [h r, h0, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨key (Equivalent.symm h), key h⟩

/-- Equivalent matrix representations have the same kernel. -/
theorem Equivalent.ker_eq {ρ σ : MatrixRepresentation k R} (h : ρ.Equivalent σ) :
    RingHom.ker ρ.toAlgHom = RingHom.ker σ.toAlgHom := by
  ext r
  exact Equivalent.apply_eq_zero_iff h r

/-- The scalar representations of `k` of dimensions one and two are not equivalent. -/
theorem not_equivalent_scalar_one_two :
    ¬ (⟨1, one_pos, Algebra.ofId k _⟩ : MatrixRepresentation k k).Equivalent
      ⟨2, two_pos, Algebra.ofId k _⟩ :=
  not_equivalent_of_dim_ne (fun h : 1 = 2 => absurd h (by decide))

end Bundled

section Classes

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]

/-- Every element of `Algebra.Irrep k R` is the class of an irreducible matrix representation. -/
theorem Irrep.exists_mk_eq (x : Irrep k R) :
    ∃ (ρ : MatrixRepresentation k R) (hρ : ρ.toAlgHom.IsIrreducibleMatrix), Irrep.mk ρ hρ = x :=
  Quot.inductionOn x fun ρ => ⟨ρ.1, ρ.2, rfl⟩

/-- Two irreducible matrix representations have the same class exactly when they are
equivalent. -/
theorem Irrep.mk_eq_mk_iff {ρ σ : MatrixRepresentation k R}
    (hρ : ρ.toAlgHom.IsIrreducibleMatrix) (hσ : σ.toAlgHom.IsIrreducibleMatrix) :
    Irrep.mk ρ hρ = Irrep.mk σ hσ ↔ ρ.Equivalent σ := by
  have hE : Equivalence fun a b : {ρ : MatrixRepresentation k R //
      ρ.toAlgHom.IsIrreducibleMatrix} => a.1.Equivalent b.1 :=
    ⟨fun a => Equivalent.refl a.1, fun h => Equivalent.symm h, fun h h' => Equivalent.trans h h'⟩
  exact hE.quot_mk_eq_iff ⟨ρ, hρ⟩ ⟨σ, hσ⟩

/-- Two irreducible homomorphisms to the `n × n` matrices have the same class exactly when an
invertible `n × n` matrix conjugates one into the other. -/
theorem mk_eq_mk_iff_matrixEquivalent {n : ℕ} (h₁ h₂ : 0 < n)
    {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (hρ₁ : ρ₁.IsIrreducibleMatrix)
    (hρ₂ : ρ₂.IsIrreducibleMatrix) :
    Irrep.mk (⟨n, h₁, ρ₁⟩ : MatrixRepresentation k R) hρ₁ = Irrep.mk ⟨n, h₂, ρ₂⟩ hρ₂ ↔
      ρ₁.MatrixEquivalent ρ₂ :=
  (Irrep.mk_eq_mk_iff (ρ := ⟨n, h₁, ρ₁⟩) (σ := ⟨n, h₂, ρ₂⟩) hρ₁ hρ₂).trans
    (equivalent_iff_matrixEquivalent h₁ h₂ ρ₁ ρ₂)

/-- The identity representation of the rational `2 × 2` matrices and its conjugate by the
transposition of the two coordinates are different representations with the same class. -/
theorem mk_id_eq_mk_reindex_rat
    (h₁ : (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)).IsIrreducibleMatrix)
    (h₂ : (Matrix.reindexAlgEquiv ℚ ℚ (Equiv.swap (0 : Fin 2) 1) :
      Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ).IsIrreducibleMatrix) :
    Irrep.mk (⟨2, two_pos, AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)⟩ :
        MatrixRepresentation ℚ (Matrix (Fin 2) (Fin 2) ℚ)) h₁ =
      Irrep.mk ⟨2, two_pos, (Matrix.reindexAlgEquiv ℚ ℚ (Equiv.swap (0 : Fin 2) 1) :
        Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)⟩ h₂ := by
  rw [mk_eq_mk_iff_matrixEquivalent, matrixEquivalent_iff_isEquivalent]
  obtain ⟨h₁', h₂', h⟩ := IrrepSanity.exists_mk_id_eq_mk_reindex
  exact (MatrixRep.Irrep.mk_eq_mk_iff h₁' h₂').mp h

/-- The class, in `MatrixRep.Irrep`, of an irreducible matrix representation. -/
def toMatrixRepIrrep (ρ : {ρ : MatrixRepresentation k R // ρ.toAlgHom.IsIrreducibleMatrix}) :
    MatrixRep.Irrep k R :=
  MatrixRep.Irrep.mk ρ.1.toAlgHom ((isIrreducibleMatrix_iff_isIrreducible _).mp ρ.2)

/-- Two irreducible matrix representations have the same class in `MatrixRep.Irrep` exactly when
they are equivalent. -/
theorem toMatrixRepIrrep_eq_iff
    (ρ σ : {ρ : MatrixRepresentation k R // ρ.toAlgHom.IsIrreducibleMatrix}) :
    toMatrixRepIrrep ρ = toMatrixRepIrrep σ ↔ ρ.1.Equivalent σ.1 := by
  obtain ⟨⟨n, hn, f⟩, hf⟩ := ρ
  obtain ⟨⟨m, hm, g⟩, hg⟩ := σ
  constructor
  · intro h
    obtain rfl : n = m := congrArg MatrixRep.Irrep.dim h
    exact (equivalent_iff_matrixEquivalent hn hm f g).mpr ((MatrixRep.Irrep.mk_eq_mk_iff _ _).mp h)
  · intro h
    obtain rfl : n = m := Equivalent.dim_eq h
    exact (MatrixRep.Irrep.mk_eq_mk_iff _ _).mpr ((equivalent_iff_matrixEquivalent hn hm f g).mp h)

/-- The bijection between `Algebra.Irrep k R` and `MatrixRep.Irrep k R` that sends the class of an
irreducible matrix representation to the class of its homomorphism. -/
noncomputable def irrepEquiv : Irrep k R ≃ MatrixRep.Irrep k R :=
  Equiv.ofBijective
    (Quot.lift toMatrixRepIrrep fun ρ σ h => (toMatrixRepIrrep_eq_iff ρ σ).mpr h)
    ⟨fun x y => Quot.inductionOn x fun ρ => Quot.inductionOn y fun σ h =>
        Quot.sound ((toMatrixRepIrrep_eq_iff ρ σ).mp h),
      fun y => by
        obtain ⟨n, ρ, h, rfl⟩ := MatrixRep.Irrep.exists_mk_eq y
        exact ⟨Irrep.mk ⟨n, h.1, ρ⟩ ((isIrreducibleMatrix_iff_isIrreducible ρ).mpr h), rfl⟩⟩

/-- The bijection `irrepEquiv` on the class of a representation. -/
theorem irrepEquiv_mk (ρ : MatrixRepresentation k R) (hρ : ρ.toAlgHom.IsIrreducibleMatrix) :
    irrepEquiv (Irrep.mk ρ hρ) =
      MatrixRep.Irrep.mk ρ.toAlgHom ((isIrreducibleMatrix_iff_isIrreducible _).mp hρ) :=
  rfl

/-- The bijection `irrepEquiv` carries the class of a representation to a class of the same
dimension. -/
theorem dim_irrepEquiv_mk (ρ : MatrixRepresentation k R) (hρ : ρ.toAlgHom.IsIrreducibleMatrix) :
    (irrepEquiv (Irrep.mk ρ hρ)).dim = ρ.dim :=
  rfl

/-- An algebra with a single element has no class of irreducible representations. -/
theorem isEmpty_irrep_of_subsingleton [Subsingleton R] : IsEmpty (Irrep k R) :=
  ⟨fun x => Quot.inductionOn x fun ρ => (isEmpty_of_subsingleton (k := k) (R := R)).false ρ.1⟩

/-- The algebra of `n × n` matrices has at most one class of irreducible representations. -/
theorem subsingleton_irrep_matrix {n : ℕ} : Subsingleton (Irrep k (Matrix (Fin n) (Fin n) k)) :=
  ⟨fun _ _ => irrepEquiv.injective (IrrepSanity.subsingleton_matrix.elim _ _)⟩

/-- The algebra of `n × n` matrices, `n > 0`, has a class of irreducible representations: that of
the identity. -/
theorem nonempty_irrep_matrix {n : ℕ} (hn : 0 < n) :
    Nonempty (Irrep k (Matrix (Fin n) (Fin n) k)) :=
  ⟨Irrep.mk ⟨n, hn, AlgHom.id k _⟩
    (isIrreducibleMatrix_of_surjective hn _ Function.surjective_id)⟩

/-- Every irreducible matrix representation of the algebra of `n × n` matrices has dimension
`n`. -/
theorem dim_eq_of_isIrreducibleMatrix_matrix {n : ℕ}
    (ρ : MatrixRepresentation k (Matrix (Fin n) (Fin n) k)) (hρ : ρ.toAlgHom.IsIrreducibleMatrix) :
    ρ.dim = n :=
  IrrepSanity.dim_eq_of_matrix (irrepEquiv (Irrep.mk ρ hρ))

/-- The algebra `k × k` has two different classes of irreducible representations. -/
theorem exists_ne_irrep_prod : ∃ x y : Irrep k (k × k), x ≠ y := by
  obtain ⟨x, y, hxy⟩ := IrrepSanity.exists_ne_prod (k := k)
  exact ⟨irrepEquiv.symm x, irrepEquiv.symm y, fun h => hxy (irrepEquiv.symm.injective h)⟩

/-- A prime algebra of finite dimension over an algebraically closed field has exactly one class
of irreducible representations (Wedderburn). -/
theorem exists_forall_eq_of_prime_of_finiteDimensional [IsAlgClosed k] [FiniteDimensional k R]
    [Nontrivial R] (hR : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) :
    ∃ x : Irrep k R, ∀ y : Irrep k R, y = x := by
  obtain ⟨x, hx, -⟩ := IrrepSanity.existsUnique_of_isPrimeRing_of_finiteDimensional
    (k := k) (R := R) ⟨inferInstance, hR⟩
  exact ⟨irrepEquiv.symm x, fun y => irrepEquiv.injective (by rw [hx (irrepEquiv y)]; simp)⟩

/-- Over an algebraically closed field every irreducible matrix representation of a commutative
algebra has dimension one. -/
theorem dim_eq_one_of_comm [IsAlgClosed k] {S : Type*} [CommRing S] [Algebra k S]
    (ρ : MatrixRepresentation k S) (hρ : ρ.toAlgHom.IsIrreducibleMatrix) : ρ.dim = 1 :=
  IrrepSanity.dim_eq_one_of_comm (irrepEquiv (Irrep.mk ρ hρ))

/-- Over the real numbers, which are not algebraically closed, the complex numbers have an
irreducible matrix representation of dimension two. -/
theorem exists_dim_eq_two_real_complex :
    ∃ ρ : MatrixRepresentation ℝ ℂ, ρ.toAlgHom.IsIrreducibleMatrix ∧ ρ.dim = 2 := by
  obtain ⟨x, hx⟩ := IrrepSanity.exists_dim_eq_two_complex
  obtain ⟨ρ, hρ, h⟩ := Irrep.exists_mk_eq (irrepEquiv.symm x)
  refine ⟨ρ, hρ, ?_⟩
  rw [← dim_irrepEquiv_mk ρ hρ, h, Equiv.apply_symm_apply, hx]

/-- Over an algebraically closed field, two irreducible matrix representations have the same
class exactly when they have the same kernel. -/
theorem mk_eq_mk_iff_ker_eq [IsAlgClosed k] (ρ σ : MatrixRepresentation k R)
    (hρ : ρ.toAlgHom.IsIrreducibleMatrix) (hσ : σ.toAlgHom.IsIrreducibleMatrix) :
    Irrep.mk ρ hρ = Irrep.mk σ hσ ↔
      RingHom.ker (ρ.toAlgHom : R →+* Matrix (Fin ρ.dim) (Fin ρ.dim) k) =
        RingHom.ker (σ.toAlgHom : R →+* Matrix (Fin σ.dim) (Fin σ.dim) k) := by
  rw [← irrepEquiv.injective.eq_iff, irrepEquiv_mk, irrepEquiv_mk]
  exact IrrepSanity.mk_eq_mk_iff_ker_eq _ _

/-- The kernel is an invariant of the class of an irreducible matrix representation of
`ℚ × ℚ`. -/
theorem ker_eq_of_mk_eq_mk_rat :
    ∀ (ρ σ : MatrixRepresentation ℚ (ℚ × ℚ)) (hρ : ρ.toAlgHom.IsIrreducibleMatrix)
      (hσ : σ.toAlgHom.IsIrreducibleMatrix),
      Irrep.mk ρ hρ = Irrep.mk σ hσ → RingHom.ker ρ.toAlgHom = RingHom.ker σ.toAlgHom :=
  fun ρ σ hρ hσ h => Equivalent.ker_eq ((Irrep.mk_eq_mk_iff (ρ := ρ) (σ := σ) hρ hσ).mp h)

end Classes

section CentralCharacter

variable {k : Type*} [Field k] [IsAlgClosed k] {R : Type*} [Ring R] [Algebra k R]

/-- The defining equation of the central character: a central element `z` acts in `ρ` as the
scalar matrix of the value of the central character at `z`. -/
theorem apply_eq_centralCharacter_smul_one {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hρ : ρ.IsIrreducibleMatrix) (z : Subalgebra.center k R) :
    ρ z = ρ.centralCharacter hρ z • (1 : Matrix (Fin n) (Fin n) k) :=
  Classical.choose_spec hρ.exists_algHom_center z

/-- The central character is the only algebra homomorphism from the centre to the field that
satisfies the defining equation: the choice in its definition is unique. -/
theorem centralCharacter_eq_iff {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hρ : ρ.IsIrreducibleMatrix) (χ : Subalgebra.center k R →ₐ[k] k) :
    ρ.centralCharacter hρ = χ ↔
      ∀ z : Subalgebra.center k R, ρ z = χ z • (1 : Matrix (Fin n) (Fin n) k) := by
  constructor
  · rintro rfl
    exact apply_eq_centralCharacter_smul_one ρ hρ
  · intro h
    have hn : 0 < n := ((AlgHom.isIrreducibleMatrix_iff ρ).mp hρ).1
    ext z
    have h1 := apply_eq_centralCharacter_smul_one ρ hρ z
    rw [h z] at h1
    simpa using (congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩).symm

/-- The value of the central character at a central element `z` is every diagonal entry of the
matrix `ρ z`. -/
theorem centralCharacter_apply {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hρ : ρ.IsIrreducibleMatrix) (z : Subalgebra.center k R) (i : Fin n) :
    ρ.centralCharacter hρ z = ρ z i i := by
  rw [apply_eq_centralCharacter_smul_one ρ hρ z]
  simp

/-- A central element is in the kernel of an irreducible representation exactly when the central
character vanishes on it. -/
theorem apply_eq_zero_iff_centralCharacter_eq_zero {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (hρ : ρ.IsIrreducibleMatrix)
    (z : Subalgebra.center k R) : ρ z = 0 ↔ ρ.centralCharacter hρ z = 0 := by
  have hn : 0 < n := ((AlgHom.isIrreducibleMatrix_iff ρ).mp hρ).1
  constructor
  · intro h
    rw [centralCharacter_apply ρ hρ z ⟨0, hn⟩, h]
    rfl
  · intro h
    rw [apply_eq_centralCharacter_smul_one ρ hρ z, h, zero_smul]

/-- The central character of `ρ` is a central character of `ρ` in the sense of
`MatrixRep.HasCentralCharacter`. -/
theorem hasCentralCharacter_centralCharacter {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hρ : ρ.IsIrreducibleMatrix) : MatrixRep.HasCentralCharacter ρ (ρ.centralCharacter hρ) :=
  apply_eq_centralCharacter_smul_one ρ hρ

/-- The central character of `ρ` is the value of `MatrixRep.Irrep.centralCharacter` at the class
of `ρ`. -/
theorem centralCharacter_mk_eq {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hρ : ρ.IsIrreducibleMatrix) :
    (MatrixRep.Irrep.mk ρ ((isIrreducibleMatrix_iff_isIrreducible ρ).mp hρ)).centralCharacter =
      ρ.centralCharacter hρ :=
  (MatrixRep.Irrep.centralCharacter_mk_eq_iff ρ _ _).mpr (hasCentralCharacter_centralCharacter ρ hρ)

/-- Equivalent irreducible representations have the same central character. -/
theorem centralCharacter_eq_of_matrixEquivalent {n : ℕ}
    {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (h : ρ₁.MatrixEquivalent ρ₂)
    (h₁ : ρ₁.IsIrreducibleMatrix) (h₂ : ρ₂.IsIrreducibleMatrix) :
    ρ₁.centralCharacter h₁ = ρ₂.centralCharacter h₂ := by
  rw [centralCharacter_eq_iff]
  intro z
  obtain ⟨x, hx⟩ := h
  rw [hx, apply_eq_centralCharacter_smul_one ρ₂ h₂ z]
  simp

/-- Equivalent irreducible matrix representations have the same central character. -/
theorem centralCharacter_eq_of_equivalent {ρ σ : MatrixRepresentation k R} (h : ρ.Equivalent σ)
    (hρ : ρ.toAlgHom.IsIrreducibleMatrix) (hσ : σ.toAlgHom.IsIrreducibleMatrix) :
    ρ.toAlgHom.centralCharacter hρ = σ.toAlgHom.centralCharacter hσ := by
  rw [centralCharacter_eq_iff]
  intro z
  obtain ⟨x, y, hxy, -, h⟩ := h
  rw [h, apply_eq_centralCharacter_smul_one σ.toAlgHom hσ z, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hxy]

/-- For the identity representation of the algebra of `n × n` matrices, the central character
sends a central matrix, which is scalar, to its diagonal entry. -/
theorem centralCharacter_id_apply {n : ℕ}
    (h : (AlgHom.id k (Matrix (Fin n) (Fin n) k)).IsIrreducibleMatrix)
    (z : Subalgebra.center k (Matrix (Fin n) (Fin n) k)) (i : Fin n) :
    (AlgHom.id k (Matrix (Fin n) (Fin n) k)).centralCharacter h z =
      (z : Matrix (Fin n) (Fin n) k) i i :=
  centralCharacter_apply _ h z i

/-- The central character of the first projection of `k × k` is the first coordinate. -/
theorem centralCharacter_fst_apply
    (h : ((Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp (AlgHom.fst k k k)).IsIrreducibleMatrix)
    (z : Subalgebra.center k (k × k)) :
    ((Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp (AlgHom.fst k k k)).centralCharacter h z =
      (z : k × k).1 := by
  rw [centralCharacter_apply _ h z 0]
  simp [Algebra.ofId_apply, Matrix.algebraMap_matrix_apply]

/-- The central character of the second projection of `k × k` is the second coordinate. -/
theorem centralCharacter_snd_apply
    (h : ((Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp (AlgHom.snd k k k)).IsIrreducibleMatrix)
    (z : Subalgebra.center k (k × k)) :
    ((Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp (AlgHom.snd k k k)).centralCharacter h z =
      (z : k × k).2 := by
  rw [centralCharacter_apply _ h z 0]
  simp [Algebra.ofId_apply, Matrix.algebraMap_matrix_apply]

/-- The central character of the evaluation of polynomials at `c`, a representation of dimension
one of the polynomial algebra, sends the indeterminate to `c`. -/
theorem centralCharacter_aeval_X (c : k)
    (h : ((Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp
      (Polynomial.aeval c : Polynomial k →ₐ[k] k)).IsIrreducibleMatrix) :
    ((Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp
      (Polynomial.aeval c : Polynomial k →ₐ[k] k)).centralCharacter h
        ⟨Polynomial.X, Subalgebra.mem_center_iff.mpr fun b => mul_comm b _⟩ = c := by
  rw [centralCharacter_apply _ h _ 0]
  simp [Algebra.ofId_apply, Matrix.algebraMap_matrix_apply]

/-- The two projections of `ℂ × ℂ` have different central characters. -/
theorem centralCharacter_fst_ne_snd_complex
    (h₁ : ((Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp
      (AlgHom.fst ℂ ℂ ℂ)).IsIrreducibleMatrix)
    (h₂ : ((Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp
      (AlgHom.snd ℂ ℂ ℂ)).IsIrreducibleMatrix) :
    ((Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp (AlgHom.fst ℂ ℂ ℂ)).centralCharacter h₁ ≠
      ((Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp (AlgHom.snd ℂ ℂ ℂ)).centralCharacter h₂ := by
  intro h
  have hz : ((1, 0) : ℂ × ℂ) ∈ Subalgebra.center ℂ (ℂ × ℂ) :=
    Subalgebra.mem_center_iff.mpr fun b => mul_comm b _
  have h' := DFunLike.congr_fun h ⟨(1, 0), hz⟩
  rw [centralCharacter_fst_apply, centralCharacter_snd_apply] at h'
  exact one_ne_zero h'

end CentralCharacter

section CentralCharacterMap

variable {k : Type*} [Field k] [IsAlgClosed k] {R : Type*} [Ring R] [Algebra k R]

/-- The central character map sends the class of an irreducible matrix representation to the
central character of that representation, whichever representation of the class is taken. -/
theorem centralCharacterMap_mk (ρ : MatrixRepresentation k R)
    (hρ : ρ.toAlgHom.IsIrreducibleMatrix) :
    centralCharacterMap k R (Irrep.mk ρ hρ) = ρ.toAlgHom.centralCharacter hρ := by
  unfold centralCharacterMap
  generalize_proofs h
  obtain ⟨σ, hσ, e, hχ⟩ := Classical.choose_spec h
  rw [← hχ]
  exact centralCharacter_eq_of_equivalent ((Irrep.mk_eq_mk_iff (ρ := σ) (σ := ρ) hσ hρ).mp e) hσ hρ

/-- Under the bijection `irrepEquiv`, the central character map is
`MatrixRep.Irrep.centralCharacter`. -/
theorem centralCharacter_irrepEquiv (x : Irrep k R) :
    (irrepEquiv x).centralCharacter = centralCharacterMap k R x := by
  obtain ⟨ρ, hρ, rfl⟩ := Irrep.exists_mk_eq x
  rw [irrepEquiv_mk, centralCharacterMap_mk]
  exact centralCharacter_mk_eq ρ.toAlgHom hρ

/-- The central character map is the composite of the bijection `irrepEquiv` and
`MatrixRep.Irrep.centralCharacter`. -/
theorem centralCharacterMap_eq_comp :
    centralCharacterMap k R = MatrixRep.Irrep.centralCharacter ∘ irrepEquiv :=
  funext fun x => (centralCharacter_irrepEquiv x).symm

/-- In every representation of a class, a central element acts as the scalar matrix of the value
at it of the image of the class under the central character map. -/
theorem apply_eq_centralCharacterMap_smul_one (ρ : MatrixRepresentation k R)
    (hρ : ρ.toAlgHom.IsIrreducibleMatrix) (z : Subalgebra.center k R) :
    ρ.toAlgHom z = centralCharacterMap k R (Irrep.mk ρ hρ) z •
      (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) k) := by
  rw [centralCharacterMap_mk]
  exact apply_eq_centralCharacter_smul_one ρ.toAlgHom hρ z

/-- For a commutative algebra the central character map is a bijection. -/
theorem centralCharacterMap_bijective_of_comm {S : Type*} [CommRing S] [Algebra k S] :
    Function.Bijective (centralCharacterMap k S) := by
  rw [centralCharacterMap_eq_comp]
  exact ⟨CentralCharacterSanity.centralCharacter_injective_of_comm.comp irrepEquiv.injective,
    CentralCharacterSanity.centralCharacter_surjective_of_comm.comp irrepEquiv.surjective⟩

/-- If finitely many elements span `R` as a module over its centre, the central character map is
surjective. -/
theorem centralCharacterMap_surjective_of_span_eq_top {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤) :
    Function.Surjective (centralCharacterMap k R) := by
  rw [centralCharacterMap_eq_comp]
  exact (CentralCharacterSanity.centralCharacter_surjective_of_span_eq_top x hx).comp
    irrepEquiv.surjective

/-- If `r` elements span `R` as a module over its centre, every fibre of the central character
map has at most `r` elements. -/
theorem encard_centralCharacterMap_preimage_le {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤)
    (τ : Subalgebra.center k R →ₐ[k] k) :
    (centralCharacterMap k R ⁻¹' {τ}).encard ≤ r := by
  have h := CentralCharacterSanity.encard_centralCharacter_preimage_le x hx τ
  rw [centralCharacterMap_eq_comp, Set.preimage_comp]
  exact (Set.encard_preimage_of_injective_subset_range irrepEquiv.injective
    (by rw [irrepEquiv.range_eq_univ]; exact Set.subset_univ _)).le.trans h

/-- The central character map is not injective in general: the algebra of upper triangular
`2 × 2` matrices has two classes with the same image. -/
theorem exists_ne_centralCharacterMap_eq_upperTriangular :
    ∃ x y : Irrep k (MatrixRepSanity.upperTriangular k),
      x ≠ y ∧ centralCharacterMap k _ x = centralCharacterMap k _ y := by
  obtain ⟨x, y, hxy, h⟩ := CentralCharacterSanity.exists_ne_centralCharacter_eq_upperTriangular k
  refine ⟨irrepEquiv.symm x, irrepEquiv.symm y, fun e => hxy (irrepEquiv.symm.injective e), ?_⟩
  rw [← centralCharacter_irrepEquiv, ← centralCharacter_irrepEquiv, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, h]

/-- The central character map is not surjective in general: the product of `k` with the algebra
of all endomorphisms of a vector space of countably infinite dimension has a class of
irreducible representations, and a character of its centre that is the image of none. -/
theorem exists_forall_centralCharacterMap_ne_prod_end :
    Nonempty (Irrep k (k × Module.End k (ℕ →₀ k))) ∧
      ∃ τ, ∀ x : Irrep k (k × Module.End k (ℕ →₀ k)), centralCharacterMap k _ x ≠ τ := by
  obtain ⟨⟨x⟩, τ, hτ⟩ := CentralCharacterSanity.exists_forall_centralCharacter_ne_prod_end k
  exact ⟨⟨irrepEquiv.symm x⟩, τ, fun y => by
    rw [← centralCharacter_irrepEquiv]
    exact hτ _⟩

/-- The central character map of `ℂ × ℂ` is not constant. -/
theorem exists_centralCharacterMap_ne_complex :
    ∃ x y : Irrep ℂ (ℂ × ℂ), centralCharacterMap ℂ (ℂ × ℂ) x ≠ centralCharacterMap ℂ (ℂ × ℂ) y := by
  obtain ⟨x, y, h⟩ := CentralCharacterSanity.exists_centralCharacter_ne_complex
  refine ⟨irrepEquiv.symm x, irrepEquiv.symm y, ?_⟩
  rw [← centralCharacter_irrepEquiv, ← centralCharacter_irrepEquiv, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact h

end CentralCharacterMap

section MaximalSpectrum

variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- The ideal of the point `toMaximalSpectrum k f` is the kernel of `f`. -/
theorem mem_toMaximalSpectrum_asIdeal (f : A →ₐ[k] k) (a : A) :
    a ∈ (AlgHom.toMaximalSpectrum k f).asIdeal ↔ f a = 0 :=
  Iff.rfl

/-- `AlgHom.toMaximalSpectrum` is the map `AlgHom.kerMaximal`, along which
`AlgHom.zariskiTopology` is pulled back. -/
theorem toMaximalSpectrum_eq_kerMaximal :
    (AlgHom.toMaximalSpectrum k : (A →ₐ[k] k) → MaximalSpectrum A) = AlgHom.kerMaximal k A :=
  rfl

/-- An algebra homomorphism to the field is determined by its kernel. -/
theorem toMaximalSpectrum_injective :
    Function.Injective (AlgHom.toMaximalSpectrum k : (A →ₐ[k] k) → MaximalSpectrum A) := by
  intro f g h
  have hker : ∀ a : A, f a = 0 ↔ g a = 0 := fun a => by
    rw [← mem_toMaximalSpectrum_asIdeal k f a, h, mem_toMaximalSpectrum_asIdeal]
  ext a
  have h0 : g (a - algebraMap k A (f a)) = 0 := (hker _).mp (by simp)
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
  exact h0.symm

/-- The point of evaluation at `1` on `ℚ[X]` contains `X - 1` and does not contain `X`. -/
theorem toMaximalSpectrum_aeval_one :
    (Polynomial.X - 1 : Polynomial ℚ) ∈
        (AlgHom.toMaximalSpectrum ℚ (Polynomial.aeval (1 : ℚ))).asIdeal ∧
      (Polynomial.X : Polynomial ℚ) ∉
        (AlgHom.toMaximalSpectrum ℚ (Polynomial.aeval (1 : ℚ))).asIdeal := by
  rw [mem_toMaximalSpectrum_asIdeal, mem_toMaximalSpectrum_asIdeal]
  simp

/-- The points of evaluation at `0` and at `1` on `ℚ[X]` are different. -/
theorem toMaximalSpectrum_aeval_zero_ne_aeval_one_rat :
    AlgHom.toMaximalSpectrum ℚ (Polynomial.aeval (0 : ℚ) : Polynomial ℚ →ₐ[ℚ] ℚ) ≠
      AlgHom.toMaximalSpectrum ℚ (Polynomial.aeval (1 : ℚ)) := by
  intro h
  have hX := DFunLike.congr_fun (toMaximalSpectrum_injective ℚ h) Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.aeval_X] at hX
  exact zero_ne_one hX

/-- The Zariski topology on the set of algebra homomorphisms to the field is induced from that of
the maximal spectrum by `AlgHom.toMaximalSpectrum`. -/
theorem zariskiTopology_eq_induced :
    AlgHom.zariskiTopology k A =
      TopologicalSpace.induced (AlgHom.toMaximalSpectrum k) MaximalSpectrum.zariskiTopology :=
  rfl

end MaximalSpectrum

end MatrixRepresentationSanity
