/-
Tests for the central character map on classes of irreducible matrix representations.
-/
import Canon.RepresentationTheory.CentralCharacter
import Canon.RepresentationTheory.MatrixRep.Sanity
import Canon.Lemmas.MatrixRep.Assembly
import Canon.Lemmas.MatrixRep.Kernel
import Canon.Lemmas.MatrixRep.Simple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for `MatrixRep.Irrep.centralCharacter`

* The central character of the class of `ρ` is the unique algebra homomorphism `τ` from the centre
  with `ρ z = τ z • 1` for all central `z`; its value at `z` is every diagonal entry of `ρ z`.
* The value chosen in the definition is unique.
* For a commutative algebra the central character map is a bijection onto the set of algebra
  homomorphisms to `k`, and the representations are given by their central characters.
* The classes with central character `τ` are the classes of the quotient by the ideal generated
  by the kernel of `τ` (Proposition 2.2).
* The two projections of `ℂ × ℂ` have different central characters.
* The central character map is not injective for the upper triangular `2 × 2` matrices, and not
  surjective for the product of `k` with the endomorphism algebra of a vector space of countably
  infinite dimension.
-/

namespace CentralCharacterSanity

open MatrixRep

section General

variable {k : Type*} {R : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]

/-- In a representation of a class, every central element acts as the scalar matrix given by the
central character of the class. -/
theorem hasCentralCharacter_centralCharacter_mk {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : IsIrreducible ρ) : HasCentralCharacter ρ (Irrep.mk ρ h).centralCharacter :=
  Irrep.hasCentralCharacter_centralCharacter_mk ρ h

/-- The class of `ρ` has central character `τ` exactly when `ρ z = τ z • 1` for all central
`z`. -/
theorem centralCharacter_mk_eq_iff {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : IsIrreducible ρ) (τ : Subalgebra.center k R →ₐ[k] k) :
    (Irrep.mk ρ h).centralCharacter = τ ↔ HasCentralCharacter ρ τ :=
  Irrep.centralCharacter_mk_eq_iff ρ h τ

/-- The central character of a class is the only algebra homomorphism that is a central character
of all representations of the class: the choice made in the definition is unique. -/
theorem centralCharacter_eq_iff (x : Irrep k R) (τ : Subalgebra.center k R →ₐ[k] k) :
    x.centralCharacter = τ ↔
      ∀ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
        Irrep.mk ρ h = x → HasCentralCharacter ρ τ := by
  constructor
  · rintro rfl n ρ h rfl
    exact Irrep.hasCentralCharacter_centralCharacter_mk ρ h
  · intro hτ
    obtain ⟨n, ρ, h, rfl⟩ := Irrep.exists_mk_eq x
    exact (Irrep.centralCharacter_mk_eq_iff ρ h τ).mpr (hτ n ρ h rfl)

/-- It is enough that one representation of the class has central character `τ`. -/
theorem centralCharacter_eq_iff_exists (x : Irrep k R) (τ : Subalgebra.center k R →ₐ[k] k) :
    x.centralCharacter = τ ↔
      ∃ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
        Irrep.mk ρ h = x ∧ HasCentralCharacter ρ τ := by
  constructor
  · rintro rfl
    obtain ⟨n, ρ, h, rfl⟩ := Irrep.exists_mk_eq x
    exact ⟨n, ρ, h, rfl, Irrep.hasCentralCharacter_centralCharacter_mk ρ h⟩
  · rintro ⟨n, ρ, h, rfl, hτ⟩
    exact (Irrep.centralCharacter_mk_eq_iff ρ h τ).mpr hτ

/-- The value of the central character at a central element `z` is each diagonal entry of the
matrix `ρ z`, for every representation `ρ` of the class. -/
theorem centralCharacter_mk_apply {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : IsIrreducible ρ) (z : Subalgebra.center k R) (i : Fin n) :
    (Irrep.mk ρ h).centralCharacter z = ρ (z : R) i i := by
  rw [Irrep.hasCentralCharacter_centralCharacter_mk ρ h z]
  simp

/-- The matrix of a central element `z` in a representation of a class is diagonal, with all its
diagonal entries equal to the value of the central character at `z`. -/
theorem map_eq_diagonal_centralCharacter {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : IsIrreducible ρ) (z : Subalgebra.center k R) :
    ρ (z : R) = Matrix.diagonal fun _ => (Irrep.mk ρ h).centralCharacter z := by
  rw [Irrep.hasCentralCharacter_centralCharacter_mk ρ h z, Matrix.smul_one_eq_diagonal]

/-- Equivalent representations have the same central character: the map is defined on
classes. -/
theorem centralCharacter_mk_eq_of_isEquivalent {n : ℕ}
    {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂)
    (h : IsEquivalent ρ₁ ρ₂) :
    (Irrep.mk ρ₁ h₁).centralCharacter = (Irrep.mk ρ₂ h₂).centralCharacter :=
  congrArg Irrep.centralCharacter ((Irrep.mk_eq_mk_iff h₁ h₂).mpr h)

/-- A central element that is killed by the central character acts as zero. -/
theorem map_eq_zero_of_centralCharacter_eq_zero {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : IsIrreducible ρ) (z : Subalgebra.center k R)
    (hz : (Irrep.mk ρ h).centralCharacter z = 0) : ρ (z : R) = 0 := by
  rw [Irrep.hasCentralCharacter_centralCharacter_mk ρ h z, hz, zero_smul]

end General

section Commutative

variable {k : Type*} [Field k] [IsAlgClosed k] {R : Type*} [CommRing R] [Algebra k R]

/-- In an irreducible representation of a commutative algebra every element `a` acts as the
scalar given by the central character at `a`. -/
theorem map_eq_centralCharacter_smul_one {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : IsIrreducible ρ) (a : R) :
    ρ a = (Irrep.mk ρ h).centralCharacter ⟨a, Subalgebra.mem_center_iff.mpr fun b => mul_comm b a⟩ •
      (1 : Matrix (Fin n) (Fin n) k) :=
  Irrep.hasCentralCharacter_centralCharacter_mk ρ h
    ⟨a, Subalgebra.mem_center_iff.mpr fun b => mul_comm b a⟩

/-- For a commutative algebra the central character map is injective. -/
theorem centralCharacter_injective_of_comm :
    Function.Injective (Irrep.centralCharacter (k := k) (R := R)) := by
  intro x y hxy
  obtain ⟨n, ρ, h, rfl⟩ := Irrep.exists_mk_eq x
  obtain ⟨m, σ, h', rfl⟩ := Irrep.exists_mk_eq y
  have hn : n = 1 :=
    h.eq_one_of_forall_commute (fun a b => by rw [← map_mul, ← map_mul, mul_comm])
  have hm : m = 1 :=
    h'.eq_one_of_forall_commute (fun a b => by rw [← map_mul, ← map_mul, mul_comm])
  subst hn hm
  have : ρ = σ := by
    apply AlgHom.ext
    intro a
    rw [map_eq_centralCharacter_smul_one ρ h a, map_eq_centralCharacter_smul_one σ h' a, hxy]
  subst this
  rfl

/-- For a commutative algebra the central character map is surjective: every algebra
homomorphism to `k` is the central character of a representation of dimension one. -/
theorem centralCharacter_surjective_of_comm :
    Function.Surjective (Irrep.centralCharacter (k := k) (R := R)) := by
  intro τ
  let ι : R →ₐ[k] Subalgebra.center k R :=
    { toFun := fun a => ⟨a, Subalgebra.mem_center_iff.mpr fun b => mul_comm b a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let ρ : R →ₐ[k] Matrix (Fin 1) (Fin 1) k :=
    (Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp (τ.comp ι)
  refine ⟨Irrep.mk ρ (isIrreducible_of_dim_one ρ), ?_⟩
  rw [Irrep.centralCharacter_mk_eq_iff]
  intro z
  show algebraMap k (Matrix (Fin 1) (Fin 1) k) (τ (ι (z : R))) = _
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

end Commutative

section Fibres

variable {k : Type*} {R : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]

/-- The class of `ρ` has central character `τ` exactly when `ρ` vanishes on the kernel of `τ`:
the fibre of the central character map over `τ` consists of the representations that factor
through the quotient by the ideal generated by the kernel of `τ`. -/
theorem centralCharacter_mk_eq_iff_forall_map_eq_zero {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ)
    (τ : Subalgebra.center k R →ₐ[k] k) :
    (Irrep.mk ρ h).centralCharacter = τ ↔
      ∀ z : Subalgebra.center k R, τ z = 0 → ρ (z : R) = 0 := by
  rw [Irrep.centralCharacter_mk_eq_iff]
  constructor
  · intro hτ z hz
    rw [hτ z, hz, zero_smul]
  · intro hker z
    have hz := hker (z - algebraMap k (Subalgebra.center k R) (τ z)) (by simp)
    have hcoe : ((z - algebraMap k (Subalgebra.center k R) (τ z) : Subalgebra.center k R) : R) =
        (z : R) - algebraMap k R (τ z) := rfl
    rw [hcoe, map_sub, AlgHom.commutes, sub_eq_zero] at hz
    rw [hz, Algebra.algebraMap_eq_smul_one]

/-- A representation whose class has central character `τ` vanishes on all multiples of the
elements of the kernel of `τ`. -/
theorem map_mul_eq_zero_of_centralCharacter_eq_zero {n : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ) (z : Subalgebra.center k R)
    (hz : (Irrep.mk ρ h).centralCharacter z = 0) (a : R) : ρ ((z : R) * a) = 0 := by
  rw [map_mul, map_eq_zero_of_centralCharacter_eq_zero ρ h z hz, zero_mul]

/-- If finitely many elements span `R` as a module over its centre, the central character map is
surjective. -/
theorem centralCharacter_surjective_of_span_eq_top {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤) :
    Function.Surjective (Irrep.centralCharacter (k := k) (R := R)) :=
  Irrep.centralCharacter_surjective x hx

/-- If `r` elements span `R` as a module over its centre, every fibre of the central character
map has at most `r` elements. -/
theorem encard_centralCharacter_preimage_le {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤)
    (τ : Subalgebra.center k R →ₐ[k] k) :
    (Irrep.centralCharacter (k := k) (R := R) ⁻¹' {τ}).encard ≤ r :=
  Irrep.encard_centralCharacter_preimage_le x hx τ

/-- Proposition 2.2: let `τ` be an algebra homomorphism from the centre to `k`, with kernel `m`.
Composition with the projection of `R` onto its quotient by the ideal `mR` is a bijection from the
classes of irreducible representations of the quotient onto the classes of `R` with central
character `τ`. -/
theorem exists_injective_range_eq_centralCharacter_preimage
    (τ : Subalgebra.center k R →ₐ[k] k) :
    ∃ f : Irrep k (R ⧸ (RingHom.ker τ).map (Subalgebra.center k R).val) → Irrep k R,
      Function.Injective f ∧
      (∀ (n : ℕ)
          (ρ : R ⧸ (RingHom.ker τ).map (Subalgebra.center k R).val →ₐ[k]
            Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
        ∃ h' : IsIrreducible (ρ.comp (Ideal.Quotient.mkₐ k _)),
          f (Irrep.mk ρ h) = Irrep.mk (ρ.comp (Ideal.Quotient.mkₐ k _)) h') ∧
      Set.range f = Irrep.centralCharacter ⁻¹' {τ} :=
  ⟨Irrep.ofQuotient _, Irrep.ofQuotient_injective _,
    fun _ ρ h => ⟨_, Irrep.ofQuotient_mk _ ρ h⟩, Irrep.range_ofQuotient_map_ker τ⟩

end Fibres

section UpperTriangular

variable (k : Type*) [Field k] [IsAlgClosed k]

/-- The central character map is not injective in general: the algebra of upper triangular
`2 × 2` matrices has two different classes of irreducible representations, those of its two
diagonal entries, with the same central character. -/
theorem exists_ne_centralCharacter_eq_upperTriangular :
    ∃ x y : Irrep k (MatrixRepSanity.upperTriangular k),
      x ≠ y ∧ x.centralCharacter = y.centralCharacter := by
  obtain ⟨h₀, h₁, hne, τ, hτ₀, hτ₁⟩ := MatrixRepSanity.exists_hasCentralCharacter_diagonalEntry k
  refine ⟨Irrep.mk _ h₀, Irrep.mk _ h₁, fun hxy => hne ((Irrep.mk_eq_mk_iff h₀ h₁).mp hxy), ?_⟩
  rw [(Irrep.centralCharacter_mk_eq_iff _ h₀ τ).mpr hτ₀,
    (Irrep.centralCharacter_mk_eq_iff _ h₁ τ).mpr hτ₁]

end UpperTriangular

section Matrix

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- For the algebra of `n × n` matrices, the central character of the class of irreducible
representations sends a central matrix, which is scalar, to its diagonal entry. -/
theorem centralCharacter_matrix_apply {n : ℕ} (x : Irrep k (Matrix (Fin n) (Fin n) k))
    (z : Subalgebra.center k (Matrix (Fin n) (Fin n) k)) (i : Fin n) :
    x.centralCharacter z = (z : Matrix (Fin n) (Fin n) k) i i := by
  rw [Irrep.eq_mk_id_of_matrix (Fin.pos i) x]
  exact centralCharacter_mk_apply _ _ z i

end Matrix

section Closed

/-- The two projections of `ℂ × ℂ` give classes with different central characters: the central
character map is not constant. -/
theorem exists_centralCharacter_ne_complex :
    ∃ x y : Irrep ℂ (ℂ × ℂ), x.centralCharacter ≠ y.centralCharacter := by
  refine ⟨Irrep.mk _ (isIrreducible_of_dim_one
      ((Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp (AlgHom.fst ℂ ℂ ℂ))),
    Irrep.mk _ (isIrreducible_of_dim_one
      ((Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp (AlgHom.snd ℂ ℂ ℂ))), fun h => ?_⟩
  have h1 := DFunLike.congr_fun
    ((isEquivalent_iff_eq_of_dim_one _ _).mp
      ((Irrep.mk_eq_mk_iff _ _).mp (centralCharacter_injective_of_comm h))) (1, 0)
  simp [Algebra.ofId_apply] at h1

/-- The central character map need not be surjective: the product of `k` with the algebra of all
linear endomorphisms of a vector space of countably infinite dimension has classes of irreducible
representations, and an algebra homomorphism from its centre to the field that is the central
character of none of them. -/
theorem exists_forall_centralCharacter_ne_prod_end (k : Type*) [Field k] [IsAlgClosed k] :
    Nonempty (Irrep k (k × Module.End k (ℕ →₀ k))) ∧
      ∃ τ, ∀ x : Irrep k (k × Module.End k (ℕ →₀ k)), x.centralCharacter ≠ τ :=
  ⟨⟨Irrep.mk ((Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp (AlgHom.fst k k _))
    (isIrreducible_of_dim_one _)⟩, Irrep.exists_forall_centralCharacter_ne_prod_end_finsupp k⟩

end Closed

end CentralCharacterSanity
