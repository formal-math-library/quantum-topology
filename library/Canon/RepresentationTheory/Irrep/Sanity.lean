/-
Tests for the set of classes of irreducible matrix representations and their dimension.
-/
import Canon.RepresentationTheory.Irrep
import Canon.RepresentationTheory.CentralCharacter
import Canon.RingTheory.RankOverCenter
import Canon.Lemmas.MatrixRep.Simple
import Canon.Lemmas.MatrixRep.Kernel
import Canon.Lemmas.Unicity.DimBound
import Canon.Lemmas.Unicity.Existence
import Canon.Lemmas.RingTheory.RankOverCenter
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for `MatrixRep.Irrep` and `MatrixRep.Irrep.dim`

* Every class has a representative; two irreducible representations give the same class exactly
  when they are equivalent, and exactly when the modules that they describe are isomorphic; a
  class determines its dimension, which is positive.
* Values: `Irrep k k` is a single class of dimension one; a matrix algebra `Matrix (Fin n) (Fin n) k`
  has exactly one class, of dimension `n`; over an algebraically closed field every class of a
  commutative algebra has dimension one; `k × k` has at least two classes; the zero algebra has
  none.
* The classes of a quotient `R ⧸ I` are the classes of `R` whose representations vanish on `I`.
* Over an algebraically closed field the classes correspond to the two-sided ideals whose quotient
  is a prime ring of finite dimension, by the kernel; a central element acts in a class by one
  scalar; for a prime algebra that is a finite module over its centre the square of the dimension
  of a class is at most the rank over the centre; an algebra of finite dimension `r` has at most
  `r` classes, and for a semisimple one the squares of the dimensions of the classes add up to
  `r`.
-/

namespace IrrepSanity

open MatrixRep

section General

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R]

/-- Every class is the class of an irreducible matrix representation. -/
theorem exists_mk_eq (x : Irrep k R) :
    ∃ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ), Irrep.mk ρ h = x :=
  Irrep.exists_mk_eq x

/-- Two irreducible representations of one dimension have the same class exactly when they are
conjugate by an invertible matrix. -/
theorem mk_eq_mk_iff_isEquivalent {n : ℕ} {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂) :
    Irrep.mk ρ₁ h₁ = Irrep.mk ρ₂ h₂ ↔ IsEquivalent ρ₁ ρ₂ :=
  Irrep.mk_eq_mk_iff h₁ h₂

/-- Representations of different dimensions have different classes. -/
theorem eq_of_mk_eq_mk {n₁ n₂ : ℕ} {ρ₁ : R →ₐ[k] Matrix (Fin n₁) (Fin n₁) k}
    {ρ₂ : R →ₐ[k] Matrix (Fin n₂) (Fin n₂) k} (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂)
    (h : Irrep.mk ρ₁ h₁ = Irrep.mk ρ₂ h₂) : n₁ = n₂ :=
  congrArg Sigma.fst h

/-- Two irreducible representations, of any dimensions, have the same class exactly when the
modules that they describe are isomorphic: if `R`-modules `M₁`, `M₂` have coordinates in which
each `a : R` acts by the matrices `ρ₁ a`, `ρ₂ a`, then `ρ₁` and `ρ₂` have the same class exactly
when `M₁` and `M₂` are isomorphic. So `Irrep k R` is the set of isomorphism classes of simple
`R`-modules of finite dimension over `k`. -/
theorem mk_eq_mk_iff_nonempty_linearEquiv {n₁ n₂ : ℕ}
    {ρ₁ : R →ₐ[k] Matrix (Fin n₁) (Fin n₁) k} {ρ₂ : R →ₐ[k] Matrix (Fin n₂) (Fin n₂) k}
    (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂)
    (M₁ : Type*) [AddCommGroup M₁] [Module k M₁] [Module R M₁] (e₁ : M₁ ≃ₗ[k] (Fin n₁ → k))
    (he₁ : ∀ (a : R) (m : M₁), e₁ (a • m) = (ρ₁ a).mulVec (e₁ m))
    (M₂ : Type*) [AddCommGroup M₂] [Module k M₂] [Module R M₂] (e₂ : M₂ ≃ₗ[k] (Fin n₂ → k))
    (he₂ : ∀ (a : R) (m : M₂), e₂ (a • m) = (ρ₂ a).mulVec (e₂ m)) :
    Irrep.mk ρ₁ h₁ = Irrep.mk ρ₂ h₂ ↔ Nonempty (M₁ ≃ₗ[R] M₂) := by
  have f₁ := asModule.ofCoordinates ρ₁ e₁ he₁
  have f₂ := asModule.ofCoordinates ρ₂ e₂ he₂
  rw [Irrep.mk_eq_mk_iff_nonempty_linearEquiv h₁ h₂]
  exact ⟨fun ⟨g⟩ => ⟨(f₁.trans g).trans f₂.symm⟩, fun ⟨g⟩ => ⟨(f₁.symm.trans g).trans f₂⟩⟩

/-- Over an algebraically closed field, two irreducible representations have the same class
exactly when they have the same kernel: a class is determined by its kernel. -/
theorem mk_eq_mk_iff_ker_eq [IsAlgClosed k] {n₁ n₂ : ℕ}
    {ρ₁ : R →ₐ[k] Matrix (Fin n₁) (Fin n₁) k} {ρ₂ : R →ₐ[k] Matrix (Fin n₂) (Fin n₂) k}
    (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂) :
    Irrep.mk ρ₁ h₁ = Irrep.mk ρ₂ h₂ ↔
      RingHom.ker (ρ₁ : R →+* Matrix (Fin n₁) (Fin n₁) k) =
        RingHom.ker (ρ₂ : R →+* Matrix (Fin n₂) (Fin n₂) k) :=
  Irrep.mk_eq_mk_iff_ker_eq h₁ h₂

/-- A prime algebra of finite dimension over an algebraically closed field has exactly one class
of irreducible representations, and the square of the dimension of the class is the dimension of
the algebra (Wedderburn). -/
theorem existsUnique_of_isPrimeRing_of_finiteDimensional [IsAlgClosed k] [FiniteDimensional k R]
    (hR : IsPrimeRingB R) :
    ∃ x : Irrep k R, (∀ y : Irrep k R, y = x) ∧ x.dim ^ 2 = Module.finrank k R :=
  Irrep.existsUnique_of_isPrimeRing_of_finiteDimensional hR

/-- Over an algebraically closed field, the kernel of a representation of a class is a prime
ideal of finite codimension: the quotient by it is a prime ring whose dimension is the square of
the dimension of the class. -/
theorem isPrimeRing_quotient_ker [IsAlgClosed k] {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : IsIrreducible ρ) :
    IsPrimeRingB (R ⧸ RingHom.ker (ρ : R →+* Matrix (Fin n) (Fin n) k)) ∧
      Module.finrank k (R ⧸ RingHom.ker (ρ : R →+* Matrix (Fin n) (Fin n) k)) =
        (Irrep.mk ρ h).dim ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  refine ⟨⟨⟨⟨1, 0, fun h10 => ?_⟩⟩, fun a b hab => ?_⟩, h.finrank_quotient_ker⟩
  · have h1 : (1 : R) ∈ RingHom.ker (ρ : R →+* Matrix (Fin n) (Fin n) k) :=
      Ideal.Quotient.eq_zero_iff_mem.mp h10
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hab' : ∀ r : R, ρ (a * r * b) = 0 := fun r => by
      have := hab (Ideal.Quotient.mk _ r)
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
    rcases h.apply_eq_zero_or_apply_eq_zero a b hab' with h0 | h0
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr h0)
    · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr h0)

/-- Over an algebraically closed field, the classes correspond to the prime ideals of finite
codimension: every two-sided ideal whose quotient is a prime ring of finite dimension is the
kernel of the representations of exactly one class. -/
theorem existsUnique_ker_eq [IsAlgClosed k] (I : Ideal R) [I.IsTwoSided]
    [FiniteDimensional k (R ⧸ I)] (hI : IsPrimeRingB (R ⧸ I)) :
    ∃! x : Irrep k R, ∀ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
      Irrep.mk ρ h = x → RingHom.ker (ρ : R →+* Matrix (Fin n) (Fin n) k) = I := by
  have := hI.1
  have : IsSimpleRing (R ⧸ I) := Unicity.isSimpleRing_of_prime_of_finiteDimensional k hI.2
  obtain ⟨n₀, hn₀, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k (R ⧸ I)
  let ρ₀ : R →ₐ[k] Matrix (Fin n₀) (Fin n₀) k :=
    (e : (R ⧸ I) →ₐ[k] Matrix (Fin n₀) (Fin n₀) k).comp (Ideal.Quotient.mkₐ k I)
  have h₀ : IsIrreducible ρ₀ :=
    isIrreducible_of_surjective _ (Nat.pos_of_ne_zero hn₀.out)
      (e.surjective.comp (Ideal.Quotient.mkₐ_surjective k I))
  have hker : RingHom.ker (ρ₀ : R →+* Matrix (Fin n₀) (Fin n₀) k) = I := by
    ext a
    rw [RingHom.mem_ker]
    change e (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
    rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨Irrep.mk ρ₀ h₀, fun n ρ h hx => ?_, fun y hy => ?_⟩
  · rw [(Irrep.mk_eq_mk_iff_ker_eq h h₀).mp hx, hker]
  · obtain ⟨n, ρ, h, rfl⟩ := Irrep.exists_mk_eq y
    exact (Irrep.mk_eq_mk_iff_ker_eq h h₀).mpr ((hy n ρ h rfl).trans hker.symm)

/-- Proposition 2.2 for any two-sided ideal `I`: composition with the projection `R → R ⧸ I` is
an injection of the classes of irreducible representations of `R ⧸ I` into those of `R`, and its
image consists of the classes whose representations vanish on `I`. -/
theorem exists_injective_of_quotient (I : Ideal R) [I.IsTwoSided] :
    ∃ f : Irrep k (R ⧸ I) → Irrep k R, Function.Injective f ∧
      (∀ (n : ℕ) (ρ : R ⧸ I →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
        ∃ h' : IsIrreducible (ρ.comp (Ideal.Quotient.mkₐ k I)),
          f (Irrep.mk ρ h) = Irrep.mk (ρ.comp (Ideal.Quotient.mkₐ k I)) h') ∧
      Set.range f = {x | ∀ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
        Irrep.mk ρ h = x → ∀ a ∈ I, ρ a = 0} :=
  ⟨Irrep.ofQuotient I, Irrep.ofQuotient_injective I,
    fun _ ρ h => ⟨_, Irrep.ofQuotient_mk I ρ h⟩, Irrep.range_ofQuotient I⟩

/-- Schur's lemma on a class: over an algebraically closed field, a central element acts in
all the representations of a class as one and the same scalar matrix. -/
theorem exists_map_eq_smul_one [IsAlgClosed k] (x : Irrep k R) (z : R)
    (hz : z ∈ Subalgebra.center k R) :
    ∃ c : k, ∀ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
      Irrep.mk ρ h = x → ρ z = c • (1 : Matrix (Fin n) (Fin n) k) :=
  ⟨x.centralCharacter ⟨z, hz⟩, fun n ρ h hx =>
    (Irrep.centralCharacter_mk_eq_iff ρ h x.centralCharacter).mp (by rw [hx]) ⟨z, hz⟩⟩

/-- The dimension of a class of irreducible representations of a prime algebra that is a finite
module over its centre is bounded by the rank of the algebra over its centre: the square of the
dimension is at most the rank. -/
theorem dim_sq_le_rankOverCenter [IsAlgClosed k] (hR : IsPrimeRingB R)
    [Module.Finite (Subalgebra.center k R) R] (x : Irrep k R) :
    ((x.dim ^ 2 : ℕ) : Cardinal) ≤ Ring.rankOverCenterB R := by
  obtain ⟨n, ρ, h, rfl⟩ := Irrep.exists_mk_eq x
  have := hR.1
  have : IsDomain (Subalgebra.center k R) := Unicity.center_isDomain_of_prime hR.2
  have : IsSimpleModule R (asModule ρ) := (isIrreducible_iff_isSimpleModule ρ).mp h
  rw [Unicity.rankOverCenter_eq_finrank_fractionRing k, Nat.cast_le]
  have hle := Unicity.finrank_sq_le_finrank_fractionRing_center (k := k) (M := asModule ρ) hR.2
  rwa [asModule.finrank_eq] at hle

/-- Every simple module `M` of finite dimension over `k` gives a class, of dimension the dimension
of `M`: the class of the matrix representations that describe the action of `R` on `M` in
coordinates. -/
theorem exists_irrep_of_isSimpleModule (M : Type*) [AddCommGroup M] [Module k M] [Module R M]
    [IsScalarTower k R M] [IsSimpleModule R M] [FiniteDimensional k M] :
    ∃ x : Irrep k R, x.dim = Module.finrank k M ∧
      ∀ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
        Irrep.mk ρ h = x ↔
          ∃ e : M ≃ₗ[k] (Fin n → k), ∀ (a : R) (m : M), e (a • m) = (ρ a).mulVec (e m) := by
  obtain ⟨ρ₀, h₀, ⟨e₀⟩⟩ := exists_isIrreducible_linearEquiv (k := k) (R := R) M
  refine ⟨Irrep.mk ρ₀ h₀, rfl, fun n ρ h => ?_⟩
  rw [Irrep.mk_eq_mk_iff_nonempty_linearEquiv]
  constructor
  · rintro ⟨g⟩
    exact ⟨(e₀.trans g.symm).restrictScalars k, fun a m => (e₀.trans g.symm).map_smul a m⟩
  · rintro ⟨e, he⟩
    exact ⟨(asModule.ofCoordinates ρ e he).symm.trans e₀⟩

/-- Over an algebraically closed field a semisimple algebra of finite dimension has finitely many
classes of irreducible representations, and the squares of their dimensions add up to the
dimension of the algebra. -/
theorem exists_equiv_fin_sum_dim_sq [IsAlgClosed k] [FiniteDimensional k R]
    [IsSemisimpleRing R] :
    ∃ (n : ℕ) (f : Fin n ≃ Irrep k R), ∑ i, (f i).dim ^ 2 = Module.finrank k R :=
  Irrep.exists_equiv_fin_sum_dim_sq k R

/-- An algebra of finite dimension `r` over `k` has at most `r` classes of irreducible
representations. -/
theorem encard_univ_le_finrank [FiniteDimensional k R] :
    (Set.univ : Set (Irrep k R)).encard ≤ Module.finrank k R := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, -, htcard⟩ :=
    Set.exists_subset_encard_eq (ENat.add_one_le_iff (by simp) |>.2 hlt)
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
  have : Fintype t := htfin.fintype
  have hcard : Fintype.card t = Module.finrank k R + 1 := by
    have h1 := Set.encard_eq_coe_toFinset_card t
    rw [htcard, Set.toFinset_card] at h1
    exact_mod_cast h1.symm
  have hrep : ∀ i : t, ∃ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
      Irrep.mk ρ h = i.1 := fun i => Irrep.exists_mk_eq i.1
  choose n ρ hρ hmk using hrep
  have hsimple : ∀ i, IsSimpleModule R (asModule (ρ i)) :=
    fun i => (isIrreducible_iff_isSimpleModule (ρ i)).1 (hρ i)
  have hM : ∀ i j, i ≠ j → IsEmpty (asModule (ρ i) ≃ₗ[R] asModule (ρ j)) :=
    fun i j hij => ⟨fun e => hij (Subtype.ext (by
      rw [← hmk i, ← hmk j]
      exact (Irrep.mk_eq_mk_iff_nonempty_linearEquiv (hρ i) (hρ j)).2 ⟨e⟩))⟩
  have hv : ∀ i, ∃ v : asModule (ρ i), v ≠ 0 := fun i =>
    have := IsSimpleModule.nontrivial R (asModule (ρ i))
    exists_ne 0
  choose v hv using hv
  choose a ha using fun i => Unicity.exists_smul_eq_single hM v i
  have hli : LinearIndependent k a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : (∑ j, c j • a j) • v = 0 := by rw [hc, zero_smul]
    rw [Finset.sum_smul] at h1
    have h2 := congrFun h1 i
    rw [Finset.sum_apply, Finset.sum_eq_single i] at h2
    · rw [smul_assoc, ha i, Pi.smul_apply, Pi.single_eq_same] at h2
      exact (smul_eq_zero.mp h2).resolve_right (hv i)
    · intro j _ hj
      rw [smul_assoc, ha j, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hj), smul_zero]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have := hli.fintype_card_le_finrank
  omega

/-- The dimension of the class of a representation by `n × n` matrices is `n`. -/
theorem dim_mk {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ) :
    (Irrep.mk ρ h).dim = n :=
  rfl

/-- The dimension of a class is positive. -/
theorem dim_pos (x : Irrep k R) : 0 < x.dim := by
  obtain ⟨n, ρ, h, rfl⟩ := Irrep.exists_mk_eq x
  exact h.1

/-- The dimension of a class is the dimension over `k` of the space of column vectors of any of
its representations. -/
theorem dim_eq_finrank {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ) :
    (Irrep.mk ρ h).dim = Module.finrank k (Fin n → k) :=
  (asModule.finrank_eq ρ).symm

/-- The zero algebra has no irreducible representation. -/
theorem isEmpty_of_subsingleton [Subsingleton R] : IsEmpty (Irrep k R) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨n, ρ, h, rfl⟩ := Irrep.exists_mk_eq x
  have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  have h1 : ρ 1 = ρ 0 := congrArg ρ (Subsingleton.elim 1 0)
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

end General

section Field

variable {k : Type*} [Field k]

/-- Every irreducible representation of the field `k` itself has dimension one. -/
theorem dim_eq_one_of_self (x : Irrep k k) : x.dim = 1 := by
  obtain ⟨n, ρ, h, rfl⟩ := Irrep.exists_mk_eq x
  refine h.eq_one_of_forall_eq_smul_one (fun a => ⟨a, ?_⟩)
  have h0 := ρ.commutes a
  rw [Algebra.algebraMap_self_apply] at h0
  rw [h0, Algebra.algebraMap_eq_smul_one]

/-- The field `k` has an irreducible representation. -/
theorem nonempty_self : Nonempty (Irrep k k) :=
  ⟨Irrep.mk (Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)) (isIrreducible_of_dim_one _)⟩

/-- The field `k` has exactly one class of irreducible representations. -/
theorem subsingleton_self : Subsingleton (Irrep k k) := by
  refine ⟨fun x y => ?_⟩
  have hx := dim_eq_one_of_self x
  have hy := dim_eq_one_of_self y
  obtain ⟨n, ρ, h, rfl⟩ := Irrep.exists_mk_eq x
  obtain ⟨m, σ, h', rfl⟩ := Irrep.exists_mk_eq y
  have hn : n = 1 := hx
  have hm : m = 1 := hy
  subst hn hm
  have : ρ = σ := Subsingleton.elim _ _
  subst this
  rfl

end Field

section Matrix

variable {k : Type*} [Field k] {n : ℕ}

/-- The identity representation of a matrix algebra is irreducible, so a matrix algebra of
positive size has an irreducible representation. -/
theorem nonempty_matrix (hn : 0 < n) : Nonempty (Irrep k (Matrix (Fin n) (Fin n) k)) :=
  ⟨Irrep.mk (AlgHom.id k _) (isIrreducible_of_surjective _ hn Function.surjective_id)⟩

/-- A simple Artinian algebra has at most one class of irreducible representations. -/
theorem subsingleton_of_isSimpleRing {R : Type*} [Ring R] [Algebra k R] [IsSimpleRing R]
    [IsArtinianRing R] : Subsingleton (Irrep k R) :=
  Irrep.subsingleton_of_isSimpleRing

/-- A matrix algebra has at most one class of irreducible representations (Wedderburn). -/
theorem subsingleton_matrix : Subsingleton (Irrep k (Matrix (Fin n) (Fin n) k)) :=
  Irrep.subsingleton_matrix

/-- Every irreducible representation of the algebra of `n × n` matrices has dimension `n`. -/
theorem dim_eq_of_matrix (x : Irrep k (Matrix (Fin n) (Fin n) k)) : x.dim = n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact (isEmpty_of_subsingleton.false x).elim
  · have := subsingleton_matrix (k := k) (n := n)
    rw [Subsingleton.elim x
      (Irrep.mk (AlgHom.id k _) (isIrreducible_of_surjective _ hn Function.surjective_id))]
    rfl

end Matrix

section Commutative

variable {k : Type*} [Field k]

/-- Over an algebraically closed field every irreducible representation of a commutative algebra
has dimension one. -/
theorem dim_eq_one_of_comm [IsAlgClosed k] {R : Type*} [CommRing R] [Algebra k R]
    (x : Irrep k R) : x.dim = 1 := by
  obtain ⟨n, ρ, h, rfl⟩ := Irrep.exists_mk_eq x
  exact h.eq_one_of_forall_commute (fun a b => by rw [← map_mul, ← map_mul, mul_comm])

/-- Over the real numbers the complex numbers, a commutative algebra, have an irreducible
representation of dimension two: algebraic closedness cannot be dropped above. -/
theorem exists_dim_eq_two_complex : ∃ x : Irrep ℝ ℂ, x.dim = 2 := by
  have hsimple : IsSimpleModule ℂ ℂ := inferInstance
  obtain ⟨ρ, hρ, -⟩ := exists_isIrreducible_linearEquiv (k := ℝ) (R := ℂ) ℂ
  refine ⟨Irrep.mk ρ hρ, ?_⟩
  show Module.finrank ℝ ℂ = 2
  exact Complex.finrank_real_complex

/-- The two projections of `k × k` give two different classes of irreducible representations. -/
theorem exists_ne_prod : ∃ x y : Irrep k (k × k), x ≠ y := by
  refine ⟨Irrep.mk _ (isIrreducible_of_dim_one
      ((Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp (AlgHom.fst k k k))),
    Irrep.mk _ (isIrreducible_of_dim_one
      ((Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp (AlgHom.snd k k k))), fun h => ?_⟩
  have h1 := DFunLike.congr_fun ((isEquivalent_iff_eq_of_dim_one _ _).mp
    ((Irrep.mk_eq_mk_iff _ _).mp h)) (1, 0)
  simp [Algebra.ofId_apply] at h1

end Commutative

section Closed

/-- The identity representation of the rational `2 × 2` matrices and its conjugate by the
permutation matrix of the transposition are different maps with the same class. -/
theorem exists_mk_id_eq_mk_reindex :
    ∃ (h₁ : IsIrreducible (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
      (h₂ : IsIrreducible
        (Matrix.reindexAlgEquiv ℚ ℚ (Equiv.swap (0 : Fin 2) 1) :
          Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)),
      Irrep.mk (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) h₁ =
        Irrep.mk (Matrix.reindexAlgEquiv ℚ ℚ (Equiv.swap (0 : Fin 2) 1) :
          Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) h₂ :=
  ⟨isIrreducible_of_surjective _ Nat.two_pos Function.surjective_id,
    isIrreducible_of_surjective _ Nat.two_pos (AlgEquiv.surjective _),
    subsingleton_matrix.elim _ _⟩

/-- The class of the identity representation of the rational `2 × 2` matrices has dimension
two. -/
theorem exists_dim_mk_id_two :
    ∃ h : IsIrreducible (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)),
      (Irrep.mk (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) h).dim = 2 :=
  ⟨isIrreducible_of_surjective _ Nat.two_pos Function.surjective_id, rfl⟩

/-- Every irreducible representation of the rational numbers over themselves has dimension
one. -/
theorem dim_eq_one_rat (x : Irrep ℚ ℚ) : x.dim = 1 :=
  dim_eq_one_of_self x

end Closed

end IrrepSanity
