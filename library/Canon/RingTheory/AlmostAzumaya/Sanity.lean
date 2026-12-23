/-
Tests for affine almost Azumaya algebras.
-/
import Canon.RingTheory.AlmostAzumaya
import Canon.RingTheory.PrimeRing.Sanity
import Canon.Lemmas.RingTheory.FiniteOverCenter
import Canon.Lemmas.RingTheory.RankOverCenter
import Canon.Lemmas.MatrixRep.Assembly
import Canon.Lemmas.Unicity.Density
import Canon.Lemmas.Unicity.DimBound
import Canon.Lemmas.Unicity.Generic
import Canon.RingTheory.PIDegree
import Canon.RingTheory.AzumayaLocus.Sanity
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Ring.PUnit

/-!
# Tests for `IsAffineAlmostAzumaya`

Commutative domains of finite type, such as polynomial rings, and matrix algebras of positive
size over them are affine almost Azumaya.  A product of two fields is not (it is not prime), the
field of rational functions is not (it is not of finite type), and the free algebra on two
generators is not (it is not a finite module over its centre, which is the field of scalars).
The rank two quantum torus is affine almost Azumaya exactly when its parameter is a root of
unity.  An order in a matrix algebra over a domain of finite type is affine almost Azumaya; the
order of the `2 × 2` matrices over `ℂ[X]` with lower left entry divisible by `X` is one that is not
Azumaya over its centre: its Azumaya locus is the affine line without the origin.

The centre of an affine almost Azumaya algebra is a domain of finite type with irreducible
maximal spectrum, the algebra is a Noetherian ring, and it is almost Azumaya: after inverting
one nonzero central element it is an Azumaya algebra over the localised centre, and its base
change to every field over the centre in which that element does not vanish is an Azumaya
algebra of one and the same square dimension.  The square of its PI-degree `D` is the dimension
of its base change to the field of fractions of the centre, and it satisfies the standard
polynomial identity in more than `D ^ 2` variables.

Over an algebraically closed field every maximal ideal of the centre is the kernel of the
central character of an irreducible representation, the dimensions of the irreducible
representations are bounded by the PI-degree, and over a dense open subset of the maximal
spectrum of the centre, the complement of the zero set of one central element, the irreducible
representation is unique up to equivalence, of dimension the PI-degree, and every module with
such a central character is semisimple.  The number of classes of irreducible representations
with a given central character is at most the number of generators of the algebra as a module
over its centre.
-/

namespace AlmostAzumayaSanity

open Polynomial

section General

variable (k : Type*) [Field k]

/-- An algebra that is a finite module over a commutative ring of scalars is a finite module
over its centre. -/
theorem finite_center_of_finite (S : Type*) (A : Type*) [CommRing S] [Ring A] [Algebra k A]
    [Algebra S A] [Module.Finite S A] : Module.Finite (Subalgebra.center k A) A := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := A)
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  rintro a -
  have ha : a ∈ Submodule.span S (s : Set A) := by
    rw [hs]
    trivial
  induction ha using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have hc : algebraMap S A c ∈ Subalgebra.center k A :=
      Subalgebra.mem_center_iff.mpr fun b => (Algebra.commutes c b).symm
    have : c • x = (⟨algebraMap S A c, hc⟩ : Subalgebra.center k A) • x := by
      rw [Algebra.smul_def]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

/-- A commutative domain that is finitely generated as an algebra is affine almost Azumaya. -/
theorem isAffineAlmostAzumaya_of_isDomain (A : Type*) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : IsAffineAlmostAzumaya k A :=
  ⟨inferInstance, PrimeRingSanity.isPrimeRing_of_noZeroDivisors A, finite_center_of_finite k A A⟩

/-- A commutative algebra is affine almost Azumaya exactly when it is a domain and finitely
generated as an algebra. -/
theorem isAffineAlmostAzumaya_iff_of_commRing (A : Type*) [CommRing A] [Algebra k A] :
    IsAffineAlmostAzumaya k A ↔ Algebra.FiniteType k A ∧ IsDomain A := by
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, (PrimeRingSanity.isPrimeRing_iff_isDomain A).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact isAffineAlmostAzumaya_of_isDomain k A

/-- The polynomial ring in one variable over a field is affine almost Azumaya. -/
theorem isAffineAlmostAzumaya_polynomial : IsAffineAlmostAzumaya k k[X] :=
  isAffineAlmostAzumaya_of_isDomain k k[X]

/-- The polynomial ring in `n` variables over a field is affine almost Azumaya. -/
theorem isAffineAlmostAzumaya_mvPolynomial (n : ℕ) :
    IsAffineAlmostAzumaya k (MvPolynomial (Fin n) k) :=
  isAffineAlmostAzumaya_of_isDomain k _

/-- Matrices of positive size over a commutative domain that is finitely generated as an
algebra form an affine almost Azumaya algebra. -/
theorem isAffineAlmostAzumaya_matrix_of_isDomain (S : Type*) [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.FiniteType k S] (n : ℕ) :
    IsAffineAlmostAzumaya k (Matrix (Fin (n + 1)) (Fin (n + 1)) S) := by
  refine ⟨?_, PrimeRingSanity.isPrimeRing_matrix S n, finite_center_of_finite k S _⟩
  exact Algebra.FiniteType.trans (S := S) inferInstance inferInstance

/-- An order in a matrix algebra: a subalgebra of the algebra of square matrices of positive size
over a commutative domain `S` of finite type that contains all the multiples by one nonzero
element `d` of `S` is affine almost Azumaya. -/
theorem isAffineAlmostAzumaya_of_smul_mem (S : Type*) [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] (n : ℕ) (L : Subalgebra S (Matrix (Fin (n + 1)) (Fin (n + 1)) S))
    (d : S) (hd : d ≠ 0) (h : ∀ m : Matrix (Fin (n + 1)) (Fin (n + 1)) S, d • m ∈ L) :
    IsAffineAlmostAzumaya k L := by
  have hS : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have hfin : Module.Finite S L :=
    Module.Finite.of_fg (IsNoetherian.noetherian (Subalgebra.toSubmodule L))
  refine ⟨?_, ⟨inferInstance, fun a b hab => ?_⟩, finite_center_of_finite k S L⟩
  · exact Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  · have key : ∀ m : Matrix (Fin (n + 1)) (Fin (n + 1)) S,
        (a : Matrix _ _ S) * m * (b : Matrix _ _ S) = 0 := by
      intro m
      have h1 := congrArg Subtype.val (hab ⟨d • m, h m⟩)
      have h2 : d • ((a : Matrix _ _ S) * m * (b : Matrix _ _ S)) = 0 := by
        simpa [mul_assoc] using h1
      exact (smul_eq_zero.mp h2).resolve_left hd
    rcases (PrimeRingSanity.isPrimeRing_matrix S n).2 _ _ key with h0 | h0
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext h0)

/-- The order of the `2 × 2` matrices over the polynomial ring `k[X]` whose lower left entry is
divisible by `X` is affine almost Azumaya, of PI-degree `2`. -/
theorem isAffineAlmostAzumaya_triangularOrder :
    IsAffineAlmostAzumaya k (AzumayaLocusSanity.triangularOrder k[X] X) ∧
      Ring.piDegreeB (AzumayaLocusSanity.triangularOrder k[X] X) = 2 :=
  ⟨isAffineAlmostAzumaya_of_smul_mem k k[X] 1 (AzumayaLocusSanity.triangularOrder k[X] X) X
      X_ne_zero (AzumayaLocusSanity.smul_mem_triangularOrder k[X] X),
    AzumayaLocusSanity.piDegree_triangularOrder k[X] X_ne_zero⟩

/-- An affine almost Azumaya algebra that is not Azumaya over its centre: over the complex
numbers, the order of the `2 × 2` matrices over `ℂ[X]` with lower left entry divisible by `X` is
affine almost Azumaya, and its Azumaya locus over `ℂ[X]` is the set of the maximal ideals that do
not contain `X`, which is not the whole maximal spectrum. -/
theorem isAffineAlmostAzumaya_triangularOrder_complex :
    IsAffineAlmostAzumaya ℂ (AzumayaLocusSanity.triangularOrder ℂ[X] X) ∧
      RingHom.azumayaLocus (algebraMap ℂ[X] (AzumayaLocusSanity.triangularOrder ℂ[X] X)) =
        {m | (X : ℂ[X]) ∉ m.asIdeal} ∧
      RingHom.azumayaLocus (algebraMap ℂ[X] (AzumayaLocusSanity.triangularOrder ℂ[X] X)) ≠
        Set.univ :=
  ⟨(isAffineAlmostAzumaya_triangularOrder ℂ).1,
    AzumayaLocusSanity.azumayaLocus_triangularOrder_polynomial, fun h =>
      AzumayaLocusSanity.span_X_notMem_azumayaLocus_triangularOrder (h ▸ Set.mem_univ _)⟩

/-- The algebra of square matrices of positive size over a field is affine almost Azumaya. -/
theorem isAffineAlmostAzumaya_matrix (n : ℕ) :
    IsAffineAlmostAzumaya k (Matrix (Fin (n + 1)) (Fin (n + 1)) k) :=
  isAffineAlmostAzumaya_matrix_of_isDomain k k n

/-- The algebra of square matrices of positive size with polynomial entries is affine almost
Azumaya; it is neither commutative nor finite-dimensional. -/
theorem isAffineAlmostAzumaya_matrix_polynomial (n : ℕ) :
    IsAffineAlmostAzumaya k (Matrix (Fin (n + 1)) (Fin (n + 1)) k[X]) :=
  isAffineAlmostAzumaya_matrix_of_isDomain k k[X] n

/-- A product of two copies of the field is not affine almost Azumaya: it is not prime. -/
theorem not_isAffineAlmostAzumaya_prod : ¬ IsAffineAlmostAzumaya k (k × k) := by
  rintro ⟨-, ⟨-, h⟩, -⟩
  rcases h (1, 0) (0, 1) (fun r => by ext <;> simp) with h0 | h0
  · simpa using congrArg Prod.fst h0
  · simpa using congrArg Prod.snd h0

/-- The zero algebra is not affine almost Azumaya. -/
theorem not_isAffineAlmostAzumaya_punit : ¬ IsAffineAlmostAzumaya k PUnit := by
  rintro ⟨-, ⟨h, -⟩, -⟩
  exact not_subsingleton PUnit inferInstance

/-- The field of rational functions in one variable is not affine almost Azumaya: it is a
commutative domain but not finitely generated as an algebra. -/
theorem not_isAffineAlmostAzumaya_ratFunc : ¬ IsAffineAlmostAzumaya k (RatFunc k) := by
  rintro ⟨h, -, -⟩
  have hfin : Module.Finite k (RatFunc k) := finite_of_finite_type_of_isJacobsonRing k (RatFunc k)
  have hinj : Function.Injective (Algebra.linearMap k[X] (RatFunc k) |>.restrictScalars k) :=
    IsFractionRing.injective k[X] (RatFunc k)
  have : Module.Finite k k[X] := Module.Finite.of_injective _ hinj
  exact Polynomial.not_finite this

/-- The free algebra on two generators is not affine almost Azumaya: it is a finitely generated
domain, but it is not a finitely generated module over its centre, which consists of the
scalars. -/
theorem not_isAffineAlmostAzumaya_freeAlgebra :
    ¬ IsAffineAlmostAzumaya k (FreeAlgebra k (Fin 2)) := by
  rintro ⟨-, -, h⟩
  exact FreeAlgebra.not_finite_center k (Fin 2) h

/-- The rank two quantum torus over a field, with `e a * e b = q ^ det (a, b) • e (a + b)`, is
affine almost Azumaya when the square of `q` has finite order, that is, when `q` is a root of
unity. -/
theorem isAffineAlmostAzumaya_quantumTorus (q : kˣ) (hN : 0 < orderOf (q ^ 2)) :
    IsAffineAlmostAzumaya k (Skein.QuantumTorus k q Skein.detForm) :=
  ⟨Skein.QuantumTorus.finiteType_detForm q, PrimeRingSanity.isPrimeRing_of_noZeroDivisors _,
    Skein.QuantumTorus.finite_subalgebraCenter_detForm q hN⟩

/-- The rank two quantum torus over a field is not affine almost Azumaya when the square of `q`
has infinite order: it is a finitely generated domain, but its centre consists of the scalars
and it is not a finitely generated module over them. -/
theorem not_isAffineAlmostAzumaya_quantumTorus (q : kˣ) (hN : orderOf (q ^ 2) = 0) :
    ¬ IsAffineAlmostAzumaya k (Skein.QuantumTorus k q Skein.detForm) := by
  rintro ⟨-, -, h⟩
  exact Skein.QuantumTorus.not_finite_subalgebraCenter_detForm q hN h

/-- The rank two quantum torus over a field is affine almost Azumaya exactly when `q` is a root
of unity. -/
theorem isAffineAlmostAzumaya_quantumTorus_iff (q : kˣ) :
    IsAffineAlmostAzumaya k (Skein.QuantumTorus k q Skein.detForm) ↔ 0 < orderOf (q ^ 2) := by
  constructor
  · intro h
    by_contra hN
    exact not_isAffineAlmostAzumaya_quantumTorus k q (Nat.eq_zero_of_not_pos hN) h
  · exact isAffineAlmostAzumaya_quantumTorus k q

end General

/-- The rank two quantum torus over the rational numbers at `q = 2` is not affine almost
Azumaya. -/
theorem not_isAffineAlmostAzumaya_quantumTorus_rat_two :
    ¬ IsAffineAlmostAzumaya ℚ
      (Skein.QuantumTorus ℚ (Units.mk0 (2 : ℚ) two_ne_zero) Skein.detForm) := by
  apply not_isAffineAlmostAzumaya_quantumTorus
  rw [orderOf_eq_zero_iff']
  intro n hn h
  have h1 := congrArg Units.val h
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
  have h2 : (1 : ℚ) < ((2 : ℚ) ^ 2) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  rw [h1] at h2
  exact lt_irrefl _ h2

section Consequences

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- The centre of an affine almost Azumaya algebra is an integral domain. -/
theorem isDomain_center (h : IsAffineAlmostAzumaya k A) : IsDomain (Subalgebra.center k A) :=
  have := h.2.1.1
  Unicity.center_isDomain_of_prime h.2.1.2

/-- Artin-Tate: the centre of an affine almost Azumaya algebra is finitely generated as an
algebra. -/
theorem finiteType_center (h : IsAffineAlmostAzumaya k A) :
    Algebra.FiniteType k (Subalgebra.center k A) := by
  obtain ⟨hfg, -, ⟨s, hs⟩⟩ := h
  exact Unicity.finiteType_center_of_span_eq_top k A s hs

/-- An algebra is affine almost Azumaya exactly when it is prime, finitely generated as an
algebra, and spanned over its centre by a finite family of elements. -/
theorem isAffineAlmostAzumaya_iff_exists_span :
    IsAffineAlmostAzumaya k A ↔ IsPrimeRingB A ∧ Algebra.FiniteType k A ∧
      ∃ (r : ℕ) (x : Fin r → A), Submodule.span (Subalgebra.center k A) (Set.range x) = ⊤ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, Module.Finite.exists_fin⟩
  · rintro ⟨h2, h1, r, x, hx⟩
    classical
    refine ⟨h1, h2, ⟨⟨Finset.univ.image x, ?_⟩⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hx

/-- An affine almost Azumaya algebra is a Noetherian ring. -/
theorem isNoetherianRing (h : IsAffineAlmostAzumaya k A) : IsNoetherianRing A := by
  have := finiteType_center h
  have := h.2.2
  have hZ : IsNoetherianRing (Subalgebra.center k A) := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherian (Subalgebra.center k A) A := isNoetherian_of_isNoetherianRing_of_finite _ _
  exact isNoetherian_of_tower (Subalgebra.center k A) this

/-- An affine almost Azumaya algebra is almost Azumaya: after inverting one nonzero central
element it becomes an Azumaya algebra over the localisation of its centre. -/
theorem exists_isAzumaya_localizationAway (h : IsAffineAlmostAzumaya k A) :
    ∃ c : Subring.center A, c ≠ 0 ∧
      IsAzumaya (Localization.Away c)
        (TensorProduct (Subring.center A) (Localization.Away c) A) := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  have := Module.Finite.subringCenter_of_subalgebraCenter k A
  exact Unicity.exists_isAzumaya_localizationAway_subringCenter hp

/-- An affine almost Azumaya algebra is generically Azumaya of constant rank a square: there are
a nonzero central element `c` and a positive natural number `N` such that for every field `K`
over the centre in which `c` does not vanish, for instance the field of fractions of the centre
or the residue field of a maximal ideal not containing `c`, the base change of the algebra to
`K` is an Azumaya algebra over `K` of dimension `N ^ 2`. -/
theorem exists_isAzumaya_fibres (h : IsAffineAlmostAzumaya k A) :
    ∃ (c : Subring.center A) (N : ℕ), c ≠ 0 ∧ 0 < N ∧
      ∀ (K : Type*) [Field K] [Algebra (Subring.center A) K],
        algebraMap (Subring.center A) K c ≠ 0 →
          IsAzumaya K (TensorProduct (Subring.center A) K A) ∧
            Module.finrank K (TensorProduct (Subring.center A) K A) = N ^ 2 := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  have := Module.Finite.subringCenter_of_subalgebraCenter k A
  have := Unicity.isDomain_subringCenter_of_prime hp
  obtain ⟨c, hc, hAz⟩ := Unicity.exists_isAzumaya_tensor_subringCenter hp
  obtain ⟨N, hN, hsq⟩ := Unicity.exists_finrank_fracTensor_eq_sq (Z := Subring.center A)
    (R := A) Subtype.val_injective hp fun x hx => ⟨⟨x, Subring.mem_center_iff.mpr hx⟩, rfl⟩
  refine ⟨c, N, hc, hN, fun K _ _ hK => ?_⟩
  obtain ⟨h1, h2⟩ := hAz K (isUnit_iff_ne_zero.mpr hK)
  exact ⟨h1, h2.trans hsq⟩

/-- The maximal spectrum of the centre of an affine almost Azumaya algebra is an irreducible
topological space. -/
theorem irreducibleSpace_maximalSpectrum_center (h : IsAffineAlmostAzumaya k A) :
    IrreducibleSpace (MaximalSpectrum (Subalgebra.center k A)) := by
  have hZ := isDomain_center h
  have hZfg := finiteType_center h
  have hJ : IsJacobsonRing (Subalgebra.center k A) := isJacobsonRing_of_finiteType (A := k)
  have hne : Nonempty (MaximalSpectrum (Subalgebra.center k A)) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (Subalgebra.center k A)
    exact ⟨⟨m, hm⟩⟩
  refine { isPreirreducible_univ := fun U V hU hV hUne hVne => ?_, toNonempty := hne }
  obtain ⟨m, -, hm⟩ := hUne
  obtain ⟨m', -, hm'⟩ := hVne
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨_, ⟨d, rfl⟩, hd, hdW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hm hW
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd (Ideal.zero_mem _)
  obtain ⟨m'', hm''V, hm''d⟩ :=
    (Unicity.dense_setOf_notMem_asIdeal_of_isJacobsonRing hd0).inter_open_nonempty V hV
      ⟨m', hm'⟩
  exact ⟨m'', Set.mem_univ _, hdW hm''d, hm''V⟩

/-- The square of the PI-degree of an affine almost Azumaya algebra is the dimension of its
base change to the field of fractions of its centre, and the PI-degree is positive. -/
theorem piDegree_sq_eq_finrank_fractionRing (h : IsAffineAlmostAzumaya k A) :
    0 < Ring.piDegreeB A ∧ Ring.piDegreeB A ^ 2 =
      Module.finrank (FractionRing (Subalgebra.center k A))
        (TensorProduct (Subalgebra.center k A) (FractionRing (Subalgebra.center k A)) A) := by
  have hZ := isDomain_center h
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  have := Module.Finite.subringCenter_of_subalgebraCenter k A
  obtain ⟨N, hN, hrank⟩ := Unicity.exists_rankOverCenter_eq_sq hp
  have hD : Ring.piDegreeB A = N := by
    rw [Ring.piDegreeB, hrank, Cardinal.toNat_natCast, Nat.sqrt_eq']
  rw [hD]
  refine ⟨hN, ?_⟩
  have h2 := Unicity.rankOverCenter_eq_finrank_fractionRing k (R := A)
  rw [hrank] at h2
  exact_mod_cast h2

/-- An affine almost Azumaya algebra satisfies a polynomial identity: with `D` its PI-degree,
the alternating sum over all orderings of the products of more than `D ^ 2` elements vanishes. -/
theorem standard_identity (h : IsAffineAlmostAzumaya k A) (n : ℕ) (hn : Ring.piDegreeB A ^ 2 < n)
    (x : Fin n → A) :
    ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • (List.ofFn fun i => x (σ i)).prod = 0 := by
  have hZ := isDomain_center h
  have hD := (piDegree_sq_eq_finrank_fractionRing h).2
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  let _ : Algebra (Subalgebra.center k A) A := Algebra.ofModule
    (fun z x y => mul_assoc (z : A) x y)
    (fun z x y => by
      change x * ((z : A) * y) = (z : A) * (x * y)
      rw [← mul_assoc, Subalgebra.mem_center_iff.mp z.2 x, mul_assoc])
  have htf : Module.IsTorsionFree (Subalgebra.center k A) A :=
    Module.IsTorsionFree.of_smul_eq_zero (Unicity.center_smul_eq_zero_of_prime hp)
  have hdep : ¬ LinearIndependent (Subalgebra.center k A) x := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [(TensorProduct.isBaseChange (Subalgebra.center k A) A
      (FractionRing (Subalgebra.center k A))).finrank_eq] at hD
    simp at h1
    omega
  have := Capelli.capelliSum_eq_zero_of_not_linearIndependent (C := Subalgebra.center k A) x
    (fun _ => 1) hdep
  simpa [Capelli.capelliSum] using this

end Consequences

section Representations

variable {k : Type*} [Field k] [IsAlgClosed k] {A : Type*} [Ring A] [Algebra k A]

/-- Irreducible representations of an affine almost Azumaya algebra `A` over an algebraically
closed field, with centre `Z`.  The map sending a class of irreducible representations to the
kernel of its central character is onto the maximal spectrum of `Z`; no irreducible
representation has dimension more than the PI-degree; and there is a dense open set `U` of
maximal ideals of `Z` such that two classes with the same image in `U` are equal and have
dimension the PI-degree, and such that every module on which `Z` acts through a character with
kernel in `U` is semisimple. -/
theorem irrep_of_isAffineAlmostAzumaya (h : IsAffineAlmostAzumaya k A) :
    Function.Surjective
        (fun x : MatrixRep.Irrep k A => AlgHom.kerMaximal k _ x.centralCharacter) ∧
      (∀ x : MatrixRep.Irrep k A, x.dim ≤ Ring.piDegreeB A) ∧
      ∃ U : Set (MaximalSpectrum (Subalgebra.center k A)), IsOpen U ∧ Dense U ∧
        (∀ x₁ x₂ : MatrixRep.Irrep k A,
          AlgHom.kerMaximal k _ x₁.centralCharacter = AlgHom.kerMaximal k _ x₂.centralCharacter →
          AlgHom.kerMaximal k _ x₁.centralCharacter ∈ U →
          x₁ = x₂ ∧ x₁.dim = Ring.piDegreeB A) ∧
        (∀ (M : Type*) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
          (τ : Subalgebra.center k A →ₐ[k] k),
          (∀ (z : Subalgebra.center k A) (m : M), (z : A) • m = τ z • m) →
          AlgHom.kerMaximal k _ τ ∈ U → IsSemisimpleModule A M) := by
  have hZ := isDomain_center h
  have hZfg := finiteType_center h
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  obtain ⟨N, c, hNpos, hc, hrank, hsurj, hle, huniq, hss⟩ := Unicity.exists_irrep_unicity k A hp
  have hD : Ring.piDegreeB A = N := by
    rw [Ring.piDegreeB, hrank, Cardinal.toNat_natCast, Nat.sqrt_eq']
  rw [hD]
  refine ⟨fun m => ?_, hle, {m | c ∉ m.asIdeal}, Unicity.isOpen_setOf_notMem_asIdeal _ c,
    Unicity.dense_setOf_notMem_asIdeal k _ hc, fun x₁ x₂ h12 h1 => ?_,
    fun M _ _ _ _ τ hchar hτ => ?_⟩
  · obtain ⟨τ, rfl⟩ := Unicity.surjective_kerMaximal k _ m
    obtain ⟨y, rfl⟩ := hsurj τ
    exact ⟨y, rfl⟩
  · exact huniq x₁ x₂ (Unicity.injective_kerMaximal k _ h12) h1
  · exact hss M τ hchar hτ

/-- If `r` elements span an affine almost Azumaya algebra over its centre, every character of
the centre is the central character of at least one and at most `r` classes of irreducible
representations. -/
theorem encard_centralCharacter_preimage (h : IsAffineAlmostAzumaya k A) (r : ℕ) (x : Fin r → A)
    (hx : Submodule.span (Subalgebra.center k A) (Set.range x) = ⊤)
    (τ : Subalgebra.center k A →ₐ[k] k) :
    1 ≤ (MatrixRep.Irrep.centralCharacter (k := k) (R := A) ⁻¹' {τ}).encard ∧
      (MatrixRep.Irrep.centralCharacter (k := k) (R := A) ⁻¹' {τ}).encard ≤ r := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  obtain ⟨N, c, hNpos, hc, hrank, hsurj, hle, huniq, -⟩ :=
    Unicity.exists_irrep_unicity.{_, _, 0} k A hp
  refine ⟨?_, MatrixRep.Irrep.encard_centralCharacter_preimage_le x hx τ⟩
  obtain ⟨y, hy⟩ := hsurj τ
  exact Set.one_le_encard_iff_nonempty.mpr ⟨y, hy⟩

/-- There is a nonzero central element `c` of an affine almost Azumaya algebra such that two
classes of irreducible representations with the same central character, not vanishing at `c`,
are equal and have dimension the PI-degree. -/
theorem exists_center_ne_zero_unicity (h : IsAffineAlmostAzumaya k A) :
    ∃ c : Subalgebra.center k A, c ≠ 0 ∧ ∀ x₁ x₂ : MatrixRep.Irrep k A,
      x₁.centralCharacter = x₂.centralCharacter → x₁.centralCharacter c ≠ 0 →
        x₁ = x₂ ∧ x₁.dim = Ring.piDegreeB A := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  obtain ⟨N, c, hNpos, hc, hrank, hsurj, hle, huniq, -⟩ :=
    Unicity.exists_irrep_unicity.{_, _, 0} k A hp
  have hD : Ring.piDegreeB A = N := by
    rw [Ring.piDegreeB, hrank, Cardinal.toNat_natCast, Nat.sqrt_eq']
  rw [hD]
  exact ⟨c, hc, huniq⟩

end Representations

end AlmostAzumayaSanity
