/-
Tests for the Frobenius–Perron dimensions of objects and of fusion categories.
-/
import Canon.Lemmas.Grothendieck.PerronValues
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.Grothendieck.FusionRuleValues
import Canon.TensorCat.FPdim
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.PerronFrobenius.FusionRing

/-!
# Tests for Frobenius–Perron dimensions in tensor categories

* Finite-dimensional vector spaces: `FPdim V = dim V`, and the category has dimension `1`.
* Representations of a finite group over any field (Etingof–Gelaki–Nikshych–Ostrik, Example
  4.5.5): `FPdim V = dim V`, semisimple or not; the complex numbers as a real representation of
  the fourth roots of unity are a simple object of dimension `2`, and in that category the squares
  of the dimensions of the simple objects add up to more than the order `4` of the group, which is
  why `FPdimCat` asks for an algebraically closed field. The representations of the group of order
  two over an algebraically closed field in which `2 ≠ 0` form a fusion category of dimension `2`.
* In a fusion category `FPdim` is the largest non-negative eigenvalue, it is the dimension of the
  class in the Grothendieck ring with its basis of simple classes, it is multiplicative, additive
  on short exact sequences, at least `1` on non-zero objects, equal on an object and its dual,
  an algebraic integer that on a simple object dominates its conjugates (Proposition 3.3.4),
  preserved by exact monoidal functors (Proposition 4.5.7), and `1` on invertible objects; an
  object of dimension `1` has a dual that inverts its class.
* `FPdimCat` of a fusion category over an algebraically closed field is a finite sum, does not
  depend on the representatives of the simple classes, is the dimension of the Grothendieck
  ring (Remark 6.1.8), is an algebraic integer, is at least the number of simple classes, and
  equals it exactly when all simple objects have dimension `1`; `FPdimCat k C - 1` is totally
  non-negative (the remark after Definition 3.3.12), and under a surjective tensor functor
  between fusion categories the dimension of the target is at most that of the source and
  divides it in the algebraic integers (Proposition 3.3.13 (3), Corollary 6.2.2).
* Values that are not integers: in a Fibonacci category the object `τ` has dimension the golden
  ratio and the category has dimension `(5 + √5) / 2`; in the Tambara–Yamagami category of a
  finite abelian group `A` the non-invertible simple object has dimension `√|A|` and the
  category has dimension `2 |A|`.
-/

namespace TensorCat

namespace FPdimSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u v' u'

attribute [local instance] fgModuleCat_isFusion fdRep_isFusion Witnesses.neZero_card_muFour
  FSymbol.Fibonacci.Fib.isFusion TambaraYamagami.isFusion

/-! ### Every monoidal category with zero morphisms -/

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The Frobenius–Perron dimension of an object is non-negative. -/
theorem FPdim_nonneg (X : C) : 0 ≤ FPdim X :=
  ZPlusRingB.perronEigenvalue_nonneg _

/-- Isomorphic objects have the same Frobenius–Perron dimension. -/
theorem FPdim_eq_of_iso {X Y : C} (e : X ≅ Y) : FPdim X = FPdim Y :=
  GrothendieckRing.perronEigenvalue_mk_eq_of_iso e

/-- A zero object has Frobenius–Perron dimension `0`. -/
theorem FPdim_of_isZero {X : C} (h : IsZero X) : FPdim X = 0 :=
  GrothendieckRing.perronEigenvalue_mk_of_isZero h

end ZeroMorphisms

/-! ### Vector spaces -/

section Vec

variable (k : Type w) [Field k]

/-- The Frobenius–Perron dimension of a finite-dimensional vector space is its dimension. -/
theorem FPdim_fgModuleCat (V : FGModuleCat.{w} k) : FPdim V = finrank k V :=
  GrothendieckRing.perronEigenvalue_mk_fgModuleCat k V

/-- The fusion category of finite-dimensional vector spaces over an algebraically closed field
has Frobenius–Perron dimension `1`. -/
theorem FPdimCat_fgModuleCat [IsAlgClosed k] : FPdimCat k (FGModuleCat.{w} k) = 1 :=
  GrothendieckRing.finsum_simpleClass_fgModuleCat k

end Vec

/-- The unit object of the category of rational vector spaces has dimension `1`. -/
theorem FPdim_unit_rat : FPdim (𝟙_ (FGModuleCat.{0} ℚ)) = 1 := by
  rw [FPdim_fgModuleCat, GrothendieckRing.fgModuleCat_finrank_unit, Nat.cast_one]

/-- The rational plane has Frobenius–Perron dimension `2`. -/
theorem FPdim_rat_plane : FPdim (FGModuleCat.of ℚ (Fin 2 → ℚ)) = 2 := by
  rw [FPdim_fgModuleCat]
  have h : finrank ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)) = 2 := by
    change finrank ℚ (Fin 2 → ℚ) = 2
    simp
  rw [h, Nat.cast_ofNat]

/-- The category of complex vector spaces has Frobenius–Perron dimension `1`. -/
theorem FPdimCat_complex : FPdimCat ℂ (FGModuleCat.{0} ℂ) = 1 :=
  FPdimCat_fgModuleCat ℂ

/-! ### Representations of finite groups -/

section Rep

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- The Frobenius–Perron dimension of a representation of a finite group whose order is
invertible in `k` is its dimension. -/
theorem FPdim_fdRep (V : FDRep k G) : FPdim V = finrank k V :=
  GrothendieckRing.perronEigenvalue_mk_fdRep V

/-- The Frobenius–Perron dimension of the category of representations of a finite group whose
order is invertible in the algebraically closed field `k` is the sum of the squares of the
dimensions of the simple representations, one for each isomorphism class. -/
theorem FPdimCat_fdRep [IsAlgClosed k] :
    FPdimCat k (FDRep k G) = ∑ᶠ a : SimpleClass (FDRep k G), (finrank k a.out : ℝ) ^ 2 :=
  GrothendieckRing.finsum_simpleClass_fdRep_pow 2

end Rep

/-- An object of finite length has non-zero morphisms to finitely many simple objects only, up to
isomorphism. -/
theorem exists_simple_quotients {C : Type u} [Category.{v} C] [Abelian C] {Y : C}
    (h : HasFiniteLength Y) :
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧
      ∀ (X : C) (f : Y ⟶ X), Simple X → f ≠ 0 → ∃ i, Nonempty (X ≅ S i) := by
  induction h with
  | zero Y hY =>
    exact ⟨0, Fin.elim0, fun i => i.elim0, fun X f _ hf => (hf (hY.eq_of_src _ _)).elim⟩
  | @step X' Y Z i p w _ hp _ hZ ih =>
    obtain ⟨n, S, hS, hX⟩ := ih
    refine ⟨n + 1, Fin.cons Z S, fun j => ?_, fun X f hs hf => ?_⟩
    · cases j using Fin.cases <;> simp [hZ, hS]
    · by_cases h0 : i ≫ f = 0
      · obtain ⟨hp⟩ := hp
        obtain ⟨g, hg⟩ : ∃ g : Z ⟶ X, p ≫ g = f := by
          obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' hp f h0
          exact ⟨g, hg⟩
        have : IsIso g := isIso_of_hom_simple fun h => hf (by rw [← hg, h, comp_zero])
        exact ⟨0, ⟨(asIso g).symm⟩⟩
      · obtain ⟨j, e⟩ := hX X (i ≫ f) hs h0
        exact ⟨j.succ, e⟩

/-- Representations of a finite group over any field, also one in which the order of the group is
zero and the category is not semisimple: the Frobenius–Perron dimension is the dimension. -/
theorem FPdim_fdRep_of_finite {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
    (V : FDRep k G) : FPdim V = finrank k V := by
  obtain ⟨n, S, hS, hX⟩ := exists_simple_quotients
    (induction_simple_extension_of_faithful_exact (Action.forget (FGModuleCat k) G)
      HasFiniteLength.zero (fun i p w hi hp hX hZ => HasFiniteLength.step i p w hi hp hX hZ)
      (FDRep.of (Representation.leftRegular k G)))
  refine GrothendieckRing.perronEigenvalue_mk_eq_finrank_obj (Action.forget (FGModuleCat k) G) S hS
    (fun X hs => ?_) V
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp (fdRep_finrank_pos X (Simple.not_isZero X))
  exact hX X (fdRepOrbitHom X x) hs fun h0 => hx (by
    rw [← fdRepLin_orbitHom X x, h0, fdRepLin_zero]; rfl)

/-- The complex numbers, as a real representation of the group of fourth roots of unity, are
a simple object. -/
theorem simple_complexLine : Simple Witnesses.complexLine :=
  Witnesses.simple_complexLine

/-- The complex numbers, as a real representation of the group of fourth roots of unity, have
Frobenius–Perron dimension `2`. -/
theorem FPdim_complexLine : FPdim Witnesses.complexLine = 2 :=
  Witnesses.perronEigenvalue_mk_complexLine

/-- Over an algebraically closed field in which the order `2` of the group is not zero, the
fusion category of representations of the group of order two has two simple objects up to
isomorphism, both of dimension `1`, and Frobenius–Perron dimension `2`. -/
theorem FPdimCat_fdRep_units_int {k : Type} [Field k] [IsAlgClosed k]
    [NeZero (Nat.card ℤˣ : k)] :
    FPdimCat k (FDRep k ℤˣ) = 2 := by
  have h2 : (2 : k) ≠ 0 := by
    have h := NeZero.ne (Nat.card ℤˣ : k)
    rwa [Nat.card_eq_fintype_card, Fintype.card_units_int, Nat.cast_ofNat] at h
  exact GrothendieckRing.finsum_simpleClass_fdRep_units_int_pow h2 2

/-- The order of the group with two elements is not zero in the complex numbers. -/
theorem neZero_card_units_int_complex : NeZero (Nat.card ℤˣ : ℂ) :=
  ⟨by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]; norm_num⟩

attribute [local instance] neZero_card_units_int_complex

/-- The fusion category of complex representations of the group of order two has
Frobenius–Perron dimension `2`, the order of the group. -/
theorem FPdimCat_fdRep_complex_units_int : FPdimCat ℂ (FDRep ℂ ℤˣ) = 2 :=
  FPdimCat_fdRep_units_int

/-! ### Fusion categories -/

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k

/-- **The largest eigenvalue.** In a fusion category the set of the non-negative real
eigenvalues of left multiplication by the class of an object on the Grothendieck ring tensored
with `ℝ` has a greatest element, and it is the Frobenius–Perron dimension of the object. -/
theorem isGreatest_FPdim (X : C) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (GrothendieckRing C) (GrothendieckRing.mk X)).baseChange ℝ) r}
      (FPdim X) := by
  classical
  obtain ⟨b, -, hb, hz, -⟩ := GrothendieckRing.exists_basis_isTransitiveZPlusRing k (C := C)
  have := GrothendieckRing.finite_of_isFusion k b hb
  cases nonempty_fintype (SimpleClass C)
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  exact ZPlusRingB.isGreatest_eigenvalues_mul b (GrothendieckRing.mk X) fun j l =>
    ZPlusRingB.repr_mul_basis_nonneg b hz
      (GrothendieckRing.repr_mk_nonneg_of_isFusion k b hb X) j l

/-- **The dimension through the ring.** In a fusion category the Frobenius–Perron dimension
of an object is the Frobenius–Perron dimension of its class in the Grothendieck ring, for
every basis of that ring formed by the classes of the simple objects. -/
theorem FPdim_eq_FPdim_mk {ι : Type*} (b : Basis ι ℤ (GrothendieckRing C))
    (hb : Set.range b = GrothendieckRing.simpleClasses C) (X : C) :
    FPdim X = ZPlusRingB.FPdim b (GrothendieckRing.mk X) :=
  GrothendieckRing.perronEigenvalue_mk_eq_FPdim k b hb X

/-- **Multiplicativity.** In a fusion category, `FPdim (X ⊗ Y) = FPdim X * FPdim Y`. -/
theorem FPdim_tensor (X Y : C) : FPdim (X ⊗ Y) = FPdim X * FPdim Y :=
  GrothendieckRing.perronEigenvalue_mk_tensor_of_isFusion k X Y

/-- In a fusion category the unit object has Frobenius–Perron dimension `1`. -/
theorem FPdim_unit : FPdim (𝟙_ C) = 1 :=
  GrothendieckRing.perronEigenvalue_mk_unit_of_isFusion k

/-- **Additivity.** In a fusion category, `FPdim` is additive on short exact sequences. -/
theorem FPdim_shortExact {T : ShortComplex C} (hT : T.ShortExact) :
    FPdim T.X₂ = FPdim T.X₁ + FPdim T.X₃ :=
  GrothendieckRing.perronEigenvalue_mk_shortExact_of_isFusion k hT

/-- In a fusion category a non-zero object has Frobenius–Perron dimension at least `1`. -/
theorem one_le_FPdim (X : C) (hX : ¬ IsZero X) : 1 ≤ FPdim X :=
  GrothendieckRing.one_le_perronEigenvalue_mk_of_isFusion k X hX

/-- In a fusion category an object is zero exactly when its Frobenius–Perron dimension
is `0`. -/
theorem FPdim_eq_zero_iff (X : C) : FPdim X = 0 ↔ IsZero X := by
  constructor
  · intro h
    by_contra hX
    have h1 := one_le_FPdim k X hX
    rw [h] at h1
    exact absurd h1 (by norm_num)
  · exact FPdim_of_isZero

/-- **Duals.** In a fusion category an object and a dual of it have the same Frobenius–Perron
dimension. -/
theorem FPdim_eq_of_exactPairing (X Y : C) [ExactPairing X Y] : FPdim Y = FPdim X :=
  GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k X Y

/-- **The Frobenius–Perron dimension is a character**: in a fusion category it is the
restriction to classes of objects of a ring homomorphism from the Grothendieck ring to the
reals. -/
theorem exists_ringHom_eq_FPdim :
    ∃ χ : GrothendieckRing C →+* ℝ, ∀ X : C, χ (GrothendieckRing.mk X) = FPdim X :=
  GrothendieckRing.exists_ringHom_eq_perronEigenvalue_mk_of_isFusion k

/-- **Uniqueness of the dimension character.** In a fusion category, a ring homomorphism from
the Grothendieck ring to the reals that is non-negative on the classes of the simple objects
is the Frobenius–Perron dimension. -/
theorem FPdim_eq_of_ringHom_nonneg (χ : GrothendieckRing C →+* ℝ)
    (hχ : ∀ X : C, Simple X → 0 ≤ χ (GrothendieckRing.mk X)) (X : C) :
    FPdim X = χ (GrothendieckRing.mk X) :=
  GrothendieckRing.perronEigenvalue_mk_eq_of_ringHom_nonneg k χ hχ X

/-- **Integrality.** In a fusion category every Frobenius–Perron dimension is an algebraic
integer. -/
theorem isIntegral_FPdim (X : C) : IsIntegral ℤ (FPdim X) :=
  GrothendieckRing.isIntegral_perronEigenvalue_mk k X

/-- **Domination of the conjugates** (Etingof–Gelaki–Nikshych–Ostrik, Proposition 3.3.4 (1)).
In a fusion category, every complex root of the minimal polynomial over `ℤ` of the
Frobenius–Perron dimension of a simple object has absolute value at most that dimension. -/
theorem norm_le_FPdim_of_aeval_minpoly (X : C) [Simple X] {z : ℂ}
    (hz : Polynomial.aeval z (minpoly ℤ (FPdim X)) = 0) : ‖z‖ ≤ FPdim X := by
  obtain ⟨b, hb', hb, hZ, -⟩ := GrothendieckRing.exists_basis_isTransitiveZPlusRing k (C := C)
  have := GrothendieckRing.finite_of_isFusion k b hb
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  have h1 : FPdim X = ZPlusRingB.FPdim b (b (SimpleClass.mk X)) := by
    rw [hb', ← FPdim_eq_of_iso e]
    exact GrothendieckRing.perronEigenvalue_mk_eq_FPdim k b hb _
  rw [h1] at hz ⊢
  exact ZPlusRingB.norm_le_FPdim_basis_of_aeval_minpoly b hZ _ hz

/-- **Invertible objects have dimension `1`.** In a fusion category, if `X ⊗ Y` is isomorphic
to the unit object then `FPdim X = 1`. -/
theorem FPdim_eq_one_of_tensor_iso_unit {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) : FPdim X = 1 := by
  have h1 : FPdim X * FPdim Y = 1 := by
    rw [← FPdim_tensor k, FPdim_eq_of_iso e, FPdim_unit k]
  have hX0 : ¬ IsZero X := fun h => by
    rw [FPdim_of_isZero h, zero_mul] at h1
    exact zero_ne_one h1
  have hY0 : ¬ IsZero Y := fun h => by
    rw [FPdim_of_isZero h, mul_zero] at h1
    exact zero_ne_one h1
  have hX := one_le_FPdim k X hX0
  have hY := one_le_FPdim k Y hY0
  nlinarith

/-- **Objects of dimension `1` are invertible in the Grothendieck ring.** In a fusion category,
if `FPdim X = 1` and `Y` is a dual of `X`, then `[X] * [Y] = 1`. -/
theorem mk_mul_mk_eq_one_of_FPdim_eq_one (X Y : C) [ExactPairing X Y] (h : FPdim X = 1) :
    (GrothendieckRing.mk X * GrothendieckRing.mk Y : GrothendieckRing C) = 1 := by
  have hX0 : ¬ IsZero X := fun h0 => by
    rw [FPdim_of_isZero h0] at h
    exact zero_ne_one h
  have hunit := IsFusion.simple_unit k C
  have hmp := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨W, hW⟩ := GrothendieckRing.exists_mk_tensor_eq_one_add X Y hX0
  have hT : FPdim (X ⊗ Y) = 1 := by
    rw [FPdim_tensor k, FPdim_eq_of_exactPairing k X Y, h, mul_one]
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_FPdim k (C := C)
  have hWdim : FPdim W = 0 := by
    have h2 := congrArg χ hW
    rw [map_add, map_one, hχ, hχ, hT] at h2
    linarith
  have hW0 : IsZero W := (FPdim_eq_zero_iff k W).1 hWdim
  rw [← GrothendieckRing.mk_tensor, hW, GrothendieckRing.mk_eq_zero_of_isZero hW0, add_zero]

/-- **Objects of dimension `1` are invertible.** In a fusion category, if `FPdim X = 1` and `Y`
is a dual of `X`, then the coevaluation `𝟙 ⟶ X ⊗ Y` and the evaluation `Y ⊗ X ⟶ 𝟙` are
isomorphisms. -/
theorem isIso_coevaluation_evaluation_of_FPdim_eq_one (X Y : C) [ExactPairing X Y]
    (h : FPdim X = 1) : IsIso (η_ X Y) ∧ IsIso (ε_ X Y) :=
  GrothendieckRing.isIso_coevaluation_evaluation_of_perronEigenvalue_mk_eq_one k X Y h

/-- In a fusion category an object of Frobenius–Perron dimension `1` has a tensor inverse. -/
theorem exists_tensor_iso_unit_of_FPdim_eq_one (X : C) (h : FPdim X = 1) :
    ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) := by
  obtain ⟨Y, hY, h1, h2⟩ :=
    GrothendieckRing.exists_exactPairing_isIso_of_perronEigenvalue_mk_eq_one k X h
  exact ⟨Y, ⟨(asIso (η_ X Y)).symm⟩, ⟨asIso (ε_ X Y)⟩⟩

/-- **Integrality of the dimension of the category.** The Frobenius–Perron dimension of a
fusion category is an algebraic integer. -/
theorem isIntegral_FPdimCat [IsAlgClosed k] : IsIntegral ℤ (FPdimCat k C) :=
  finsum_induction _ isIntegral_zero (fun _ _ => IsIntegral.add)
    fun a => (isIntegral_FPdim k a.out).pow 2

/-- **Pointed categories.** All simple objects of a fusion category have Frobenius–Perron
dimension `1` exactly when the Frobenius–Perron dimension of the category is its rank. -/
theorem forall_simple_FPdim_eq_one_iff [IsAlgClosed k] :
    (∀ X : C, Simple X → FPdim X = 1) ↔ FPdimCat k C = rank C :=
  GrothendieckRing.forall_simple_perronEigenvalue_mk_eq_one_iff k

/-- **A finite sum.** A fusion category has finitely many isomorphism classes of simple
objects, and its Frobenius–Perron dimension is the sum of the squares of the dimensions over
them. -/
theorem FPdimCat_eq_sum [IsAlgClosed k] [Fintype (SimpleClass C)] :
    FPdimCat k C = ∑ a : SimpleClass C, FPdim a.out ^ 2 :=
  finsum_eq_sum_of_fintype _

/-- The Frobenius–Perron dimension of a fusion category is non-negative. -/
theorem FPdimCat_nonneg [IsAlgClosed k] : 0 ≤ FPdimCat k C :=
  finsum_nonneg fun _ => sq_nonneg _

/-- The isomorphism classes of simple objects of a fusion category are finitely many. -/
theorem finite_simpleClass : Finite (SimpleClass C) :=
  SimpleClass.finite_of_isFiniteAbelian k C

/-- The Frobenius–Perron dimension of a fusion category can be computed with any
representatives of the isomorphism classes of simple objects. -/
theorem FPdimCat_eq_finsum_of_iso [IsAlgClosed k] (r : SimpleClass C → C)
    (hr : ∀ a, Nonempty (r a ≅ a.out)) :
    FPdimCat k C = ∑ᶠ a : SimpleClass C, FPdim (r a) ^ 2 :=
  finsum_congr fun a => by
    obtain ⟨e⟩ := hr a
    rw [FPdim_eq_of_iso e]

/-- **The two Frobenius–Perron dimensions agree.** For a fusion category `C`, `FPdimCat k C`
is the Frobenius–Perron dimension of the Grothendieck ring of `C` with its basis formed by the
classes of the simple objects. -/
theorem exists_basis_FPdimCat_eq_FPdimRing [IsAlgClosed k] :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C),
      (∀ a, b a = GrothendieckRing.mk a.out) ∧ FPdimCat k C = ZPlusRingB.FPdimRing b :=
  GrothendieckRing.exists_basis_finsum_sq_eq_FPdimRing k

/-- The Frobenius–Perron dimension of a fusion category is at least its rank. -/
theorem rank_le_FPdimCat [IsAlgClosed k] : (rank C : ℝ) ≤ FPdimCat k C :=
  GrothendieckRing.natCard_simpleClass_le_finsum_sq k

/-- The Frobenius–Perron dimension of a fusion category is at least `1`. -/
theorem one_le_FPdimCat [IsAlgClosed k] : 1 ≤ FPdimCat k C := by
  have h := rank_le_FPdimCat k (C := C)
  have hfin := SimpleClass.finite_of_isFiniteAbelian k C
  have hne : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  have h1 : 1 ≤ rank C := Nat.card_pos
  have h2 : (1 : ℝ) ≤ rank C := by exact_mod_cast h1
  linarith

end Fusion

/-! ### A field that is not algebraically closed -/

/-- **Why `FPdimCat` asks for an algebraically closed field.** The group of fourth roots of
unity has order `4`, but over the real numbers the squares of the Frobenius–Perron dimensions
of its simple representations add up to more than `4`: the complex numbers are a simple
representation of dimension `2`.  Over such a field the sum of the squares is not the
dimension of the regular representation. -/
theorem card_muFour_lt_finsum_FPdim_sq :
    (Nat.card Witnesses.MuFour : ℝ) <
      ∑ᶠ a : SimpleClass (FDRep ℝ Witnesses.MuFour), FPdim a.out ^ 2 := by
  classical
  have hcard : Nat.card Witnesses.MuFour = 4 := Complex.card_rootsOfUnity 4
  have := finite_simpleClass ℝ (C := FDRep ℝ Witnesses.MuFour)
  cases nonempty_fintype (SimpleClass (FDRep ℝ Witnesses.MuFour))
  have hunit : Simple (𝟙_ (FDRep ℝ Witnesses.MuFour)) := IsFusion.simple_unit ℝ _
  have hW := Witnesses.simple_complexLine
  obtain ⟨a₁, h1⟩ : ∃ a : SimpleClass (FDRep ℝ Witnesses.MuFour), FPdim a.out = 1 := by
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ (FDRep ℝ Witnesses.MuFour))
    exact ⟨_, by rw [FPdim_eq_of_iso e, FPdim_unit ℝ]⟩
  obtain ⟨a₂, h2⟩ : ∃ a : SimpleClass (FDRep ℝ Witnesses.MuFour), FPdim a.out = 2 := by
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Witnesses.complexLine
    exact ⟨_, by rw [FPdim_eq_of_iso e, FPdim_complexLine]⟩
  have hne : a₁ ≠ a₂ := fun h => by
    rw [h, h2] at h1
    norm_num at h1
  have key : ∀ {α : Type _} [Fintype α] (f : α → ℝ), (∀ a, 0 ≤ f a) → ∀ a b : α, a ≠ b →
      f a + f b ≤ ∑ x, f x := by
    intro α _ f hf a b hab
    calc f a + f b = ∑ x ∈ {a, b}, f x := (Finset.sum_pair hab).symm
      _ ≤ ∑ x, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hf x
  have h5 := key (fun a : SimpleClass (FDRep ℝ Witnesses.MuFour) => FPdim a.out ^ 2)
    (fun _ => sq_nonneg _) a₁ a₂ hne
  simp only [h1, h2] at h5
  rw [finsum_eq_sum_of_fintype, hcard]
  refine lt_of_lt_of_le ?_ h5
  norm_num

/-! ### Fibonacci and Tambara–Yamagami categories -/

/-- Over an algebraically closed field there are parameters of a Fibonacci category. -/
theorem nonempty_fibonacci_datum (k : Type) [Field k] [IsAlgClosed k] :
    Nonempty (FSymbol.Fibonacci.Datum k) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial k) (by
      have h : (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial k).degree = 2 := by
        compute_degree!
      rw [h]
      exact two_ne_zero)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_eq_mul_self a
  refine ⟨⟨a, b, hb.symm, ?_⟩⟩
  have h1 : a ^ 2 + a - 1 = 0 := by simpa using ha
  linear_combination h1

/-- **The golden ratio.** In a Fibonacci category over an algebraically closed field, the simple
object `τ` with `τ ⊗ τ ≅ 𝟙 ⊕ τ` has Frobenius–Perron dimension the golden ratio. -/
theorem FPdim_fibonacci {k : Type} [Field k] [IsAlgClosed k] (d : FSymbol.Fibonacci.Datum k) :
    FPdim (FSymbol.Fibonacci.Fib.obj d 1) = Real.goldenRatio :=
  GrothendieckRing.perronEigenvalue_mk_fib_one d

/-- The Frobenius–Perron dimension of the object `τ` of a Fibonacci category is not an
integer. -/
theorem FPdim_fibonacci_ne_intCast {k : Type} [Field k] [IsAlgClosed k]
    (d : FSymbol.Fibonacci.Datum k) (n : ℤ) : FPdim (FSymbol.Fibonacci.Fib.obj d 1) ≠ n :=
  GrothendieckRing.perronEigenvalue_mk_fib_one_ne_intCast d n

/-- A Fibonacci category over an algebraically closed field has Frobenius–Perron dimension
`φ + 2 = 1 + φ ^ 2`, for the golden ratio `φ`. -/
theorem FPdimCat_fibonacci {k : Type} [Field k] [IsAlgClosed k] (d : FSymbol.Fibonacci.Datum k) :
    FPdimCat k (FSymbol.Fibonacci.Fib d) = Real.goldenRatio + 2 :=
  GrothendieckRing.finsum_simpleClass_fib_sq d

/-- The Frobenius–Perron dimension of a Fibonacci category is `(5 + √5) / 2`. -/
theorem FPdimCat_fibonacci_eq {k : Type} [Field k] [IsAlgClosed k]
    (d : FSymbol.Fibonacci.Datum k) :
    FPdimCat k (FSymbol.Fibonacci.Fib d) = (5 + √5) / 2 := by
  rw [FPdimCat_fibonacci, Real.goldenRatio]
  ring

/-- **Tambara–Yamagami categories.** In the Tambara–Yamagami category of a finite abelian group
`A` over an algebraically closed field, the non-invertible simple object has Frobenius–Perron
dimension `√|A|`. -/
theorem FPdim_tambaraYamagami {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommGroup A]
    [Fintype A] [DecidableEq A] (d : TambaraYamagami.Datum k A) :
    FPdim ((TambaraYamagami.realization d).X none) = √(Fintype.card A : ℝ) :=
  GrothendieckRing.perronEigenvalue_mk_ty_none d

/-- In a Tambara–Yamagami category the simple objects labelled by the group have
Frobenius–Perron dimension `1`. -/
theorem FPdim_tambaraYamagami_some {k : Type} [Field k] [IsAlgClosed k] {A : Type}
    [CommGroup A] [Fintype A] [DecidableEq A] (d : TambaraYamagami.Datum k A) (a : A) :
    FPdim ((TambaraYamagami.realization d).X (some a)) = 1 :=
  GrothendieckRing.perronEigenvalue_mk_ty_some d a

/-- The Tambara–Yamagami category of a finite abelian group `A` over an algebraically closed
field has Frobenius–Perron dimension `2 |A|`. -/
theorem FPdimCat_tambaraYamagami {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommGroup A]
    [Fintype A] [DecidableEq A] (d : TambaraYamagami.Datum k A) :
    FPdimCat k (TambaraYamagami.TY d).1 = 2 * (Fintype.card A : ℝ) :=
  GrothendieckRing.finsum_simpleClass_ty_sq d

/-! ### Functors -/

section Functor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] (k' : Type w) [Field k'] {D : Type u'} [Category.{v'} D]
  [Preadditive D] [Linear k' D] [MonoidalCategory D] [IsFusion k' D]

include k k'

/-- **Exact monoidal functors preserve Frobenius–Perron dimensions** (Proposition 4.5.7): for a
monoidal functor `F` between fusion categories that preserves zero morphisms, finite limits and
finite colimits, `FPdim (F.obj X) = FPdim X`. -/
theorem FPdim_map_obj (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : C) :
    FPdim (F.obj X) = FPdim X := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_FPdim k' (C := D)
  have h := FPdim_eq_of_ringHom_nonneg k (χ.comp (GrothendieckRing.map F)) (fun Y _ => by
    rw [RingHom.comp_apply, GrothendieckRing.map_mk, hχ]
    exact FPdim_nonneg _) X
  rw [h, RingHom.comp_apply, GrothendieckRing.map_mk, hχ]

end Functor

/-! ### Fusion categories over algebraically closed fields -/

section AlgClosed

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k

/-- **Total non-negativity** (the remark after Definition 3.3.12).  For a fusion category `C`
over an algebraically closed field the number `FPdimCat k C - 1` is totally non-negative: every
complex root of its minimal polynomial over `ℤ`, that is, every conjugate of it, is a
non-negative real number. -/
theorem exists_nonneg_of_aeval_minpoly_FPdimCat_sub_one {z : ℂ}
    (hz : Polynomial.aeval z (minpoly ℤ (FPdimCat k C - 1)) = 0) : ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  obtain ⟨b, hb, hbr, -, -⟩ := GrothendieckRing.exists_basis_isTransitiveZPlusRing k (C := C)
  have h1 : FPdimCat k C = ZPlusRingB.FPdimRing b :=
    finsum_congr fun a => by rw [FPdim, GrothendieckRing.perronEigenvalue_mk_eq_FPdim k b hbr, hb]
  rw [h1] at hz
  exact ZPlusRingB.FusionRing.exists_nonneg_of_aeval_minpoly_FPdimRing_sub_one
    (GrothendieckRing.isFusionRing_of_range_eq k b hbr) hz

end AlgClosed

/-! ### Surjective tensor functors -/

section Surjective

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] (k' : Type w) [Field k'] [IsAlgClosed k']
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k' D] [MonoidalCategory D]
  [IsFusion k' D]

include k k'

/-- **The Grothendieck rings under a surjective tensor functor.** Let `F` be a monoidal functor
between fusion categories over algebraically closed fields that preserves zero morphisms,
finite limits and finite colimits, and suppose every simple object of the target has a non-zero
morphism to the image of some object.  Then the Grothendieck rings are fusion rings with the
bases of simple classes, their Frobenius–Perron dimensions are those of the categories, and the
induced homomorphism has a matrix with non-negative entries in which every basis element of the
target occurs. -/
theorem exists_basis_map_nonneg (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ Y : D, Simple Y → ∃ (X : C) (f : Y ⟶ F.obj X), f ≠ 0) :
    ∃ (b : Basis (SimpleClass C) ℤ (GrothendieckRing C))
      (b' : Basis (SimpleClass D) ℤ (GrothendieckRing D)),
      IsFusionRing b ∧ IsFusionRing b' ∧ FPdimCat k C = ZPlusRingB.FPdimRing b ∧
        FPdimCat k' D = ZPlusRingB.FPdimRing b' ∧
        (∀ a a', 0 ≤ b'.repr (GrothendieckRing.map F (b a)) a') ∧
        ∀ a', ∃ a, b'.repr (GrothendieckRing.map F (b a)) a' ≠ 0 := by
  obtain ⟨b, hb, hbr, -, -⟩ := GrothendieckRing.exists_basis_isTransitiveZPlusRing k (C := C)
  obtain ⟨b', hb', hbr', -, -⟩ := GrothendieckRing.exists_basis_isTransitiveZPlusRing k' (C := D)
  have hrepr : ∀ (Y : D) (a' : SimpleClass D),
      b'.repr (GrothendieckRing.mk Y) a' = (finrank k' (a'.out ⟶ Y) : ℤ) :=
    GrothendieckRing.repr_mk_eq_finrank_hom k' b' (fun a' => a'.simple_out) hb'
  refine ⟨b, b', GrothendieckRing.isFusionRing_of_range_eq k b hbr,
    GrothendieckRing.isFusionRing_of_range_eq k' b' hbr',
    finsum_congr fun a => by rw [FPdim, GrothendieckRing.perronEigenvalue_mk_eq_FPdim k b hbr, hb],
    finsum_congr fun a => by
      rw [FPdim, GrothendieckRing.perronEigenvalue_mk_eq_FPdim k' b' hbr', hb'],
    fun a a' => ?_, fun a' => ?_⟩
  · rw [hb, GrothendieckRing.map_mk, hrepr]
    exact Int.natCast_nonneg _
  · obtain ⟨X, f, hf⟩ := hF a'.out a'.simple_out
    by_contra hcon
    have hzero : ((Finsupp.lapply a').comp b'.repr.toLinearMap).comp
        (GrothendieckRing.map F).toAddMonoidHom.toIntLinearMap = 0 :=
      b.ext fun a => not_not.mp (not_exists.mp hcon a)
    have h0 : b'.repr (GrothendieckRing.map F (GrothendieckRing.mk X)) a' = 0 :=
      LinearMap.congr_fun hzero (GrothendieckRing.mk X)
    rw [GrothendieckRing.map_mk, hrepr] at h0
    have hfin : Module.Finite k' (a'.out ⟶ F.obj X) := IsLocallyFinite.finite_hom _ _
    have : 0 < finrank k' (a'.out ⟶ F.obj X) := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf⟩
    omega

/-- **Divisibility of dimensions** (Proposition 3.3.13 (3); Corollary 6.2.2 for fusion
categories).  If `F` is a surjective tensor functor between fusion categories, that is, every
simple object of the target has a non-zero morphism to the image of some object, then the
quotient of the Frobenius–Perron dimension of the source by that of the target is an algebraic
integer. -/
theorem isIntegral_FPdimCat_div (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ Y : D, Simple Y → ∃ (X : C) (f : Y ⟶ F.obj X), f ≠ 0) :
    IsIntegral ℤ (FPdimCat k C / FPdimCat k' D) := by
  obtain ⟨b, b', hfus, hfus', h1, h2, hf, hsurj⟩ := exists_basis_map_nonneg k k' F hF
  rw [h1, h2]
  exact ZPlusRingB.FusionRing.isIntegral_FPdimRing_div hfus hfus' (GrothendieckRing.map F) hf hsurj

/-- **Monotonicity of dimensions** (Corollary 6.2.2 for fusion categories).  If `F` is a
surjective tensor functor between fusion categories, the Frobenius–Perron dimension of the
target is at most that of the source. -/
theorem FPdimCat_le_of_surjective (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ Y : D, Simple Y → ∃ (X : C) (f : Y ⟶ F.obj X), f ≠ 0) :
    FPdimCat k' D ≤ FPdimCat k C := by
  obtain ⟨b, b', hfus, hfus', h1, h2, hf, hsurj⟩ := exists_basis_map_nonneg k k' F hF
  have := hfus.2.2
  cases nonempty_fintype (SimpleClass C)
  obtain ⟨i₀, hi₀⟩ := hfus.2.1
  obtain ⟨j₀, hj₀⟩ := hfus'.2.1
  have key := ZPlusRingB.FusionRing.map_FPdim_basis hfus hfus' (GrothendieckRing.map F) hf hsurj j₀
  rw [hj₀, ZPlusRingB.FusionRing.FPdim_one hfus', mul_one] at key
  have hone : (1 : ℝ) = (b'.repr (GrothendieckRing.map F (b i₀)) j₀ : ℝ) *
      ZPlusRingB.FPdim b (b i₀) := by
    rw [hi₀, map_one, ZPlusRingB.FusionRing.FPdim_one hfus, ← hj₀, Basis.repr_self,
      Finsupp.single_eq_same, Int.cast_one, mul_one]
  have hle : (1 : ℝ) ≤ ZPlusRingB.FPdimRing b / ZPlusRingB.FPdimRing b' := by
    rw [← key, hone]
    exact Finset.single_le_sum (f := fun i => (b'.repr (GrothendieckRing.map F (b i)) j₀ : ℝ) *
      ZPlusRingB.FPdim b (b i)) (fun i _ => mul_nonneg (Int.cast_nonneg (hf i j₀))
        (zero_le_one.trans (ZPlusRingB.FusionRing.one_le_FPdim_basis hfus i)))
      (Finset.mem_univ i₀)
  have hpos : 0 < ZPlusRingB.FPdimRing b' :=
    one_pos.trans_le (ZPlusRingB.FusionRing.one_le_FPdimRing hfus')
  rw [h1, h2]
  rwa [le_div_iff₀ hpos, one_mul] at hle

end Surjective
end FPdimSanity

end TensorCat
