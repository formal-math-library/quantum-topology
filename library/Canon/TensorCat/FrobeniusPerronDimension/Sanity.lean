/-
Tests for the Frobenius–Perron dimension on a fusion category, as a pair.
-/
import Canon.TensorCat.FrobeniusPerronDimension
import Canon.TensorCat.FPdim.Sanity
import Canon.TambaraYamagami.Datum.Sanity
import Canon.Lemmas.Grothendieck.FibonacciEigenvalue

/-!
# Tests for `TensorCat.frobeniusPerronDimension`

* The two entries are `TensorCat.FPdim` and `TensorCat.FPdimCat`.
* The first entry: its value on `X` is the greatest non-negative real eigenvalue of left
  multiplication by the class of `X`, and no real eigenvalue has a larger absolute value; it is
  the restriction to the classes of objects of exactly
  one ring homomorphism from the Grothendieck ring to `ℝ`, and a ring homomorphism without
  negative values on classes of objects restricts to it; it is at least `1` on non-zero objects,
  `0` on zero objects only, `1` on the unit, multiplicative, and additive on short exact
  sequences.
* The second entry: the sum of the squares of the first entry over any representatives of the
  isomorphism classes of simple objects; at least the number of these classes, with equality
  exactly when all simple objects have dimension `1`.
* Values: vector spaces and representations of a finite group have their dimension, and the
  category of vector spaces has dimension `1`, that of the representations of the group of
  order two has dimension `2`; in a Fibonacci category the object `τ` has the golden ratio `φ`
  for dimension, which is no integer, the object `τ ⊗ τ` has dimension `φ + 1`, the larger of
  two positive eigenvalues, and the category has dimension `(5 + √5) / 2`, which is not its
  number of simple classes; in a Tambara–Yamagami category of a finite abelian group `A`
  the non-invertible simple object has dimension `√|A|` and the category has dimension `2 |A|`.
  Fibonacci categories exist over every algebraically closed field, and Tambara–Yamagami
  categories of every finite abelian group over such a field of characteristic zero.
-/

namespace TensorCat

namespace FrobeniusPerronDimensionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

attribute [local instance] fgModuleCat_isFusion fdRep_isFusion
  FSymbol.Fibonacci.Fib.isFusion TambaraYamagami.isFusion

/-! ### Every fusion category -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The first entry is the Frobenius–Perron dimension of objects, `TensorCat.FPdim`. -/
theorem fst_apply (X : C) : (frobeniusPerronDimension k C).1 X = FPdim X :=
  rfl

/-- The second entry is the Frobenius–Perron dimension of the category, `TensorCat.FPdimCat`. -/
theorem snd_eq : (frobeniusPerronDimension k C).2 = FPdimCat k C :=
  rfl

/-- **The largest eigenvalue.** The set of the non-negative real eigenvalues of left
multiplication by the class of `X` on the Grothendieck ring tensored with `ℝ` has a greatest
element, and it is the value of the first entry on `X`. -/
theorem isGreatest_fst (X : C) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (GrothendieckRing C) (GrothendieckRing.mk X)).baseChange ℝ) r}
      ((frobeniusPerronDimension k C).1 X) :=
  FPdimSanity.isGreatest_FPdim k X

/-- **The spectral radius.** Every real eigenvalue of left multiplication by the class of `X`
on the Grothendieck ring tensored with `ℝ` has absolute value at most the value of the first
entry on `X`, which is itself such an eigenvalue. -/
theorem abs_le_fst (X : C) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (GrothendieckRing C) (GrothendieckRing.mk X)).baseChange ℝ) μ) :
    |μ| ≤ (frobeniusPerronDimension k C).1 X := by
  classical
  obtain ⟨b, -, hb, hz, -⟩ := GrothendieckRing.exists_basis_isTransitiveZPlusRing k (C := C)
  have := GrothendieckRing.finite_of_isFusion k b hb
  cases nonempty_fintype (SimpleClass C)
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  have hf : ∀ i j, 0 ≤ LinearMap.toMatrix (Algebra.TensorProduct.basis ℝ b)
      (Algebra.TensorProduct.basis ℝ b)
      ((LinearMap.mul ℤ (GrothendieckRing C) (GrothendieckRing.mk X)).baseChange ℝ) i j := by
    intro i j
    rw [ZPlusRingB.toMatrix_baseChange_mul, ZPlusRingB.leftMulReal_apply]
    exact_mod_cast ZPlusRingB.repr_mul_basis_nonneg b hz
      (GrothendieckRing.repr_mk_nonneg_of_isFusion k b hb X) j i
  obtain ⟨z, hz0, hzeq⟩ :=
    (PerronFrobenius.hasEigenvalue_iff_exists_mulVec (Algebra.TensorProduct.basis ℝ b) _ μ).1 hμ
  rw [(isGreatest_fst k X).unique
    (PerronFrobenius.isGreatest_eigenvalues (Algebra.TensorProduct.basis ℝ b) _ hf)]
  exact PerronFrobenius.abs_le_perronRoot hf hz0 hzeq

/-- **The ring homomorphism `FPdim : K(C) → ℝ`.** The first entry is the restriction to the
classes of objects of exactly one ring homomorphism from the Grothendieck ring to `ℝ`. -/
theorem existsUnique_ringHom_mk_eq_fst :
    ∃! χ : GrothendieckRing C →+* ℝ,
      ∀ X : C, χ (GrothendieckRing.mk X) = (frobeniusPerronDimension k C).1 X := by
  obtain ⟨χ, hχ⟩ := FPdimSanity.exists_ringHom_eq_FPdim k (C := C)
  exact ⟨χ, hχ, fun ψ hψ => GrothendieckRing.ringHom_ext fun X => (hψ X).trans (hχ X).symm⟩

/-- **Uniqueness.** A ring homomorphism from the Grothendieck ring to `ℝ` that has no negative
value on the class of an object restricts to the first entry. -/
theorem ringHom_mk_eq_fst_of_nonneg (χ : GrothendieckRing C →+* ℝ)
    (hχ : ∀ X : C, 0 ≤ χ (GrothendieckRing.mk X)) (X : C) :
    χ (GrothendieckRing.mk X) = (frobeniusPerronDimension k C).1 X :=
  (FPdimSanity.FPdim_eq_of_ringHom_nonneg k χ (fun X _ => hχ X) X).symm

/-- The first entry is at least `1` on every non-zero object. -/
theorem one_le_fst (X : C) (hX : ¬ IsZero X) : 1 ≤ (frobeniusPerronDimension k C).1 X :=
  FPdimSanity.one_le_FPdim k X hX

/-- The first entry vanishes on the zero objects and on no other object. -/
theorem fst_eq_zero_iff (X : C) : (frobeniusPerronDimension k C).1 X = 0 ↔ IsZero X :=
  FPdimSanity.FPdim_eq_zero_iff k X

/-- The unit object has dimension `1`. -/
theorem fst_unit : (frobeniusPerronDimension k C).1 (𝟙_ C) = 1 :=
  FPdimSanity.FPdim_unit k

/-- The first entry is multiplicative. -/
theorem fst_tensor (X Y : C) :
    (frobeniusPerronDimension k C).1 (X ⊗ Y) =
      (frobeniusPerronDimension k C).1 X * (frobeniusPerronDimension k C).1 Y :=
  FPdimSanity.FPdim_tensor k X Y

/-- The first entry is additive on short exact sequences. -/
theorem fst_shortExact {T : ShortComplex C} (hT : T.ShortExact) :
    (frobeniusPerronDimension k C).1 T.X₂ =
      (frobeniusPerronDimension k C).1 T.X₁ + (frobeniusPerronDimension k C).1 T.X₃ :=
  FPdimSanity.FPdim_shortExact k hT

/-- **The dimension of the category.** The second entry is the sum of the squares of the first
entry, with one term for each isomorphism class of simple objects and any choice of
representatives of these classes. -/
theorem snd_eq_finsum_sq (r : SimpleClass C → C) (hr : ∀ a, Nonempty (r a ≅ a.out)) :
    (frobeniusPerronDimension k C).2 =
      ∑ᶠ a : SimpleClass C, (frobeniusPerronDimension k C).1 (r a) ^ 2 :=
  FPdimSanity.FPdimCat_eq_finsum_of_iso k r hr

/-- The dimension of the category is at least its number of classes of simple objects. -/
theorem rank_le_snd : (rank C : ℝ) ≤ (frobeniusPerronDimension k C).2 :=
  FPdimSanity.rank_le_FPdimCat k

/-- The dimension of the category is at least `1`. -/
theorem one_le_snd : 1 ≤ (frobeniusPerronDimension k C).2 :=
  FPdimSanity.one_le_FPdimCat k

/-- **Pointed fusion categories.** All simple objects have dimension `1` exactly when the
dimension of the category is its number of classes of simple objects. -/
theorem forall_simple_fst_eq_one_iff :
    (∀ X : C, Simple X → (frobeniusPerronDimension k C).1 X = 1) ↔
      (frobeniusPerronDimension k C).2 = rank C :=
  FPdimSanity.forall_simple_FPdim_eq_one_iff k

end Fusion

/-! ### Vector spaces and representations of finite groups -/

/-- A finite-dimensional vector space has its dimension for Frobenius–Perron dimension. -/
theorem fst_fgModuleCat (k : Type w) [Field k] [IsAlgClosed k] (V : FGModuleCat.{w} k) :
    (frobeniusPerronDimension k (FGModuleCat.{w} k)).1 V = finrank k V :=
  FPdimSanity.FPdim_fgModuleCat k V

/-- The complex plane has Frobenius–Perron dimension `2`. -/
theorem fst_complex_plane :
    (frobeniusPerronDimension ℂ (FGModuleCat.{0} ℂ)).1 (FGModuleCat.of ℂ (Fin 2 → ℂ)) = 2 := by
  rw [fst_fgModuleCat]
  have h : finrank ℂ (FGModuleCat.of ℂ (Fin 2 → ℂ)) = 2 := by
    change finrank ℂ (Fin 2 → ℂ) = 2
    simp
  rw [h, Nat.cast_ofNat]

/-- The category of finite-dimensional vector spaces has Frobenius–Perron dimension `1`. -/
theorem snd_fgModuleCat (k : Type w) [Field k] [IsAlgClosed k] :
    (frobeniusPerronDimension k (FGModuleCat.{w} k)).2 = 1 :=
  FPdimSanity.FPdimCat_fgModuleCat k

/-- The category of complex vector spaces has Frobenius–Perron dimension `1`. -/
theorem snd_complex : (frobeniusPerronDimension ℂ (FGModuleCat.{0} ℂ)).2 = 1 :=
  snd_fgModuleCat ℂ

section Rep

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Finite G]
  [NeZero (Nat.card G : k)]

/-- A representation of a finite group whose order is invertible in `k` has its dimension for
Frobenius–Perron dimension. -/
theorem fst_fdRep (V : FDRep k G) : (frobeniusPerronDimension k (FDRep k G)).1 V = finrank k V :=
  FPdimSanity.FPdim_fdRep V

/-- The category of the representations of a finite group whose order is invertible in `k` has
for Frobenius–Perron dimension the sum of the squares of the dimensions of the simple
representations. -/
theorem snd_fdRep :
    (frobeniusPerronDimension k (FDRep k G)).2 =
      ∑ᶠ a : SimpleClass (FDRep k G), (finrank k a.out : ℝ) ^ 2 :=
  FPdimSanity.FPdimCat_fdRep

end Rep

attribute [local instance] FPdimSanity.neZero_card_units_int_complex in
/-- The category of the complex representations of the group of order two has Frobenius–Perron
dimension `2`. -/
theorem snd_fdRep_complex_units_int : (frobeniusPerronDimension ℂ (FDRep ℂ ℤˣ)).2 = 2 :=
  FPdimSanity.FPdimCat_fdRep_complex_units_int

/-! ### Fibonacci and Tambara–Yamagami categories -/

/-- **The golden ratio.** In a Fibonacci category the simple object `τ` with `τ ⊗ τ ≅ 𝟙 ⊕ τ` has
Frobenius–Perron dimension the golden ratio. -/
theorem fst_fibonacci {k : Type} [Field k] [IsAlgClosed k] (d : FSymbol.Fibonacci.Datum k) :
    (frobeniusPerronDimension k (FSymbol.Fibonacci.Fib d)).1 (FSymbol.Fibonacci.Fib.obj d 1) =
      Real.goldenRatio :=
  FPdimSanity.FPdim_fibonacci d

/-- The Frobenius–Perron dimension of the object `τ` of a Fibonacci category is no integer. -/
theorem fst_fibonacci_ne_intCast {k : Type} [Field k] [IsAlgClosed k]
    (d : FSymbol.Fibonacci.Datum k) (n : ℤ) :
    (frobeniusPerronDimension k (FSymbol.Fibonacci.Fib d)).1 (FSymbol.Fibonacci.Fib.obj d 1) ≠
      n :=
  FPdimSanity.FPdim_fibonacci_ne_intCast d n

/-- **The largest of two positive eigenvalues.** In a Fibonacci category the object `τ ⊗ τ`,
which is `𝟙 ⊕ τ`, has Frobenius–Perron dimension `φ + 1`, for the golden ratio `φ`, while left
multiplication by its class has a second eigenvalue that is not negative, the smaller number
`2 - φ`. -/
theorem fst_fibonacci_tensor_self {k : Type} [Field k] [IsAlgClosed k]
    (d : FSymbol.Fibonacci.Datum k) :
    (frobeniusPerronDimension k (FSymbol.Fibonacci.Fib d)).1
        (FSymbol.Fibonacci.Fib.obj d 1 ⊗ FSymbol.Fibonacci.Fib.obj d 1) = Real.goldenRatio + 1 ∧
      0 ≤ 2 - Real.goldenRatio ∧ 2 - Real.goldenRatio < Real.goldenRatio + 1 ∧
      Module.End.HasEigenvalue
        ((LinearMap.mul ℤ (GrothendieckRing (FSymbol.Fibonacci.Fib d))
          (GrothendieckRing.mk (FSymbol.Fibonacci.Fib.obj d 1 ⊗
            FSymbol.Fibonacci.Fib.obj d 1))).baseChange ℝ) (2 - Real.goldenRatio) :=
  ⟨by rw [fst_tensor, fst_fibonacci, ← sq, Real.goldenRatio_sq],
    by linarith [Real.goldenRatio_lt_two], by linarith [Real.one_lt_goldenRatio],
    GrothendieckRing.hasEigenvalue_mk_fib_tensor_self d⟩

/-- A Fibonacci category has Frobenius–Perron dimension `(5 + √5) / 2`. -/
theorem snd_fibonacci {k : Type} [Field k] [IsAlgClosed k] (d : FSymbol.Fibonacci.Datum k) :
    (frobeniusPerronDimension k (FSymbol.Fibonacci.Fib d)).2 = (5 + √5) / 2 :=
  FPdimSanity.FPdimCat_fibonacci_eq d

/-- The Frobenius–Perron dimension of a Fibonacci category is not its number of classes of
simple objects: it is not a natural number. -/
theorem snd_fibonacci_ne_natCast {k : Type} [Field k] [IsAlgClosed k]
    (d : FSymbol.Fibonacci.Datum k) (n : ℕ) :
    (frobeniusPerronDimension k (FSymbol.Fibonacci.Fib d)).2 ≠ n := by
  rw [snd_fibonacci]
  intro h
  have h5 : Irrational (√(5 : ℝ)) := by
    have := Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
    simpa using this
  exact h5.ne_rat (2 * n - 5) (by push_cast; linarith)

/-- **Tambara–Yamagami categories.** In the Tambara–Yamagami category of a finite abelian group
`A` the non-invertible simple object has Frobenius–Perron dimension `√|A|`. -/
theorem fst_tambaraYamagami {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommGroup A]
    [Fintype A] [DecidableEq A] (d : TambaraYamagami.Datum k A) :
    (frobeniusPerronDimension k (TambaraYamagami.TY d).1).1
      ((TambaraYamagami.realization d).X none) = √(Fintype.card A : ℝ) :=
  FPdimSanity.FPdim_tambaraYamagami d

/-- The Tambara–Yamagami category of a finite abelian group `A` has Frobenius–Perron dimension
`2 |A|`. -/
theorem snd_tambaraYamagami {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommGroup A]
    [Fintype A] [DecidableEq A] (d : TambaraYamagami.Datum k A) :
    (frobeniusPerronDimension k (TambaraYamagami.TY d).1).2 = 2 * (Fintype.card A : ℝ) :=
  FPdimSanity.FPdimCat_tambaraYamagami d

/-- **A Fibonacci category exists.** Over an algebraically closed field there is a Fibonacci
category; its object `τ` has Frobenius–Perron dimension the golden ratio, and the category has
Frobenius–Perron dimension `(5 + √5) / 2`. -/
theorem exists_fibonacci (k : Type) [Field k] [IsAlgClosed k] :
    ∃ d : FSymbol.Fibonacci.Datum k,
      (frobeniusPerronDimension k (FSymbol.Fibonacci.Fib d)).1 (FSymbol.Fibonacci.Fib.obj d 1) =
        Real.goldenRatio ∧
      (frobeniusPerronDimension k (FSymbol.Fibonacci.Fib d)).2 = (5 + √5) / 2 :=
  (FPdimSanity.nonempty_fibonacci_datum k).elim fun d => ⟨d, fst_fibonacci d, snd_fibonacci d⟩

/-- **Tambara–Yamagami categories exist.** Over an algebraically closed field of characteristic
zero every finite abelian group `A` has a Tambara–Yamagami category; its non-invertible simple
object has Frobenius–Perron dimension `√|A|`, and the category has Frobenius–Perron dimension
`2 |A|`. -/
theorem exists_tambaraYamagami (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (A : Type)
    [CommGroup A] [Fintype A] [DecidableEq A] :
    ∃ d : TambaraYamagami.Datum k A,
      (frobeniusPerronDimension k (TambaraYamagami.TY d).1).1
        ((TambaraYamagami.realization d).X none) = √(Fintype.card A : ℝ) ∧
      (frobeniusPerronDimension k (TambaraYamagami.TY d).1).2 = 2 * (Fintype.card A : ℝ) :=
  (TambaraYamagami.Datum.nonempty_datum k A).elim fun d =>
    ⟨d, fst_tambaraYamagami d, snd_tambaraYamagami d⟩

end FrobeniusPerronDimensionSanity

end TensorCat
