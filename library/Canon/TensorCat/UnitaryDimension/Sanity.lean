import Canon.TensorCat.UnitaryDimension
import Canon.Lemmas.FurtherNotions.TensorCat.UnitaryDimension
import Canon.Lemmas.TensorCat.Unitary.Dimension
import Canon.TensorCat.Witnesses.SignTwist
import Canon.TensorCat.Witnesses.UnitaryRepSqrt
import Canon.Lemmas.TensorCat.ExactPairing
import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Models.FurtherTheory.UnitaryDimension
import Canon.Lemmas.FurtherNotions.TensorCat.SignedLines
import Canon.Lemmas.FurtherTheory.UnitaryDimension.Standard
import Canon.Lemmas.FurtherTheory.UnitaryDimension.Values

/-!
# Tests for the dimension given by a dagger

Examples: a finite-dimensional Hilbert space has its linear dimension, the anyon `τ` of the
Fibonacci category has the golden ratio `2 cos (π / 5)`, and its square has `1` more.
Non-examples: no other number is the dimension of these objects; the plane has a normalised
solution of squared norm `17 / 4`, which is not its dimension; for the sign-twisted conjugation of
lines, where `f† ∘ f` can be negative, the unit object has a standard solution of squared norm `-1`
and no dimension.
Properties: an object of any category has at most one dimension, which is at least `1` unless the
object is zero; with duals it exists.  In a C*-fusion category the dimension is additive on
orthogonal sums, multiplicative, the same for a conjugate, and the Frobenius–Perron dimension; it
is the least squared norm of a normalised solution, attained exactly by the standard ones; below
`2` it is one of the numbers `2 cos (π / n)`.
-/

namespace TensorCat.UnitaryDimensionSanity

universe v u

open CategoryTheory MonoidalCategory DaggerCategory

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- An object has at most one unitary dimension, whatever the category and its dagger. -/
theorem isUnitaryDim_unique {X : C} {d d' : ℝ} (h : IsUnitaryDim X d) (h' : IsUnitaryDim X d') :
    d = d' :=
  FurtherNotions.UnitaryDimension.eq_of_isUnitaryDim h h'

/-- A non-zero object has dimension at least `1`, whatever the category and its dagger. -/
theorem one_le_of_isUnitaryDim {X : C} {d : ℝ} (h : IsUnitaryDim X d)
    (hX : ¬ Limits.IsZero X) : 1 ≤ d :=
  FurtherNotions.UnitaryDimension.one_le_of_isUnitaryDim
    (fun h0 => hX ((Limits.IsZero.iff_id_eq_zero X).2 h0)) h

/-- In a tensor category over `ℂ` with the dagger of a C*-tensor category, which may have
infinitely many simple objects, every object has exactly one unitary dimension. -/
theorem existsUnique_isUnitaryDim_of_isTensor [IsTensor ℂ C] [IsCStarTensorCategory C] (X : C) :
    ∃! d : ℝ, IsUnitaryDim X d :=
  (FurtherNotions.UnitaryDimension.exists_isUnitaryDim X).imp fun _ h =>
    ⟨h, fun _ h' => isUnitaryDim_unique h' h⟩

/-- In a C*-tensor category with simple unit object, the unit object has dimension `1` and no
other; in particular not `-1`. -/
theorem isUnitaryDim_tensorUnit_iff [IsCStarTensorCategory C] (h : IsSimpleObject ℂ (𝟙_ C))
    (d : ℝ) : IsUnitaryDim (𝟙_ C) d ↔ d = 1 := by
  have h1 : IsUnitaryDim (𝟙_ C) 1 := by
    refine isUnitaryDim_of_simple h h h exactPairingUnit ?_ ?_
    · show (ρ_ (𝟙_ C)).inv ≫ dagger (ρ_ (𝟙_ C)).inv = _
      rw [← IsCStarTensorCategory.dagger_rightUnitor, dagger_dagger,
        IsCStarTensorCategory.dagger_rightUnitor, Iso.inv_hom_id, Complex.ofReal_one, one_smul]
    · show dagger (ρ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom = _
      rw [IsCStarTensorCategory.dagger_rightUnitor, Iso.inv_hom_id, Complex.ofReal_one, one_smul]
  exact ⟨fun hd => isUnitaryDim_unique hd h1, fun hd => hd ▸ h1⟩

end General

section SignedLines

attribute [local instance] FurtherNotions.SignedLines.monoidal

/-- Non-example: let the positive and the negative line carry the conjugation of numbers with a
sign `-1` on the morphisms between them. It respects the tensor product, `f† ∘ f = 0` only for
`f = 0`, and the unit object and the negative line have a normalised solution of the conjugate
equations of squared norm `-1`. As `f† ∘ f` can be negative, this is no C*-category, and the unit
object has no unitary dimension. -/
theorem signedLine_not_isUnitaryDim :
    (∀ {a b : SignedLine} (f : a ⟶ b), dagger f ≫ f = 0 → f = 0) ∧
    (∀ {a b c e : SignedLine} (f : a ⟶ b) (g : c ⟶ e),
      dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g) ∧
    (∃ (Y : SignedLine) (P : ExactPairing (𝟙_ SignedLine) Y),
      (IsSimpleObject ℂ (𝟙_ SignedLine) ∧ IsSimpleObject ℂ Y) ∧
      P.coevaluation' ≫ dagger P.coevaluation' = ((-1 : ℝ) : ℂ) • 𝟙 (𝟙_ SignedLine) ∧
      dagger P.evaluation' ≫ P.evaluation' = ((-1 : ℝ) : ℂ) • 𝟙 (𝟙_ SignedLine)) ∧
    ∀ d : ℝ, ¬ IsUnitaryDim (𝟙_ SignedLine) d :=
  ⟨FurtherNotions.SignedLines.eq_zero_of_dagger_comp_self, FurtherNotions.SignedLines.dagger_tensorHom,
    ⟨FurtherNotions.SignedLines.neg, FurtherNotions.SignedLines.pairing,
      ⟨FurtherNotions.SignedLines.bijective_algebraMap_end _,
        FurtherNotions.SignedLines.bijective_algebraMap_end _⟩,
      FurtherNotions.SignedLines.coevaluation_comp_dagger,
      FurtherNotions.SignedLines.dagger_comp_evaluation⟩,
    fun _ h => FurtherNotions.SignedLines.not_isCStarPositive h.1.1.cstarPositive⟩

end SignedLines

section CStarFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]

/-- Every object has exactly one unitary dimension. -/
theorem existsUnique_isUnitaryDim (X : C) : ∃! d : ℝ, IsUnitaryDim X d :=
  ⟨FPdim X, isUnitaryDim_iff.2 rfl, fun _ h => isUnitaryDim_iff.1 h⟩

/-- The unitary dimension is the Frobenius–Perron dimension. -/
theorem isUnitaryDim_iff_FPdim (X : C) (d : ℝ) : IsUnitaryDim X d ↔ d = FPdim X :=
  isUnitaryDim_iff

/-- The unit object has dimension `1` and no other. -/
theorem isUnitaryDim_unit_iff (d : ℝ) : IsUnitaryDim (𝟙_ C) d ↔ d = 1 := by
  rw [isUnitaryDim_iff, FrobeniusPerron.FPdim_unit ℂ]

/-- The unitary dimension is multiplicative. -/
theorem isUnitaryDim_tensor {X Y : C} {a b : ℝ} (hX : IsUnitaryDim X a) (hY : IsUnitaryDim Y b) :
    IsUnitaryDim (X ⊗ Y) (a * b) := by
  rw [isUnitaryDim_iff] at hX hY ⊢
  rw [hX, hY, FrobeniusPerron.FPdim_tensor ℂ]

/-- The unitary dimension is additive on orthogonal sums. -/
theorem isUnitaryDim_orthogonalSum {X : C} {ι : Type} [Fintype ι] {S : ι → C}
    (w : ∀ i, S i ⟶ X) (hw : ∀ i, w i ≫ dagger (w i) = 𝟙 (S i))
    (hsum : ∑ i, dagger (w i) ≫ w i = 𝟙 X) (d : ι → ℝ) (hd : ∀ i, IsUnitaryDim (S i) (d i)) :
    IsUnitaryDim X (∑ i, d i) := by
  rw [isUnitaryDim_iff]
  apply Complex.ofReal_injective
  rw [FPdim_eq_sum_of_isometries w hw hsum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [isUnitaryDim_iff.1 (hd i)]

/-- A zero object has dimension `0` and no other. -/
theorem isUnitaryDim_zero_iff {X : C} (hX : Limits.IsZero X) (d : ℝ) :
    IsUnitaryDim X d ↔ d = 0 := by
  rw [isUnitaryDim_iff, FrobeniusPerron.FPdim_of_isZero hX]

/-- The dimension of a non-zero object is `2 cos (π / n)` with `3 ≤ n` or lies in `[2, ∞)`. -/
theorem values_of_isUnitaryDim {X : C} {d : ℝ} (h : IsUnitaryDim X d)
    (hX : ¬ Limits.IsZero X) :
    (∃ n : ℕ, 3 ≤ n ∧ d = 2 * Real.cos (Real.pi / n)) ∨ 2 ≤ d := by
  rw [isUnitaryDim_iff.1 h]
  exact FurtherTheory.UnitaryDim.FPdim_mem_values X hX

/-- In a standard solution the coevaluation, too, is the sum of those of the summands:
`r̄ = ∑ᵢ (w i ⊗ v i) ∘ r̄ᵢ`. -/
theorem exists_coevaluation_sum {X : C} {d : ℝ} (h : IsUnitaryDim X d) :
    ∃ (Y : C) (P : ExactPairing X Y) (n : ℕ) (S T : Fin n → C) (w : ∀ i, S i ⟶ X)
      (v : ∀ i, T i ⟶ Y) (Q : ∀ i, ExactPairing (S i) (T i)),
      (∀ i, IsSimpleObject ℂ (S i)) ∧
      P.coevaluation' ≫ dagger P.coevaluation' = (d : ℂ) • 𝟙 (𝟙_ C) ∧
      P.coevaluation' = ∑ i, (Q i).coevaluation' ≫ (w i ⊗ₘ v i) := by
  obtain ⟨-, Y, P, n, S, T, w, v, Q, h1, -, hs, hw, hw0, hws, hv, hv0, hvs, -, hP⟩ := h
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  let _ := Q
  let P₀ : ExactPairing X Y := exactPairingOfSum (T := S) (T' := T) w (fun i => dagger (w i)) v
    (fun i => dagger (v i)) hw hw0 hws hv hv0 hvs
  have he : P.evaluation' = P₀.evaluation' := by
    rw [← dagger_dagger P.evaluation', hP, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dagger_comp, IsUnitaryFusion.dagger_tensorHom, dagger_dagger]
    rfl
  exact ⟨Y, P, n, S, T, w, v, Q, fun i => (hs i).1, h1,
    ExactPairing.coevaluation_eq_of_evaluation_eq P P₀ he⟩

/-- For a simple object every normalised solution of the conjugate equations gives the
dimension. -/
theorem isUnitaryDim_of_normalized {S T : C} [Simple S] (P : ExactPairing S T) {c : ℝ}
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = (c : ℂ) • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = (c : ℂ) • 𝟙 (𝟙_ C)) : IsUnitaryDim S c :=
  isUnitaryDim_iff.2 (Complex.ofReal_injective (eq_FPdim_of_normalized P h1 h2))

/-- A normalised solution need not be standard: the sum of two copies of a solution of a simple
object scaled by `2` and by `1 / 2` is normalised, and its squared norm is not the dimension. -/
theorem exists_normalized_not_isUnitaryDim :
    ∃ (X Y : C) (P : ExactPairing X Y) (c : ℝ),
      P.coevaluation' ≫ dagger P.coevaluation' = (c : ℂ) • 𝟙 (𝟙_ C) ∧
      dagger P.evaluation' ≫ P.evaluation' = (c : ℂ) • 𝟙 (𝟙_ C) ∧ ¬ IsUnitaryDim X c := by
  classical
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  let k := SimpleClass.mk (𝟙_ C)
  obtain ⟨k', q, r, hr, h1, h2⟩ := exists_simpleClass_exactPairing_normalized k
  obtain ⟨X, f, hf, hf0, hfs⟩ := exists_isometries_of_simpleClass fun _ : Fin 2 => k
  obtain ⟨Y, g, hg, hg0, hgs⟩ := exists_isometries_of_simpleClass fun _ : Fin 2 => k'
  let t : Fin 2 → ℝ := ![2, 1 / 2]
  have ht : ∀ j, (t j : ℂ) ≠ 0 := fun j => by
    fin_cases j <;> simp [t]
  let _ : ∀ _ : Fin 2, ExactPairing k.out k'.out := fun _ => q
  let f' : ∀ _ : Fin 2, k.out ⟶ X := fun j => (t j : ℂ) • f j
  let q' : ∀ _ : Fin 2, X ⟶ k.out := fun j => (t j : ℂ)⁻¹ • dagger (f j)
  let P : ExactPairing X Y := exactPairingOfSum (T := fun _ : Fin 2 => k.out)
    (T' := fun _ : Fin 2 => k'.out) f' q' g (fun j => dagger (g j))
    (fun j => by
      simp only [f', q', Linear.smul_comp, Linear.comp_smul, hf, smul_smul]
      rw [inv_mul_cancel₀ (ht j), one_smul])
    (fun i j h => by
      simp only [f', q', Linear.smul_comp, Linear.comp_smul, hf0 i j h, smul_zero])
    (by
      rw [← hfs]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f', q', Linear.smul_comp, Linear.comp_smul, smul_smul]
      rw [mul_inv_cancel₀ (ht j), one_smul])
    hg hg0 hgs
  refine ⟨X, Y, P, 17 / 4 * r, ?_, ?_, fun h => ?_⟩
  · have h := sum_comp_dagger_sum (fun j => (t j : ℂ) • q.coevaluation') f g
      (fun j => (t j : ℂ) * t j * r) (fun j => by
        rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, h1, smul_smul, smul_smul,
          Complex.conj_ofReal]) hf hf0 hg
    have he : P.coevaluation' = ∑ j, ((t j : ℂ) • q.coevaluation') ≫ (f j ⊗ₘ g j) := by
      show sumCoevaluation f' g = _
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f', tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul]
      rfl
    rw [he, h]
    congr 1
    simp [t, Fin.sum_univ_two]
    ring
  · have h := sum_comp_dagger_sum (fun j => (t j : ℂ)⁻¹ • dagger q.evaluation') g f
      (fun j => (t j : ℂ)⁻¹ * (t j : ℂ)⁻¹ * r) (fun j => by
        rw [dagger_smul, dagger_dagger, Linear.smul_comp, Linear.comp_smul, h2, smul_smul,
          smul_smul, map_inv₀, Complex.conj_ofReal]) hg hg0 hf
    have he : dagger P.evaluation' =
        ∑ j, ((t j : ℂ)⁻¹ • dagger q.evaluation') ≫ (g j ⊗ₘ f j) := by
      show dagger (sumEvaluation q' fun j => dagger (g j)) = _
      rw [sumEvaluation, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [q']
      rw [dagger_comp, IsUnitaryFusion.dagger_tensorHom, dagger_dagger, dagger_smul, dagger_dagger,
        map_inv₀, Complex.conj_ofReal]
      simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul]
      rfl
    rw [← dagger_dagger P.evaluation', he, dagger_dagger (∑ j, _), h]
    congr 1
    simp [t, Fin.sum_univ_two]
    ring
  · have e := FPdim_eq_sum_of_isometries f hf hfs
    rw [← isUnitaryDim_iff.1 h, ← eq_FPdim_of_normalized q h1 h2] at e
    have e' : (17 / 4 * r : ℝ) = 2 * r := Complex.ofReal_injective (by
      rw [e, Fin.sum_univ_two, Complex.ofReal_mul, Complex.ofReal_ofNat, two_mul])
    linarith

/-- An object and its conjugate have the same dimension. -/
theorem isUnitaryDim_conjugate_iff {X Y : C} (P : ExactPairing X Y) (d : ℝ) :
    IsUnitaryDim Y d ↔ IsUnitaryDim X d := by
  let _ := P
  have h : FPdim Y = FPdim X :=
    GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ X Y
  rw [isUnitaryDim_iff, isUnitaryDim_iff, h]

/-- The dimension is at most the squared norm of every normalised solution. -/
theorem le_of_normalized {X Y : C} (P : ExactPairing X Y) {c d : ℝ}
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = (c : ℂ) • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = (c : ℂ) • 𝟙 (𝟙_ C))
    (hd : IsUnitaryDim X d) : d ≤ c :=
  isUnitaryDim_iff.1 hd ▸ FurtherTheory.UnitaryDim.FPdim_le_of_normalized P h1 h2

/-- The dimension is the least squared norm of a normalised solution of the conjugate
equations. -/
theorem isUnitaryDim_iff_isLeast (X : C) (d : ℝ) :
    IsUnitaryDim X d ↔
      IsLeast {c : ℝ | ∃ (Y : C) (P : ExactPairing X Y),
        P.coevaluation' ≫ dagger P.coevaluation' = (c : ℂ) • 𝟙 (𝟙_ C) ∧
        dagger P.evaluation' ≫ P.evaluation' = (c : ℂ) • 𝟙 (𝟙_ C)} d := by
  obtain ⟨-, Y, P, n, S, T, w, v, Q, h1, h2, -⟩ :=
    (isUnitaryDim_iff (X := X) (d := FPdim X)).2 rfl
  constructor
  · intro hd
    obtain rfl := isUnitaryDim_iff.1 hd
    refine ⟨⟨Y, P, h1, h2⟩, ?_⟩
    rintro c ⟨Y', P', e1, e2⟩
    exact FurtherTheory.UnitaryDim.FPdim_le_of_normalized P' e1 e2
  · rintro ⟨⟨Y', P', e1, e2⟩, hd⟩
    exact isUnitaryDim_iff.2 (le_antisymm (hd ⟨Y, P, h1, h2⟩)
      (FurtherTheory.UnitaryDim.FPdim_le_of_normalized P' e1 e2))

/-- A normalised solution has the least squared norm exactly when it is standard: when its
evaluation is the sum of those of normalised solutions of orthogonal simple summands. -/
theorem eq_dim_iff_standard {X Y : C} (P : ExactPairing X Y) {c d : ℝ}
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = (c : ℂ) • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = (c : ℂ) • 𝟙 (𝟙_ C))
    (hd : IsUnitaryDim X d) :
    c = d ↔ ∃ (n : ℕ) (S T : Fin n → C) (w : ∀ i, S i ⟶ X) (v : ∀ i, T i ⟶ Y)
      (Q : ∀ i, ExactPairing (S i) (T i)),
      (∀ i, Simple (S i) ∧ Simple (T i)) ∧
      (∀ i, w i ≫ dagger (w i) = 𝟙 (S i)) ∧ (∀ i j, i ≠ j → w i ≫ dagger (w j) = 0) ∧
      ∑ i, dagger (w i) ≫ w i = 𝟙 X ∧
      (∀ i, v i ≫ dagger (v i) = 𝟙 (T i)) ∧ (∀ i j, i ≠ j → v i ≫ dagger (v j) = 0) ∧
      ∑ i, dagger (v i) ≫ v i = 𝟙 Y ∧
      (∀ i, (Q i).coevaluation' ≫ dagger (Q i).coevaluation' =
        dagger (Q i).evaluation' ≫ (Q i).evaluation') ∧
      dagger P.evaluation' = ∑ i, dagger (Q i).evaluation' ≫ (v i ⊗ₘ w i) := by
  obtain rfl := isUnitaryDim_iff.1 hd
  constructor
  · rintro rfl
    exact FurtherTheory.UnitaryDim.exists_standard_of_normalized P h1 h2
  · rintro ⟨n, S, T, w, v, Q, hs, h⟩
    have hs' : ∀ i, IsSimpleObject ℂ (S i) ∧ IsSimpleObject ℂ (T i) := fun i =>
      ⟨(isSimpleObject_iff_simple_of_isSemisimple ℂ _).2 (hs i).1,
        (isSimpleObject_iff_simple_of_isSemisimple ℂ _).2 (hs i).2⟩
    exact isUnitaryDim_iff.1 ⟨⟨FurtherNotions.isCStarTensorCategory_of_isCStarFusion C,
      IsFusion.unit_end⟩, Y, P, n, S, T, w, v, Q, h1, h2, hs', h⟩

/-- A normalised solution has the least squared norm exactly when its right and left traces
agree. -/
theorem eq_dim_iff_spherical {X Y : C} (P : ExactPairing X Y) {c d : ℝ}
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = (c : ℂ) • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = (c : ℂ) • 𝟙 (𝟙_ C))
    (hd : IsUnitaryDim X d) :
    c = d ↔ rightTr P = leftTr P := by
  obtain rfl := isUnitaryDim_iff.1 hd
  constructor
  · rintro rfl
    obtain ⟨e1, e2⟩ := FurtherTheory.UnitaryDim.traces_eq_of_normalized P h1 h2
    rw [e1, e2]
  · intro h
    obtain ⟨X', p₀, hR, hL⟩ := exists_exactPairing_trace_eq_fpTrace X
    have e := FurtherTheory.UnitaryDim.rightTr_id_of_norm P h1
    rw [rightTr_eq_fpTrace_of_rightTr_eq_leftTr p₀ hR hL P h, fpTrace_id] at e
    exact (Complex.ofReal_injective e).symm

end CStarFusion

/-- Example: in finite-dimensional Hilbert spaces with the adjoint the line has dimension `1`, and
every space has exactly one dimension. -/
theorem isUnitaryDim_fdHilb :
    letI := FdHilb.adjointDagger
    IsUnitaryDim (𝟙_ FdHilb) 1 ∧ ∀ X : FdHilb, ∃! d : ℝ, IsUnitaryDim X d := by
  let _ := FdHilb.adjointDagger
  have : IsCStarFusion FdHilb := FurtherTheory.UnitaryDim.isCStarFusion_fdHilb
  exact ⟨(isUnitaryDim_unit_iff 1).2 rfl, existsUnique_isUnitaryDim⟩

/-- Example: the dimension of a finite-dimensional Hilbert space is its linear dimension. -/
theorem isUnitaryDim_fdHilb_iff :
    letI := FdHilb.adjointDagger
    ∀ (X : FdHilb) (d : ℝ), IsUnitaryDim X d ↔ d = Module.finrank ℂ X := by
  let _ := FdHilb.adjointDagger
  have : IsCStarFusion FdHilb := FurtherTheory.UnitaryDim.isCStarFusion_fdHilb
  intro X d
  rw [isUnitaryDim_iff, FurtherTheory.UnitaryDim.FPdim_fdHilb]

/-- Value: the plane has dimension `2`. -/
theorem isUnitaryDim_plane :
    letI := FdHilb.adjointDagger
    IsUnitaryDim (⟨EuclideanSpace ℂ (Fin 2)⟩ : FdHilb) 2 := by
  let _ := FdHilb.adjointDagger
  rw [isUnitaryDim_fdHilb_iff, finrank_euclideanSpace_fin]
  norm_num

/-- Non-example: a space of dimension `2` has a normalised solution of squared norm `17 / 4`,
which is not its dimension. -/
theorem exists_normalized_fdHilb_not_isUnitaryDim :
    letI := FdHilb.adjointDagger
    ∃ (X Y : FdHilb) (P : ExactPairing X Y),
      Module.finrank ℂ X = 2 ∧
      P.coevaluation' ≫ dagger P.coevaluation' = ((17 / 4 : ℝ) : ℂ) • 𝟙 (𝟙_ FdHilb) ∧
      dagger P.evaluation' ≫ P.evaluation' = ((17 / 4 : ℝ) : ℂ) • 𝟙 (𝟙_ FdHilb) ∧
      IsUnitaryDim X 2 ∧ ¬ IsUnitaryDim X (17 / 4) := by
  let _ := FdHilb.adjointDagger
  have : IsCStarFusion FdHilb := FurtherTheory.UnitaryDim.isCStarFusion_fdHilb
  obtain ⟨X, Y, P, -, -, h1, h2, -, -, -, -, -, -, -, hX⟩ :=
    FurtherTheory.UnitaryDim.exists_scaled_pairing (C := FdHilb)
  refine ⟨X, Y, P, ?_, h1, h2, isUnitaryDim_iff.2 hX.symm, ?_⟩
  · rw [FurtherTheory.UnitaryDim.FPdim_fdHilb] at hX
    exact_mod_cast hX
  · rw [isUnitaryDim_iff, hX]
    norm_num

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion

/-- Example: in the Fibonacci category with the conjugate transpose the dimension of `τ` is the
golden ratio. -/
theorem isUnitaryDim_fibonacci_iff (d : ℝ) :
    IsUnitaryDim (Fib.obj complexDatum 1) d ↔ d = Real.goldenRatio := by
  rw [isUnitaryDim_iff, FurtherTheory.UnitaryDim.FPdim_fib_one]

/-- The dimension of `τ` is the value `2 cos (π / 5)`, which lies strictly between `1` and `2`. -/
theorem isUnitaryDim_fibonacci_cos :
    IsUnitaryDim (Fib.obj complexDatum 1) (2 * Real.cos (Real.pi / 5)) ∧
      1 < 2 * Real.cos (Real.pi / 5) ∧ 2 * Real.cos (Real.pi / 5) < 2 := by
  have h : 2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
    rw [Real.cos_pi_div_five, Real.goldenRatio]
    ring
  rw [h]
  exact ⟨(isUnitaryDim_fibonacci_iff _).2 rfl, Real.one_lt_goldenRatio,
    Real.goldenRatio_lt_two⟩

/-- The square of `τ`, a sum of the unit and `τ`, has dimension one more than `τ`. -/
theorem isUnitaryDim_fibonacci_square :
    IsUnitaryDim (Fib.obj complexDatum 1 ⊗ Fib.obj complexDatum 1) (Real.goldenRatio + 1) := by
  rw [← Real.goldenRatio_sq, sq]
  exact isUnitaryDim_tensor ((isUnitaryDim_fibonacci_iff _).2 rfl)
    ((isUnitaryDim_fibonacci_iff _).2 rfl)

end Fibonacci

end TensorCat.UnitaryDimensionSanity
