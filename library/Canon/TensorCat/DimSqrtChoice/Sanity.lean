/-
Tests for consistent choices of square roots of dimensions.
-/
import Canon.TensorCat.DimSqrtChoice
import Canon.TensorCat.SphericalFusion
import Canon.Lemmas.TambaraYamagami.Categorification
import Canon.Lemmas.TensorCat.CharacterLines
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PlainLines
import Canon.Lemmas.TensorCat.VecSpherical
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for consistent choices of square roots of dimensions

`TensorCat.DimSqrtChoice` is tested on

* finite-dimensional vector spaces, the example of the source: every simple object is
  isomorphic to the unit object, so `√d_X = 1` for every simple `X` is the only choice;
* the `ℤ/3`-graded rational lines `TensorCat.PlainLines (ZMod 3)`, three simple objects of
  dimension `1` of which the second and the third are dual to each other: a choice is
  determined by its value `±1` at the second object, and there are exactly two choices;
* the `ℤ`-graded rational lines with the sign pivotal structure, a spherical category in which
  the object of degree `1` has dimension `-1`: over `ℚ` there is no choice.
* the Tambara-Yamagami category of the Klein four-group, whose simple object `m` is not
  invertible and has dimension `2`: over `ℝ` the choices have `√d_m = ±√2`, and over `ℚ` there
  is no choice.

In general isomorphic simple objects get the same square root, two choices differ by a sign at
each simple object, and a choice exists for every spherical fusion category over an
algebraically closed field, the setting of the source.
In a fusion category the square of the chosen root of `X`, times the identity of the unit
object, is the dimension of `X`.
-/

namespace TensorCat.DimSqrtChoiceSanity

open CategoryTheory MonoidalCategory

universe w v u

/-! ### General properties -/

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- A choice is determined by its square roots. -/
theorem ext {s t : DimSqrtChoice k C} (h : ∀ (X : C) [Simple X], s.sqrt X = t.sqrt X) :
    s = t := by
  cases s
  cases t
  congr
  funext X hX
  exact h X

/-- Property. Isomorphic simple objects get the same square root, when one of them has a simple
dual: this dual is a dual of both. -/
theorem sqrt_eq_of_iso (s : DimSqrtChoice k C) {X X' : C} [Simple X] [Simple X']
    [Simple (Xᘁ : C)] (e : X ≅ X') : s.sqrt X = s.sqrt X' := by
  have h := s.sqrt_dual X (Xᘁ : C)
  have h' := @DimSqrtChoice.sqrt_dual k _ C _ _ _ _ _ _ s X' (Xᘁ : C) _ _
    (exactPairingCongrLeft e.symm)
  exact h.symm.trans h'

/-- Property. A simple object isomorphic to the unit object has the square root `1`: it is a
dual of the unit object. -/
theorem sqrt_eq_one_of_iso_unit (s : DimSqrtChoice k C) [Simple (𝟙_ C)] {X : C} [Simple X]
    (e : X ≅ 𝟙_ C) : s.sqrt X = 1 := by
  have h := @DimSqrtChoice.sqrt_dual k _ C _ _ _ _ _ _ s (𝟙_ C) X _ _
    (@exactPairingCongrRight C _ _ (𝟙_ C) X (𝟙_ C) exactPairingUnit e)
  rw [h, s.sqrt_unit]

/-- Property. The square root at the chosen dual `Xᘁ` is the square root at `X`. -/
theorem sqrt_rightDual (s : DimSqrtChoice k C) (X : C) [Simple X] [Simple (Xᘁ : C)] :
    s.sqrt (Xᘁ : C) = s.sqrt X :=
  s.sqrt_dual X (Xᘁ : C)

/-- Property. Two choices differ by a sign at each simple object. -/
theorem sqrt_eq_or_eq_neg (s t : DimSqrtChoice k C) (X : C) [Simple X] :
    s.sqrt X = t.sqrt X ∨ s.sqrt X = -t.sqrt X :=
  sq_eq_sq_iff_eq_or_eq_neg.1 ((s.sq_sqrt X).trans (t.sq_sqrt X).symm)

/-- Property. The chosen square root of a non-zero dimension is not zero. -/
theorem sqrt_ne_zero (s : DimSqrtChoice k C) (X : C) [Simple X]
    (h : PivotalCategoryB.scalarDim k X ≠ 0) : s.sqrt X ≠ 0 := fun h0 =>
  h (by rw [← s.sq_sqrt X, h0, zero_pow two_ne_zero])

/-- The setting of the source given back. In a spherical fusion category over an algebraically
closed field a consistent choice of square roots of dimensions exists. -/
theorem nonempty_of_isSphericalFusion [IsAlgClosed k] [IsSphericalFusion k C] :
    Nonempty (DimSqrtChoice k C) := by
  classical
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  choose r hr using fun x : k => IsAlgClosed.exists_pow_nat_eq x (n := 2) two_pos
  refine ⟨{ sqrt := fun X _ => if PivotalCategoryB.scalarDim k X = 1 then 1
              else r (PivotalCategoryB.scalarDim k X)
            sq_sqrt := fun X _ => ?_
            sqrt_unit := ?_
            sqrt_dual := fun X Y _ _ _ => ?_ }⟩
  · split_ifs with h
    · rw [h, one_pow]
    · exact hr _
  · intro _
    rw [if_pos (PivotalCategoryB.scalarDim_unit k hunit)]
  · rw [PivotalCategoryB.scalarDim_eq_of_exactPairing k hunit X Y]

end General

/-! ### Vector spaces -/

section Vec

variable (K : Type u) [Field K]

section Pivotal

variable [PivotalCategoryB (FGModuleCat.{u} K)]

/-- Example of the source. For finite-dimensional vector spaces, with their pivotal structure,
`√d_X = 1` for every simple `X` is a consistent choice: the simple objects are the lines, of
dimension `1`. -/
noncomputable def vecChoice : DimSqrtChoice K (FGModuleCat.{u} K) where
  sqrt _ _ := 1
  sq_sqrt X _ := by
    rw [one_pow, fgModuleCat_scalarDim, fgModuleCat_finrank_eq_one_of_simple X, Nat.cast_one]
  sqrt_unit := rfl
  sqrt_dual _ _ := rfl

/-- Value of the source. Every consistent choice for finite-dimensional vector spaces has
`√d_X = 1` for every simple `X`: a simple space is isomorphic to the unit object. -/
theorem sqrt_fgModuleCat (s : DimSqrtChoice K (FGModuleCat.{u} K)) (X : FGModuleCat.{u} K)
    [Simple X] : s.sqrt X = 1 := by
  have hunit : Simple (𝟙_ (FGModuleCat.{u} K)) := fgModuleCat_simple_of_finrank_eq_one
    (Module.finrank_self K)
  obtain ⟨e⟩ := fgModuleCat_simple_iso X
  exact sqrt_eq_one_of_iso_unit s (e : X ≅ 𝟙_ (FGModuleCat.{u} K))

/-- Value. Finite-dimensional vector spaces have exactly one consistent choice. -/
theorem eq_vecChoice (s : DimSqrtChoice K (FGModuleCat.{u} K)) : s = vecChoice K :=
  ext fun X _ => sqrt_fgModuleCat K s X

end Pivotal

/-- Example of the source, with the pivotal structure constructed: finite-dimensional vector
spaces have a pivotal structure and a consistent choice for it, with `√d_X = 1` for every
simple `X`. -/
theorem exists_pivotalCategory_dimSqrtChoice_fgModuleCat :
    ∃ (P : PivotalCategoryB (FGModuleCat.{u} K))
      (s : @DimSqrtChoice K _ (FGModuleCat.{u} K) _ _ _ _ _ P),
      ∀ (X : FGModuleCat.{u} K) [Simple X], @DimSqrtChoice.sqrt K _ _ _ _ _ _ _ P s X _ = 1 := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := K)
  exact ⟨P, @vecChoice K _ P, fun _ _ => rfl⟩

end Vec

/-! ### Graded lines with the sign pivotal structure -/

section SignLines

/-- Non-example. The `ℤ`-graded rational lines with the sign pivotal structure have no
consistent choice of square roots of dimensions over `ℚ`: the line of degree `1` is simple of
dimension `-1`, which is not a square. The source's field is algebraically closed. -/
theorem isEmpty_signLines : IsEmpty (DimSqrtChoice ℚ SignLines) := by
  refine ⟨fun s => ?_⟩
  have : Simple (SignLines.obj 1) :=
    Pointed.simple (b := Pointed.trivialBicharacter ℚ ℤ) _
  have h := s.sq_sqrt (SignLines.obj 1)
  rw [SignLines.scalarDim_eq] at h
  have h1 : SignLines.deg (SignLines.obj 1) = 1 := rfl
  rw [h1, zpow_one] at h
  have h2 := sq_nonneg (s.sqrt (SignLines.obj 1))
  rw [h] at h2
  norm_num at h2

end SignLines

/-! ### Plain graded lines -/

section PlainLines

/-- The choice for the `ℤ/3`-graded rational lines with value `ε = ±1` at the two lines of
non-zero degree. -/
def plainChoice (ε : ℚ) (hε : ε ^ 2 = 1) : DimSqrtChoice ℚ (PlainLines (ZMod 3)) where
  sqrt x _ := if PlainLines.deg x = 0 then 1 else ε
  sq_sqrt x _ := by
    rw [PlainLines.scalarDim_eq]
    split_ifs
    · exact one_pow 2
    · exact hε
  sqrt_unit := if_pos PlainLines.deg_tensorUnit
  sqrt_dual x y _ _ _ := by
    rw [PlainLines.deg_eq_neg_of_exactPairing x y]
    exact if_congr neg_eq_zero rfl rfl

/-- Example. The `ℤ/3`-graded rational lines, all of dimension `1`, have a consistent choice of
square roots of dimensions. -/
theorem nonempty_plainLines : Nonempty (DimSqrtChoice ℚ (PlainLines (ZMod 3))) :=
  ⟨plainChoice 1 (one_pow 2)⟩

/-- Property. A choice for the `ℤ/3`-graded rational lines is determined by its value at the
line of degree `1`: the value at the unit object is `1`, and the line of degree `2` is the dual
of the line of degree `1`. -/
theorem eq_of_sqrt_obj_one_eq :
    ∀ s t : DimSqrtChoice ℚ (PlainLines (ZMod 3)),
      s.sqrt (PlainLines.obj 1) = t.sqrt (PlainLines.obj 1) → s = t := by
  intro s t h
  refine ext fun X _ => ?_
  have h3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases h3 (PlainLines.deg X) with h0 | h1 | h2
  · obtain rfl : X = 𝟙_ (PlainLines (ZMod 3)) := PlainLines.ext h0
    rw [s.sqrt_unit, t.sqrt_unit]
  · obtain rfl : X = PlainLines.obj 1 := PlainLines.ext h1
    exact h
  · obtain rfl : X = ((PlainLines.obj 1 : PlainLines (ZMod 3))ᘁ : PlainLines (ZMod 3)) :=
      PlainLines.ext (h2.trans (by decide))
    rw [sqrt_rightDual s, sqrt_rightDual t, h]

/-- Value. The `ℤ/3`-graded rational lines have exactly two consistent choices of square roots
of dimensions: the value at the two lines of non-zero degree is `1` or `-1`. -/
theorem card_plainLines : Nat.card (DimSqrtChoice ℚ (PlainLines (ZMod 3))) = 2 := by
  have hneg : ((-1 : ℚ)) ^ 2 = 1 := by norm_num
  have hval : ∀ (ε : ℚ) (hε : ε ^ 2 = 1),
      (plainChoice ε hε).sqrt (PlainLines.obj 1) = ε := fun ε hε =>
    show (if PlainLines.deg (PlainLines.obj (1 : ZMod 3)) = 0 then (1 : ℚ) else ε) = ε from
      if_neg (by decide)
  refine Nat.card_eq_two_iff.2 ⟨plainChoice 1 (one_pow 2), plainChoice (-1) hneg, fun h => ?_,
    Set.eq_univ_of_forall fun s => ?_⟩
  · have h2 := congrArg (fun s => s.sqrt (PlainLines.obj 1)) h
    simp only [hval] at h2
    norm_num at h2
  · rcases sqrt_eq_or_eq_neg s (plainChoice 1 (one_pow 2)) (PlainLines.obj 1) with h | h
    · exact Or.inl (eq_of_sqrt_obj_one_eq _ _ h)
    · refine Or.inr (eq_of_sqrt_obj_one_eq _ _ ?_)
      rw [h, hval, hval]

end PlainLines

/-! ### A Tambara-Yamagami category -/

section TambaraYamagami

open TambaraYamagami

attribute [local instance] TambaraYamagami.simple_X

/-- Example beyond lines. Let `k` be a field in which `2 ≠ 0` and `C` the Tambara-Yamagami
category of the Klein four-group over `k`, with the simple objects `a` of the group and the
simple object `m`, `m ⊗ m = ⨁ a`. It has a spherical structure in which `m` has dimension `2`
and every `a` has dimension `1`, and for each `r` with `r² = 2` a consistent choice of square
roots of dimensions with `√d_m = r`. -/
theorem exists_sqrt_tambaraYamagami_klein {k : Type w} [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (_ : RightRigidCategory (TY (kleinDatum h2)).1)
      (_ : PivotalCategoryB (TY (kleinDatum h2)).1),
      IsSpherical (TY (kleinDatum h2)).1 ∧
      PivotalCategoryB.scalarDim k ((realization (kleinDatum h2)).X none) = 2 ∧
      (∀ a, PivotalCategoryB.scalarDim k ((realization (kleinDatum h2)).X (some a)) = 1) ∧
      ∀ r : k, r ^ 2 = 2 → ∃ s : DimSqrtChoice k (TY (kleinDatum h2)).1,
        s.sqrt ((realization (kleinDatum h2)).X none) = r := by
  classical
  have h4 : ((2 : k)) ^ 2 = (Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) : k) := by
    have h : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
    rw [h]
    norm_num
  obtain ⟨hR, hP, hS, ha, hm⟩ := exists_isSpherical_dim_TY (kleinDatum h2) 2 h4
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ (TY (kleinDatum h2)).1))) :=
    (isFusion (kleinDatum h2)).unit_end
  have hne : 𝟙 (𝟙_ (TY (kleinDatum h2)).1) ≠ 0 := id_ne_zero_of_bijective_algebraMap hunit
  have dm : PivotalCategoryB.scalarDim k ((realization (kleinDatum h2)).X none) = 2 := by
    rw [PivotalCategoryB.scalarDim, hm, endScalar_smul_id k hne]
  have da : ∀ a, PivotalCategoryB.scalarDim k ((realization (kleinDatum h2)).X (some a)) = 1 :=
    fun a => by rw [PivotalCategoryB.scalarDim, ha, endScalar_id k hne]
  refine ⟨hR, hP, hS, dm, da, fun r hr => ?_⟩
  have h21 : (2 : k) ≠ 1 := fun h => h2 (by linear_combination 2 * h)
  refine ⟨{ sqrt := fun X _ => if PivotalCategoryB.scalarDim k X = 1 then 1 else r
            sq_sqrt := fun X _ => ?_
            sqrt_unit := ?_
            sqrt_dual := fun X Y _ _ _ => ?_ }, ?_⟩
  · obtain ⟨s, ⟨e⟩⟩ := exists_iso_X_of_simple (kleinDatum h2) X
    rw [← PivotalCategoryB.scalarDim_eq_of_iso k e]
    cases s with
    | none => rw [dm, if_neg h21, hr]
    | some a => rw [da a, if_pos rfl, one_pow]
  · intro _
    rw [if_pos (PivotalCategoryB.scalarDim_unit k hunit)]
  · rw [PivotalCategoryB.scalarDim_eq_of_exactPairing k hunit X Y]
  · show (if PivotalCategoryB.scalarDim k ((realization (kleinDatum h2)).X none) = 1 then 1
      else r) = r
    rw [dm, if_neg h21]

/-- Value beyond lines. In the Tambara-Yamagami category of the Klein four-group over the real
numbers, with a spherical structure in which `m` has dimension `2`, some consistent choice has
`√d_m = √2` and some has `√d_m = -√2`, and every consistent choice has one of the two
values. -/
theorem sqrt_tambaraYamagami_klein_real :
    ∃ (_ : RightRigidCategory (TY (kleinDatum (k := ℝ) two_ne_zero)).1)
      (_ : PivotalCategoryB (TY (kleinDatum (k := ℝ) two_ne_zero)).1),
      IsSpherical (TY (kleinDatum (k := ℝ) two_ne_zero)).1 ∧
      PivotalCategoryB.scalarDim ℝ ((realization (kleinDatum (k := ℝ) two_ne_zero)).X none) = 2 ∧
      (∃ s : DimSqrtChoice ℝ (TY (kleinDatum (k := ℝ) two_ne_zero)).1,
        s.sqrt ((realization (kleinDatum (k := ℝ) two_ne_zero)).X none) = Real.sqrt 2) ∧
      (∃ s : DimSqrtChoice ℝ (TY (kleinDatum (k := ℝ) two_ne_zero)).1,
        s.sqrt ((realization (kleinDatum (k := ℝ) two_ne_zero)).X none) = -Real.sqrt 2) ∧
      ∀ s : DimSqrtChoice ℝ (TY (kleinDatum (k := ℝ) two_ne_zero)).1,
        s.sqrt ((realization (kleinDatum (k := ℝ) two_ne_zero)).X none) = Real.sqrt 2 ∨
          s.sqrt ((realization (kleinDatum (k := ℝ) two_ne_zero)).X none) = -Real.sqrt 2 := by
  obtain ⟨hR, hP, hS, dm, -, hs⟩ := exists_sqrt_tambaraYamagami_klein (k := ℝ) two_ne_zero
  have h1 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨hR, hP, hS, dm, hs _ h1, hs _ (by rw [neg_sq, h1]), fun s => ?_⟩
  have h := s.sq_sqrt ((realization (kleinDatum (k := ℝ) two_ne_zero)).X none)
  rw [dm, ← h1] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

/-- Non-example beyond lines. In the Tambara-Yamagami category of the Klein four-group over the
rational numbers, with a spherical structure in which `m` has dimension `2`, there is no
consistent choice of square roots of dimensions: `2` is not a square in `ℚ`. -/
theorem isEmpty_tambaraYamagami_klein_rat :
    ∃ (_ : RightRigidCategory (TY (kleinDatum (k := ℚ) two_ne_zero)).1)
      (_ : PivotalCategoryB (TY (kleinDatum (k := ℚ) two_ne_zero)).1),
      IsSpherical (TY (kleinDatum (k := ℚ) two_ne_zero)).1 ∧
      PivotalCategoryB.scalarDim ℚ ((realization (kleinDatum (k := ℚ) two_ne_zero)).X none) = 2 ∧
      IsEmpty (DimSqrtChoice ℚ (TY (kleinDatum (k := ℚ) two_ne_zero)).1) := by
  obtain ⟨hR, hP, hS, dm, -, -⟩ := exists_sqrt_tambaraYamagami_klein (k := ℚ) two_ne_zero
  refine ⟨hR, hP, hS, dm, ⟨fun s => ?_⟩⟩
  have h := s.sq_sqrt ((realization (kleinDatum (k := ℚ) two_ne_zero)).X none)
  rw [dm] at h
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have h3 : ((s.sqrt ((realization (kleinDatum (k := ℚ) two_ne_zero)).X none) : ℚ) : ℝ) ^ 2 =
      2 := by exact_mod_cast h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h3.trans (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm)
    with h5 | h5
  · exact hirr ⟨_, h5⟩
  · exact hirr.neg ⟨_, h5⟩

end TambaraYamagami

/-! ### The dimension as a scalar -/

section ScalarDim

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The setting of the source. In a fusion category the square of the chosen root of a simple
object `X` gives the dimension of `X` itself, the endomorphism `dim X` of the unit object: the
dimension is the multiple of the identity by the scalar `d_X`, and the default value of `d_X`
is not used there. -/
theorem sq_sqrt_smul_id_of_isFusion [IsFusion k C] (s : DimSqrtChoice k C) (X : C) [Simple X] :
    (s.sqrt X ^ 2) • 𝟙 (𝟙_ C) = PivotalCategoryB.dim X := by
  rw [s.sq_sqrt X]
  exact endScalar_smul_id_eq IsFusion.unit_end (PivotalCategoryB.dim X)

end ScalarDim

end TensorCat.DimSqrtChoiceSanity
