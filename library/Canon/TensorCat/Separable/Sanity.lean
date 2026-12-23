import Canon.TensorCat.Separable
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.FieldTheory.RatFuncImperfect
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.VecExtension
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic

/-!
# Tests for separable tensor categories

* A separable tensor category is a multifusion category over a perfect field, and its
  Drinfeld centre is semisimple; over a perfect field a multifusion category is separable
  exactly when its Drinfeld centre is semisimple.
* Over a perfect field, a braided multifusion category in which the unit object detects
  morphisms out of tensor products is separable: its centre is equivalent to the category
  itself.
* The category of finite-dimensional vector spaces over a field is separable exactly when
  the field is perfect; over the rational functions in one variable over the field with two
  elements it is not.
* The category of vector spaces graded by a group `G`, with trivial associator, is not
  separable over a field `k` as soon as there is a non-zero additive map `G → k`: the centre
  then contains the plane on which `g` acts through `[[1, χ g], [0, 1]]`, which is
  indecomposable and not simple.  In particular the vector spaces graded by the cyclic group
  of order `p` are not separable in characteristic `p`.
* The category of vector spaces graded by a finite group `G`, with associator twisted by any
  3-cocycle, is separable over a perfect field in which the order of `G` is not zero: its
  centre is a fusion category.  Hence, over a perfect field, the vector spaces graded by a
  cyclic group of prime order `p` are separable exactly when `p` is not zero in the field.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u u₁

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The field of a separable tensor category is perfect. -/
theorem IsSeparable.perfectField (h : IsSeparable k C) : PerfectField k :=
  h.1

/-- Over a field that is not perfect no category is a separable tensor category. -/
theorem not_isSeparable_of_not_perfectField (hk : ¬ PerfectField k) : ¬ IsSeparable k C :=
  fun h => hk h.perfectField

/-- A separable tensor category is a multifusion category. -/
theorem IsSeparable.isMultifusion (h : IsSeparable k C) : IsMultifusion k C :=
  h.2.1

/-- A separable tensor category is semisimple. -/
theorem IsSeparable.isSemisimple (h : IsSeparable k C) : IsSemisimple C :=
  h.2.1.toIsSemisimple

/-- The Drinfeld centre of a separable tensor category is semisimple. -/
theorem IsSeparable.isSemisimple_drinfeldCenter [MonoidalPreadditive C] (h : IsSeparable k C) :
    IsSemisimple (DrinfeldCenter C) := by
  obtain ⟨_, _, _, P, L, hin, hss⟩ := h
  obtain rfl := hin.preadditive_eq
  exact hss

/-- The choice of the inherited structure is harmless: the Drinfeld centre of a separable
tensor category is semisimple for every additive and linear structure of the centre that is
inherited from the category. -/
theorem IsSeparable.isSemisimple_of_isInherited (h : IsSeparable k C)
    (P : Preadditive (DrinfeldCenter C)) (L : Linear k (DrinfeldCenter C))
    (hin : DrinfeldCenter.IsInherited k C) : IsSemisimple (DrinfeldCenter C) := by
  have : MonoidalPreadditive C := h.2.1.monoidalPreadditiveB
  obtain rfl := hin.preadditive_eq
  exact h.isSemisimple_drinfeldCenter

/-- Over a perfect field, a multifusion category with additive tensor product is separable
exactly when its Drinfeld centre is semisimple. -/
theorem isSeparable_iff_isSemisimple_drinfeldCenter [PerfectField k] [MonoidalPreadditive C]
    (h : IsMultifusion k C) : IsSeparable k C ↔ IsSemisimple (DrinfeldCenter C) :=
  haveI : MonoidalLinear k C := h.monoidalLinear
  ⟨fun hs => hs.isSemisimple_drinfeldCenter, fun hz =>
    ⟨‹PerfectField k›, h, ‹MonoidalPreadditive C›, inferInstance, inferInstance,
      DrinfeldCenter.isInherited k C, hz⟩⟩

/-- Separability without a chosen structure on the centre: the field is perfect, the category
is multifusion, and the Drinfeld centre, with the zero morphisms that it has because the
tensor product is additive, is semisimple. -/
theorem isSeparable_iff_exists_monoidalPreadditive :
    IsSeparable k C ↔
      PerfectField k ∧ IsMultifusion k C ∧
        ∃ _ : MonoidalPreadditive C, IsSemisimple (DrinfeldCenter C) :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.1.monoidalPreadditiveB,
      haveI : MonoidalPreadditive C := h.2.1.monoidalPreadditiveB
      h.isSemisimple_drinfeldCenter⟩,
    fun ⟨hk, hm, _, hz⟩ =>
      haveI : PerfectField k := hk
      (isSeparable_iff_isSemisimple_drinfeldCenter hm).2 hz⟩

/-- In a braided semisimple category whose unit object detects morphisms out of tensor
products, the Drinfeld centre is semisimple: it is equivalent to the category itself. -/
theorem isSemisimple_drinfeldCenter_of_unitDetects [MonoidalPreadditive C] [BraidedCategory C]
    (hC : UnitDetects C) [IsSemisimple C] : IsSemisimple (DrinfeldCenter C) := by
  exact @IsSemisimple.of_isEquivalence C _ _ (DrinfeldCenter C) _ _ (Center.ofBraided C)
    (isEquivalence_ofBraided hC) _

/-- Over a perfect field, a braided multifusion category whose unit object detects morphisms
out of tensor products is separable. -/
theorem isSeparable_of_unitDetects [PerfectField k] [MonoidalPreadditive C] [BraidedCategory C]
    (hC : UnitDetects C) (h : IsMultifusion k C) : IsSeparable k C :=
  haveI : IsSemisimple C := h.toIsSemisimple
  (isSeparable_iff_isSemisimple_drinfeldCenter h).2 (isSemisimple_drinfeldCenter_of_unitDetects hC)

end General

/-- The category of finite-dimensional vector spaces over a perfect field is a separable
tensor category. -/
theorem isSeparable_fgModuleCat (k : Type u) [Field k] [PerfectField k] :
    IsSeparable k (FGModuleCat.{u} k) :=
  isSeparable_of_unitDetects (unitDetects_fgModuleCat k) fgModuleCat_isMultifusion

/-- The category of finite-dimensional vector spaces over a field is a separable tensor
category exactly when the field is perfect. -/
theorem isSeparable_fgModuleCat_iff (k : Type u) [Field k] :
    IsSeparable k (FGModuleCat.{u} k) ↔ PerfectField k :=
  ⟨fun h => h.perfectField, fun _ => isSeparable_fgModuleCat k⟩

/-- The finite-dimensional vector spaces over the field of rational functions in one variable
over the field with two elements are not a separable tensor category: that field is not
perfect. -/
theorem not_isSeparable_fgModuleCat_ratFunc :
    ¬ IsSeparable (RatFunc (ZMod 2)) (FGModuleCat.{0} (RatFunc (ZMod 2))) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  not_isSeparable_of_not_perfectField (RatFunc.not_perfectField_zmod 2)

/-- The finite-dimensional real vector spaces are not a separable tensor category over the
rational numbers, although that field is perfect and their Drinfeld centre is semisimple: the
endomorphisms of the line are not finite-dimensional over the rational numbers. -/
theorem not_isSeparable_rat_real : ¬ IsSeparable ℚ (FGModuleCat.{0} ℝ) := fun h =>
  fgModuleCat_not_finite_end ℚ ℝ not_finite_rat_real
    (h.isMultifusion.finite_hom _ _)

section Graded

variable {k : Type u} [Field k] {G : Type u₁} [Group G]

/-- If a group `G` has a non-zero additive map to the field `k`, the category of `G`-graded
vector spaces over `k` with trivial associator is not separable: its Drinfeld centre is not
semisimple. -/
theorem not_isSeparable_vecG_of_additive (χ : G → k) (hχ : ∀ g h, χ (g * h) = χ g + χ h)
    {g₀ : G} (hg₀ : χ g₀ ≠ 0) :
    ¬ IsSeparable k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) := fun h =>
  VecG.not_isSemisimple_drinfeldCenter χ hχ (Ne.isUnit hg₀)
    (IsSeparable.isSemisimple_drinfeldCenter h)

/-- The category of vector spaces graded by a finite group `G`, with associator twisted by
any 3-cocycle `ω`, is separable over a perfect field `k` in which the order of `G` is not
zero. -/
theorem isSeparable_vecG_of_card_ne_zero [PerfectField k] [Fintype G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (hG : (Fintype.card G : k) ≠ 0) :
    IsSeparable k (VecG k ω) :=
  (isSeparable_iff_isSemisimple_drinfeldCenter (VecG.isFusion).toIsMultifusion).2
    (VecG.isFusion_drinfeldCenter hG).toIsMultifusion.toIsSemisimple

end Graded

/-- Over a field of characteristic `p`, the category of vector spaces graded by the cyclic
group `ℤ/p`, with trivial associator (the 3-cocycle `ω = 1`), is not separable. For `p = 0`
the group is `ℤ`. -/
theorem not_isSeparable_vecG_zmod (k : Type u) [Field k] (p : ℕ) [CharP k p]
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ) (hω : ω = 1) :
    ¬ IsSeparable k (VecG k ω) := by
  subst hω
  exact not_isSeparable_vecG_of_additive
    (fun g => ZMod.castHom (dvd_refl p) k (Multiplicative.toAdd g)) (fun g h => by simp)
    (g₀ := Multiplicative.ofAdd 1) (by simp)

/-- For a prime `p`, the category of vector spaces graded by the cyclic group `ℤ/p`, with
trivial associator (the 3-cocycle `ω = 1`), is separable over a perfect field `k` exactly
when `p` is not zero in `k`. -/
theorem isSeparable_vecG_zmod_iff (k : Type u) [Field k] [PerfectField k] (p : ℕ)
    [Fact p.Prime]
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ) (hω : ω = 1) :
    IsSeparable k (VecG k ω) ↔ (p : k) ≠ 0 := by
  constructor
  · intro h hp
    have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
    exact not_isSeparable_vecG_zmod k p ω hω h
  · intro hp
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    refine isSeparable_vecG_of_card_ne_zero ω ?_
    rw [Fintype.card_multiplicative, ZMod.card]
    exact hp

end TensorCat
