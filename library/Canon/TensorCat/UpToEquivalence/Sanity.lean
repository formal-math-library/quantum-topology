/-
Tests for fusion and group-theoretical categories up to tensor equivalence.
-/
import Canon.TensorCat.UpToEquivalence
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.GroupTheoretical.Sanity
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.Functor

/-!
# Tests for `TensorCat.IsFusionUpToEquivalence` and `TensorCat.IsGroupTheoreticalUpToEquivalence`

* The two notions of the source, spelled out: a category is fusion up to equivalence exactly
  when some equivalence of categories to a fusion category has a `k`-linear monoidal functor,
  and group-theoretical up to equivalence exactly when such an equivalence goes to a
  group-theoretical fusion category.
* Fusion categories and group-theoretical categories are closed under tensor equivalence, so a
  category is fusion up to equivalence exactly when it is a fusion category, and
  group-theoretical up to equivalence exactly when it is group-theoretical.
* Both notions are invariant under tensor equivalence, and a category that is group-theoretical
  up to equivalence is fusion up to equivalence.
* Examples: finite-dimensional vector spaces and the complex representations of the symmetric
  group on three letters are group-theoretical up to equivalence; the complex Fibonacci
  category is fusion up to equivalence and not group-theoretical up to equivalence.
* Non-examples: the representations of the group of order two in characteristic two, and the
  complex vector spaces as a linear category over the real numbers, are not fusion up to
  equivalence, hence not group-theoretical up to equivalence.
-/

namespace TensorCat

namespace UpToEquivalenceSanity

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-! ### Fusion up to equivalence -/

/-- Fusion up to equivalence, spelled out: some equivalence of categories from `D` to a fusion
category over `k` has a functor that is monoidal and `k`-linear. -/
theorem isFusionUpToEquivalence_iff_exists :
    IsFusionUpToEquivalence k D ↔
      ∃ (F : Type u) (_ : Category.{v} F) (_ : Preadditive F) (_ : Linear k F)
        (_ : MonoidalCategory F) (e : D ≌ F) (_ : e.functor.Monoidal),
        IsFusion k F ∧ e.functor.Additive ∧ e.functor.Linear k := by
  constructor
  · rintro ⟨F, _, _, _, _, hF, hE⟩
    obtain ⟨e, hM, hA, hL⟩ := (isTensorEquivalent_iff k D F).mp hE
    exact ⟨F, _, _, _, _, e, hM, hF, hA, hL⟩
  · rintro ⟨F, _, _, _, _, e, hM, hF, hA, hL⟩
    exact ⟨F, _, _, _, _, hF, (isTensorEquivalent_iff k D F).mpr ⟨e, hM, hA, hL⟩⟩

/-- A category is fusion up to equivalence exactly when it is a fusion category: fusion
categories are closed under tensor equivalence. -/
theorem isFusionUpToEquivalence_iff : IsFusionUpToEquivalence k D ↔ IsFusion k D := by
  constructor
  · rintro ⟨F, _, _, _, _, hF, hE⟩
    exact hE.symm.isFusion
  · intro hD
    exact ⟨D, _, _, _, _, hD, IsTensorEquivalent.refl k D⟩

/-- Fusion up to equivalence is invariant under tensor equivalence. -/
theorem isFusionUpToEquivalence_congr {D' : Type u} [Category.{v} D'] [Preadditive D']
    [Linear k D'] [MonoidalCategory D'] (h : IsTensorEquivalent k D D') :
    IsFusionUpToEquivalence k D ↔ IsFusionUpToEquivalence k D' := by
  constructor
  · rintro ⟨F, _, _, _, _, hF, hE⟩
    exact ⟨F, _, _, _, _, hF, h.symm.trans hE⟩
  · rintro ⟨F, _, _, _, _, hF, hE⟩
    exact ⟨F, _, _, _, _, hF, h.trans hE⟩

/-- Example: finite-dimensional vector spaces are fusion up to equivalence. -/
theorem isFusionUpToEquivalence_fgModuleCat (k : Type u) [Field k] :
    IsFusionUpToEquivalence k (FGModuleCat.{u} k) :=
  isFusionUpToEquivalence_iff.mpr (isGroupTheoretical_fgModuleCat k).isFusion

/-- Example: the complex Fibonacci category is fusion up to equivalence. -/
theorem isFusionUpToEquivalence_fib_complex :
    IsFusionUpToEquivalence ℂ (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum) :=
  isFusionUpToEquivalence_iff.mpr (FSymbol.Fibonacci.Fib.isFusion _)

/-- Non-example: over a field of characteristic two, the finite-dimensional representations of
the group of order two are not fusion up to equivalence. -/
theorem not_isFusionUpToEquivalence_fdRep_cyclicTwo (k : Type u) [Field k] [CharP k 2] :
    ¬ IsFusionUpToEquivalence k (FDRep k (Multiplicative (ZMod 2))) :=
  fun h => BasicSanity.not_isFusion_fdRep_cyclicTwo k (isFusionUpToEquivalence_iff.mp h)

/-- Non-example: finite-dimensional complex vector spaces, as a linear monoidal category over
the real numbers, are not fusion up to equivalence. -/
theorem not_isFusionUpToEquivalence_real_complex :
    ¬ IsFusionUpToEquivalence ℝ (FGModuleCat.{0} ℂ) :=
  fun h => BasicSanity.not_isFusion_real_complex (isFusionUpToEquivalence_iff.mp h)

/-! ### Group-theoretical up to equivalence -/

/-- Group-theoretical up to equivalence, spelled out: some equivalence of categories from `D`
to a group-theoretical fusion category over `k` has a functor that is monoidal and
`k`-linear. -/
theorem isGroupTheoreticalUpToEquivalence_iff_exists :
    IsGroupTheoreticalUpToEquivalence k D ↔
      ∃ (F : Type u) (_ : Category.{v} F) (_ : Preadditive F) (_ : Linear k F)
        (_ : MonoidalCategory F) (e : D ≌ F) (_ : e.functor.Monoidal),
        IsGroupTheoretical k F ∧ e.functor.Additive ∧ e.functor.Linear k := by
  constructor
  · rintro ⟨F, _, _, _, _, hF, hE⟩
    obtain ⟨e, hM, hA, hL⟩ := (isTensorEquivalent_iff k D F).mp hE
    exact ⟨F, _, _, _, _, e, hM, hF, hA, hL⟩
  · rintro ⟨F, _, _, _, _, e, hM, hF, hA, hL⟩
    exact ⟨F, _, _, _, _, hF, (isTensorEquivalent_iff k D F).mpr ⟨e, hM, hA, hL⟩⟩

/-- A category is group-theoretical up to equivalence exactly when it is a group-theoretical
fusion category: these are closed under tensor equivalence. -/
theorem isGroupTheoreticalUpToEquivalence_iff :
    IsGroupTheoreticalUpToEquivalence k D ↔ IsGroupTheoretical k D := by
  constructor
  · rintro ⟨F, _, _, _, _, hF, hE⟩
    exact hF.of_isTensorEquivalent hE
  · intro hD
    exact ⟨D, _, _, _, _, hD, IsTensorEquivalent.refl k D⟩

/-- Group-theoretical up to equivalence is invariant under tensor equivalence. -/
theorem isGroupTheoreticalUpToEquivalence_congr {D' : Type u} [Category.{v} D'] [Preadditive D']
    [Linear k D'] [MonoidalCategory D'] (h : IsTensorEquivalent k D D') :
    IsGroupTheoreticalUpToEquivalence k D ↔ IsGroupTheoreticalUpToEquivalence k D' := by
  constructor
  · rintro ⟨F, _, _, _, _, hF, hE⟩
    exact ⟨F, _, _, _, _, hF, h.symm.trans hE⟩
  · rintro ⟨F, _, _, _, _, hF, hE⟩
    exact ⟨F, _, _, _, _, hF, h.trans hE⟩

/-- A category that is group-theoretical up to equivalence is fusion up to equivalence. -/
theorem isFusionUpToEquivalence_of_isGroupTheoreticalUpToEquivalence
    (h : IsGroupTheoreticalUpToEquivalence k D) : IsFusionUpToEquivalence k D := by
  obtain ⟨F, _, _, _, _, hF, hE⟩ := h
  exact ⟨F, _, _, _, _, hF.isFusion, hE⟩

/-- Example: finite-dimensional vector spaces are group-theoretical up to equivalence. -/
theorem isGroupTheoreticalUpToEquivalence_fgModuleCat (k : Type u) [Field k] :
    IsGroupTheoreticalUpToEquivalence k (FGModuleCat.{u} k) :=
  isGroupTheoreticalUpToEquivalence_iff.mpr (isGroupTheoretical_fgModuleCat k)

/-- Example: the complex representations of the symmetric group on three letters, a fusion
category that is not pointed, are group-theoretical up to equivalence. -/
theorem isGroupTheoreticalUpToEquivalence_fdRep_dihedralThree :
    IsGroupTheoreticalUpToEquivalence ℂ (FDRep ℂ (DihedralGroup 3)) ∧
      ¬ IsPointed (FDRep ℂ (DihedralGroup 3)) :=
  ⟨isGroupTheoreticalUpToEquivalence_iff.mpr isGroupTheoretical_fdRep_dihedralThree.1,
    isGroupTheoretical_fdRep_dihedralThree.2⟩

/-- Non-example: the complex Fibonacci category is not group-theoretical up to equivalence,
although it is fusion up to equivalence. -/
theorem not_isGroupTheoreticalUpToEquivalence_fib_complex :
    ¬ IsGroupTheoreticalUpToEquivalence ℂ
      (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum) :=
  fun h => not_isGroupTheoretical_fib_complex (isGroupTheoreticalUpToEquivalence_iff.mp h)

/-- Non-example: over a field of characteristic two, the finite-dimensional representations of
the group of order two are not group-theoretical up to equivalence. -/
theorem not_isGroupTheoreticalUpToEquivalence_fdRep_cyclicTwo (k : Type) [Field k]
    [CharP k 2] :
    ¬ IsGroupTheoreticalUpToEquivalence k (FDRep k (Multiplicative (ZMod 2))) :=
  fun h => not_isGroupTheoretical_fdRep_cyclicTwo k (isGroupTheoreticalUpToEquivalence_iff.mp h)

end UpToEquivalenceSanity

end TensorCat
