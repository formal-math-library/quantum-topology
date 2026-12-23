/-
Tests for simple skeins.
-/
import Canon.Skein.SimpleSkein
import Canon.Skein.TorusGenerators
import Canon.Lemmas.Skein.SimpleSkein
import Canon.Lemmas.Skein.TorusGenerators
import Mathlib.Algebra.Field.Rat

/-!
# Tests for `Skein.IsSimpleSkein`

* A simple skein is the class of a framed link which is the vertical band over a loop of the
  surface and has one component; conversely the class of the vertical band over a loop, between
  any two heights, is a simple skein.
* Examples: in the skein algebra of the torus the classes of the curves of coprime slopes are
  simple skeins, among them the generators `x`, `y`, `z` and the threaded elements `(p, q)_T`.
* The augmentation of the skein module, defined when `A ^ 3 = -1`, takes the value `A + A⁻¹` on
  every simple skein.
* Non-examples, at `A = -1` over the rational numbers: the unit (the class of the empty link),
  zero, the sum and the product of the generators `x` and `y` of the torus are not simple.
-/

namespace Skein.SimpleSkeinSanity

open scoped Manifold ContDiff
open TorusProductToSum

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ)

/-! ### Representatives -/

/-- The class of the vertical band over a loop in the interior of the surface is a simple
skein. -/
theorem isSimpleSkein_curveClass {C : Set S} (h : Surface.IsSmoothLoop I C)
    (hint : ∀ p ∈ C, I.IsInteriorPoint p) : IsSimpleSkein o R A (curveClass o R A C) :=
  ⟨C, h, hint, rfl⟩

/-- A simple skein is the class of a framed knot over a simple closed curve with vertical
framing: a framed link whose underlying set is the product of a loop of the surface with the
segment of heights `[-1, 1]`, and which has one connected component. -/
theorem exists_framedLink_of_isSimpleSkein {x : SkeinModule (thickenedOrientation o) R A}
    (hx : IsSimpleSkein o R A x) :
    ∃ (C : Set S) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)), Surface.IsSmoothLoop I C ∧
      (L : Set (S × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      Nat.card (ConnectedComponents (L : Set (S × ℝ))) = 1 ∧
      SkeinModule.mk (thickenedOrientation o) R A L = x := by
  obtain ⟨C, hC, hint, rfl⟩ := hx
  obtain ⟨L, hL, h1⟩ := exists_framedLink_of_isSmoothLoop hC hint
  exact ⟨C, L, hC, hL, h1, (curveClass_eq_mk_of_coe_eq o R A hL).symm⟩

/-- The heights do not matter: the class of every framed link which is the product of a loop in
the interior of the surface with a segment of heights `[a, b]`, `a < b`, is a simple skein. -/
theorem isSimpleSkein_mk_of_coe_eq {C : Set S} (h : Surface.IsSmoothLoop I C)
    (hint : ∀ p ∈ C, I.IsInteriorPoint p) {a b : ℝ} (hab : a < b)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hL : (L : Set (S × ℝ)) = C ×ˢ Set.Icc a b) :
    IsSimpleSkein o R A (SkeinModule.mk (thickenedOrientation o) R A L) := by
  obtain ⟨K, rfl⟩ := exists_link_of_isSmoothLoop h
  refine ⟨K.carrier, h, hint, ?_⟩
  rw [curveClass_of_forall_isInteriorPoint o R A hint]
  exact SkeinModule.mk_ofSet_carrier_prod_Icc (thickenedOrientation o) R A K
    (fun i t => hint _ (Set.mem_iUnion.2 ⟨i, Set.mem_range_self t⟩)) (by norm_num) hab hL

/-! ### The augmentation -/

/-- If `A ^ 3 = -1`, the augmentation of the skein module, which sends a framed link with `k`
components to `(A + A⁻¹) ^ k`, takes the value `A + A⁻¹` on every simple skein. -/
theorem augmentation_eq_of_isSimpleSkein (hA : (A : R) ^ 3 = -1)
    {x : SkeinModule (thickenedOrientation o) R A} (hx : IsSimpleSkein o R A x) :
    SkeinModule.augmentation (thickenedOrientation o) R A hA x = (A : R) + ((A⁻¹ : Rˣ) : R) := by
  obtain ⟨C, hC, hint, rfl⟩ := hx
  exact augmentation_curveClass_of_isSmoothLoop o R A hA hC hint

/-- If `A ^ 3 = -1` and `A + A⁻¹ ≠ 1`, the unit of the skein algebra, the class of the empty
link, is not a simple skein. -/
theorem not_isSimpleSkein_one (hA : (A : R) ^ 3 = -1) (h1 : (A : R) + ((A⁻¹ : Rˣ) : R) ≠ 1) :
    ¬ IsSimpleSkein o R A 1 := by
  intro hx
  have h := augmentation_eq_of_isSimpleSkein o R A hA hx
  rw [show (1 : SkeinModule (thickenedOrientation o) R A) =
    SkeinModule.mk (thickenedOrientation o) R A ∅ from rfl,
    SkeinModule.augmentation_mk_empty] at h
  exact h1 h.symm

/-- If `A ^ 3 = -1` and `A + A⁻¹ ≠ 0`, zero is not a simple skein. -/
theorem not_isSimpleSkein_zero (hA : (A : R) ^ 3 = -1) (h0 : (A : R) + ((A⁻¹ : Rˣ) : R) ≠ 0) :
    ¬ IsSimpleSkein o R A 0 := by
  intro hx
  have h := augmentation_eq_of_isSimpleSkein o R A hA hx
  rw [map_zero] at h
  exact h0 h.symm

end General

/-! ### The torus -/

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- In the skein algebra of the torus the class of the curve of a coprime slope `(p, q)` is a
simple skein. -/
theorem isSimpleSkein_curveClass_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    IsSimpleSkein Surface.torusOrientation R A
      (curveClass Surface.torusOrientation R A (torusCurve p q)) :=
  ⟨torusCurve p q, isSmoothLoop_torusCurve h,
    fun _ _ => BoundarylessManifold.isInteriorPoint, rfl⟩

/-- For coprime `p` and `q` the threaded element `(p, q)_T` of Frohman and Gelca is a simple
skein of the torus. -/
theorem isSimpleSkein_torusThreaded {p q : ℤ} (h : IsCoprime p q) :
    IsSimpleSkein Surface.torusOrientation R A (torusThreaded R A (p, q)) := by
  rw [torusThreaded_of_isCoprime R A h]
  exact isSimpleSkein_curveClass_torusCurve R A h

/-- The generator `x` of the skein algebra of the torus is a simple skein. -/
theorem isSimpleSkein_torusX : IsSimpleSkein Surface.torusOrientation R A (torusX R A) :=
  isSimpleSkein_curveClass_torusCurve R A isCoprime_one_right

/-- The generator `y` of the skein algebra of the torus is a simple skein. -/
theorem isSimpleSkein_torusY : IsSimpleSkein Surface.torusOrientation R A (torusY R A) :=
  isSimpleSkein_curveClass_torusCurve R A isCoprime_one_left

/-- The generator `z` of the skein algebra of the torus is a simple skein. -/
theorem isSimpleSkein_torusZ : IsSimpleSkein Surface.torusOrientation R A (torusZ R A) :=
  isSimpleSkein_curveClass_torusCurve R A isCoprime_one_left

/-- At `A = -1` over the rational numbers, the unit of the skein algebra of the torus is not a
simple skein. -/
theorem not_isSimpleSkein_one_torus :
    ¬ IsSimpleSkein Surface.torusOrientation ℚ (-1) 1 :=
  not_isSimpleSkein_one Surface.torusOrientation ℚ (-1) (by norm_num) (by norm_num)

/-- At `A = -1` over the rational numbers, zero is not a simple skein of the torus. -/
theorem not_isSimpleSkein_zero_torus :
    ¬ IsSimpleSkein Surface.torusOrientation ℚ (-1) 0 :=
  not_isSimpleSkein_zero Surface.torusOrientation ℚ (-1) (by norm_num) (by norm_num)

/-- At `A = -1` over the rational numbers, the sum of the simple skeins `x` and `y` of the torus
is not a simple skein. -/
theorem not_isSimpleSkein_torusX_add_torusY :
    ¬ IsSimpleSkein Surface.torusOrientation ℚ (-1) (torusX ℚ (-1) + torusY ℚ (-1)) := by
  intro hx
  have hA : (((-1 : ℚˣ) : ℚ)) ^ 3 = -1 := by norm_num
  have h := augmentation_eq_of_isSimpleSkein Surface.torusOrientation ℚ (-1) hA hx
  rw [map_add, augmentation_eq_of_isSimpleSkein _ ℚ (-1) hA (isSimpleSkein_torusX ℚ (-1)),
    augmentation_eq_of_isSimpleSkein _ ℚ (-1) hA (isSimpleSkein_torusY ℚ (-1))] at h
  norm_num at h

/-- At `A = -1` over the rational numbers, the product of the simple skeins `x` and `y` of the
torus, whose curves cross once, is not a simple skein. -/
theorem not_isSimpleSkein_torusX_mul_torusY :
    ¬ IsSimpleSkein Surface.torusOrientation ℚ (-1) (torusX ℚ (-1) * torusY ℚ (-1)) := by
  intro hx
  have hA : (((-1 : ℚˣ) : ℚ)) ^ 3 = -1 := by norm_num
  have h := augmentation_eq_of_isSimpleSkein Surface.torusOrientation ℚ (-1) hA hx
  have hX : torusX ℚ (-1) = torusThreaded ℚ (-1) (0, 1) :=
    (torusThreaded_of_isCoprime ℚ (-1) isCoprime_one_right).symm
  have hY : torusY ℚ (-1) = torusThreaded ℚ (-1) (1, 0) :=
    (torusThreaded_of_isCoprime ℚ (-1) isCoprime_one_left).symm
  have h1 : IsCoprime ((0 : ℤ) + 1) ((1 : ℤ) + 0) := by norm_num
  have h2 : IsCoprime ((0 : ℤ) - 1) ((1 : ℤ) - 0) := by norm_num
  rw [hX, hY, torusThreaded_mul_eq, map_add, map_smul, map_smul,
    augmentation_eq_of_isSimpleSkein _ ℚ (-1) hA (isSimpleSkein_torusThreaded ℚ (-1) h1),
    augmentation_eq_of_isSimpleSkein _ ℚ (-1) hA (isSimpleSkein_torusThreaded ℚ (-1) h2)] at h
  norm_num at h

end Torus

end Skein.SimpleSkeinSanity
