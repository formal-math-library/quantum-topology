import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.PropertyF.Basic
import Canon.PropertyF.Into
import Canon.Lemmas.PropertyF.Basic
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.GradedLines.Basic
import Canon.Lemmas.PointedCenter.Dual
import Canon.Lemmas.PropertyF.Generator
import Canon.TensorCat.GroupTheoretical
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.QuantumSl2.TiltingPropertyF
import Canon.Lemmas.QuantumSl2.TiltingWeylSeq

/-!
# Tests for property F into the simple objects

* In a braided fusion category it follows from finite braid group images and is equivalent to
  them, to property F and to finiteness of the linear actions on the morphism spaces.
* It fails outside fusion categories, as for graded lines.
* Vector spaces have it, the Fibonacci categories do not, and `C(sl₂, q, ℓ)` has it exactly for
  `ℓ ∈ {2, 3, 4, 6}`.
-/

namespace PropertyF.Sanity.Into

open CategoryTheory MonoidalCategory GradedLines

universe w v u

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [hC : TensorCat.IsFusion k C]

/-- In a braided fusion category finite braid group images give property F into the simple
objects. -/
theorem hasPropertyFInto_of_hasFiniteBraidGroupImages (h : HasFiniteBraidGroupImages C) :
    HasPropertyFInto k C := ⟨hC, fun X m a _ =>
  ((h X m).image fun (g : Aut (BraidRep.tensorPow X m)) (f : BraidRep.tensorPow X m ⟶ a) =>
    g.hom ≫ f).subset (by
    rintro _ ⟨c, rfl⟩
    exact ⟨BraidRep.rep X m c, ⟨c, rfl⟩, rfl⟩)⟩

/-- For a linear category the maps of morphism spaces are the linear maps given by composition
before the morphism, so finiteness may be asked of these. -/
theorem hasPropertyFInto_iff_leftComp :
    HasPropertyFInto k C ↔ ∀ (X : C) (m : ℕ) (a : C), Simple a →
      (Set.range fun c : Braid.BraidGroup m =>
        Linear.leftComp k a (BraidRep.rep X m c).hom).Finite :=
  (and_iff_right hC).trans <| forall₄_congr fun X m a _ => by
    rw [← Set.finite_image_iff (f := fun T : (BraidRep.tensorPow X m ⟶ a) →ₗ[k]
      (BraidRep.tensorPow X m ⟶ a) => ⇑T) DFunLike.coe_injective.injOn, ← Set.range_comp]
    rfl

/-- In a braided fusion category it is property F. -/
theorem hasPropertyFInto_iff_hasPropertyF : HasPropertyFInto k C ↔ HasPropertyF k C :=
  (hasPropertyFInto_iff_leftComp k).trans (hasPropertyF_iff_finite_range_leftComp k).symm

/-- In a braided fusion category it is finiteness of the braid group images. -/
theorem hasPropertyFInto_iff_hasFiniteBraidGroupImages :
    HasPropertyFInto k C ↔ HasFiniteBraidGroupImages C :=
  (hasPropertyFInto_iff_hasPropertyF k).trans (hasPropertyF_iff_hasFiniteBraidGroupImages k)

/-- It can be decided on a generating object: when every simple object is a retract of a tensor
power of `X`, it holds exactly when the braid groups have finite images on the tensor powers of
`X` alone. -/
theorem hasPropertyFInto_iff_generator (X : C)
    (hgen : ∀ S : C, Simple S → ∃ a : ℕ, Nonempty (Retract S (BraidRep.tensorPow X a))) :
    HasPropertyFInto k C ↔ ∀ n : ℕ, (Set.range (BraidRep.rep X n)).Finite :=
  (hasPropertyFInto_iff_hasFiniteBraidGroupImages k).trans ⟨fun h n => h X n, fun h =>
    (TensorCat.hasPropertyF_of_generator (k := k) X h hgen).hasFiniteBraidGroupImages k⟩

end Fusion

/-- Braided fusion categories over an algebraically closed field that are pointed, such as
`(A₂, 1)` and the toric code, or group-theoretical have it. -/
theorem hasPropertyFInto_pointed_or_groupTheoretical {k : Type w} [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [TensorCat.IsFusion k C]
    (h : TensorCat.IsPointed C ∨ TensorCat.IsGroupTheoretical k C) : HasPropertyFInto k C := by
  refine hasPropertyFInto_of_hasFiniteBraidGroupImages k ?_
  rcases h with hC | ⟨-, D, _, _, _, _, _, hP, hM⟩
  · exact hasFiniteBraidGroupImages_of_isPointed (k := k) hC
  · exact PointedCenter.hasFiniteBraidGroupImages_of_isMoritaEquivalent hP hM

/-- Finite-dimensional vector spaces have it. -/
theorem hasPropertyFInto_fgModuleCat (k : Type u) [Field k] :
    HasPropertyFInto k (FGModuleCat.{u} k) :=
  have : TensorCat.IsFusion k (FGModuleCat.{u} k) := TensorCat.fgModuleCat_isFusion
  hasPropertyFInto_of_hasFiniteBraidGroupImages k (hasFiniteBraidGroupImages_of_symmetric _)

/-- Rational lines with the sign braiding do not have it, not being a fusion category, although
their braid group images are finite. -/
theorem not_hasPropertyFInto_lines_sign :
    ¬ HasPropertyFInto ℚ (Lines (intBichar ratNegOne)) := fun h =>
  not_hasPropertyF_lines (intBichar ratNegOne)
    ⟨h.1, fun X m a _ => BraidRep.finite_range_homRep ℚ a X m
      ((hasFiniteBraidGroupImages_lines_iff _).2 (fun _ => isOfFinOrder_ratNegOne_zpow _) X m)⟩

/-- A Fibonacci category over a field of characteristic zero, whatever its braiding, does not
have it. -/
theorem not_hasPropertyFInto_fib {k : Type v} [Field k] [CharZero k]
    (d : FSymbol.Fibonacci.Datum k) [BraidedCategory (FSymbol.Fibonacci.Fib d)] :
    ¬ HasPropertyFInto k (FSymbol.Fibonacci.Fib d) :=
  have := FSymbol.Fibonacci.Fib.isFusion d
  fun h => not_hasPropertyF_of_fibonacci (FSymbol.Fibonacci.Fib.realization d)
    ((FSymbol.Fibonacci.Fib.realization d).simple
      (FSymbol.Fibonacci.Fib.realization_generates d) 1) d.a_mul_self_add d.b_mul_self
    (FSymbol.Fibonacci.Fib.realization_fSymbol d) ((hasPropertyFInto_iff_hasPropertyF k).1 h)

/-- The Fibonacci category over the complex numbers with its braiding at `e^{πi/5}` does not
have it. -/
theorem not_hasPropertyFInto_fib_complex :
    ¬ HasPropertyFInto ℂ (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum) :=
  not_hasPropertyFInto_fib FSymbol.Fibonacci.complexDatum

/-- `C(sl₂, q, ℓ)` has property F into the simple objects exactly for `ℓ ∈ {2, 3, 4, 6}`. -/
theorem hasPropertyFInto_verlindeCat_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (s : ℂˣ)
    (h : IsPrimitiveRoot ((s : ℂ) ^ 4) ℓ) :
    HasPropertyFInto ℂ (QuantumSl2.VerlindeCat s) ↔ ℓ ∈ ({2, 3, 4, 6} : Set ℕ) :=
  have := QuantumSl2.VerlindeCat.isFusion hℓ h
  (hasPropertyFInto_iff_hasPropertyF ℂ).trans
    ((QuantumSl2.VerlindeCat.tfae_propertyF hℓ h).out 1 2)

end PropertyF.Sanity.Into
