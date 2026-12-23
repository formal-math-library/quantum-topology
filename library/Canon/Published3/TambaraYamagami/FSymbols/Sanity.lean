import Canon.Lemmas.Links3.TambaraYamagami.SimpleObject
import Canon.Published3.FusionCategory.SplittingBases
import Canon.Published3.TambaraYamagami.FSymbols
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Tests for the F-symbols of the Tambara–Yamagami categories

* The fusion rules are `a × b = ab`, `a × m = m × a = m` and `m × m = ∑ a`.
* The F-symbols are `χ(a, b)` for `a, m, b` and for `m, a, m`, the matrix `τ χ(a, b)⁻¹` for `m, m,
  m`, and `1` at all other trees.
* With complex values, the entries of this matrix are `ϰ χ(a, b)⁻¹ / √|A|` for a sign `ϰ`.
* The category `TY(A, χ, τ)` has splitting bases with these F-symbols.
-/

namespace Published3.TambaraYamagami

open _root_.TambaraYamagami (Datum TY fusion realization realization_fSymbol realization_isUnital)
open CategoryTheory

universe u v

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]
  (d : Datum k A)

/-- The vacuum is `1`, and the product of `a` and `b` is `ab`. -/
theorem fSymbolSystem_N_some (a b : A) (u : Option A) :
    (fSymbolSystem d).vacuum = some 1 ∧
      ((fSymbolSystem d).N (some a) (some b) u ↔ u = some (a * b)) :=
  ⟨rfl, Iff.rfl⟩

/-- The products of `a` and `m`, in either order, are `m`. -/
theorem fSymbolSystem_N_some_none (a : A) (u : Option A) :
    ((fSymbolSystem d).N (some a) none u ↔ u = none) ∧
      ((fSymbolSystem d).N none (some a) u ↔ u = none) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- The product of `m` with itself is the sum of all `a`. -/
theorem fSymbolSystem_N_none (u : Option A) :
    (fSymbolSystem d).N none none u ↔ ∃ a, u = some a :=
  Option.ne_none_iff_exists'

/-- `F^{amb}_m = F^{mam}_b = χ(a, b)`. -/
theorem fSymbolSystem_F_χ (a b : A) :
    (fSymbolSystem d).F (some a) none (some b) none none none = d.χ a b ∧
      (fSymbolSystem d).F none (some a) none (some b) none none = d.χ a b :=
  ⟨rfl, rfl⟩

/-- The F-matrix of `m`, `m` and `m` has the entries `τ χ(a, b)⁻¹`. -/
theorem fSymbolSystem_F_τ (a b : A) :
    (fSymbolSystem d).F none none none none (some a) (some b) = d.τ * (d.χ a b : k)⁻¹ := by
  rw [← Units.val_inv_eq_inv_val]
  rfl

/-- With complex values, the entries of the F-matrix of `m`, `m` and `m` are `ϰ χ(a, b)⁻¹ / √|A|`
for a sign `ϰ`. -/
theorem exists_sign_fSymbolSystem_F (d : Datum ℂ A) :
    ∃ ϰ : ℤˣ, ∀ a b : A, (fSymbolSystem d).F none none none none (some a) (some b) =
      ϰ / (√(Fintype.card A) : ℝ) * (d.χ a b : ℂ)⁻¹ := by
  have h0 : ((√(Fintype.card A) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 Fintype.card_pos))
  have h : (d.τ * (√(Fintype.card A) : ℝ)) ^ 2 = 1 := by
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast,
      d.tau_sq]
  obtain h | h := sq_eq_one_iff.1 h
  · exact ⟨1, fun a b => by rw [fSymbolSystem_F_τ, eq_div_of_mul_eq h0 h]; simp⟩
  · exact ⟨-1, fun a b => by rw [fSymbolSystem_F_τ, eq_div_of_mul_eq h0 h]; simp⟩

/-- The F-symbols with two neighbouring labels in `A` are `1` at all allowed trees. -/
theorem fSymbolSystem_F_some_some (a b : A) (c u x y : Option A) :
    ((fSymbolSystem d).N (some a) (some b) x → (fSymbolSystem d).N x c u →
        (fSymbolSystem d).N (some b) c y → (fSymbolSystem d).F (some a) (some b) c u x y = 1) ∧
      ((fSymbolSystem d).N c (some a) x → (fSymbolSystem d).N x (some b) u →
        (fSymbolSystem d).N (some a) (some b) y →
          (fSymbolSystem d).F c (some a) (some b) u x y = 1) := by
  constructor <;> intro hx hu hy <;> rcases c with _ | c <;> rcases u with _ | u <;>
    rcases x with _ | x <;> rcases y with _ | y <;>
      simp_all [fSymbolSystem, fusion, _root_.TambaraYamagami.fSymbol]

/-- The F-symbols of `a`, `m`, `m` and of `m`, `m`, `a` are `1` at all allowed trees. -/
theorem fSymbolSystem_F_some_none_none (a b : A) :
    (fSymbolSystem d).F (some a) none none (some (a * b)) none (some b) = 1 ∧
      (fSymbolSystem d).F none none (some a) (some (b * a)) (some b) none = 1 := by
  simp [fSymbolSystem, _root_.TambaraYamagami.fSymbol]

/-- The category `TY(A, χ, τ)` has splitting bases with these F-symbols. -/
theorem exists_splittingBases :
    ∃ B : SplittingBases k (TY d).1 fusion (some 1),
      B.X = simpleObj d ∧ B.fSymbol = (fSymbolSystem d).F :=
  ⟨⟨realization d, Iso.refl _, realization_isUnital d⟩, rfl, realization_fSymbol d⟩

end Published3.TambaraYamagami
