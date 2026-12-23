import Canon.Lemmas.QuantumSl2.BraidingWeyl
import Canon.Lemmas.QuantumSl2.Fundamental
import Canon.Lemmas.QuantumSl2.HighestWeight
import Canon.Lemmas.QuantumSl2.RMatrix
import Canon.Published3.QuantumSl2.DoubleBraiding

/-!
# Tests for the double braiding of quantum `sl₂`

* It is the composite of the two braidings and, on restricted modules, an endomorphism of the
  module `X ⊗ Y`.
* Where `E` kills both factors it multiplies by `s` to twice the product of the weights.
* On the square of the two-dimensional module it satisfies
  `(M - s ^ 2) (M - s ^ (-6)) = 0`, so it is not the identity unless `s ^ 2 = 1`.
* With the trivial module it is the identity.
-/

namespace Published3.QuantumSl2.DoubleBraidingSanity

open _root_.QuantumSl2 _root_.QuantumSl2.WeightModuleB CategoryTheory MonoidalCategory

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {s : kˣ}

/-- The double braiding is the braiding `X ⊗ Y → Y ⊗ X` followed by the braiding
`Y ⊗ X → X ⊗ Y`. -/
theorem doubleBraiding_eq_braidingMatrix_mul (X Y : WeightModuleB (s ^ 2)) :
    doubleBraiding X Y = braidingMatrix Y X * braidingMatrix X Y := by
  ext p p'
  rw [doubleBraiding, Matrix.mul_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv (Equiv.prodComm X.ι Y.ι) _ _ fun x => rfl

/-- On restricted modules, which are all of them when `q` is not a root of unity, the double
braiding is an endomorphism of `X ⊗ Y`. -/
theorem doubleBraiding_mem (X Y : WeightModuleB (s ^ 2)) (hX : IsRestricted X)
    (hY : IsRestricted Y) : doubleBraiding X Y ∈ homSubmodule (X ⊗ Y) (X ⊗ Y) := by
  rw [doubleBraiding_eq_braidingMatrix_mul]
  exact mul_mem_homSubmodule (braidingMatrix_mem X Y hX hY) (braidingMatrix_mem Y X hY hX)

/-- The double braiding is natural in both modules. -/
theorem doubleBraiding_natural {X X' Y Y' : WeightModuleB (s ^ 2)} (f : X ⟶ X') (g : Y ⟶ Y') :
    doubleBraiding X' Y' * (f ⊗ₘ g).1 = (f ⊗ₘ g).1 * doubleBraiding X Y := by
  have h1 := braidingMatrix_natural f g
  have h2 := braidingMatrix_natural g f
  change _ * (f.1 ⊗ₖ g.1) = (f.1 ⊗ₖ g.1) * _
  rw [doubleBraiding_eq_braidingMatrix_mul, doubleBraiding_eq_braidingMatrix_mul, Matrix.mul_assoc,
    ← h1, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc]

/-- On a product of two basis vectors killed by `E` the double braiding is multiplication by
`s ^ (2 a b)`, where `a` and `b` are their weights. -/
theorem doubleBraiding_apply_of_E_eq_zero (X Y : WeightModuleB (s ^ 2)) (a : X.ι) (b : Y.ι)
    (ha : ∀ i, X.E i a = 0) (hb : ∀ j, Y.E j b = 0) (a' : X.ι) (b' : Y.ι) :
    doubleBraiding X Y (a', b') (a, b) =
      if a' = a ∧ b' = b then ((s ^ (2 * (X.wt a * Y.wt b)) : kˣ) : k) else 0 := by
  rw [doubleBraiding_eq_braidingMatrix_mul, Matrix.mul_apply, Finset.sum_eq_single (b, a)]
  · rw [braidingMatrix_apply_of_E_eq_zero X Y a ha b b a,
      braidingMatrix_apply_of_E_eq_zero Y X b hb a a' b', if_pos (And.intro rfl rfl), ite_mul,
      zero_mul, ← Units.val_mul, ← zpow_add]
    simp only [and_comm, mul_comm (Y.wt b), two_mul]
  · rintro ⟨y, x⟩ - h
    rw [braidingMatrix_apply_of_E_eq_zero X Y a ha, if_neg, mul_zero]
    rintro ⟨rfl, rfl⟩
    exact h rfl
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The double braiding with the trivial module is the identity. -/
theorem doubleBraiding_unit (X : WeightModuleB (s ^ 2)) :
    doubleBraiding X (WeightModuleB.unit : WeightModuleB (s ^ 2)) = 1 := by
  have h1 : rMatrix (WeightModuleB.unit : WeightModuleB (s ^ 2)) X = 1 := by
    ext ⟨i, j⟩ ⟨a, j'⟩
    have h := theta_apply_of_E_eq_zero (WeightModuleB.unit : WeightModuleB (s ^ 2)) X a
      (fun _ => rfl) i j j'
    have hw : (WeightModuleB.unit : WeightModuleB (s ^ 2)).wt i = 0 := rfl
    rw [rMatrix_apply, h, hw, zero_mul, zpow_zero, Units.val_one, one_mul, Matrix.one_apply]
    simp only [Prod.mk.injEq]
  have h2 : rMatrix X (WeightModuleB.unit : WeightModuleB (s ^ 2)) = 1 := by
    have hF : X.E ⊗ₖ (WeightModuleB.unit : WeightModuleB (s ^ 2)).F = 0 :=
      Matrix.kronecker_zero X.E
    ext ⟨i, j⟩ ⟨a, j'⟩
    have : Nonempty X.ι := ⟨i⟩
    have hw : (WeightModuleB.unit : WeightModuleB (s ^ 2)).wt j = 0 := rfl
    rw [rMatrix_apply, theta_def, hF, smul_zero, qExp_eq_of_pow_eq_zero Fintype.card_pos
      (pow_one _), qExp_one, hw, mul_zero, zpow_zero, Units.val_one, one_mul]
  rw [doubleBraiding, h1, h2, mul_one]
  ext p p'
  simp [Matrix.one_apply]

/-- The double braiding of the two-dimensional module `V`, with basis `v₀`, `v₁`, with itself:
the vectors `v₀ ⊗ v₀` and `v₁ ⊗ v₁` are multiplied by `s ^ 2`, and on the span of `v₀ ⊗ v₁` and
`v₁ ⊗ v₀` the matrix is `s ^ (-2)` times `1, l; l, 1 + l ^ 2`, where `l = q - q⁻¹`. -/
theorem doubleBraiding_stdModule_apply (s : kˣ) (i j a b : Fin 2) :
    doubleBraiding (stdModule (s ^ 2)) (stdModule (s ^ 2)) (i, j) (a, b) =
      if i = j then (if a = i ∧ b = j then (s : k) ^ 2 else 0)
      else if a = b then 0
      else ((s : k) ^ 2)⁻¹ * (if i ≠ a then (s : k) ^ 2 - ((s : k) ^ 2)⁻¹
        else if i = 0 then 1 else 1 + ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) ^ 2) := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  have h : doubleBraiding (stdModule (s ^ 2)) (stdModule (s ^ 2)) (i, j) (a, b) =
      ∑ x : Fin 2, ∑ y : Fin 2,
        braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) (i, j) (x, y) *
          braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) (x, y) (a, b) := by
    rw [doubleBraiding_eq_braidingMatrix_mul, Matrix.mul_apply]
    exact Fintype.sum_prod_type _
  rw [h]
  simp only [braidingMatrix_stdModule_apply, Fin.sum_univ_two, lam]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp <;> field_simp

/-- The double braiding `M` of `V` with itself satisfies `(M - s ^ 2) (M - s ^ (-6)) = 0`. -/
theorem doubleBraiding_stdModule_quadratic (s : kˣ) :
    (doubleBraiding (stdModule (s ^ 2)) (stdModule (s ^ 2)) - ((s : k) ^ 2) • 1) *
      (doubleBraiding (stdModule (s ^ 2)) (stdModule (s ^ 2)) - ((s : k) ^ 6)⁻¹ • 1) = 0 := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k,
      M = doubleBraiding (stdModule (s ^ 2)) (stdModule (s ^ 2)) := ⟨_, rfl⟩
  have h (i j a b : Fin 2) := (congrFun (congrFun hM (i, j)) (a, b)).trans
    (doubleBraiding_stdModule_apply s i j a b)
  suffices (M - ((s : k) ^ 2) • 1) * (M - ((s : k) ^ 6)⁻¹ • 1) = 0 by rw [hM] at this; exact this
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, h, Fin.sum_univ_two, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

/-- The double braiding of `V` with itself is not the identity unless `s ^ 2 = 1`: the braiding is
not symmetric. -/
theorem doubleBraiding_stdModule_ne_one (s : kˣ) (h : (s : k) ^ 2 ≠ 1) :
    doubleBraiding (stdModule (s ^ 2)) (stdModule (s ^ 2)) ≠ 1 := fun h1 =>
  h ((doubleBraiding_stdModule_apply s 0 0 0 0).symm.trans
    ((congrFun (congrFun h1 ((0 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (0 : Fin 2))).trans
      (Matrix.one_apply_eq _)))

end Published3.QuantumSl2.DoubleBraidingSanity
