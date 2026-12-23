/-
The signed sum of the classes of symmetric square cosets on a cycle of tetrahedra.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SymSquareValue

/-!
# The regulator of a cycle of symmetric squares

On a cycle of decorated tetrahedra whose glued faces have translated cosets and the same
logarithms, the terms of the faces cancel, so the regulator of the classes is four times the
signed sum of the Rogers dilogarithms of the flattenings. The vectors that give the logarithms may
differ from the columns of the matrices by factors that agree up to sign on glued vertices.

## Main results

* `VolumeConjecture.Expansion.sum_regulatorHom_symSquare`: the sum on a cycle.
* `VolumeConjecture.Expansion.chernSimonsClass_eq_of_four_mul`: division of the class by four.
-/

noncomputable section

open Complex Matrix Ptolemy
open scoped Real MatrixGroups

namespace VolumeConjecture.Expansion

variable {ι : Type*} [Fintype ι] {h : ι → Fin 4 → SL(2, ℂ)} {l : ι → Fin 4 → Fin 4 → ℂ}
  {F : ι → FlattenedBloch.Flattening} {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}

/-- **The faces cancel on a cycle.** -/
theorem sum_regulatorHom_symSquare_columns
    (hd : ∀ j a b, a < b → columnDet (h j a) (h j b) ≠ 0)
    (hl : ∀ j a b, a < b → exp (2 * l j a b) = columnDet (h j a) (h j b) ^ 2)
    (h₀ : ∀ j, (F j).logParam 0 = l j 0 3 + l j 1 2 - l j 0 2 - l j 1 3)
    (h₁ : ∀ j, (F j).logParam 1 = l j 0 2 + l j 1 3 - l j 0 1 - l j 2 3)
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hglue : ∀ f, ∃ g : SpecialLinearGroup (Fin 3) ℂ,
      g • ((symSquareCoset ∘ h f.1) ∘ f.2.succAbove) =
        (symSquareCoset ∘ h (pair f).1) ∘ (pair f).2.succAbove)
    (hlglue : ∀ f, facePairs (l f.1) f.2 = facePairs (l (pair f).1) (pair f).2) :
    ∑ j, ε j • ExtendedBloch.regulatorHom (cosetClass (symSquareCoset ∘ h j)) =
      ((4 * ∑ j, ε j * rogersTerm (F j) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) := by
  simp only [fun j => regulatorHom_cosetClass_symSquare (F j) (hd j) (hl j) (h₀ j) (h₁ j),
    zsmul_add, Finset.sum_add_distrib]
  have hz : ∑ j, ε j • ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) •
      faceTerm ((symSquareCoset ∘ h j) ∘ a.succAbove) (facePairs (l j) a) = 0 := by
    simp only [Finset.smul_sum, smul_smul]
    rw [← Fintype.sum_prod_type' (f := fun j (a : Fin 4) => (ε j * (-1) ^ (a : ℕ)) •
      faceTerm ((symSquareCoset ∘ h j) ∘ a.succAbove) (facePairs (l j) a))]
    refine Finset.sum_involution (fun f _ => pair f) (fun f _ => ?_) (fun f _ hne he => hne ?_)
      (fun _ _ => Finset.mem_univ _) fun f _ => hpair f
    · obtain ⟨g, hg⟩ := hglue f
      rw [hsign f, ← hg, ← hlglue f,
        show faceTerm (g • ((symSquareCoset ∘ h f.1) ∘ f.2.succAbove)) (facePairs (l f.1) f.2) = _
          from faceTerm_smul g _ _,
        neg_zsmul, add_neg_cancel]
    · have h' := hsign f
      rw [he] at h'
      rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega]
      exact zero_zsmul _
  rw [hz, add_zero]
  simp only [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum, Finset.mul_sum, zsmul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

/-- **The sum on a cycle**, with logarithms of the squares of the determinants of vectors that
give the columns up to factors. -/
theorem sum_regulatorHom_symSquare (w : ι → Fin 4 → Fin 2 → ℂ) (lam : ι → Fin 4 → ℂ)
    (hw : ∀ j a i, (h j a).1 i 0 = lam j a * w j a i)
    (hd : ∀ j a b, a < b → columnDet (h j a) (h j b) ≠ 0)
    (hl : ∀ j a b, a < b →
      exp (2 * l j a b) = (w j a 0 * w j b 1 - w j a 1 * w j b 0) ^ 2)
    (h₀ : ∀ j, (F j).logParam 0 = l j 0 3 + l j 1 2 - l j 0 2 - l j 1 3)
    (h₁ : ∀ j, (F j).logParam 1 = l j 0 2 + l j 1 3 - l j 0 1 - l j 2 3)
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hglue : ∀ f, ∃ g : SpecialLinearGroup (Fin 3) ℂ,
      g • ((symSquareCoset ∘ h f.1) ∘ f.2.succAbove) =
        (symSquareCoset ∘ h (pair f).1) ∘ (pair f).2.succAbove)
    (hlglue : ∀ f, facePairs (l f.1) f.2 = facePairs (l (pair f).1) (pair f).2)
    (hlam : ∀ f i, lam f.1 (f.2.succAbove i) ^ 2 = lam (pair f).1 ((pair f).2.succAbove i) ^ 2) :
    ∑ j, ε j • ExtendedBloch.regulatorHom (cosetClass (symSquareCoset ∘ h j)) =
      ((4 * ∑ j, ε j * rogersTerm (F j) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) := by
  set μ : ι → Fin 4 → ℂ := fun j a => Complex.log (lam j a ^ 2) / 2
  refine sum_regulatorHom_symSquare_columns (l := fun j a b => l j a b + μ j a + μ j b) hd
    (fun j a b hab => ?_) (fun j => by rw [h₀ j]; ring) (fun j => by rw [h₁ j]; ring) hpair hsign
    hglue fun f => ?_
  · have hne := hd j a b hab
    simp only [columnDet, hw] at hne ⊢
    have hla : lam j a ≠ 0 := fun e => hne (by rw [e]; ring)
    have hlb : lam j b ≠ 0 := fun e => hne (by rw [e]; ring)
    simp only [μ, mul_add, exp_add, hl j a b hab, mul_div_cancel₀ _ (two_ne_zero (α := ℂ)),
      exp_log (pow_ne_zero 2 hla), exp_log (pow_ne_zero 2 hlb)]
    ring
  · funext i
    have h01 := congrFun (hlglue f) 0
    have h02 := congrFun (hlglue f) 1
    have h12 := congrFun (hlglue f) 2
    simp only [facePairs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h01 h02 h12
    fin_cases i <;>
      simp only [facePairs, μ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hlam f 0, hlam f 1, hlam f 2, h01, h02, h12]

/-- **Division by four**: the class from the integral modulo `4π²`. -/
theorem chernSimonsClass_eq_of_four_mul {g : Hyperbolic.UpperHalfSpace → SL(2, ℂ)}
    {D : Set Hyperbolic.UpperHalfSpace} {s : ℂ}
    (hs : ((4 * Hyperbolic.chernSimonsIntegral g D : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) =
      ((4 * s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples _)) :
    Hyperbolic.chernSimonsClass g D = ((-s.re : ℝ) : AddCircle (π ^ 2)) := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hs)
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-k, ?_⟩)
  have := congrArg Complex.re hk
  simp [zsmul_eq_mul, ← ofReal_pow] at this ⊢
  linarith

end VolumeConjecture.Expansion

end
