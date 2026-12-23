/-
The Veronese map from the real projective line to the flags of ℝ^m.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive

/-!
# The Veronese map to the flag variety

The principal homomorphism `GL₂ → GL_m` carries the projective line, which is the flag variety of
`GL₂`, into the flag variety of `GL_m`.  A point of the line goes to the osculating flag of the
Veronese curve at that point.  The limit curve of a Fuchsian representation is of this form.

## Main definitions

* `Published3.HigherTeichmuller.veroneseFlag`: the map from the projective line to the flags.
-/

open scoped LinearAlgebra.Projectivization
open Matrix FockGoncharov

namespace Published3.HigherTeichmuller

/-- An invertible matrix whose first column is the non-zero vector `v`; the second column is
orthogonal to it. -/
noncomputable def lineFrame (v : {v : Fin 2 → ℝ // v ≠ 0}) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![v.1 0, -v.1 1; v.1 1, v.1 0] fun h => v.2 <| by
    rw [det_fin_two_of] at h
    have h0 : v.1 0 = 0 := by nlinarith [mul_self_nonneg (v.1 0), mul_self_nonneg (v.1 1)]
    have h1 : v.1 1 = 0 := by nlinarith [mul_self_nonneg (v.1 0), mul_self_nonneg (v.1 1)]
    funext i
    fin_cases i
    exacts [h0, h1]

/-- The *Veronese map* from the real projective line to the complete flags of `ℝ^m`: the line of the
vector `v` goes to the flag of the matrix `ι(g)`, where `g` is an invertible matrix with the first
column `v` and `ι` is the principal homomorphism from `GL₂(ℝ)` to `GL_m(ℝ)`.  It is the map of flag
varieties that `ι` induces.

See more: fock-goncharov-moduli-local-systems p.73
See more: fock-goncharov-moduli-local-systems p.148
Convention: the principal homomorphism is the action on binary forms of degree m - 1 in the monomial basis, so the first member of the flag is the line of the coefficients of (v₀X₀ + v₁X₁)^(m-1); the second column of g does not matter. -/
noncomputable def veroneseFlag (m : ℕ) : ℙ ℝ (Fin 2 → ℝ) → RealFlag m :=
  Projectivization.lift (fun v => (principalHom m (lineFrame v) : RealFlag m)) <| by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ t (rfl : v = t • w)
    have ht : t ≠ 0 := fun h => hv (by rw [h, zero_smul])
    have h : lineFrame ⟨t • w, hv⟩ =
        lineFrame ⟨w, hw⟩ * GeneralLinearGroup.scalar (Fin 2) (Units.mk0 t ht) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lineFrame, mul_comm]
    rw [h, map_mul]
    refine QuotientGroup.mk_mul_of_mem _ ?_
    show (formMatrix m (Matrix.scalar (Fin 2) t)).BlockTriangular id
    rw [formMatrix_scalar]
    exact blockTriangular_diagonal _

end Published3.HigherTeichmuller
