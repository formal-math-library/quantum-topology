import Canon.Published2.GNS
import Canon.Subfactor.Factor

/-!
# The Hilbert space of a finite von Neumann algebra

A trace on a von Neumann algebra `M` restricts to a tracial state of the `*`-algebra of the
elements of `M`, and left multiplications by elements of `M` are bounded for it.  The construction
of Gelfand, Naimark and Segal gives the Hilbert space `L²(M)`, on which `M` acts from the left and
from the right.

## Main definition

* `Published2.TracialState.ofIsTrace h`: the trace of a von Neumann algebra as a tracial state.
-/

namespace Published2.TracialState

open scoped ComplexOrder InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem summable_inner {ξ : ℕ → H} (hξ : Summable fun n => ‖ξ n‖ ^ 2) (x : H →L[ℂ] H) :
    Summable fun n => ⟪ξ n, x (ξ n)⟫_ℂ := by
  refine Summable.of_norm_bounded (hξ.mul_left ‖x‖) fun n => ?_
  calc ‖⟪ξ n, x (ξ n)⟫_ℂ‖ ≤ ‖ξ n‖ * ‖x (ξ n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ n‖ * (‖x‖ * ‖ξ n‖) := by gcongr; exact x.le_opNorm _
    _ = ‖x‖ * ‖ξ n‖ ^ 2 := by ring

private theorem summable_norm_sq {ξ : ℕ → H} (hξ : Summable fun n => ‖ξ n‖ ^ 2) (x : H →L[ℂ] H) :
    Summable fun n => ‖x (ξ n)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (hξ.mul_left (‖x‖ ^ 2))
  rw [← mul_pow]
  gcongr
  exact x.le_opNorm _

variable [CompleteSpace H]

private theorem tsum_inner_star_mul_self (ξ : ℕ → H) (x : H →L[ℂ] H) :
    ∑' n, ⟪ξ n, (star x * x) (ξ n)⟫_ℂ = ((∑' n, ‖x (ξ n)‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

variable {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- The trace `τ` of a von Neumann algebra `M` as a **tracial state** on the `*`-algebra of the
elements of `M`: the linear functional whose values are those of `τ`.  Its Hilbert space is `L²(M)`,
and its left action is the standard form of `M`.

See more: muger-subfactors-categories-i p.51
See more: banica-principles-operator-algebras p.234 -/
noncomputable def ofIsTrace (h : M.IsTrace τ) : TracialState M.toStarSubalgebra where
  toLinearMap :=
    { toFun x := τ x
      map_add' x y := by
        obtain ⟨⟨ξ, hξ, hτ⟩, -⟩ := h
        have hx := hτ x x.2
        have hy := hτ y y.2
        have hxy := hτ _ (x + y).2
        rw [hx, hy, hxy, ← (summable_inner hξ _).tsum_add (summable_inner hξ _)]
        exact tsum_congr fun n => inner_add_right _ _ _
      map_smul' c x := by
        obtain ⟨⟨ξ, hξ, hτ⟩, -⟩ := h
        have hx := hτ x x.2
        have hcx := hτ _ (c • x).2
        rw [hx, hcx, RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun n => inner_smul_right _ _ _ }
  nonneg x := by
    obtain ⟨⟨ξ, hξ, hτ⟩, -⟩ := h
    have hx := hτ _ (star x * x).2
    refine (hx.trans (tsum_inner_star_mul_self ξ x)).ge.trans' ?_
    exact Complex.zero_le_real.2 (tsum_nonneg fun n => sq_nonneg _)
  bounded x := by
    obtain ⟨⟨ξ, hξ, hτ⟩, -⟩ := h
    refine ⟨‖(x : H →L[ℂ] H)‖ ^ 2, fun y => ?_⟩
    have hxy := (hτ _ (star (x * y) * (x * y)).2).trans (tsum_inner_star_mul_self ξ (x * y))
    have hy := (hτ _ (star y * y).2).trans (tsum_inner_star_mul_self ξ y)
    refine hxy.le.trans (le_of_le_of_eq ?_ (congrArg _ hy.symm))
    rw [← Complex.ofReal_mul, Complex.real_le_real, ← tsum_mul_left]
    refine (summable_norm_sq hξ _).tsum_le_tsum (fun n => ?_) ((summable_norm_sq hξ _).mul_left _)
    rw [← mul_pow]
    gcongr
    exact (x : H →L[ℂ] H).le_opNorm _
  map_one := h.2.1
  map_mul_comm x y := h.2.2.1 x x.2 y y.2

end Published2.TracialState
