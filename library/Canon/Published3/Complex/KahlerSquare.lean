/-
The square of the Kähler form of a Hermitian vector space.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Manifold.Dolbeault

/-!
# The square of the Kähler form

The Kähler form `ω(u, v) = Im ⟪u, v⟫` of a Hermitian vector space is a real alternating form of
degree two.  Half its square is the area form of the complex surfaces in the space, and so a basis
of a complex plane is positively oriented when the square is positive on it.

## Main definitions

* `Published3.kahlerSquare E`: the alternating form `ω ∧ ω` of degree four.
-/

noncomputable section

namespace Published3

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Kähler form `ω(u, v) = Im ⟪u, v⟫` of a Hermitian vector space as an alternating form. -/
def kahlerForm : E [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := EmbeddedKahler.symplecticForm (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp [EmbeddedKahler.symplecticForm, inner_add_left, inner_add_right]
  map_update_smul' v i c x := by
    fin_cases i <;>
      simp [EmbeddedKahler.symplecticForm, ← Complex.coe_smul, inner_smul_left, inner_smul_right]
  map_eq_zero_of_eq' v i j h hij := by
    have h01 : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rw [EmbeddedKahler.symplecticForm, h01]
    exact inner_self_im (𝕜 := ℂ) _
  cont := by
    unfold EmbeddedKahler.symplecticForm
    fun_prop

/-- The **square of the Kähler form** `ω` of a Hermitian vector space `E`: the real alternating form
`ω ∧ ω` of degree four.  On `ℂⁿ` the form `ω` is `∑ dxⱼ ∧ dyⱼ`.

See more: standard textbooks
Convention: the wedge product is the sum over shuffles, so that the value on `(v, i v, w, i w)` is `2` for orthonormal vectors `v` and `w`. -/
def kahlerSquare : E [⋀^Fin 4]→L[ℝ] ℝ :=
  Manifold.wedgeAt (kahlerForm E) (kahlerForm E)

end Published3

end
