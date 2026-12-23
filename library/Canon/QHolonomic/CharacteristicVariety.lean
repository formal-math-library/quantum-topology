import Canon.QHolonomic.Specialization
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Analysis.Complex.Basic

/-!
# The characteristic variety of a left ideal of the quantum torus

A left ideal `I` of the quantum torus `R⟨M^±1, L^±1⟩/(LM = t²ML)` consists of operators; when
the parameter `t` is specialised to a square root of `1` in `ℂ`, the polynomials in `L` and `M`
among them become polynomials `ε(P)` in two commuting variables. The common zeros of these
`ε(P)` in the torus `(ℂˣ)²` form the characteristic variety of `I`; for the recurrence ideal of
the coloured Jones function of a knot this is the characteristic variety of the knot. The quantum
torus is the `q`-Weyl algebra `R⟨Q, E⟩/(E Q = q Q E)` with `Q = M`, `E = L` and `q = t²`, made
to contain the inverses of `Q` and `E`, so a left ideal of it is known from its elements in that
algebra.

## Main definition

* `QHolonomic.characteristicVariety φ t ht I`: the set of common zeros in `(ℂˣ)²` of the
  specialisations of the elements of `I` in the `q`-Weyl algebra, as a subset of `ℂ²`.
-/

namespace QHolonomic

variable {R : Type*} [CommRing R]

/-- The map from the `q`-Weyl algebra in one variable with `q = t²` to the quantum torus: it sends
`Q` to `M = e (0, 1)` and `E` to `L = e (1, 0)`, for which `L M = t² M L`. -/
noncomputable def weylToTorus (t : Rˣ) :
    QWeylAlgebra R ((t ^ 2 : Rˣ) : R) Unit →ₐ[R] Skein.QuantumTorus R t Skein.detForm :=
  QWeylAlgebra.lift (Sum.elim (fun _ => Skein.QuantumTorus.e t Skein.detForm (0, 1))
      fun _ => Skein.QuantumTorus.e t Skein.detForm (1, 0)) (by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩)
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      rw [Skein.QuantumTorus.e_mul_e_comm]
      congr 2
    · exact absurd (Subsingleton.elim i j) hij
    · rfl
    · rfl)

/-- The characteristic variety of a left ideal `I` of the quantum torus
`R⟨M^±1, L^±1⟩/(LM = t²ML)`, for a specialisation `φ : R →+* ℂ` of the scalars sending `t` to a
square root of `1`, so `q = t²` to `1`: the set of points `p = (x, y)` of the torus `(ℂˣ)²`,
inside `ℂ²`, at which `ε(P)` vanishes for every element `P` of the `q`-Weyl algebra
`R⟨Q, E⟩/(E Q = q Q E)` that lies in `I` when `E` is read as `L` and `Q` as `M`; here `ε` is
`QHolonomic.QWeylAlgebra.specialization`, the evaluation at `q = 1`, so that `ε(P)` is a polynomial
in `E` and `Q`, evaluated at `(E, Q) = (x, y)`. The characteristic variety of a function
`f : ℤ → R` is that of its recurrence ideal `recurrenceIdeal t f`.

See more: garoufalidis-characteristic-deformation p.3
Convention: the source's `E` is `L = e (1, 0)`, its `Q` is `M = e (0, 1)`, its `q` is `t ^ 2`, so `E Q = q Q E`, and `φ` evaluates at `q = 1`; the quantum torus stands for the q-Weyl algebra, whose left ideals give the same varieties; a point `p` is `(x, y) = (p 0, p 1)`, so the torus is the set of points with both coordinates nonzero. -/
def characteristicVariety (φ : R →+* ℂ) (t : Rˣ) (ht : φ t * φ t = 1)
    (I : Ideal (Skein.QuantumTorus R t Skein.detForm)) : Set (Fin 2 → ℂ) :=
  {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ ∀ P : QWeylAlgebra R ((t ^ 2 : Rˣ) : R) Unit,
    weylToTorus t P ∈ I → MvPolynomial.eval p
      (QWeylAlgebra.specialization φ _ (by simp [pow_two, ht]) P) = 0}

end QHolonomic
