/-
The flattening of a decorated ideal tetrahedron.
-/
import Canon.Published3.Bloch.DecoratedSimplex
import Canon.RingTheory.KTheory.FlattenedBloch

/-!
# Decorated ideal tetrahedra

The logarithms at the edges of a decorated ideal tetrahedron give three log-parameters, which are
those of a flattening of the ideal tetrahedron.

## Main definitions

* `Published3.DecoratedSimplex.logParam`: the log-parameters.
* `Published3.DecoratedSimplex.flattening`: the flattening.
-/

noncomputable section

open scoped Real

namespace Published3

namespace SignedVector

/-- The point `x / y` of `ℂ ∪ {∞}` for the vector `(x, y)`. -/
def point : SignedVector → OnePoint ℂ :=
  Quotient.lift (fun v => if v.1 1 = 0 then OnePoint.infty else ((v.1 0 / v.1 1 : ℂ) : OnePoint ℂ))
    (by rintro _ _ (h | h) <;> simp [h])

theorem detSq_eq_zero_iff (u v : SignedVector) : detSq u v = 0 ↔ u.point = v.point :=
  Quotient.inductionOn₂ u v fun u v => by
    change (u.1 0 * v.1 1 - u.1 1 * v.1 0) ^ 2 = 0 ↔ (if u.1 1 = 0 then _ else _) = ite _ _ _
    have hu : u.1 1 = 0 → u.1 0 ≠ 0 := fun h h' =>
      u.2 (funext fun i => by fin_cases i <;> assumption)
    have hv : v.1 1 = 0 → v.1 0 ≠ 0 := fun h h' =>
      v.2 (funext fun i => by fin_cases i <;> assumption)
    rw [sq_eq_zero_iff, sub_eq_zero]
    split_ifs with h h' h'
    · simp [h, h']
    · simp [h, h', hu h]
    · simp [h, h', hv h']
    · rw [OnePoint.coe_eq_coe, div_eq_div_iff h h', mul_comm (u.1 1)]

end SignedVector

namespace DecoratedSimplex

theorem point_injective {ι : Type*} (S : DecoratedSimplex ι) :
    Function.Injective fun i => (S.vertex i).point := fun i j h => by
  by_contra hij
  exact Complex.exp_ne_zero _
    ((S.exp_edgeLog i j hij).trans ((SignedVector.detSq_eq_zero_iff _ _).2 h))

/-- The log-parameters `(w₀, w₁, w₂)` of a decorated tetrahedron with the logarithms `cᵢⱼ`: `w₀ =
c₀₃ + c₁₂ - c₀₂ - c₁₃` at the edges `01` and `23`, `w₁ = c₀₂ + c₁₃ - c₀₁ - c₂₃` at `12` and `03`,
and `w₂ = c₀₁ + c₂₃ - c₀₃ - c₁₂` at `02` and `13`.

See more: gtz-complex-volume-sl p.24 -/
def logParam (S : DecoratedSimplex (Fin 4)) : Fin 3 → ℂ :=
  let c := S.edgeLog
  ![c 0 3 (by decide) + c 1 2 (by decide) - c 0 2 (by decide) - c 1 3 (by decide),
    c 0 2 (by decide) + c 1 3 (by decide) - c 0 1 (by decide) - c 2 3 (by decide),
    c 0 1 (by decide) + c 2 3 (by decide) - c 0 3 (by decide) - c 1 2 (by decide)]

/-- The shape of a decorated tetrahedron: the cross-ratio of the four points of `ℂ ∪ {∞}` that its
vectors give. -/
def shape (S : DecoratedSimplex (Fin 4)) : PreBloch.Shape :=
  PreBloch.shape (fun i => (S.vertex i).point) S.point_injective

/-- The flattening `(z; p, q)` of a decorated tetrahedron: `z` is the cross-ratio of its vertices,
and `p` and `q` are the integers for which `Log z + p π i` and `-Log (1 - z) + q π i` are its first
two log-parameters.

See more: gtz-complex-volume-sl p.24 ; neumann-extended-bloch-group p.8
Convention: `p` and `q` are written as the integers nearest to the quotients by `π i` of the differences from these logarithms; the quotients are themselves integers. -/
def flattening (S : DecoratedSimplex (Fin 4)) : FlattenedBloch.Flattening where
  z := S.shape
  p := round ((S.logParam 0 - Complex.log S.shape.1).im / π)
  q := round ((S.logParam 1 + Complex.log (1 - S.shape.1)).im / π)

end DecoratedSimplex

end Published3

end
