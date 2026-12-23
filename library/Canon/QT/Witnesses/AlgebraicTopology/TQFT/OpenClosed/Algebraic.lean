import Canon.AlgebraicTopology.TQFT.OpenClosed.Algebraic
import Canon.AlgebraicTopology.TQFT.OpenClosed.Algebraic.Sanity

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.Algebraic

/-- Moore–Segal's Chan–Paton open sector (`O_ab = Hom(W_b, W_a)`, `θ_a = tr`, with
`dim W_false = 1`, `dim W_true = 2`) has perfect, symmetric pairings `θ_a(ψ₁ ψ₂) = θ_b(ψ₂ ψ₁)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.2, item 2c,
eqs. 2.4-2.5, p. 7.
Catalogue: qt-def-perfect-pairing-between-o-ab-and-o-ba. -/
theorem chanPatonSector_hasPerfectPairing : chanPatonSector.HasPerfectPairing where
  isPerfPair _ _ := by
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
      ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    · rw [Matrix.ext_iff_trace_mul_right]
      intro z
      simpa [OpenSectorAlgebra.pairing] using LinearMap.congr_fun hx z
    · rw [Matrix.ext_iff_trace_mul_left]
      intro z
      simpa [OpenSectorAlgebra.pairing] using LinearMap.congr_fun hy z
  symm _ _ x y := by
    simp only [OpenSectorAlgebra.pairing, LinearMap.compr₂_apply]
    exact Matrix.trace_mul_comm x y

end QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.Algebraic

