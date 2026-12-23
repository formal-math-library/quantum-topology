import Canon.AlgebraicTopology.TQFT.SymmetryType.Stable
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stable.Sanity

open SymmetryType

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.SymmetryType.Stable

/-- The trivial complex line bundle `E³ × ℂ → E³` with `H̄₃ = ℝ³ ⋊ O₃` (`ρ = id : O₃ → O₃`)
acting by `(b, A) · (x, v) = (A x + b, v)`: a point-observable bundle (FH Remark 3.28) with the
full Euclidean group of `E³` acting. -/
theorem euclideanLineBundle :
    Nonempty (PointObservableBundle (MonoidHom.id (Matrix.orthogonalGroup (Fin 3) ℝ))) :=
  SymmetryType.Sanity.pointObservableBundle_nonempty _ continuous_subtype_val

end QT.Witnesses.AlgebraicTopology.TQFT.SymmetryType.Stable

