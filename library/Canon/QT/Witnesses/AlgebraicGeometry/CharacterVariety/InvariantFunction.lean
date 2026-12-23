import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction.Sanity

open scoped Manifold Quaternion

namespace QT.Witnesses.AlgebraicGeometry.CharacterVariety.InvariantFunction

example : LieGroup.InvariantFunction 𝓘(ℝ, ℍ) ℍˣ := LieGroup.Sanity.quatTrace

example : LieGroup.OrthogonalStructure 𝓘(ℝ, ℍ) ℍˣ := LieGroup.Sanity.quatOrth

end QT.Witnesses.AlgebraicGeometry.CharacterVariety.InvariantFunction
