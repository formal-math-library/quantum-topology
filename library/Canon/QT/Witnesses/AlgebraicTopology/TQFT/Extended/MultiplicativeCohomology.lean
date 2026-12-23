import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology
import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology.Sanity

open CategoryTheory CategoryTheory.NFoldSimplicialObject

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology

/-- The constant `ℤ/2` coefficient system of degree `0` over the discrete symmetric monoidal
(∞,1)-category `⟨l⟩ ↦ (ℤ/2)^l`: total space `⟨l⟩ ↦ (ℤ/2 × ℤ/2)^l`, projection the first
factor, zero section `a ↦ (a, 0)`; every fibre is `K(ℤ/2, 0) = ℤ/2`.
See more: Lurie, On the classification of topological field theories, Variant 3.5.13 and
Example 3.5.14. -/
def z2ConstantSystem :
    MultiplicativeCoefficients (MultiplicativeCohomologySanity.gammaObj 1 (ZMod 2)) 0 :=
  MultiplicativeCohomologySanity.z2System 1

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology

