/-
Intersection numbers of singular chains of Euclidean space.
-/
import Canon.Published2.SingularHomology.CrossProduct
import Canon.Published2.SingularHomology.LocalDegree

/-!
# Intersection numbers of chains

Two singular chains of `ℝⁿ` whose dimensions add up to `n` in general meet in isolated points. When
neither of them meets the boundary of the other, the number of these points, counted with signs,
does not change under small motions of the chains: it is the number of times that the difference
`x - y` of a point `x` of the one and a point `y` of the other covers the origin.

## Main definitions

* `Published2.SingularHomology.intersectionNumber c d`: the intersection number of `c` and `d`.
-/

noncomputable section

namespace Published2.SingularHomology

open Classical in
/-- The **intersection number** `c · d` of a singular `p`-chain `c` and a singular `q`-chain `d` of
`ℝᵖ⁺ᑫ` with integer coefficients, neither of which meets the boundary of the other: up to the sign
`(-1)^q`, the local degree at the origin of the image of the cross product `c × d` under the map
`(x, y) ↦ x - y`.

See more: standard notion (Friedl, Algebraic topology I-VI)
Convention: affine simplices with the edge vectors `v₁, …, v_p` and `w₁, …, w_q` that cross in an interior point have the number `1` if `v₁, …, v_p, w₁, …, w_q` is a positive basis of `ℝᵖ⁺ᑫ`; the value is zero if the origin lies on the boundary of the difference, so only if a chain meets the other's boundary. -/
def intersectionNumber {p q : ℕ}
    (c : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X p)
    (d : ((TopCat.singularChainComplexOver ℤ).obj
      (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X q) :
    ℤ :=
  let z := (((TopCat.singularChainComplexOver ℤ).map (TopCat.ofHom
    (ContinuousMap.fst - ContinuousMap.snd :
      C(EuclideanSpace ℝ (Fin (p + q)) × EuclideanSpace ℝ (Fin (p + q)), _)))).f (p + q)).hom
    (crossProduct ℤ p q c d)
  if h : z ∈ relativeCycles ℤ {0}ᶜ (p + q) then (-1) ^ q * localDegree 0 ⟨z, h⟩ else 0

end Published2.SingularHomology

end
