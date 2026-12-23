import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.AlgebraicGeometry.FlagVariety.Bruhat

noncomputable section

namespace AlgebraicGeometry.AffineGrassmannian

open HopfAlgebra

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The constant arcs `G(k) → G(k[[t]])`, induced by `k → k[[t]]`: the copy of `G` inside `G(O)`
through which `G` acts on the affine Grassmannian. It splits reduction modulo `t`.
See more: beilinson-drinfeld-hitchin, §9.1.3, continued from the preceding page, p. 371.
Catalogue: rt-con-g-orbit-orb-parabolic-subgroup-p. -/
def constantArc : Points k H k →* ArcGroup k H k :=
  pointsMap k H (Algebra.ofId k (PowerSeries k))

/-- The point `L_λ = [λ] ∈ Gr_G(k)` of a coweight `λ : 𝔾_m → G`: the image `t^λ G(O)` of
`t^λ ∈ G(K)`. For `λ = 0` it is the base point `G(O)`; for `λ` in a maximal torus `T` these are the
`T`-fixed points of `Gr_G`, and `Gr^λ = G_O · L_λ` (`cartanOrbit λ`).
See more: mirkovic-vilonen-geometric-satake, §2, pp. 4-5, prose.
Catalogue: rt-con-schubert-stratification-affine-grassmannian. -/
def tPowPoint (lam : H →ₐc[k] LaurentPolynomial k) : AffineGrassmannian k H k :=
  QuotientGroup.mk (tPow k H lam)

/-- The `T`-fixed points of `Gr_G(k)` for a subgroup `T ⊆ G(k)` (the `k`-points of a maximal
torus), `T` acting through the constant arcs: the points `x` with `t · x = x` for all `t ∈ T`.
For a maximal torus they are exactly the points `L_λ`, `λ ∈ X_*(T)`.
See more: mirkovic-vilonen-geometric-satake, §2, pp. 4-5, prose.
Catalogue: rt-con-schubert-stratification-affine-grassmannian. -/
def torusFixedPoints (T : Subgroup (Points k H k)) : Set (AffineGrassmannian k H k) :=
  {x | ∀ t ∈ T, ArcGroup.toLoopGroup k H k (constantArc k H t) • x = x}

/-- The subgroup `P_χ⁻ = Stab_G([χ]) ⊆ G(k)`: the `g ∈ G` (constant arcs) fixing `[χ] = t^χ G(O)`,
equivalently with `t_{-χ} g t_χ ∈ G(O)`. For reductive `G` and dominant `χ` it is the parabolic
subgroup with Lie algebra `Lie H ⊕ ⊕_{(α,χ) ≤ 0} 𝔤_α`, containing `B⁻`.
See more: beilinson-drinfeld-hitchin, §9.1.3, continued from the preceding page, p. 371.
Catalogue: rt-con-g-orbit-orb-parabolic-subgroup-p. -/
def orbitParabolic (lam : H →ₐc[k] LaurentPolynomial k) : Subgroup (Points k H k) :=
  (MulAction.stabilizer (LoopGroup k H k) (tPowPoint k H lam)).comap
    ((ArcGroup.toLoopGroup k H k).comp (constantArc k H))

/-- The `G`-orbit `orb_χ = G·[χ] ⊆ Orb_χ ⊆ Gr_G(k)` of the point `[χ]`, `G = G(k)` acting by
constant arcs; it is identified with `G/P_χ⁻` by `flagToOrbit`.
See more: beilinson-drinfeld-hitchin, §9.1.3, continued from the preceding page, p. 371.
Catalogue: rt-con-g-orbit-orb-parabolic-subgroup-p. -/
def constantOrbit (lam : H →ₐc[k] LaurentPolynomial k) : Set (AffineGrassmannian k H k) :=
  Set.range fun g : Points k H k => ArcGroup.toLoopGroup k H k (constantArc k H g) •
    tPowPoint k H lam

/-- The orbit map `G/P_χ⁻ → Gr_G(k)`, `gP_χ⁻ ↦ g·[χ]`: a bijection of `G/P_χ⁻` onto `orb_χ`,
computed on a representative `g` of the coset, acting (as a constant arc in the loop group)
on the point `t^χ`.
See more: beilinson-drinfeld-hitchin, §9.1.3, p. 371.
Catalogue: rt-con-g-orbit-orb-parabolic-subgroup-p. -/
def flagToOrbit (lam : H →ₐc[k] LaurentPolynomial k) :
    FlagVariety (orbitParabolic k H lam) → AffineGrassmannian k H k :=
  fun x => ArcGroup.toLoopGroup k H k (constantArc k H (Quotient.out x)) • tPowPoint k H lam

/-- The map `G/P_χ⁻ → Orb_χ`, `gP_χ⁻ ↦ g t^χ G(O)`, into the `G(O)`-orbit `Orb_χ` of `t^χ`
(`cartanOrbit`): `G` sits in `G(O)` as the constant arcs. It is always injective, with image
`orb_χ`; when `Orb_χ` is closed (`χ` minimal) it is onto, `G(O)` acts on `Orb_χ` through
`G = G(O/tO)`, and `Orb_χ = orb_χ = G/P_χ⁻` is projective.
See more: beilinson-drinfeld-hitchin, §4.5.12, unnumbered, p. 182.
Catalogue: rt-con-closed-orbits-g-p. -/
def flagToCartanOrbit (lam : H →ₐc[k] LaurentPolynomial k) :
    FlagVariety (orbitParabolic k H lam) → cartanOrbit k H lam :=
  fun x => ⟨QuotientGroup.mk (ArcGroup.toLoopGroup k H k (constantArc k H (Quotient.out x)) *
    tPow k H lam), constantArc k H (Quotient.out x), rfl⟩

end AlgebraicGeometry.AffineGrassmannian
