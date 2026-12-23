import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.GroupTheory.Coxeter.Parabolic
import Mathlib.GroupTheory.Coxeter.Length

noncomputable section

open WithConv HopfAlgebra

namespace AlgebraicGeometry.AffineGrassmannian

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- `t^μ := μ(ϖ) ∈ G(k((t)))`, the image of the unit `ϖ` of `k((t))` under the cocharacter
`μ : 𝔾_m → G`, given as a bialgebra map `H → k[T, T⁻¹]`: the point `H → k[T, T⁻¹] → k((t))`,
`T ↦ ϖ`. For a uniformiser `ϖ` this is the source's `t^μ`; for `ϖ = t` it is `tPow k H μ`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-not-t-uniformiser-raised-coweight. -/
def tPowAt (ϖ : (LaurentSeries k)ˣ) (lam : H →ₐc[k] LaurentPolynomial k) : LoopGroup k H k :=
  Points.ofAlgHom k H ((AddMonoidAlgebra.lift k (LaurentSeries k) ℤ
    ((Units.coeHom (LaurentSeries k)).comp (zpowersHom _ ϖ))).comp (lam : H →ₐ[k] _))

/-- See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-not-t-uniformiser-raised-coweight. -/
def tPowGr (ϖ : (LaurentSeries k)ˣ) (lam : H →ₐc[k] LaurentPolynomial k) :
    AffineGrassmannian k H k :=
  QuotientGroup.mk (tPowAt k H ϖ lam)

end AlgebraicGeometry.AffineGrassmannian

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The number `d^J_w = ℓ(w) + ℓ(w₀^J)`, with `ℓ(w₀^J)` the largest length of an element of the
parabolic subgroup `W_J = cs.parabolicSubgroup J` (for `J` of finite type, the length of its
longest element `cs.parabolicLongestElement J hJ`). For `w ∈ ᴶW` (`cs.minRightCosetReps J`) it
is the dimension of the `U^J U_J^-`-orbit `X^{Wh,J}_w ⊆ G/B`; for other `w` it is only the
formula.
See more: amrw-koszul-tilting, §6.2, unnumbered (prose).
Catalogue: rt-con-standard-costandard-objects-wh-w-j-wh-w-j-via-recollement-fo. -/
def whittakerOrbitDim (J : Set B) (w : W) : ℕ :=
  cs.length w + sSup (cs.length '' (cs.parabolicSubgroup J : Set W))

end CoxeterSystem
