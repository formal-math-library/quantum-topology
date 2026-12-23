import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag

noncomputable section

open WithConv HopfAlgebra

namespace AlgebraicGeometry.AffineGrassmannian

section CommRing

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  {HN : Type*} [CommRing HN] [HopfAlgebra k HN]

/-- The semi-infinite orbit `S_λ = N(K)·L_λ ⊆ Gr_G(k)` of a subgroup `N → G`, given by a bialgebra
map `qN : H → H_N`, through the point `L_λ = t^λ G(O)` of a cocharacter `λ`. For `N` the unipotent
radical of a Borel this is MV's `S_λ`; for the opposite radical `N⁻` it is `T_λ`.
See more: mirkovic-vilonen-geometric-satake, §3, p.7, prose.
Catalogue: rt-con-semi-infinite-orbit, rt-con-opposite-semi-infinite-orbit. -/
def semiInfiniteOrbit (qN : H →ₐc[k] HN) (lam : H →ₐc[k] LaurentPolynomial k) :
    Set (AffineGrassmannian k H k) :=
  Set.range fun g : LoopGroup k HN k =>
    Points.comap k qN (LaurentSeries k) g •
      (QuotientGroup.mk (tPow k H lam) : AffineGrassmannian k H k)

/-- The `k`-points of the Beilinson–Drinfeld Grassmannian `Gr_{Xⁿ}`, fibre by fibre: a point
`x = (x₁,…,xₙ) ∈ Xⁿ` and a point of `∏_{y ∈ {x₁,…,xₙ}} Gr_y`, the product over the distinct
points among the `xᵢ`, each `Gr_y` identified with `Gr_G` by a formal coordinate at `y`.
See more: mirkovic-vilonen-geometric-satake, §6, p. 21, around (6.11)-(6.18).
Catalogue: rt-con-family-semi-infinite-orbits-s-t-fixed-point-loci-c-global-af. -/
abbrev BeilinsonDrinfeldPoint (X : Type*) (n : ℕ) :=
  Σ x : Fin n → X, (Set.range x → AffineGrassmannian k H k)

variable {k H} {X : Type*} {n : ℕ} {Λ : Type*} [AddCommMonoid Λ]

variable (X n) in
/-- The family semi-infinite orbit `S_ν(Xⁿ) ⊆ Gr_{Xⁿ}` (for `N⁻`, `T_ν(Xⁿ)`): over `x ∈ Xⁿ`, the
union over `ν' : {x₁,…,xₙ} → X_*(T)` with `Σ_y ν'(y) = ν` of `∏_y S_{ν'(y)} ⊆ ∏_y Gr_y`.
See more: mirkovic-vilonen-geometric-satake, §6, p. 21, around (6.11)-(6.18).
Catalogue: rt-con-family-semi-infinite-orbits-s-t-fixed-point-loci-c-global-af. -/
def familySemiInfiniteOrbit (qN : H →ₐc[k] HN) (cochar : Λ → H →ₐc[k] LaurentPolynomial k)
    (ν : Λ) : Set (BeilinsonDrinfeldPoint k H X n) :=
  {p | ∃ ν' : Set.range p.1 → Λ, ∑ᶠ y, ν' y = ν ∧
    ∀ y, p.2 y ∈ semiInfiniteOrbit k H qN (cochar (ν' y))}

variable (k H) in
/-- The point `η(s) ∈ G(k)` of a cocharacter `η : 𝔾_m → G` (a bialgebra map `H → k[T, T⁻¹]`) at
`s ∈ kˣ = 𝔾_m(k)`: the composite of `η` with evaluation `T ↦ s`.
See more: mirkovic-vilonen-geometric-satake, §6, p. 21, around (6.11)-(6.18).
Catalogue: rt-con-family-semi-infinite-orbits-s-t-fixed-point-loci-c-global-af. -/
def cocharacterPoint (η : H →ₐc[k] LaurentPolynomial k) (s : kˣ) : Points k H k :=
  Points.ofAlgHom k H (({ LaurentPolynomial.eval₂ (RingHom.id k) s with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, ← LaurentPolynomial.C_eq_algebraMap,
          OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
          LaurentPolynomial.eval₂_C, RingHom.id_apply, Algebra.algebraMap_self] } :
        LaurentPolynomial k →ₐ[k] k).comp
    (η : H →ₐ[k] LaurentPolynomial k))

/-- The action of `s ∈ 𝔾_m(k)` on `Gr_{Xⁿ}` through a cocharacter `η` (MV: `η = 2ρ̌`): left
translation by the constant loop `η(s) ∈ G(k) ⊆ G(O) ⊆ G(K)` on every factor `Gr_y`.
See more: mirkovic-vilonen-geometric-satake, §6, p. 21, around (6.11)-(6.18).
Catalogue: rt-con-family-semi-infinite-orbits-s-t-fixed-point-loci-c-global-af. -/
def gmSmul (η : H →ₐc[k] LaurentPolynomial k) (s : kˣ) (p : BeilinsonDrinfeldPoint k H X n) :
    BeilinsonDrinfeldPoint k H X n :=
  ⟨p.1, fun y => ArcGroup.toLoopGroup k H k
    (pointsMap k H (Algebra.ofId k (PowerSeries k)) (cocharacterPoint k H η s)) • p.2 y⟩

end CommRing

section Field

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {HN : Type*} [CommRing HN] [HopfAlgebra k HN] {X : Type*} {n : ℕ} {Λ : Type*} [AddCommMonoid Λ]

variable (X n) in
/-- The fixed-point locus `Gr_{Xⁿ}^{𝔾_m}` of the action of `𝔾_m` through `η`, over an infinite
field `k`: the points fixed by `η(s)` for every `s ∈ kˣ`. Fixedness by the `k`-points of `𝔾_m` is
fixedness by `𝔾_m` only because `kˣ` is Zariski dense in `𝔾_m`, which needs `k` infinite (over a
finite field, `kˣ`-invariance is strictly weaker; over `ZMod 2` every point would be fixed).
See more: mirkovic-vilonen-geometric-satake, §6, p. 21, around (6.11)-(6.18).
Catalogue: rt-con-family-semi-infinite-orbits-s-t-fixed-point-loci-c-global-af. -/
def familyFixedPoints [Infinite k] (η : H →ₐc[k] LaurentPolynomial k) :
    Set (BeilinsonDrinfeldPoint k H X n) :=
  {p | ∀ s : kˣ, gmSmul η s p = p}

variable (X n) in
/-- The locus `C_ν = Gr_{Xⁿ}^{𝔾_m} ∩ S_ν(Xⁿ)` over an infinite field `k`: the part of the fixed
locus of `η` (MV: `2ρ̌`) lying in `S_ν(Xⁿ)`.
See more: mirkovic-vilonen-geometric-satake, §6, p. 21, around (6.11)-(6.18).
Catalogue: rt-con-family-semi-infinite-orbits-s-t-fixed-point-loci-c-global-af. -/
def familyFixedLocus [Infinite k] (qN : H →ₐc[k] HN) (cochar : Λ → H →ₐc[k] LaurentPolynomial k)
    (η : H →ₐc[k] LaurentPolynomial k) (ν : Λ) : Set (BeilinsonDrinfeldPoint k H X n) :=
  familyFixedPoints X n η ∩ familySemiInfiniteOrbit X n qN cochar ν

end Field

end AlgebraicGeometry.AffineGrassmannian
