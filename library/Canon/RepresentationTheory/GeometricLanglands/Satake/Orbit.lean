import Canon.AlgebraicGeometry.AffineGrassmannian.Stratification

noncomputable section

open HopfAlgebra

namespace AlgebraicGeometry.AffineGrassmannian

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N]

section Orbit

/-- The point `λ ∈ Gr_G(k)` of a cocharacter `λ ∈ X_•(T)`: the class `t^λ G(O)` of the image
in `G(k((t)))` of the element `t^λ` obtained by composing `λ` with `T ⊆ G` (`tPow`), i.e. the
image of `λ` under the map `X_•(T) = Gr_T(k) → Gr_G(k)` induced by `T ⊆ G`.
See more: decataldo-migliorini-decomposition, §4.5, unnumbered, p. 72.
Catalogue: rt-con-orb-orbit-affine-grassmannian-2. -/
def coweightPoint (G : SplitReductiveGroup k H ι M N) (lam : N) : AffineGrassmannian k H k :=
  QuotientGroup.mk (tPow k H ((G.cocharacter lam).comp G.torus))

/-- The `G(O)`-orbit `Orb_λ = G(O) · λ ⊆ Gr_G(k)` of the point `λ` of a cocharacter
`λ ∈ X_•(T)` (`coweightPoint`): the library's `cartanOrbit` at the cocharacter
`λ : 𝔾_m → T ⊆ G`. Over `k = ℂ` (the source) it is a finite-dimensional orbit of `G(O)` on the
ind-scheme `Gr_G`; here it is only a set of `k`-points.
See more: decataldo-migliorini-decomposition, §4.5, unnumbered, p. 72, prose.
Catalogue: rt-con-orb-orbit-affine-grassmannian-2. -/
def coweightOrbit (G : SplitReductiveGroup k H ι M N) (lam : N) :
    Set (AffineGrassmannian k H k) :=
  cartanOrbit k H ((G.cocharacter lam).comp G.torus)

end Orbit

section Locus

/-- Zhu's locus `X(μ, γφ) = {x ∈ Gr | Inv(x, γφ(x)) ≤ μ}` for `γ ∈ G(K)` and a self-map `φ` of
`Gr_G(k)`: the points `x = gG(O)` with `g⁻¹γφ(x) ∈ Gr_{≤μ}` (`orbitClosure`), i.e. with
`g⁻¹γφ(g) ∈ (LG)_{≤μ}` when `φ` comes from an endomorphism of `LG` preserving `L⁺G`. For
`φ = σ` it is the affine Deligne–Lusztig set of `(μ, γ)`, for `φ = id` the affine Springer
fibre of `γ`.
See more: zhu-intro-affine-grassmannians, §2.2, unnumbered.
Catalogue: rt-con-sub-ind-scheme-x-gr. -/
def affineDeligneLusztigLocus (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base)
    (μ : N) (γ : LoopGroup k H k) (φ : AffineGrassmannian k H k → AffineGrassmannian k H k) :
    Set (AffineGrassmannian k H k) :=
  {x | ∃ g : LoopGroup k H k, (QuotientGroup.mk g : AffineGrassmannian k H k) = x ∧
    g⁻¹ • γ • φ x ∈ orbitClosure G b μ}

end Locus

section TwistedProduct

variable (k H) in
/-- The relation `(g, x) ∼ (gc, c⁻¹x)`, `c ∈ G(O)`, on `G(K) × Gr_G(k)`, whose quotient is the
twisted product `G(K) ×^{G(O)} Gr_G`.
See more: decataldo-migliorini-decomposition, §4.5, unnumbered, p. 74, prose.
Catalogue: rt-con-stratification-twisted-product-g-g-gr-g-s. -/
def twistedProductSetoid : Setoid (LoopGroup k H k × AffineGrassmannian k H k) where
  r p q := ∃ c : ArcGroup k H k, q.1 = p.1 * ArcGroup.toLoopGroup k H k c ∧
    q.2 = (ArcGroup.toLoopGroup k H k c)⁻¹ • p.2
  iseqv :=
    { refl := fun p => ⟨1, by rw [map_one, mul_one], by rw [map_one, inv_one, one_smul]⟩
      symm := by
        intro p q h
        obtain ⟨c, h1, h2⟩ := h
        exact ⟨c⁻¹, by rw [h1, map_inv, mul_inv_cancel_right],
          by rw [h2, map_inv, inv_inv, smul_inv_smul]⟩
      trans := by
        intro p q r h h'
        obtain ⟨c, h1, h2⟩ := h
        obtain ⟨c', h1', h2'⟩ := h'
        exact ⟨c * c', by rw [h1', h1, map_mul, mul_assoc],
          by rw [h2', h2, map_mul, mul_inv_rev, mul_smul]⟩ }

variable (k H) in
/-- The twisted product `G(K) ×^{G(O)} Gr_G` (points over `k`): the quotient of
`G(K) × Gr_G(k)` by the action `c · (g, x) = (gc⁻¹, cx)` of `G(O)`.
See more: decataldo-migliorini-decomposition, §4.5, unnumbered, p. 74, prose.
Catalogue: rt-con-stratification-twisted-product-g-g-gr-g-s. -/
def TwistedProduct : Type _ := Quotient (twistedProductSetoid k H)

/-- The stratum `S_{λ,µ} = π⁻¹(Orb_λ) ×^{G(O)} Orb_µ` of `G(K) ×^{G(O)} Gr_G`, for
`π : G(K) → Gr_G` the projection: the classes of the pairs `(g, x)` with `gG(O) ∈ Orb_λ` and
`x ∈ Orb_µ`. For `k` a field, the strata over dominant `λ, µ` partition the twisted product.
See more: decataldo-migliorini-decomposition, §4.5, unnumbered, p. 74, prose.
Catalogue: rt-con-stratification-twisted-product-g-g-gr-g-s. -/
def twistedStratum (G : SplitReductiveGroup k H ι M N) (lam mu : N) :
    Set (TwistedProduct k H) :=
  Quotient.mk _ '' {p | (QuotientGroup.mk p.1 : AffineGrassmannian k H k) ∈ coweightOrbit G lam ∧
    p.2 ∈ coweightOrbit G mu}

end TwistedProduct

end AlgebraicGeometry.AffineGrassmannian
