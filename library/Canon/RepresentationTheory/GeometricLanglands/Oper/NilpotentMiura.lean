import Canon.AlgebraicGeometry.FlagVariety.Bruhat
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Modification
import Mathlib.LinearAlgebra.ExteriorPower.Basic

universe u

open CategoryTheory Limits

namespace FlagVariety

variable {G 𝔤 : Type*} [Group G] [MulAction G 𝔤]

/-- `Ln~~ = 𝔤̃ ×_𝔤 𝔫`, the family of thickened Springer fibres over the nilradical `𝔫`, at a test
ring: pairs `(gB, x)` with `x ∈ 𝔫` and `x ∈ Ad(g)𝔟`, i.e. the library's
`FlagVariety.nilpotentAlteration 𝔫 𝔟` with its factors swapped. Its fibre over `x` is the
scheme-theoretic Springer fibre of `x`, which is non-reduced: over `k[ε]/ε²` the fibre over a
regular nilpotent has a point other than the base flag.
See more: frenkel-langlands-loop-groups, §10.4.3, unnumbered, p. 347.
Catalogue: rt-con-fiber-product-ln-tilde-tilde-family-thickened-springer-fiber. -/
def thickenedSpringerFamily (B : Subgroup G) (𝔟 𝔫 : Set 𝔤) : Set ((G ⧸ B) × 𝔤) :=
  Prod.swap ⁻¹' nilpotentAlteration (B := B) 𝔫 𝔟

/-- `MOp'^0 = Op^nilp ×_{𝔫/B} (Ln~~/B) = Op^nilp ×_𝔫 Ln~~`: triples `(χ, gB, x)` with
`(gB, x) ∈ Ln~~` and `x = Res_F(χ)`. Here `res : Op → 𝔤` is the residue `Res_F` of the nilpotent
opers `Op` for a trivialisation of `F_{B,0}`. The fibre over `χ` is the thickened Springer fibre of
`Res(χ)`.
See more: frenkel-langlands-loop-groups, §10.4.3, unnumbered, p. 348.
Catalogue: rt-con-thickened-family-nilpotent-miura-opers-mop-0-lg. -/
def thickenedMiuraOpers {Op : Type*} (res : Op → 𝔤) (B : Subgroup G) (𝔟 𝔫 : Set 𝔤) :
    Set (Op × ((G ⧸ B) × 𝔤)) :=
  {p | p.2 ∈ thickenedSpringerFamily B 𝔟 𝔫 ∧ res p.1 = p.2.2}

/-- The flag `y = gB` is in relative position `w` with `B` (Frenkel's convention): the library's
relative position `FlagVariety.relativePosition B y` is the double coset `B (w⁻¹w₀)˙ B`, i.e.
`g ∈ B (w⁻¹w₀)˙ B` (`y` in the `B`-orbit of `ẇ⁻¹ẇ₀ B`), for representatives `lift : W → G` of the
Weyl group and `w₀` its longest element.
See more: frenkel-langlands-loop-groups, §9.3.2, unnumbered, p. 270, formula (9.3-11).
Catalogue: rt-def-nilpotent-miura-opers-second-reduction-fixed-relative-positi. -/
def IsInRelativePosition {W : Type*} [Group W] (B : Subgroup G) (lift : W → G) (w₀ w : W)
    (y : G ⧸ B) : Prop :=
  relativePosition ((1 : G) : G ⧸ B) y = DoubleCoset.mk B B (lift (w⁻¹ * w₀))

/-- `MOp^{λ,w} = Op^{nilp,λ} ×_{𝔫/B} (ñ_w/B)`: the nilpotent Miura opers `(χ, F_{B,0}^0 = gB, x)`
over `χ` with `x = Res_F(χ)` in `gB`, whose second reduction satisfies the relative-position
condition for `w` with respect to `B` (`IsInRelativePosition B lift w₀ w`). The points are over
a field, where `ñ` and `Ln~~` agree.
See more: frenkel-langlands-loop-groups, §9.3.2, unnumbered, p. 270, formula (9.3-11).
Catalogue: rt-def-nilpotent-miura-opers-second-reduction-fixed-relative-positi. -/
def nilpotentMiuraOperStratum {Op W : Type*} [Group W] (res : Op → 𝔤) (B : Subgroup G)
    (𝔟 𝔫 : Set 𝔤) (lift : W → G) (w₀ w : W) : Set (Op × ((G ⧸ B) × 𝔤)) :=
  {p | p ∈ thickenedMiuraOpers res B 𝔟 𝔫 ∧ IsInRelativePosition B lift w₀ w p.2.1}

end FlagVariety

namespace LinearMap

variable {A E E' : Type*} [CommRing A] [AddCommGroup E] [Module A E] [AddCommGroup E']
  [Module A E']

/-- The cokernel of `β : E → E'` is killed by `I^c`, i.e. `I^c E' ⊆ β(E)`: for `β` a modification at
the divisor `I`, its type is bounded by `c` in the standard representation.
See more: fgv-whittaker-patterns, §A.1, unnumbered.
Catalogue: rt-con-multi-point-fiber-product-z-x. -/
def IsCokernelAnnihilatedBy (β : E →ₗ[A] E') (I : Ideal A) (c : ℕ) : Prop :=
  I ^ c • (⊤ : Submodule A E') ≤ LinearMap.range β

end LinearMap

namespace AlgebraicGeometry.Laumon

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {n d : ℕ}

/-- `E ↪ E'` is a modification at `x` of type bounded by `λ = (λ₁ ≥ ⋯ ≥ λ_n)`: on every affine
`V ⊆ X_T` and for `1 ≤ i ≤ n`, `I_x^{λ₁+⋯+λ_i} · Λ^i E'(V) ⊆ Λ^i E(V)` (the `Λ^i` bounds), for
`I_x` the ideal of the graph of `x`. For `i = 1` this is `I_x^{λ₁} E' ⊆ E`, in FGV's dual form
`M' ⊂ M ⊂ M'(λ₁·x)`; with length `|λ|` it says the type of the modification is `≤ λ`.
See more: fgv-whittaker-patterns, §A.1, unnumbered.
Catalogue: rt-con-multi-point-fiber-product-z-x. -/
def LowerModification.IsBoundedAt (x : T ⟶ Over.mk p) (lam : Fin n → ℕ) :
    ObjectProperty (LowerModification p T n d) := fun m ↦
  ∀ V : (family p T).Opens, IsAffineOpen V → ∀ i : Fin n,
    LinearMap.IsCokernelAnnihilatedBy
      (exteriorPower.map ((i : ℕ) + 1)
        { toFun := m.emb.app V, map_add' := map_add _,
          map_smul' := Scheme.Modules.Hom.app_smul m.emb })
      (RingHom.ker ((Drinfeld.graph p T x).app V).hom) (∑ j ∈ Finset.Iic i, lam j)

/-- FGV's open `Q^{ν,x} ⊂ Q̄^{ν,x}`: every `s_i` is a maximal embedding, i.e. has no zeros beyond
the prescribed `Σ_j c^j_i x_j`. Dually, for `0 < i ≤ n`, `κ_i^*` maps onto `I_D · L_i` near every
point of `X_T`, `I_D = ∏_j I_{x_j}^{c^j_i}`: its values span `(∏_j I_{x_j}(V)^{c^j_i}) · Γ(L_i, V)`
on every affine `V` in a neighbourhood. For `ν = 0` this is `PluckerData.IsDegreeZero` (`Q^0`).
See more: fgv-whittaker-patterns, §4.8, unnumbered.
Catalogue: rt-con-multi-point-fiber-product-z-x. -/
def _root_.AlgebraicGeometry.Drinfeld.DrinfeldQ.Twisted.IsMaximal (ω : X.CharacterLineBundles ℤ)
    {m : ℕ} (ν : Fin m → Fin n → ℤ) (hν : ∀ j i, 0 ≤ Drinfeld.partialWeight ν j i)
    (x : Fin m → (T ⟶ Over.mk p)) :
    ObjectProperty (Drinfeld.DrinfeldQ.Twisted p T ω n ν hν x) := fun q ↦
  ∀ (i : ℕ) (hi : 0 < i) (hk : i ≤ n) (y : family p T), ∃ U : (family p T).Opens, y ∈ U ∧
    ∀ V ≤ U, IsAffineOpen V →
      Submodule.span Γ(family p T, V) (Set.range ((q.kappa i hi hk).app V)) =
        (∏ j, RingHom.ker ((Drinfeld.graph p T (x j)).app V).hom ^
          (Drinfeld.partialWeight ν j i).toNat) • ⊤

variable (p T) in
/-- `Z^{λ,μ,x}(T) = Q^{-μ,x} ×_{Bun_n} xH^λ_n`, `x = (x, x₁, …, x_m)`, `λ = (λ, 0, …, 0)`, for
`λ = (λ₁ ≥ ⋯ ≥ λ_n ≥ 0)` dominant (`Antitone lam`). A point is a point `(E, κ)` of the open
`Q^{-μ,x} ⊂ Q̄^{-μ,x}` (`κ_i^*` twisted at each `x_j` by `-μ_j` and onto the twisted line bundle,
`DrinfeldQ.Twisted.IsMaximal`), a modification `E ↪ E'` at `x` of length `|λ|` with
`I_x^{λ₁+⋯+λ_i} Λ^i E' ⊆ Λ^i E` (`1 ≤ i ≤ n`), and an isomorphism of the bundle of the `Q`-point
with `E` (`q = h^←` over `Bun_n`).
See more: fgv-whittaker-patterns, §A.1, unnumbered.
Catalogue: rt-con-multi-point-fiber-product-z-x. -/
abbrev MultiPointHeckeZ (ω : X.CharacterLineBundles ℤ) {m : ℕ} (μ : Fin (m + 1) → Fin n → ℤ)
    (hμ : ∀ j i, 0 ≤ Drinfeld.partialWeight (-μ) j i) (x : Fin (m + 1) → (T ⟶ Over.mk p))
    (lam : Fin n → ℕ) (_hlam : Antitone lam) : Type (u + 1) :=
  Comma (((Drinfeld.DrinfeldQ.Twisted.IsMaximal ω (-μ) hμ x).ι ⋙
      (inducedFunctor Drinfeld.DrinfeldQ.Twisted.toPluckerData :
        Drinfeld.DrinfeldQ.Twisted p T ω n (-μ) hμ x ⥤ Drinfeld.DrinfeldQ p T ω n)) ⋙
      Drinfeld.PluckerData.bundle)
    ((LowerModification.IsBoundedAt (d := ∑ i, lam i) (x 0) lam).ι ⋙
      LowerModification.hLeft)

end AlgebraicGeometry.Laumon
