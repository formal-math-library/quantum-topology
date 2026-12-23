/-
Izumi systems.
-/
import Canon.Published2.CuntzFamily
import Canon.Published2.Izumi.Family
import Mathlib.Algebra.Star.StarAlgHom

/-!
# Izumi systems

## Main definition

* `Published2.IzumiSystem G 𝔄`: isometries `s` and `t g` of a `*`-algebra with an endomorphism `ρ`
  and an action of the group `G` such that `ρ ρ` is the direct sum of the identity and of the
  endomorphisms `α g ρ`.
-/

namespace Published2

/-- An **Izumi system** for the finite abelian group `G` of odd order in the complex `*`-algebra
`𝔄`. It consists of a Cuntz family `s`, `t g`, of an endomorphism `ρ` and of an action `α` of `G` by
automorphisms, such that `α g ρ = ρ α (-g)` and `ρ ρ` is the direct sum of the identity and of the
endomorphisms `α g ρ`, the summands being embedded by `s` and by the `t g`. For the group of order
three these are the data from which the Haagerup subfactor is constructed.

Original citation: Izumi, The structure of sectors associated with Longo-Rehren inclusions II.
See more: Izumi, The classification of 3^n subfactors and related fusion categories, arXiv:1609.07604,
Section 4, Theorem 4.1; Definition 3.1 (after Izumi, 2001)
See more: jones-morrison-snyder-index-5 p.22
Convention: the isometries are normalised as in Izumi's formulas: `α g` fixes `s` and sends `t h` to `t (h + 2 g)`, and the image of `s` is `d⁻¹ s + d ^ (-1/2) ∑ g, t g t g`. The order of the group may be any, and `𝔄` need not be the Cuntz algebra. -/
structure IzumiSystem (G : Type*) [AddCommGroup G] [Fintype G] (𝔄 : Type*) [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] where
  /-- The isometry that embeds the identity in `ρ ρ`. -/
  s : 𝔄
  /-- The isometries that embed the endomorphisms `α g ρ` in `ρ ρ`. -/
  t : G → 𝔄
  /-- The isometries form a Cuntz family. -/
  isCuntzFamily : IsCuntzFamily fun i : Option G => i.elim s t
  /-- The endomorphism. -/
  rho : 𝔄 →⋆ₐ[ℂ] 𝔄
  /-- The action of the group. -/
  alpha : G → 𝔄 →⋆ₐ[ℂ] 𝔄
  /-- The neutral element acts as the identity. -/
  alpha_zero (x : 𝔄) : alpha 0 x = x
  /-- The action is multiplicative. -/
  alpha_add (g h : G) (x : 𝔄) : alpha (g + h) x = alpha g (alpha h x)
  /-- The action fixes `s`. -/
  alpha_s (g : G) : alpha g s = s
  /-- The action permutes the `t h`. -/
  alpha_t (g h : G) : alpha g (t h) = t (h + (g + g))
  /-- The endomorphism inverts the action. -/
  alpha_rho (g : G) (x : 𝔄) : alpha g (rho x) = rho (alpha (-g) x)
  /-- The decomposition of `ρ ρ`. -/
  rho_rho (x : 𝔄) : rho (rho x) = s * x * star s + ∑ g, t g * alpha g (rho x) * star (t g)
  /-- The image of `s`. -/
  rho_s : rho s = (Izumi.dim G : ℂ)⁻¹ • s + (√(Izumi.dim G) : ℂ)⁻¹ • ∑ g, t g * t g

end Published2
