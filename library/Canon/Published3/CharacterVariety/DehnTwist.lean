import Canon.Published3.CharacterVariety.SurfaceRepresentation

/-!
# Dehn twists on the representations of a surface group

A homeomorphism of a closed oriented surface acts on the homomorphisms from its fundamental group to
a group `G`. For a Dehn twist about a simple closed curve that does not separate the surface, take
standard generators of which the curve is one: only the value at the generator that crosses the
curve changes, and it changes by the value at the curve.

## Main definition

* `Published3.dehnTwistRepresentation ψ i ρ`: the homomorphism `ρ` after the Dehn twist about the
  `i`-th of the curves `aᵢ` of a system `ψ` of standard generators.
-/

open scoped commutatorElement

namespace Published3

/-- The **action of a Dehn twist on the representations** `ρ : π → G` of the fundamental group `π`
of a closed oriented surface of genus `g`. The isomorphism `ψ` gives standard generators `a₁`, `b₁`,
…, `a_g`, `b_g` of `π`, with `⁅a₁, b₁⁆ ⋯ ⁅a_g, b_g⁆ = 1`, and the twist is about the curve `aᵢ`. It
replaces the value `ρ(bᵢ)` by `ρ(bᵢ) ρ(aᵢ)⁻¹`, where `ρ(aᵢ)` is the holonomy along the curve, and
leaves the values at the other generators as they are.

See more: pickrell-xia-ergodicity-mapping-class p.3
See more: goldman-invariant-functions p.25
Convention: the curve is given by standard generators which contain it; every simple closed curve that does not separate the surface is in such a system, and two systems that orient the surface differently give the twist and its inverse. -/
def dehnTwistRepresentation {g : ℕ} {π G : Type*} [Group π] [Group G] (ψ : SurfaceGroup g ≃* π)
    (i : Fin g) (ρ : π →* G) : π →* G :=
  let x := (surfaceRepresentationEquiv g G).symm (ρ.comp ψ)
  (surfaceRepresentationEquiv g G
    ⟨Function.update x.1 i ((x.1 i).1, (x.1 i).2 * (x.1 i).1⁻¹), by
      refine .trans (congrArg _ (congrArg _ (funext fun j => ?_))) x.2
      obtain rfl | hj := eq_or_ne j i
      · simp [commutatorElement_def, mul_assoc]
      · rw [Function.update_of_ne hj]⟩).comp ψ.symm

end Published3
