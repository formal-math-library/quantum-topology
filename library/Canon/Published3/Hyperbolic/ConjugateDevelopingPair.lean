import Canon.Hyperbolic.DevelopingPair

/-!
# Changing a developing map by an isometry

A developing map of a hyperbolic structure depends on the chart from which it is continued. Another
choice gives the developing map followed by an isometry of hyperbolic space, and the holonomy
changes by conjugation with this isometry.

## Main definitions

* `Published3.conjugateDevelopingPair g P`: the developing pair with the developing map of `P`
  followed by the isometry `g`.
-/

noncomputable section

namespace Published3

open Hyperbolic

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The developing pair obtained from the developing pair `P` of a hyperbolic 3-manifold by an
isometry `g` of hyperbolic space. The hyperbolic structure is that of `P`; the developing map is the
composite `g ∘ D` of the developing map `D` of `P` with `g`; the holonomy is the conjugate
`γ ↦ g * ρ γ * g⁻¹` of the holonomy `ρ` of `P`. By the choice of `g` all developing maps of the
hyperbolic structure are obtained in this way.

See more: purcell-hyperbolic-knot-theory p.64 ; purcell-hyperbolic-knot-theory p.65
Convention: for hyperbolic structures on 3-manifolds, the group `G` of the source being the group of all isometries of hyperbolic 3-space. -/
def conjugateDevelopingPair (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (P : DevelopingPair e) :
    DevelopingPair e where
  __ := P
  dev p := g (P.dev p)
  hol := (MulAut.conj g).toMonoidHom.comp P.hol
  dev_eventuallyEq φ hφ p hp := by
    obtain ⟨k, hk⟩ := P.dev_eventuallyEq φ hφ p hp
    exact ⟨g * k, hk.mono fun q hq => congrArg g hq⟩
  dev_apply γ p := by simp [P.dev_apply]

end Published3

end
