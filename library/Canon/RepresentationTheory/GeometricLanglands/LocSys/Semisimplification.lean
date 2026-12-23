import Canon.RepresentationTheory.GeometricLanglands.LocSys.Betti

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry

/-- A parabolic subgroup `P ⊆ G` with its Levi quotient `q : P →* M = P/U_P` and a chosen Levi
section `s : M →* P` with `q ∘ s = id` (the standard Levi subgroup, so `P = s(M) ⋉ U_P`). That `P`
is parabolic, `ker q = U_P` and `s` the standard Levi section is the caller's obligation.
See more: agkrrv-restricted-variation, §3.6.13, unnumbered (p. 51).
Catalogue: rt-def-semi-simplification.
Catalogue: rt-con-union-images-class-association-maps-h. -/
structure ParabolicDatum (G : Type u) [Group G] where
  /-- The parabolic subgroup `P`. -/
  parabolic : Subgroup G
  /-- The Levi quotient `M`. -/
  Levi : Type u
  /-- The group structure of `M`. -/
  [group : Group Levi]
  /-- The quotient map `q : P → M`. -/
  leviQuotient : parabolic →* Levi
  /-- The chosen Levi section `s : M → P` (the Levi subgroup `s(M) ⊆ P`). -/
  leviSection : Levi →* parabolic
  /-- `q ∘ s = id`. -/
  leviQuotient_leviSection : ∀ m, leviQuotient (leviSection m) = m

attribute [instance] ParabolicDatum.group

/-- The improper parabolic `P = G`, with Levi quotient `G` itself (`G` reductive: `U_G = 1`) and
its inverse as Levi section.
See more: agkrrv-restricted-variation, §3.6.13, unnumbered (p. 51).
Catalogue: rt-def-semi-simplification. -/
def ParabolicDatum.top (G : Type u) [Group G] : ParabolicDatum G where
  parabolic := ⊤
  Levi := G
  leviQuotient := Subgroup.topEquiv.toMonoidHom
  leviSection := Subgroup.topEquiv.symm.toMonoidHom
  leviQuotient_leviSection m := MulEquiv.apply_symm_apply _ m

/-- The parabolics of `G` (up to conjugacy, e.g. the standard ones), containing `G` itself.
See more: agkrrv-restricted-variation, §3.6.13, unnumbered (p. 51).
Catalogue: rt-def-semi-simplification. -/
structure ParabolicSystem (G : Type u) [Group G] where
  /-- The parabolic data. -/
  parabolics : Set (ParabolicDatum G)
  /-- `G` itself is among them. -/
  top_mem : ParabolicDatum.top G ∈ parabolics

variable {Γ : Type*} [Groupoid Γ] {G : Type u} [Group G]

/-- The local system `φ_*σ` induced from a `G`-local system `σ` along `φ : G →* H`.
See more: agkrrv-restricted-variation, §3.6.13, unnumbered (p. 51).
Catalogue: rt-def-semi-simplification. -/
abbrev pushLocalSystem {H : Type u} [Group H] (φ : G →* H)
    (σ : Γ ⥤ ActionCategory G PUnit.{u + 1}) : Γ ⥤ ActionCategory H PUnit.{u + 1} :=
  σ ⋙ ActionCategory.map φ (fun _ => PUnit.unit) (fun _ _ => rfl)

/-- A reduction of a `G`-local system `σ` to the parabolic `P`: a `P`-local system `σ_P` with an
isomorphism `ι_*σ_P ≅ σ` of the induced `G`-local system with `σ`.
See more: agkrrv-restricted-variation, §3.6.13, unnumbered (p. 51).
Catalogue: rt-def-semi-simplification.
Catalogue: rt-con-union-images-class-association-maps-h. -/
structure LocalSystemReduction (D : ParabolicDatum G)
    (σ : Γ ⥤ ActionCategory G PUnit.{u + 1}) where
  /-- The `P`-local system `σ_P`. -/
  toLocalSystem : Γ ⥤ ActionCategory D.parabolic PUnit.{u + 1}
  /-- `ι_*σ_P ≅ σ`. -/
  iso : pushLocalSystem D.parabolic.subtype toLocalSystem ≅ σ

/-- The `M`-local system `q_*σ_P` induced from a reduction along the Levi quotient `q : P → M`.
See more: agkrrv-restricted-variation, §3.6.13, unnumbered (p. 51).
Catalogue: rt-def-semi-simplification.
Catalogue: rt-con-union-images-class-association-maps-h. -/
def LocalSystemReduction.leviLocalSystem {D : ParabolicDatum G}
    {σ : Γ ⥤ ActionCategory G PUnit.{u + 1}} (r : LocalSystemReduction D σ) :
    Γ ⥤ ActionCategory D.Levi PUnit.{u + 1} :=
  pushLocalSystem D.leviQuotient r.toLocalSystem

/-- A `G`-local system `σ` is semi-simple (completely reducible) for the parabolics `𝒫`: every
reduction `σ_P` of `σ` to a parabolic `P ∈ 𝒫` reduces further to its chosen Levi subgroup, i.e.
`σ_P ≅ s_* q_* σ_P` for the Levi section `s` of the datum.
See more: agkrrv-restricted-variation, §3.6.13, unnumbered (p. 51).
Catalogue: rt-def-semi-simplification. -/
def IsSemisimpleLocalSystem (PS : ParabolicSystem G) (σ : Γ ⥤ ActionCategory G PUnit.{u + 1}) :
    Prop :=
  ∀ D ∈ PS.parabolics, ∀ r : LocalSystemReduction D σ,
    Nonempty (r.toLocalSystem ≅ pushLocalSystem D.leviSection r.leviLocalSystem)

/-- `σ₂` is a semi-simplification of `σ₁`: `σ₂` is semi-simple, and there are a parabolic
`P ∈ 𝒫` and reductions `σ₁,P`, `σ₂,P` of `σ₁`, `σ₂` to `P` whose induced local systems for
the Levi quotient of `P` are isomorphic.
See more: agkrrv-restricted-variation, §3.6.13, unnumbered (p. 51).
Catalogue: rt-def-semi-simplification. -/
def IsSemisimplification (PS : ParabolicSystem G)
    (σ₁ σ₂ : Γ ⥤ ActionCategory G PUnit.{u + 1}) : Prop :=
  IsSemisimpleLocalSystem PS σ₂ ∧ ∃ D ∈ PS.parabolics,
    ∃ (r₁ : LocalSystemReduction D σ₁) (r₂ : LocalSystemReduction D σ₂),
      Nonempty (r₁.leviLocalSystem ≅ r₂.leviLocalSystem)

/-- `Maps(Rep(G), H)_𝒞` on `k`-points, for a set `𝒞` of pairs `(P, σ_M)` of a parabolic and a
local system for its Levi quotient (the source: a class of association). It is the union over
`(P, σ_M) ∈ 𝒞` of the images of `π : Maps(Rep(P), H)_{σ_M} → Maps(Rep(G), H)`, i.e. the
`G`-local systems with a reduction `σ_P` to `P` such that `q_*σ_P ≅ σ_M`.
See more: agkrrv-restricted-variation, §3.7.6, unnumbered (p. 52).
Catalogue: rt-con-union-images-class-association-maps-h. -/
def parabolicInductionLocus
    (cls : Set (Σ D : ParabolicDatum G, Γ ⥤ ActionCategory D.Levi PUnit.{u + 1})) :
    ObjectProperty (Γ ⥤ ActionCategory G PUnit.{u + 1}) :=
  fun σ => ∃ c ∈ cls, ∃ r : LocalSystemReduction c.1 σ, Nonempty (r.leviLocalSystem ≅ c.2)

end AlgebraicGeometry
