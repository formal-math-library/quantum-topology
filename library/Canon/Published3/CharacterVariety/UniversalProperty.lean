import Canon.Lemmas.CharacterVariety.CharRingFunctorial

/-!
# The universal property of the `SL₂` representation ring

For a commutative ring `k` and a group `Γ`, the universal representation ring
`CharacterVariety.RepRing k Γ` is the coordinate ring of the scheme of the representations of `Γ`
in `SL₂`.  Its `k`-algebra maps to a commutative `k`-algebra `B` are the representations of `Γ`
in `SL₂(B)`.  It is functorial in the group, so that isomorphic groups have isomorphic rings.

## Main definitions

* `Published3.CharacterVariety.representationEquiv k Γ B`: the bijection between the `k`-algebra
  maps `RepRing k Γ →ₐ[k] B` and the homomorphisms `Γ →* SL₂(B)`.
* `Published3.CharacterVariety.representationRingMap k f`: the map between the rings of two groups
  given by a homomorphism `f` of the groups.
* `Published3.CharacterVariety.representationRingCongr k e`: the isomorphism between the rings of
  two groups given by an isomorphism `e` of the groups.
-/

namespace Published3.CharacterVariety

open _root_.CharacterVariety Matrix

/-- The **universal property** of the `SL₂` representation ring `A = RepRing k Γ` of a group `Γ`:
for every commutative `k`-algebra `B`, the `k`-algebra maps from `A` to `B` correspond bijectively
to the representations of `Γ` in `SL₂(B)`.  A map `f` corresponds to the representation that sends
`γ` to the matrix with the entries `f (X(γ) i j)`, where `X : Γ → SL₂(A)` is the universal
representation; a representation `ρ` corresponds to the map that sends the entry `X(γ) i j` to the
entry `(ρ γ) i j`.

See more: sikora-sln-character-varieties-graphs p.3
See more: przytycki-sikora p.28
See more: sikora-character-varieties p.10
Convention: the case of 2 by 2 matrices over any commutative ring `k`; the unique factorisation of a representation through the universal one is written as a bijection. -/
noncomputable def representationEquiv (k : Type*) [CommRing k] (Γ : Type*) [Group Γ]
    (B : Type*) [CommRing B] [Algebra k B] :
    (RepRing k Γ →ₐ[k] B) ≃ (Γ →* SpecialLinearGroup (Fin 2) B) :=
  RepRing.lift.symm

/-- The homomorphism of the `SL₂` representation rings given by a homomorphism of groups `f`: it
sends the entries of the universal matrix of `γ` to those of the universal matrix of `f γ`.  On the
schemes of representations it is the composition with `f`.

See more: berest-samuelson-double-affine-hecke p.11
Convention: the functor `Rep(-, G)` of the source for `G = SL₂`, over any commutative ring `k`, as a map of the coordinate rings. -/
noncomputable def representationRingMap (k : Type*) [CommRing k] {Γ Δ : Type*} [Group Γ]
    [Group Δ] (f : Γ →* Δ) : RepRing k Γ →ₐ[k] RepRing k Δ :=
  RepRing.map k f

/-- The isomorphism of the `SL₂` representation rings of two groups given by an isomorphism `e`
of the groups: it sends the entries of the universal matrix of `γ` to those of the universal
matrix of `e γ`.  On the schemes of representations it is the composition with `e`, so that the
scheme depends on the group alone, and not on a presentation of it.

See more: berest-samuelson-double-affine-hecke p.11
Convention: the case of an isomorphism of groups and of `SL₂`, over any commutative ring `k`; the map of schemes runs the other way. -/
noncomputable def representationRingCongr (k : Type*) [CommRing k] {Γ Δ : Type*} [Group Γ]
    [Group Δ] (e : Γ ≃* Δ) : RepRing k Γ ≃ₐ[k] RepRing k Δ :=
  AlgEquiv.ofAlgHom (RepRing.map k e.toMonoidHom) (RepRing.map k e.symm.toMonoidHom)
    (by
      rw [← RepRing.map_comp, ← RepRing.map_id]
      exact congrArg _ (MonoidHom.ext e.apply_symm_apply))
    (by
      rw [← RepRing.map_comp, ← RepRing.map_id]
      exact congrArg _ (MonoidHom.ext e.symm_apply_apply))

end Published3.CharacterVariety
