import Canon.Published3.Hyperbolic.CoverStructure
import Canon.Hyperbolic.Manifold.Sanity
import Canon.Lemmas.Topology.IntermediateCovering

/-!
# Tests for the coverings of complete hyperbolic 3-manifolds

* The covering map to `X`, through which the projection from `H³` factors, and which is determined
  by this.
* The fundamental group; the volume; the trivial subgroup and the whole group.
* A covering of infinite volume of a manifold of finite volume.
-/

namespace Published3.hyperbolicCover.Sanity

open Hyperbolic

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
  (Δ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (hΔ : Δ ≤ S.Γ)

/-- **The covering map.** Exactly one map `r` from `H³/Δ` to `X` satisfies `r ∘ π = q`, where `π`
and `q` are the projections from `H³`, and it is a surjective covering map. So `H³/Δ` covers `X`,
and the covering map is a local isometry. -/
theorem existsUnique_isCoveringMap :
    ∃! r : MulAction.orbitRel.Quotient Δ UpperHalfSpace → X,
      (IsCoveringMap r ∧ Function.Surjective r) ∧
        ∀ p, r ((hyperbolicCover S Δ hΔ).proj p) = S.proj p := by
  have hwd : ∀ p q : UpperHalfSpace, MulAction.orbitRel Δ UpperHalfSpace p q →
      S.proj p = S.proj q := by
    rintro p q ⟨g, rfl⟩
    exact S.proj_eq_proj_iff.2 ⟨g.1, hΔ g.2, rfl⟩
  have hr : ∀ p, Quotient.lift S.proj hwd ((hyperbolicCover S Δ hΔ).proj p) = S.proj p := fun _ => rfl
  refine ⟨Quotient.lift S.proj hwd, ⟨⟨?_, fun x => ?_⟩, hr⟩, fun r h => ?_⟩
  · refine Canon.isCoveringMap_of_comp_quotient_subgroup S.isQuotientCoveringMap_proj
      (hyperbolicCover S Δ hΔ).isQuotientCoveringMap_proj.isOpenQuotientMap.isQuotientMap (Δ.subgroupOf S.Γ)
      (fun {a b} => ?_) hr
    rw [(hyperbolicCover S Δ hΔ).proj_eq_proj_iff]
    constructor
    · rintro ⟨g, hg, h⟩
      exact ⟨⟨g, hΔ hg⟩, hg, h⟩
    · rintro ⟨g, hg, h⟩
      exact ⟨g, hg, h⟩
  · obtain ⟨p, rfl⟩ := S.proj_surjective x
    exact ⟨_, hr p⟩
  · funext y
    obtain ⟨p, rfl⟩ := (hyperbolicCover S Δ hΔ).proj_surjective y
    rw [h.2, hr]

include hΔ in
/-- The fundamental group of the covering space is `Δ`, up to the order of the factors. -/
theorem nonempty_fundamentalGroup_mulEquiv (y : MulAction.orbitRel.Quotient Δ UpperHalfSpace) :
    Nonempty (FundamentalGroup (MulAction.orbitRel.Quotient Δ UpperHalfSpace) y ≃* Δᵐᵒᵖ) :=
  (hyperbolicCover S Δ hΔ).nonempty_fundamentalGroup_mulEquiv y

/-- **The volume.** For a subgroup of finite index `n` the covering has `n` times the volume. -/
theorem volume_eq_relIndex_mul (h : Δ.relIndex S.Γ ≠ 0) :
    (hyperbolicCover S Δ hΔ).volume = Δ.relIndex S.Γ * S.volume :=
  S.volume_eq_relIndex_mul (hyperbolicCover S Δ hΔ) hΔ h

/-- The covering for the whole group has the volume of `X`. -/
theorem volume_self : (hyperbolicCover S S.Γ le_rfl).volume = S.volume :=
  (hyperbolicCover S S.Γ le_rfl).volume_eq_of_Γ_eq S rfl

/-- The covering for the trivial subgroup is `H³` itself, and its volume is infinite. -/
theorem bot :
    (∃ e : UpperHalfSpace ≃ₜ MulAction.orbitRel.Quotient
        (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) UpperHalfSpace,
      ∀ p, e p = (hyperbolicCover S ⊥ bot_le).proj p) ∧
      (hyperbolicCover S ⊥ bot_le).volume = ⊤ :=
  ⟨⟨((hyperbolicCover S ⊥ bot_le).isHomeomorph_proj_of_Γ_eq_bot rfl).homeomorph, fun _ => rfl⟩,
    (hyperbolicCover S ⊥ bot_le).volume_eq_top_of_Γ_eq_bot rfl⟩

/-- The structures of the covering of a covering are those of the smaller subgroup. -/
theorem trans (Δ' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (h : Δ' ≤ Δ) :
    hyperbolicCover (hyperbolicCover S Δ hΔ) Δ' h = hyperbolicCover S Δ' (h.trans hΔ) :=
  rfl

/-- There is a complete hyperbolic 3-manifold of finite volume; its covering for the whole group has
finite volume, and its covering for the trivial subgroup has not. -/
theorem exists_volume_lt_top :
    ∃ S : CompleteStructure (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace),
      (hyperbolicCover S S.Γ le_rfl).volume < ⊤ ∧ (hyperbolicCover S ⊥ bot_le).volume = ⊤ := by
  obtain ⟨S, -, h⟩ := CompleteStructure.exists_volume_lt_top
  exact ⟨S, (volume_self S).trans_lt h, (bot S).2⟩

end Published3.hyperbolicCover.Sanity
