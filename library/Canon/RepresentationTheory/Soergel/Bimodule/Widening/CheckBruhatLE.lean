import Canon.RepresentationTheory.Soergel.Bimodule

namespace CoxeterSystem

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The Bruhat order is reflexive: `w ≤ w`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem bruhatLE_refl (w : W) : cs.BruhatLE w w :=
  Relation.ReflTransGen.refl

/-- The Bruhat order is transitive: `u ≤ v` and `v ≤ w` give `u ≤ w`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem bruhatLE_trans {u v w : W} (huv : cs.BruhatLE u v) (hvw : cs.BruhatLE v w) :
    cs.BruhatLE u w :=
  Relation.ReflTransGen.trans huv hvw

/-- The Bruhat order is antisymmetric: `u ≤ w` and `w ≤ u` give `u = w`, since the length grows
strictly along every step of a chain.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem bruhatLE_antisymm {u w : W} (huw : cs.BruhatLE u w) (hwu : cs.BruhatLE w u) : u = w := by
  have hlen : ∀ {a b : W}, cs.BruhatLE a b → cs.length a ≤ cs.length b := fun hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | tail _ hbc ih =>
      obtain ⟨_, _, _, hlt⟩ := hbc
      exact ih.trans hlt.le
  rcases Relation.ReflTransGen.cases_tail huw with h | ⟨c, hc, t, -, -, hlt⟩
  · exact h.symm
  · have h1 := hlen hc
    have h2 := hlen hwu
    omega

end CoxeterSystem
