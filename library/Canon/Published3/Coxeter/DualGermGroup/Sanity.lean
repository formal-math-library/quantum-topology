import Canon.GarsideBaxter.DualArtin.Sanity
import Canon.Published3.Coxeter.DualArtin.Sanity
import Canon.Published3.Coxeter.DualGermGroup
import Canon.Published3.Garside.GermGroup.Sanity

/-!
# Tests for the group of the dual germ

* Values: an element of the interval goes to its simple element, and the generators of the dual
  Artin group come from the reflections.
* It is the only homomorphism with these values, and it is compatible with the maps to the Coxeter
  group.
* The infinite dihedral group: the group of the dual germ of `r 1` is free on two reflections.
-/

namespace Published3.DualGermGroupSanity

open Published3.Coxeter Published3.Germ GarsideBaxter GarsideBaxter.CoxeterIntervalSanity
  DihedralGroup

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w : W}

/-- Value. An element of the interval goes to the simple element over it. -/
theorem dualGermGroupEquiv_of (u : reflectionInterval cs w) :
    dualGermGroupEquiv cs w (EnvelopingGroup.of (dualGerm cs w) u) = DualArtin.simple u :=
  EnvelopingGroup.lift_of (G := dualGerm cs w) _ simple_mul_simple u

/-- Value. The generator of a reflection comes from this reflection. -/
theorem dualGermGroupEquiv_symm_of (t : IntervalReflection cs w) :
    (dualGermGroupEquiv cs w).symm (DualArtinGroup.of cs w t) =
      EnvelopingGroup.of (dualGerm cs w) ⟨t, t.2.2⟩ := by
  rw [MulEquiv.symm_apply_eq, dualGermGroupEquiv_of, simple_reflection]

/-- Property. The isomorphism is the only homomorphism that sends each reflection of the interval to
its generator. -/
theorem eq_dualGermGroupEquiv (φ : (dualGerm cs w).EnvelopingGroup →* DualArtinGroup cs w)
    (hφ : ∀ t : IntervalReflection cs w,
      φ (EnvelopingGroup.of (dualGerm cs w) ⟨t, t.2.2⟩) = DualArtinGroup.of cs w t) :
    φ = dualGermGroupEquiv cs w := by
  have h : φ.comp (dualGermGroupEquiv cs w).symm.toMonoidHom = MonoidHom.id _ :=
    DualArtinSanity.hom_eq cs fun t => by
      simpa [dualGermGroupEquiv_symm_of] using hφ t
  ext x
  simpa using DFunLike.congr_fun h (dualGermGroupEquiv cs w x)

/-- Property. Both groups map to the Coxeter group, and the isomorphism respects these maps. -/
theorem projection_dualGermGroupEquiv (u : reflectionInterval cs w) :
    DualArtin.projection cs w (dualGermGroupEquiv cs w (EnvelopingGroup.of (dualGerm cs w) u)) =
      u := by
  rw [dualGermGroupEquiv_of, Published3.DualArtinSanity.projection_simple]

/-- Example. For the Coxeter element `r 1` of the infinite dihedral group the group of the dual germ
is free on the two simple reflections. -/
theorem exists_freeGroup_equiv : ∃ φ : FreeGroup (Fin 2) ≃*
    (dualGerm infiniteDihedral (r (1 : ZMod 0))).EnvelopingGroup, ∀ j : Fin 2,
      φ (FreeGroup.of j) = EnvelopingGroup.of (dualGerm infiniteDihedral (r (1 : ZMod 0)))
        ⟨sr ((j : ℕ) : ZMod 0), (mem_interval_infiniteDihedral _).2 (.inr (.inr ⟨_, rfl⟩))⟩ := by
  obtain ⟨φ, hφ⟩ := DualArtinSanity.freeGroup_equiv
  refine ⟨φ.trans (dualGermGroupEquiv _ _).symm, fun j => ?_⟩
  rw [MulEquiv.trans_apply, hφ, dualGermGroupEquiv_symm_of]
  rfl

end Published3.DualGermGroupSanity
