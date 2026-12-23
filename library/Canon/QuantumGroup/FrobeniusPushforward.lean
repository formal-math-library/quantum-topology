/-
The functor of invariants of the small quantum group.
-/
import Canon.QuantumGroup.ClassicalRep
import Canon.QuantumGroup.SmallInvariants
import Canon.QuantumGroup.FrobeniusRoot
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants

/-!
# The invariants of the small quantum group as a functor

The vectors of an object of `Rep_q(G)` on which the small quantum group acts by its counit form a
representation of `G`; this is the functor `QuantumGroup.ReductiveDatum.frobeniusPushforward`.
-/

open CategoryTheory

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

namespace ReductiveDatum

variable (hq : G.IsFrobeniusOrder q)

/-- The invariants of the small quantum group in an object of `Rep_q(G)`, as an object of
`Rep(G)`. -/
def frobeniusPushforwardRep (W : LocallyFiniteLusztigRep G ℂ q) : ClassicalRep G ℂ where
  V := W.obj.smallInvariants
  ρ := LusztigRep.invariantsAction hq W.property
  locallyFinite := LusztigRep.exists_finite_invariantsAction hq W.property
  iSup_weightSpace := LusztigRep.iSup_weightSpace_invariantsAction hq W.property

/-- A morphism of `Rep_q(G)` carries invariants to invariants. -/
theorem apply_mem_smallInvariants {W W' : LocallyFiniteLusztigRep G ℂ q} (g : W ⟶ W')
    {w : W.obj.V} (hw : w ∈ W.obj.smallInvariants) : g.hom.1 w ∈ W'.obj.smallInvariants :=
  fun a ha => by
    have h := LinearMap.congr_fun (g.hom.2.1 a) w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hw a ha, map_smul] at h
    exact h.symm

/-- The restriction of a morphism to the invariants commutes with `U(𝔤)`. -/
theorem isRepHom_restrict {W W' : LocallyFiniteLusztigRep G ℂ q} (g : W ⟶ W') :
    Hopf.IsRepHom (frobeniusPushforwardRep hq W).ρ (frobeniusPushforwardRep hq W').ρ
      (g.hom.1.restrict fun _ hw => apply_mem_smallInvariants g hw) :=
  envelopingAlgebra.isRepHom_of_generators (ρ := LusztigRep.invariantsAction hq W.property)
    (σ := LusztigRep.invariantsAction hq W'.property)
    (g.hom.1.restrict fun _ hw => apply_mem_smallInvariants g hw)
    (fun μ => LinearMap.congr_fun
      (f := (g.hom.1.restrict fun _ hw => apply_mem_smallInvariants g hw) ∘ₗ
        LusztigRep.invariantsAction hq W.property (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)))
      (g := LusztigRep.invariantsAction hq W'.property
          (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)) ∘ₗ
        (g.hom.1.restrict fun _ hw => apply_mem_smallInvariants g hw))
      (W.obj.smallInvariants_linearMap_ext fun x v hv hx => Subtype.ext (by
        simp only [LinearMap.comp_apply, LusztigRep.invariantsAction_h,
          LinearMap.coe_restrict_apply]
        rw [W.obj.invH_apply_of_mem μ ⟨v, hv⟩ hx, map_smul,
          W'.obj.invH_apply_of_mem μ _ (g.hom.2.2 x v hx)]
        rfl)))
    (fun i v => Subtype.ext (by
      rw [LusztigRep.invariantsAction_e, LusztigRep.invariantsAction_e]
      exact LinearMap.congr_fun (g.hom.2.1 _) v.1))
    (fun i v => Subtype.ext (by
      rw [LusztigRep.invariantsAction_f, LusztigRep.invariantsAction_f]
      exact LinearMap.congr_fun (g.hom.2.1 _) v.1))

/-- **The functor of invariants** `Fr_* : Rep_q(G) → Rep(G)`: the vectors of a module on which
the small quantum group `u_q` acts by its counit, with `e_i`, `f_i` acting as `E_i^(ℓ)`,
`F_i^(ℓ)` and degree `ℓ y` becoming weight `y`; the maps are restricted.

See more: ganev-jordan-safronov p.7
Convention: the functor `Fr_*` of the passage, without its monoidal structure; the invariants are a `G`-module by the action that makes the inclusion intertwine `U_q^L` with `U(𝔤)` along `Fr`. -/
def frobeniusPushforward : LocallyFiniteLusztigRep G ℂ q ⥤ ClassicalRep G ℂ where
  obj := frobeniusPushforwardRep hq
  map g := ⟨_, isRepHom_restrict hq g⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end ReductiveDatum

end QuantumGroup

end
