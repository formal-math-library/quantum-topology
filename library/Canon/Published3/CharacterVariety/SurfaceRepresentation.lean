import Canon.AlgebraicGeometry.CharacterVariety.Basic

/-!
# Representations of a surface group as tuples

The fundamental group of the closed oriented surface of genus `g` has generators
`A₁, B₁, …, A_g, B_g` with the one relation `⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = 1`. So its homomorphisms to a
group `G` are the tuples of `2 g` elements of `G` that satisfy this relation.

## Main definition

* `Published3.surfaceRepresentationEquiv g G`: the bijection from these tuples to the homomorphisms.
-/

open scoped commutatorElement

namespace Published3

/-- The tuples `(A₁, B₁, …, A_g, B_g)` of elements of the group `G` with
`⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = 1`, where `⁅A, B⁆ = A B A⁻¹ B⁻¹`, **are the homomorphisms to `G` from the
fundamental group** of the closed oriented surface of genus `g`: a tuple corresponds to the
homomorphism with these values at the standard generators.

See more: goldman-symplectic-nature p.4 -/
def surfaceRepresentationEquiv (g : ℕ) (G : Type*) [Group G] :
    {x : Fin g → G × G // (List.ofFn fun i => ⁅(x i).1, (x i).2⁆).prod = 1} ≃
      (SurfaceGroup g →* G) where
  toFun x := PresentedGroup.toGroup (f := Sum.elim (fun i => (x.1 i).1) fun i => (x.1 i).2) <| by
    rintro _ rfl
    simpa only [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr] using x.2
  invFun ρ := ⟨fun i => (ρ (PresentedGroup.of (.inl i)), ρ (PresentedGroup.of (.inr i))), by
    have h := map_list_prod (ρ.comp (PresentedGroup.mk {SurfaceGroup.relator g})) <|
      List.ofFn fun i => ⁅(.of (.inl i) : FreeGroup (Fin g ⊕ Fin g)), .of (.inr i)⁆
    simp only [List.map_ofFn, Function.comp_def, map_commutatorElement] at h
    exact h.symm.trans ((congrArg ρ (PresentedGroup.one_of_mem rfl)).trans (map_one ρ))⟩
  left_inv x := Subtype.ext <| funext fun i => by
    simp only [PresentedGroup.toGroup.of, Sum.elim_inl, Sum.elim_inr]
  right_inv ρ := PresentedGroup.ext fun
    | .inl i => by simp only [PresentedGroup.toGroup.of, Sum.elim_inl]
    | .inr i => by simp only [PresentedGroup.toGroup.of, Sum.elim_inr]

end Published3
