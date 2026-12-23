import Canon.Published3.CharacterVariety.SurfaceRepresentation
import Canon.AlgebraicGeometry.CharacterVariety.Betti
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the representations of a surface group as tuples

The homomorphism of a tuple takes the entries of the tuple as its values at the standard generators,
and this is compatible with homomorphisms of `G`. For the sphere there is one tuple, for the torus
the tuples are the commuting pairs. Two transpositions of three letters do not commute, so they are
not the values of a homomorphism for the torus; taken twice, the second time in the other order,
they give a homomorphism for the surface of genus two whose image is not abelian. For an algebraic
group the bijection is the isomorphism between the two forms of the representation variety in the
library.
-/

namespace Published3.SurfaceRepresentation.Sanity

open CategoryTheory AlgebraicGeometry

open scoped commutatorElement

/-- Value. The homomorphism of a tuple has the entry `Aᵢ` as its value at the generator `aᵢ` and the
entry `Bᵢ` as its value at `bᵢ`. -/
theorem apply_generators {g : ℕ} {G : Type*} [Group G] (i : Fin g) (x) :
    surfaceRepresentationEquiv g G x (PresentedGroup.of (.inl i)) = (x.1 i).1 ∧
      surfaceRepresentationEquiv g G x (PresentedGroup.of (.inr i)) = (x.1 i).2 := by
  rw [← congrFun (congrArg Subtype.val ((surfaceRepresentationEquiv g G).symm_apply_apply x)) i]
  exact ⟨rfl, rfl⟩

/-- Property. Composition with a homomorphism `f : G → H` applies `f` to the entries of the
tuple. -/
theorem comp_eq {g : ℕ} {G H : Type*} [Group G] [Group H] (f : G →* H) (ρ : SurfaceGroup g →* G)
    (i : Fin g) :
    ((surfaceRepresentationEquiv g H).symm (f.comp ρ)).1 i =
      Prod.map f f (((surfaceRepresentationEquiv g G).symm ρ).1 i) :=
  rfl

/-- Degenerate case. For the sphere the only tuple is the empty one, and it gives the trivial
homomorphism. -/
theorem sphere {G : Type*} [Group G] (x) : surfaceRepresentationEquiv 0 G x = 1 :=
  (surfaceRepresentationEquiv 0 G).symm.injective <| Subtype.ext <| Subsingleton.elim _ _

/-- Example. For the torus every pair of commuting elements `A`, `B` gives exactly one homomorphism
with the values `A` and `B` at the two generators. -/
theorem torus {G : Type*} [Group G] {A B : G} (h : Commute A B) :
    ∃! ρ : SurfaceGroup 1 →* G,
      ρ (PresentedGroup.of (.inl 0)) = A ∧ ρ (PresentedGroup.of (.inr 0)) = B := by
  refine ⟨surfaceRepresentationEquiv 1 G ⟨fun _ => (A, B), ?_⟩, apply_generators 0 _, ?_⟩
  · simpa using commutatorElement_eq_one_iff_commute.2 h
  · rintro ρ ⟨rfl, rfl⟩
    rw [← Equiv.symm_apply_eq]
    exact Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)

/-- Non-example. Two transpositions of three letters that do not commute are not the values of a
homomorphism at the generators of the fundamental group of the torus. -/
theorem not_torus :
    ¬ ∃ ρ : SurfaceGroup 1 →* Equiv.Perm (Fin 3),
      ρ (PresentedGroup.of (.inl 0)) = .swap 0 1 ∧ ρ (PresentedGroup.of (.inr 0)) = .swap 1 2 := by
  rintro ⟨ρ, ha, hb⟩
  have h := ((surfaceRepresentationEquiv 1 _).symm ρ).2
  have hab : ((surfaceRepresentationEquiv 1 _).symm ρ).1 0 = (.swap 0 1, .swap 1 2) :=
    Prod.ext ha hb
  rw [List.ofFn_succ, List.ofFn_zero, hab] at h
  revert h
  decide

/-- Example. The transpositions `s = (0 1)` and `t = (1 2)` give the homomorphism with the values
`s`, `t`, `t`, `s` for the surface of genus two; its image is not abelian. -/
theorem genus_two : ∃ ρ : SurfaceGroup 2 →* Equiv.Perm (Fin 3),
    (∀ i, ((surfaceRepresentationEquiv 2 _).symm ρ).1 i
      = ![(.swap 0 1, .swap 1 2), (.swap 1 2, .swap 0 1)] i) ∧ ∃ γ δ, ¬ Commute (ρ γ) (ρ δ) := by
  refine ⟨surfaceRepresentationEquiv 2 _
    ⟨![(.swap 0 1, .swap 1 2), (.swap 1 2, .swap 0 1)], by decide⟩, fun i => ?_,
    PresentedGroup.of (.inl 0), PresentedGroup.of (.inr 0), ?_⟩
  · rw [Equiv.symm_apply_apply]
  · rw [(apply_generators 0 _).1, (apply_generators 0 _).2]
    simp only [Commute, SemiconjBy]
    decide

/-- Property. For a group functor `G` the bijections for the groups `G(A)` are an isomorphism from
the variety of the tuples to the variety of the representations of the surface group. -/
theorem exists_iso {k : CommRingCat.{0}} (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) (g : ℕ) :
    ∃ e : Space.surfaceRepresentations G g ≅ Space.representations (SurfaceGroup g) G,
      ∀ A x, e.hom.app A x = surfaceRepresentationEquiv g (G.obj A) x :=
  ⟨NatIso.ofComponents (fun A => (surfaceRepresentationEquiv g (G.obj A)).toIso) fun {_ B} f =>
      ConcreteCategory.hom_ext _ _ fun x =>
        (surfaceRepresentationEquiv g (G.obj B)).eq_symm_apply.1 <| Subtype.ext <|
          funext fun i => Prod.ext (congrArg (G.map f) (apply_generators i x).1.symm)
            (congrArg (G.map f) (apply_generators i x).2.symm),
    fun _ _ => rfl⟩

end Published3.SurfaceRepresentation.Sanity
