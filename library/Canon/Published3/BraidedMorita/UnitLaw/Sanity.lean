import Canon.BraidedDualizability.CentralAdjunction.Sanity
import Canon.Published3.BraidedMorita.UnitLaw

/-!
# Tests for the unit laws of the composition of central algebras

A unit constraint presents the composite with an identity by an action: `a ⊠ c` is `F (a ⊠ 𝟙) ⊗ c`,
and `c ⊠ b` is `c ⊗ F (𝟙 ⊠ b)`. Every central algebra has a right unit constraint. Regular algebras,
and algebras of families of vector spaces along an injective map, have a left one. For the
representations of the group of signs, the constraint of the regular algebra stops being one when
its identification of central functors is changed by the action of `-1`.
-/

namespace Published3.CentralAlgebra

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas BraidedDualizability

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C : CentralAlg A B}

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

/-- In a left unit constraint `a ⊠ c` is the action `F (a ⊠ 𝟙) ⊗ c`. -/
theorem IsLeftUnitor.nonempty_iso {l : CentralAlg.Composite (CentralAlg.regular A) C C}
    (h : IsLeftUnitor l) (a : A.carrier) (c : C.carrier) :
    Nonempty ((l.balanced.functor.obj a).obj c ≅ (C.left.obj a).1 ⊗ c) := by
  obtain ⟨ψ, -⟩ := h
  let e : a ≅ 𝟙_ A.carrier ⊗ 𝟙_ A.carrier ⊗ a := (λ_ a).symm ≪≫ (λ_ _).symm
  exact ⟨(l.balanced.functor.mapIso e).app c ≪≫ l.balanced.balancing (𝟙_ A.carrier) a c ≪≫
    ψ (a ⊙ₗ c)⟩

/-- In a right unit constraint `c ⊠ b` is the action `c ⊗ F (𝟙 ⊠ b)`. -/
theorem IsRightUnitor.nonempty_iso {r : CentralAlg.Composite C (CentralAlg.regular B) C}
    (h : IsRightUnitor r) (c : C.carrier) (b : B.carrier) :
    Nonempty ((r.balanced.functor.obj c).obj b ≅ c ⊗ (C.right.obj b).1) := by
  obtain ⟨ψ, -⟩ := h
  let e : b ≅ (b ⊗ 𝟙_ B.carrier) ⊗ 𝟙_ B.carrier := (ρ_ b).symm ≪≫ (ρ_ _).symm
  exact ⟨(r.balanced.functor.obj c).mapIso e ≪≫ (r.balanced.balancing c b (𝟙_ B.carrier)).symm ≪≫
    ψ (c ⊙ᵣ b)⟩

/-- Every central algebra has a right unit constraint. -/
theorem exists_isRightUnitor (C : CentralAlg A B) :
    ∃ r : CentralAlg.Composite C (CentralAlg.regular B) C, IsRightUnitor r :=
  ⟨_, isRightUnitComposite_rightUnit C⟩

/-- The regular central algebra has a left unit constraint. -/
theorem exists_isLeftUnitor_regular (A : BrTensCat k) :
    ∃ l : CentralAlg.Composite (CentralAlg.regular A) (CentralAlg.regular A)
      (CentralAlg.regular A), IsLeftUnitor l :=
  ⟨_, isLeftUnitComposite_rightUnit_regular A⟩

/-- The algebra of the families of vector spaces indexed by `P`, along maps from `P` to two other
sets of which the first is injective, has a left unit constraint. -/
theorem exists_isLeftUnitor_families {P S T : Type u} (f : P → S) (g : P → T)
    (hf : Function.Injective f) :
    ∃ l : CentralAlg.Composite (CentralAlg.regular (FamilyDual.famBr k S))
      (FamilyDual.famAlg f g) (FamilyDual.famAlg f g), IsLeftUnitor l :=
  ⟨_, FamilyDual.isLeftUnitComposite_leftUnitComposite f g hf⟩

attribute [local instance] isMonoidal_regular_centralAut

/-- The regular algebra of the representations of the group of signs as its own square, by the
tensor product, with the identification of central functors changed by the action of `-1` on the
first factor. -/
noncomputable abbrev signComposite (k : Type u) [Field k] :
    CentralAlg.Composite (CentralAlg.regular (repBrTensCat k ℤˣ))
      (CentralAlg.regular (repBrTensCat k ℤˣ)) (CentralAlg.regular (repBrTensCat k ℤˣ)) :=
  twistComposite (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
    (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
    ((CentralAlg.regular (repBrTensCat k ℤˣ)).functorAutOfLeft
      (actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ)))

/-- With the identification of central functors changed there is no left unit constraint. -/
theorem not_isLeftUnitor_sign (k : Type u) [Field k] : ¬ IsLeftUnitor (signComposite k) :=
  (not_isLeftUnitComposite_twist k).2

/-- With the identification of central functors changed there is no right unit constraint. -/
theorem not_isRightUnitor_sign (k : Type u) [Field k] : ¬ IsRightUnitor (signComposite k) :=
  (not_isRightUnitComposite_twist k).2

end Published3.CentralAlgebra
