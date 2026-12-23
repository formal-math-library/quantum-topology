import Canon.TensorCat.Unitary.Uniqueness.Statements
import Canon.Lemmas.TensorCat.Unitarise.MonoidalEquivalence

/-!
# Proofs of Reutter's uniqueness theorems for unitary fusion categories

A linear equivalence is conjugate to a dagger functor, and the endomorphisms that measure the
failure of its tensor isomorphisms to be unitary form a positive 2-cocycle. The logarithm of
this cocycle is an additive 2-cocycle of the identity functor, so it is a coboundary, and
conjugating by the exponential of a primitive makes the equivalence unitary. The files with
these steps are under `Canon/Lemmas/TensorCat/Unitarise`.
-/

universe v₀ u₀ v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [IsFusion ℂ D] [DaggerCategory D] [IsCStarFusion D]

/-- A linear monoidal equivalence between two unitary fusion categories can be replaced, up to a
monoidal isomorphism of functors, by a unitary one.

Route: Proposition prop:replacefunctor (a linear functor is isomorphic to a *-functor) is
`exists_isDaggerFunctor_conjFunctor`; Propositions prop:naturaltrafopolar and prop:trick (square
roots of positive morphisms) are replaced by `exists_isIso_eq_comp_dagger_of_forall_simple` and
the spectral calculus of `exists_positive_primitive_of_twoCocycle`. Departure from Theorem
thm:functorstep1 and Proposition prop:functorstep2: instead of polar decomposing the tensor
isomorphisms and citing the finiteness of the group of auto-equivalences (ENO Thm 4.15), the
positive cocycle is shown to be a coboundary by taking its logarithm and averaging
(`exists_positive_primitive_of_twoCocycle`, over `Ocneanu.exists_natEnd_of_twoCocycle`).
-/
theorem exists_monoidalIso_isUnitaryMonoidalEquivalence_proved (F : C ⥤ D) [F.Monoidal]
    [F.Additive] [F.Linear ℂ] [F.IsEquivalence] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (η : F ≅ G),
      IsUnitaryMonoidalEquivalence G ∧ NatTrans.IsMonoidal η.hom := by
  obtain ⟨G, hGm, hGe, hGa, hGl, i, hi, hG⟩ :=
    exists_iso_isUnitaryMonoidalFunctor_of_isEquivalence F
  exact ⟨G, hGm, i, isUnitaryMonoidalEquivalence_of_isEquivalence G hG, hi⟩

/-- Two unitary fusion categories whose underlying fusion categories are tensor equivalent to one
fusion category are related by a unitary monoidal equivalence.

Route: Theorem thm:functor (`exists_iso_isUnitaryMonoidalFunctor_of_isEquivalence`), applied to the
composite of the inverse of one equivalence with the other
(`exists_isUnitaryMonoidalFunctor_of_equivalence_of_equivalence`). Of the results beneath that
theorem, Proposition prop:replacefunctor is `exists_isDaggerFunctor_conjFunctor`. Departure: as in
the proof of that theorem, the polar decomposition of Theorem thm:functorstep1 and the finiteness of
the group of auto-equivalences (ENO Thm 4.15) in Proposition prop:functorstep2 are replaced by the
averaging argument for positive cocycles (`exists_positive_primitive_of_twoCocycle`).
-/
theorem exists_isUnitaryMonoidalEquivalence_of_isTensorEquivalent_proved {E : Type u₀}
    [Category.{v₀} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E] [IsFusion ℂ E]
    (h₁ : IsTensorEquivalent ℂ E C) (h₂ : IsTensorEquivalent ℂ E D) :
    ∃ (G : C ⥤ D) (_ : G.Monoidal), IsUnitaryMonoidalEquivalence G := by
  obtain ⟨F₁, hm₁, ⟨ha₁, hl₁, -, -, -⟩, he₁⟩ := h₁
  obtain ⟨F₂, hm₂, ⟨ha₂, hl₂, -, -, -⟩, he₂⟩ := h₂
  obtain ⟨G, hGm, hGe, hGa, hGl, hG⟩ :=
    exists_isUnitaryMonoidalFunctor_of_equivalence_of_equivalence (C := C) (D := D) F₁ F₂
  exact ⟨G, hGm, isUnitaryMonoidalEquivalence_of_isEquivalence G hG⟩

/-- The braided form: a linear braided equivalence between two unitary braided fusion categories
can be replaced, up to a monoidal isomorphism of functors, by one whose structure is unitary.

Route: Propositions prop:replacefunctor (`exists_isDaggerFunctor_conjFunctor`) and
prop:functorstep2 and the polar decomposition of Theorem thm:functorstep1, which the source uses one
after the other, are together `exists_isUnitaryMonoidalFunctor_conjFunctor_conjFunctor`. Departures:
the finiteness of the group of auto-equivalences (ENO Thm 4.15) in prop:functorstep2 is replaced by
the averaging argument for positive cocycles (`exists_positive_primitive_of_twoCocycle`); the
unitary functor is the given one conjugated by automorphisms of its values, so it is braided by
transport (`conjFunctorBraided`), and Proposition prop:trick is not needed.
-/
theorem exists_monoidalIso_isUnitaryBraidedEquivalence_proved [BraidedCategory C]
    [BraidedCategory D] [IsUnitaryBraidedFusion C] [IsUnitaryBraidedFusion D] (F : C ⥤ D)
    [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence] :
    ∃ (G : C ⥤ D) (_ : G.Braided) (η : F ≅ G),
      IsUnitaryMonoidalEquivalence G ∧ NatTrans.IsMonoidal η.hom := by
  obtain ⟨G, hGb, hGe, hGa, hGl, i, hi, hG⟩ :=
    exists_braided_iso_isUnitaryMonoidalFunctor_of_isEquivalence F
  exact ⟨G, hGb, i, isUnitaryMonoidalEquivalence_of_isEquivalence G hG, hi⟩

end TensorCat
