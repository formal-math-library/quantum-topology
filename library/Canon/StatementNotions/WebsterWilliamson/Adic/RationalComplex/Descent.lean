import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteSections
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex

/-!
# Galois descent for Weil sheaves

Let `F` be an algebraic closure of a finite field `k`. By Galois descent, a sheaf on a quotient stack
over `k` is a sheaf on its extension of scalars to `F` with a continuous action of the Galois group.
The Frobenius automorphism generates the Galois group, so such a sheaf is a Weil sheaf. The action
is continuous, if every section over the extension of scalars of a scheme over `k` is fixed by a
power of the Frobenius automorphism.

## Main definitions

* `Supplements.WebsterWilliamson.sectionFrobenius V m p`: the action of the Frobenius automorphism
  on the sections of a Weil sheaf over the extension of scalars of a scheme `p` over `k`.
* `Supplements.WebsterWilliamson.IsOverBase V`: the Weil sheaf `V` comes from a sheaf over `k`.

## Main result

* `Supplements.WebsterWilliamson.constructibleComplex_le`: the cohomology sheaves of constructible
  complexes of Weil sheaves come from sheaves over `k`.
-/

open CategoryTheory Opposite TensorProduct WebsterWilliamson Adic FurtherNotions.WebsterWilliamson
open QuotientStack (LisseEtale)

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k}

section

variable (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

/-- The extension of scalars to `F` of a scheme over a quotient stack over `k`. -/
def extendScalars (p : LisseEtale S k) : LisseEtale S F :=
  have : Algebra.FiniteType k p.ring := by
    rw [← RingHom.finiteType_algebraMap, ← Algebra.toRingHom_ofId,
      Subsingleton.elim (Algebra.ofId k p.ring) p.structureMap]
    exact p.finiteType
  p.isSmooth.scheme F

/-- The Frobenius automorphism of `F` gives an isomorphism between the extension of scalars of a
scheme over `k` and its conjugate. -/
def conjExtendScalars (p : LisseEtale S k) :
    (LisseEtale.conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm).obj (extendScalars F p) ≅
      extendScalars F p :=
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k F
  have h (τ : F ≃ₐ[k] F) : QuotientStack.mapGroup (leftMap k F p.ring τ)
      (1 : S.Group (F ⊗[k] p.ring)) * 1 = 1 := (mul_one _).trans (map_one _)
  { hom := .mk (p := (LisseEtale.conj σ.symm).obj (extendScalars F p))
      (leftMap k F p.ring σ.symm) rfl 1 (mapPoint_leftMap F p.point σ.symm)
    inv := .mk (q := (LisseEtale.conj σ.symm).obj (extendScalars F p)) (leftMap k F p.ring σ)
      (AlgHom.ext fun c ↦ congrArg (· ⊗ₜ 1) (σ.apply_symm_apply c)) 1
        (mapPoint_leftMap F p.point σ)
    hom_inv_id := LisseEtale.Hom.ext (leftMap_comp F σ.symm σ σ.symm_apply_apply) (h σ.symm)
    inv_hom_id := LisseEtale.Hom.ext (leftMap_comp F σ σ.symm σ.apply_symm_apply) (h σ) }

end

section

variable {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
  (V : WeilSystem S F R) (m : ℕ) (p : LisseEtale S k)

/-- The action of the Frobenius automorphism on the sections of a Weil sheaf over the extension of
scalars of a scheme over `k`. -/
def sectionFrobenius : (V.obj.a.obj (op m)).obj.obj (op (extendScalars F p)) ⟶
    (V.obj.a.obj (op m)).obj.obj (op (extendScalars F p)) :=
  (V.obj.a.obj (op m)).obj.map (conjExtendScalars F p).hom.op ≫ (V.obj.str.app (op m)).hom.app _

theorem injective_sectionFrobenius : Function.Injective (sectionFrobenius V m p) := by
  have : IsIso V.obj.str := V.property
  have : IsIso ((V.obj.str.app (op m)).hom.app (op (extendScalars F p))) := inferInstanceAs
    (IsIso ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).map (V.obj.str.app (op m))))
  have : IsIso (sectionFrobenius V m p) := IsIso.comp_isIso' inferInstance this
  exact (ConcreteCategory.bijective_of_isIso _).1

end

variable {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- A system of Weil sheaves comes from a system of sheaves over `k`, if the Galois group acts
continuously: every section over the extension of scalars of a scheme over `k` is fixed by a power
of the Frobenius automorphism. -/
def IsOverBase : ObjectProperty (ModuleSystem S F E) := fun V ↦
  ∀ (m : ℕ) (p : LisseEtale S k) (s : (V.obj.obj.a.obj (op m)).obj.obj (op (extendScalars F p))),
    ∃ n > 0, (sectionFrobenius V.obj m p)^[n] s = s

/-- The cohomology sheaves of a constructible complex of Weil sheaves come from sheaves over `k`, as
they have finitely many sections. -/
theorem constructibleComplex_le [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] :
    constructibleComplex S F E ≤ cohomologyProperty IsOverBase := fun K hK j m p ↦
  have : Finite ((((DerivedCategory.Plus.homologyFunctor _ j).obj K).obj.obj.a.obj (op m)).obj.obj
      (op (extendScalars F p))) :=
    finite_obj (((ModuleSystem.triangEnvelope_eq.le _ hK).1 j m).1 (extendScalars F p))
  (injective_sectionFrobenius _ m p).mem_periodicPts

end Supplements.WebsterWilliamson
