import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.Spanning
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.FingerSpanning
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.GradingShift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Monoidal
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.PantsAssociativity
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.PantsUnit
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Snake
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SnakeZero
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SphereSpanning
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.UnionValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.UnitLeft
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.UnitSphereCut

/-!
# The graded theory is a monoidal functor

Pants are associative, a ball in their right hole does nothing, grading spheres span the states of
simply connected surfaces, a shift above a grading sphere multiplies the states by the power of
`q` of its degree, and the values split across spheres of a pair. The snake of spheres of opposite
degrees closed by pants and the cap is a multiple of the identity: in degree zero this follows from
the unit, otherwise from a drawing. So the graded spaces are a monoidal functor.

## Main results

* `Canon.IsStatePairing.exists_isMonoidalFunctor_of_not_dvd`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

/-- For `r` not divisible by `4` the graded spaces of a pairing by the values are a monoidal
functor. -/
theorem IsStatePairing.exists_isMonoidalFunctor_of_not_dvd (hr : ¬ 4 ∣ r)
    (hP : IsStatePairing P) :
    ∃ (Pt : ∀ S T : DecoratedSurface r, gradedStateSpace P S ⊗[ℂ] gradedStateSpace P T →ₗ[ℂ]
        gradedStateSpace P (S.disjointUnion T))
      (u : ℂ →ₗ[ℂ] gradedStateSpace P (empty r)),
      (∀ S T, IsPantsProduct P S T (Pt S T)) ∧ IsUnitMap P u ∧
        ∃ _ : ∀ S : DecoratedSurface r, Module.Finite ℂ (gradedStateSpace P S),
        IsMonoidalFunctor (V := gradedStateSpace P) (gradedMultidegreePart P)
          (fun _ _ M F ↦ IsGradedStateSpaceMap P M F) Pt u := by
  have hI := ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic (r := r) hr
  have hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U), ∃ K, IsComposite M N K := exists_isComposite
  have hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) K K',
      IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K' :=
    fun _ _ _ _ h h' ↦ h.isDiffeomorphic h'
  have hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S)
      (N : DecoratedCobordism S T) (L : DecoratedCobordism T U) MN NL K K',
      IsComposite M N MN → IsComposite MN L K → IsComposite N L NL → IsComposite M NL K' →
        K.IsDiffeomorphic K' :=
    fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄
  have hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
      IsComposite S.identityCylinder M M := isComposite_identityCylinder_left
  have hZ := existsUnique_isZValue_of_not_dvd hr
  obtain ⟨Bu, hBu⟩ : ∃ B : DecoratedCobordism (empty r) (gradingSphere r 0), B.IsUnitBall := by
    rw [← neg_zero]
    exact exists_isUnitBall r
  have hPA := fun {k l p kl lp n : ℤ} {B : DecoratedSurface r} {Q₁ Q₂ Q₁' Q₂' R R'} ↦
    hP.vector_eq_of_pants_assoc hr (k := k) (l := l) (p := p) (kl := kl) (lp := lp) (n := n)
      (B := B) (Q₁ := Q₁) (Q₂ := Q₂) (Q₁' := Q₁') (Q₂' := Q₂') (R := R) (R' := R')
  have hPuR := fun {k l : ℤ} {B : DecoratedSurface r} {Bu Q R} ↦
    hP.vector_eq_of_pants_unit hr (k := k) (l := l) (B := B) (Bu := Bu) (Q := Q) (R := R)
  have hS := hP.vector_degreeShift_gradingSphere_eq_smul hr
  obtain ⟨Bd, hcutBd⟩ := hP.exists_test_cut_gradingSphere_zero hr
  have hcut₀ := IsStatePairing.exists_cut_cap hC hU hA hP hZ hI hr hBu (hcutBd hBu)
  have hsnake : ∀ {l : ℤ} {Q : DecoratedCobordism
      ((gradingSphere r l).disjointUnion (gradingSphere r (-l))) (gradingSphere r 0)},
      Q.IsPants l (-l) → ∃ (E : DecoratedCobordism (empty r)
          ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (a : ℂ), a ≠ 0 ∧
        ∀ {R S}, IsComposite Q (DoubledBall.cap r) R →
          IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
              (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)
            ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
              (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
                (gradingSphere r l)).symm) S →
          ActsAs P a S ((gradingSphere r l).identityCylinder.relabel
            (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l))) :=
    fun {l} {Q} hQ₁ ↦ by
    by_cases hl : l = 0
    · subst hl
      exact IsStatePairing.exists_snake_zero hC hU hA hL hP hZ hPuR hBu hcut₀ hQ₁
    · exact hP.exists_snake hr hl hQ₁
  refine hP.exists_isMonoidalFunctor hr hPA
    (fun hBk hQ hR _ _ hX ↦ IsStatePairing.vector_eq_unit_left hC hU hA hL hP hZ
      (exists_isPants_degrees r) hPA hPuR hBu hcut₀ hsnake hBk hQ hR hX)
    hPuR
    (fun hQ _ hf ↦ IsStatePairing.injective_merge_of_snake hC hU hA hL hP hZ
      (exists_isPants_degrees r) hPA hPuR hBu hcut₀ hsnake hQ hf)
    (fun n hn ↦ IsStatePairing.subsingleton_gradingSphere hU hP hZ hS hn)
    ?_ hS
    (IsStatePairing.exists_test_disjointUnion hC hU hA hP hZ hI)
    (IsStatePairing.exists_isSpanningFamily_gradingSphere hP hZ hC hU hA
      (hP.exists_isNonIntegralConnected_isSpanningStateFamily hr)
      (fun T hT hs ↦ hT.exists_compression_of_not_dvd hr hP hs)
      fun _ hT hs ↦ hT.exists_isSpanningStateFamily_gradingSphere hr hP hs)
  rw [neg_zero]
  intro B hB
  exact IsStatePairing.span_vector_eq_top_of_cut hC hU hA hP hZ hI (hcutBd hB)

end Canon

end
