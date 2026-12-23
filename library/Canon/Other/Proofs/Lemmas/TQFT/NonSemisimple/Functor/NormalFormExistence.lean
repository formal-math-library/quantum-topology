import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShiftCalculus
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShiftMiddle
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyCylinderMaps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ComponentSplit
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Spanning
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionShift

/-!
# The normal form of states

Every surface has a finite family of cobordisms out of unions of grading spheres, one sphere for
each component and joined to that component only, that spans the states beside every surface.

Spanning by spheres of the connected surfaces, existence, uniqueness and associativity of
composites, the left unit and existence and uniqueness of the values are hypotheses here.

## Main results

* `Canon.IsStatePairing.exists_normalForm`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r} (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
    IsComposite S.identityCylinder M M)
  (hconn : ∀ S : DecoratedSurface r, S.numComponents = 1 →
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ)
      (G : ∀ j, DecoratedCobordism (gradingSphere r (n j)) S), IsSpanningStateFamily P G)

namespace DecoratedCobordism

include hC hU hA in
/-- Two cobordisms through which a degree passes compose to one through which it passes. -/
theorem IsComposite.degreeCylinder {R S T : DecoratedSurface r} {G : DecoratedCobordism R S}
    {D : DecoratedCobordism S T} {K : DecoratedCobordism R T} (hK : IsComposite G D K) {ψ ϕ' ϕ}
    (hG : IsComposite (R.degreeCylinder ψ) G (G.degreeShift ϕ'))
    (hD : IsComposite (S.degreeCylinder ϕ') D (D.degreeShift ϕ)) :
    IsComposite (R.degreeCylinder ψ) K (K.degreeShift ϕ) := by
  obtain ⟨X, hX⟩ := hC (G.degreeShift ϕ') D
  have h₁ : IsComposite (R.degreeCylinder ψ) K X := hG.assoc hC hA hX hK
  have h₂ : IsComposite G (D.degreeShift ϕ) X :=
    (isComposite_degreeCylinder G ϕ').assoc hC hA hX hD
  exact h₁.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
    (hU _ _ _ _ h₂ (hK.degreeShift ϕ))

end DecoratedCobordism

namespace IsStatePairing

include hP hZ hC hU hA hL hconn in
/-- The normal form with the sources named, by induction on the number of components. -/
private theorem exists_normalForm_aux : ∀ (c : ℕ) (S : DecoratedSurface r), S.numComponents = c →
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → Fin c → ℤ) (R : ι → DecoratedSurface r)
      (G : ∀ j, DecoratedCobordism (R j) S), (∀ j, R j = sphereUnion r (n j)) ∧
        IsSpanningStateFamily P G ∧
        ∀ j (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (ψ : Fin (R j).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
          (∀ (i : Fin (R j).numComponents) (i' : Fin S.numComponents),
            (i : ℕ) = i' → ψ i = ϕ i') →
            IsComposite ((R j).degreeCylinder ψ) (G j) ((G j).degreeShift ϕ)
  | 0, S, h => by
    have : IsEmpty S.surface.carrier := ⟨fun x ↦
      (h ▸ (S.bijective_component.2 (ConnectedComponents.mk x)).choose : Fin 0).elim0⟩
    have : IsEmpty (empty r).surface.carrier := inferInstanceAs (IsEmpty Empty)
    let e : (empty r).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := fun x ↦ isEmptyElim x
        contMDiff_invFun := fun x ↦ isEmptyElim x }
    let L := Relabelling.ofIsEmpty e fun x ↦ isEmptyElim x
    refine ⟨Unit, inferInstance, fun _ i ↦ i.elim0, fun _ ↦ empty r,
      fun _ ↦ (empty r).identityCylinder.relabel L, fun _ ↦ rfl,
      IsSpanningStateFamily.of_relabelling L, fun _ ϕ ψ _ ↦ ?_⟩
    obtain rfl : ψ = 0 := funext fun i : Fin 0 ↦ i.elim0
    obtain rfl : ϕ = 0 := funext fun i ↦ (h ▸ i : Fin 0).elim0
    rw [DecoratedSurface.degreeCylinder, degreeShift_zero, degreeShift_zero]
    exact hL _
  | c + 1, S, h => by
    obtain ⟨S₀, S₁, h₀, h₁, D, hD, hDϕ⟩ := S.exists_componentSplit hC hA c h
    obtain ⟨ι₀, _, n₀, R₀, G₀, hR₀, hG₀, hG₀ϕ⟩ := exists_normalForm_aux c S₀ h₀
    obtain ⟨ι₁, _, n₁, G₁, hG₁⟩ := hconn S₁ h₁
    choose K hK using fun q : ι₀ × ι₁ ↦ hC ((G₀ q.1).disjointSum (G₁ q.2)) D
    refine ⟨ι₀ × ι₁, inferInstance, fun q ↦ Fin.snoc (n₀ q.1) (n₁ q.2),
      fun q ↦ (R₀ q.1).disjointUnion (gradingSphere r (n₁ q.2)), K, fun q ↦ ?_, ?_,
      fun q ϕ ψ hψ ↦ ?_⟩
    · simp [sphereUnion, hR₀]
    · refine hD.comp hP hZ hC hU hA (p := fun _ ↦ ())
        (H := fun q : ι₀ × ι₁ ↦ (G₀ q.1).disjointSum (G₁ q.2)) (fun _ ↦ ?_) hK
      intro B
      rw [eq_top_iff, ← hG₀.disjointSum hP hZ hC hU hA hL hG₁ B]
      refine Submodule.span_mono ?_
      rintro x ⟨q, W, X, h⟩
      exact ⟨⟨q, rfl⟩, W, X, h⟩
    have hR : (R₀ q.1).numComponents = c := by rw [hR₀, numComponents_sphereUnion]
    have hS : S.numComponents = (S₀.disjointUnion S₁).numComponents :=
      h.trans (show c + 1 = S₀.numComponents + S₁.numComponents by omega)
    let φ : Fin (S₀.disjointUnion S₁).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
      ϕ ∘ Fin.cast hS.symm
    let φ₀ := fun i : Fin S₀.numComponents ↦ φ (Fin.castAdd S₁.numComponents i)
    let φ₁ := fun i : Fin S₁.numComponents ↦ φ (Fin.natAdd S₀.numComponents i)
    let ψ₀ := fun i : Fin (R₀ q.1).numComponents ↦ ψ (Fin.castAdd 1 i)
    let ψ₁ := fun i : Fin (gradingSphere r (n₁ q.2)).numComponents ↦
      ψ (Fin.natAdd (R₀ q.1).numComponents i)
    have e₀ : IsComposite ((R₀ q.1).degreeCylinder ψ₀) (G₀ q.1) ((G₀ q.1).degreeShift φ₀) :=
      hG₀ϕ q.1 φ₀ ψ₀ fun _ _ e ↦ hψ _ _ e
    let a := φ₁ ⟨0, by omega⟩
    have ea : φ₁ = fun _ ↦ a := funext fun i ↦ congrArg φ₁ (Fin.ext (by omega))
    have ea' : ψ₁ = fun _ ↦ a := funext fun i ↦ hψ _ _ (by
      show (R₀ q.1).numComponents + (i : ℕ) = S₀.numComponents + 0
      have : (i : ℕ) < 1 := i.2
      omega)
    have e₁ : IsComposite ((gradingSphere r (n₁ q.2)).degreeCylinder ψ₁) (G₁ q.2)
        ((G₁ q.2).degreeShift φ₁) := by
      rw [ea, ea']
      exact (hL (G₁ q.2)).degreeShift_const a
    have e₂ := e₀.disjointUnion e₁ (isDisjointUnion_degreeCylinder _ _ ψ₀ ψ₁)
      (isDisjointUnion_disjointSum _ _) ((isDisjointUnion_disjointSum _ _).degreeShift φ₀ φ₁)
    rw [show Fin.append ψ₀ ψ₁ = ψ from Fin.append_castAdd_natAdd,
      show Fin.append φ₀ φ₁ = φ from Fin.append_castAdd_natAdd] at e₂
    exact (hK q).degreeCylinder hC hU hA e₂ (hDϕ ϕ φ fun i i' e ↦ congrArg ϕ (Fin.ext e))

include hP hZ hC hU hA hL hconn in
/-- The normal form of states: finitely many cobordisms out of unions of grading spheres, each
component met by its sphere only, span the states beside every surface. -/
theorem exists_normalForm (S : DecoratedSurface r) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → Fin S.numComponents → ℤ)
      (G : ∀ j, DecoratedCobordism (sphereUnion r (n j)) S),
      (∀ j (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        IsComposite ((sphereUnion r (n j)).degreeCylinder
          (ϕ ∘ Fin.cast (numComponents_sphereUnion r (n j)))) (G j) ((G j).degreeShift ϕ)) ∧
      ∀ B : DecoratedSurface r, Submodule.span ℂ {x | ∃ j W X,
        IsComposite W ((G j).disjointSum B.identityCylinder) X ∧
          universalSpace.vector (P (S.disjointUnion B)) X = x} = ⊤ := by
  obtain ⟨ι, hι, n, R, G, hR, hG, hGϕ⟩ :=
    exists_normalForm_aux hP hZ hC hU hA hL hconn S.numComponents S rfl
  obtain rfl : R = fun j ↦ sphereUnion r (n j) := funext hR
  exact ⟨ι, hι, n, G, fun j ϕ ↦ hGϕ j ϕ _ fun i i' e ↦ congrArg ϕ (Fin.ext e), hG⟩

end IsStatePairing

end Canon

end
