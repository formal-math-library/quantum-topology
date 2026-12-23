import Canon.HigherCat.ExtendedSingular
import Canon.Lemmas.Bordism.Higher.Outside
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.TangleGeneral.Labels.Proofs.SimplexFaces

/-!
# Tangles labelled over the faces of an extended simplex of labels

For labels over the product of an extended simplex and a space, the faces and the standard simplex
act on the labelled tangles by weak equivalences on every level, as the extended simplex retracts
to them along straight lines.  Two faces meet in their common face.

## Main definitions

* `TangleGeneral.Labels.extFace B i`: a face of the extended simplex, times the space `B`.
* `TangleGeneral.Labels.stdPart B k`: the standard simplex in the extended one, times `B`.

## Main results

* `TangleGeneral.Labels.mono_extFace`, `isWeakEquivalence_extFace`, `isWeakEquivalence_stdPart`.
* `TangleGeneral.Labels.exists_extFace`: two faces meet in their common face.
-/

open CategoryTheory Simplicial Opposite SimplexCategory HigherBord HigherTangle HigherCat

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {r e n : ℕ}

variable (B : Type) [TopologicalSpace B] {k : ℕ}

/-- A face of the extended simplex, times a space. -/
abbrev extFace (i : Fin (k + 2)) : C(ExtSimplex k × B, ExtSimplex (k + 1) × B) :=
  (extSimplexMap (δ i)).prodMap (ContinuousMap.id B)

/-- A left inverse of a face. -/
abbrev extFaceRetraction (i : Fin (k + 2)) : C(ExtSimplex (k + 1) × B, ExtSimplex k × B) :=
  (ContinuousMap.mk (ExtSimplex.faceProj i) (ExtSimplex.continuous_faceProj i)).prodMap
    (ContinuousMap.id B)

variable {B}

/-- The retraction is a left inverse of the face. -/
theorem extFaceRetraction_extFace (i : Fin (k + 2)) (x : ExtSimplex k × B) :
    extFaceRetraction B i (extFace B i x) = x :=
  Prod.ext (ExtSimplex.faceProj_map i x.1) rfl

/-- A face is injective. -/
theorem injective_extFace (i : Fin (k + 2)) : Function.Injective (extFace B i) := fun x y h ↦ by
  rw [← extFaceRetraction_extFace i x, h, extFaceRetraction_extFace]

/-- Parts of the labels over an extended simplex onto which these retract, leaving the second
coordinate, act by weak equivalences: the retraction is homotopic to the identity along lines. -/
theorem isWeakEquivalence_of_retraction {Y : Type} [TopologicalSpace Y]
    {π : C(ExtSimplex k × B, Descent.Planes r e n)} {π' : C(Y, Descent.Planes r e n)}
    (i : C(Y, ExtSimplex k × B)) (hi : ∀ y, π (i y) = π' y) (p : C(ExtSimplex k × B, Y))
    (hp : ∀ y, p (i y) = y) (hB : ∀ x, (i (p x)).2 = x.2)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Labelled.map (a := pathStart π') (a' := pathStart π)
      (pathMap i hi) fun _ ↦ rfl).app K) := by
  let q : C(ExtSimplex k × B, ExtSimplex k × B) := i.comp p
  let c : C(unitInterval × (ExtSimplex k × B), ExtSimplex k × B) :=
    ⟨fun w ↦ (ExtSimplex.lineTo w.2.1 (q w.2).1 (w.1 : ℝ), w.2.2), by
      unfold ExtSimplex.lineTo
      exact (Continuous.subtype_mk (by fun_prop) _).prodMk (continuous_snd.comp continuous_snd)⟩
  refine isWeakEquivalence_pathMap_of_retraction i hi p hp c
    (fun x ↦ Prod.ext (ExtSimplex.lineTo_zero _ _) rfl)
    (fun x ↦ Prod.ext (ExtSimplex.lineTo_one _ _) (hB x).symm) (fun u y ↦ ?_) K
  refine Prod.ext ?_ rfl
  change ExtSimplex.lineTo (i y).1 (i (p (i y))).1 (u : ℝ) = (i y).1
  rw [hp]
  exact ExtSimplex.ext (by simp [ExtSimplex.lineTo, ← add_smul])

variable {π : C(ExtSimplex (k + 1) × B, Descent.Planes r e n)}
  {π' : C(ExtSimplex k × B, Descent.Planes r e n)}

/-- **A face of the labels is a monomorphism of labelled tangles.** -/
theorem mono_extFace (i : Fin (k + 2)) (hf : ∀ x, π (extFace B i x) = π' x) :
    Mono (Labelled.map (a := pathStart π') (a' := pathStart π) (pathMap (extFace B i) hf)
      fun _ ↦ rfl) :=
  mono_map_of_injective _ _ (injective_pathMap _ hf (injective_extFace i))

/-- **A face of the labels is a weak equivalence of labelled tangles on every level.** -/
theorem isWeakEquivalence_extFace (i : Fin (k + 2)) (hf : ∀ x, π (extFace B i x) = π' x)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Labelled.map (a := pathStart π') (a' := pathStart π)
      (pathMap (extFace B i) hf) fun _ ↦ rfl).app K) :=
  isWeakEquivalence_of_retraction _ hf (extFaceRetraction B i) (extFaceRetraction_extFace i)
    (fun _ ↦ rfl) K

/-- **Two faces of the labels meet in their common face.** -/
theorem exists_extFace {i j : Fin (k + 2)} (hij : i ≤ j)
    {π₂ : C(ExtSimplex (k + 2) × B, Descent.Planes r e n)}
    {πi πj : C(ExtSimplex (k + 1) × B, Descent.Planes r e n)}
    (hi : ∀ x, π₂ (extFace B i.castSucc x) = πi x) (hj : ∀ x, π₂ (extFace B j.succ x) = πj x)
    (hj' : ∀ x, πi (extFace B j x) = π' x) (hi' : ∀ x, πj (extFace B i x) = π' x)
    {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : ((Labelled (pathStart πi)).obj K).obj L) (σ' : ((Labelled (pathStart πj)).obj K).obj L)
    (h : ((Labelled.map (a := pathStart πi) (a' := pathStart π₂)
      (pathMap (extFace B i.castSucc) hi) fun _ ↦ rfl).app K).app L σ =
      ((Labelled.map (a := pathStart πj) (a' := pathStart π₂)
        (pathMap (extFace B j.succ) hj) fun _ ↦ rfl).app K).app L σ') :
    ∃ z, ((Labelled.map (a := pathStart π') (a' := pathStart πi) (pathMap (extFace B j) hj')
        fun _ ↦ rfl).app K).app L z = σ ∧
      ((Labelled.map (a := pathStart π') (a' := pathStart πj) (pathMap (extFace B i) hi')
        fun _ ↦ rfl).app K).app L z = σ' := by
  refine exists_map_pathMap_of_square _ hi _ hj (injective_extFace _) _ hj' _ hi' (fun w ↦ ?_)
    (extFaceRetraction B j) (fun y y' e' ↦ ?_) σ σ' h
  · refine Prod.ext ?_ rfl
    change extSimplexMap (δ i.castSucc) (extSimplexMap (δ j) w.1) =
      extSimplexMap (δ j.succ) (extSimplexMap (δ i) w.1)
    rw [← ContinuousMap.comp_apply, ← extSimplexMap_comp, ← δ_comp_δ hij, extSimplexMap_comp]
    rfl
  · refine Prod.ext (ExtSimplex.map_faceProj j _ ?_) rfl
    have h1 : ExtSimplex.map i.castSucc.succAbove y.1 = ExtSimplex.map j.succ.succAbove y'.1 :=
      congrArg Prod.fst e'
    have h2 := congrArg (fun s : ExtSimplex (k + 2) ↦ s.1 (i.castSucc.succAbove j)) h1
    simp only [ExtSimplex.map_succAbove_val_succAbove] at h2
    rw [h2, Fin.succAbove_castSucc_of_le _ _ hij, ExtSimplex.map_succAbove_val_self]

section Standard

variable (B) (k) in
/-- The standard simplex in the extended one, times a space. -/
abbrev stdPart : C(stdSimplex ℝ (Fin (k + 1)) × B, ExtSimplex k × B) :=
  (HigherCat.stdSimplexIncl k).prodMap (ContinuousMap.id B)

variable {π : C(ExtSimplex k × B, Descent.Planes r e n)}
  {π' : C(stdSimplex ℝ (Fin (k + 1)) × B, Descent.Planes r e n)}

/-- **The standard part of the labels is a weak equivalence on every level.** -/
theorem isWeakEquivalence_stdPart (hf : ∀ x, π (stdPart B k x) = π' x)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Labelled.map (a := pathStart π') (a' := pathStart π)
      (pathMap (stdPart B k) hf) fun _ ↦ rfl).app K) :=
  isWeakEquivalence_of_retraction _ hf
    ((ContinuousMap.mk _ ExtSimplex.continuous_toStdSimplex).prodMap (ContinuousMap.id B))
    (fun x ↦ Prod.ext (ExtSimplex.toStdSimplex_ofStdSimplex x.1) rfl) (fun _ ↦ rfl) K

end Standard

end TangleGeneral.Labels
