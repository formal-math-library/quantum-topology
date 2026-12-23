import Canon.TangleGeneral.Higher.Proofs.Birth.InnerProfile
import Canon.TangleGeneral.Higher.Proofs.Birth.Legs
import Canon.TangleGeneral.Higher.Proofs.Birth.StarKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.TrimKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.TrimStage

/-!
# The first stages of the legs at the births

In the part at the births over a class which holds every formed tangle, trimming by the chosen
rates gives every member the form of a birth, so aligned charts, and the members stay stars.  On
the inner intervals their folds are then smooth star profiles, onto which they are squeezed; all
three stages stay in the part and keep the tangles without new points and those with one.  So the
old leg of the part needs only a last deformation which takes the squeezed tangles, keeping those
without new points, into these.

## Main definitions

* `TangleGeneral.Higher.birthTrimStage`: trimming on the part at the births.
* `TangleGeneral.Higher.birthFirstMap`: trimmed tangles on inner intervals.
* `TangleGeneral.Higher.birthSqueezeStage`: the squeeze onto their profiles.

## Main results

* `TangleGeneral.Higher.hasBirthForm_birthFirstMap`, `nonempty_foldStar_birthFirstMap`: the forms
  and the profiles.
* `TangleGeneral.Higher.unmarked_trimTangle_iff`: trimming keeps the unmarked tangles.
* `TangleGeneral.Higher.isWeakEquivalence_birthPart_inf_unmarked`: **the old leg at the births.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}

section Keep

variable {V : Type} [TopologicalSpace V] {G₀ : MarkCondition k (n + 1) V}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : ((markedTangles π V).obj d).obj L) (r : ExtSimplex L.unop.len → ℝ)
  (hr : ExtSimplex.IsSmooth r) (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1)

/-- Trimming keeps the tangles without new points and makes no others so. -/
theorem unmarked_trimTangle_iff :
    (newMarking π G₀).unmarked.Mem (K := d) (l := L)
        (trimTangle (z : LabelledSimplex (r := 0) (pathStart (markProj π V))
          (fun i ↦ (d.unop i).len) L.unop.len) r hr hr') ↔
      (newMarking π G₀).unmarked.Mem z :=
  forall₂_congr fun y s ↦ not_congr (isPoint_trimTangle_iff z r hr hr' y s)

end Keep

variable {p : Fin (n + 1)} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (S : SimplexData (birthPart π p Q B IsStarMember d : SSet))
  (hn : 1 ≤ n)

/-- A formed tangle all whose members are stars is in the part. -/
theorem mem_birthPart_of_le (hB : memberwiseSub (HasBirthFormNear p Q)
    (fun g _ h ↦ h.restrict g) ≤ B) {L : SimplexCategoryᵒᵖ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len)
    (hf : ∀ s, HasBirthFormNear p Q (simplexMembers σ s))
    (hs : ∀ s, IsStarMember (simplexMembers σ s)) :
    σ ∈ (birthPart π p Q B IsStarMember d).obj L :=
  ⟨⟨hf, hB (K := d) (l := L) σ hf⟩, hs⟩

/-- The members of a tangle of the part have the form near the centred box. -/
theorem hasBirthFormNear_of_mem_birthPart {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d : SSet).obj L) (s : ExtSimplex L.unop.len) :
    HasBirthFormNear p Q (simplexMembers (z.1 : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s) :=
  z.2.1.1 s

include hB hn in
/-- Trimming by the chosen rates stays in the part. -/
theorem trimmedAt_mem_birthPart {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d : SSet).obj L) :
    trimmedAt hπ hQ hasBirthFormNear_of_mem_birthPart w z ∈
      (birthPart π p Q B IsStarMember d).obj L :=
  mem_birthPart_of_le hB _
    (fun s ↦ hasBirthFormNear_trimTangle _ _ _ _ s (hasBirthFormNear_of_mem_birthPart z s))
    fun s ↦ (isStarMember_trimTangle_iff _ _ _ _ hn s).2 (z.2.2 s)

/-- **Trimming on the part at the births.** -/
def birthTrimStage : S.Stage :=
  trimStage hπ hQ hasBirthFormNear_of_mem_birthPart S
    fun w z ↦ trimmedAt_mem_birthPart hπ hQ hB hn w z

include hB hn in
/-- The inner intervals stay in the part. -/
theorem innerCut_mem_birthPart {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d : SSet).obj L) :
    innerCut (z.1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len) w ∈ (birthPart π p Q B IsStarMember d).obj L :=
  mem_birthPart_of_le hB _
    (fun s ↦ hasBirthFormNear_innerCut _ w s (hasBirthFormNear_of_mem_birthPart z s))
    fun s ↦ (isStarMember_innerCut_iff _ w hn s).2 (z.2.2 s)

/-- **The first map**: trimmed by the chosen rates, on inner intervals. -/
abbrev birthFirstMap : (birthPart π p Q B IsStarMember d : SSet) ⟶
    (markedTangles π (Mark k n)).obj d :=
  trimmedInnerMap S (birthTrimStage hπ hQ hB S hn)

/-- Its values. -/
theorem birthFirstMap_app {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d : SSet).obj L) :
    (birthFirstMap hπ hQ hB S hn).app L z =
      innerCut (trimmedAt hπ hQ hasBirthFormNear_of_mem_birthPart (fun _ ↦ 1) z) fun _ ↦ 1 := by
  conv_lhs => rw [← S.toSimplex_choose z]
  rw [birthFirstMap, trimmedInnerMap_app, birthTrimStage, toSimplex_trimStage, S.toSimplex_choose]

/-- **Its members have the form.** -/
theorem hasBirthForm_birthFirstMap {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d : SSet).obj L) (s : ExtSimplex L.unop.len) :
    HasBirthForm p Q (simplexMembers ((birthFirstMap hπ hQ hB S hn).app L z : LabelledSimplex
      (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s) := by
  rw [birthFirstMap_app]
  exact hasBirthForm_simplexMembers_cutDown _ _ _ _ s
    (hasBirthForm_trimmedAt_one hπ hQ hasBirthFormNear_of_mem_birthPart z s)

include hn in
/-- A tangle of stars whose members have the form is on the inner intervals about a smooth star
profile. -/
theorem nonempty_foldStar_innerCut {L : SimplexCategoryᵒᵖ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len)
    (h : ∀ s, HasBirthForm p Q (simplexMembers σ s))
    (hstar : ∀ s, IsStarMember (simplexMembers σ s)) :
    Nonempty (FoldStar (innerCut σ fun _ ↦ 1).toPBordSimplex) := by
  have hc : HasMemberCharts σ.toPBordSimplex p := hasMemberCharts_of_hasBirthForm σ h
  have hs : ∀ s, IsStarAt σ.toPBordSimplex s := fun s ↦
    (isStarMember_simplexMembers_iff σ σ.toPBordSimplex
      (inter_eq_left.2 fun x hx ↦ σ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hc s).1 (hstar s)
  refine hc.nonempty_foldStar hn (hc.isStarFold_foldValue hn hs) (innerRamp_one _) ?_
  show σ.M ∩ Prod.snd ⁻¹' boxFamily (innerRamp σ.I fun _ ↦ 1) = _
  rw [innerRamp_one]

/-- **Its families are about smooth star profiles.** -/
theorem nonempty_foldStar_birthFirstMap {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d : SSet).obj L) :
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex
      ((birthFirstMap hπ hQ hB S hn).app L z))) := by
  rw [birthFirstMap_app]
  exact nonempty_foldStar_innerCut hn _
    (hasBirthForm_trimmedAt_one hπ hQ hasBirthFormNear_of_mem_birthPart z)
    (trimmedAt_mem_birthPart hπ hQ hB hn (fun _ ↦ 1) z).2

include hB in
/-- The squeeze of a tangle whose members have the form is in the part. -/
theorem squeezeFold_mem_birthPart {L : SimplexCategoryᵒᵖ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len)
    (h : ∀ s, HasBirthForm p Q (simplexMembers σ s)) (hn : 0 < n)
    (C : FoldStar σ.toPBordSimplex) (w : Fin (L.unop.len + 1) → ℝ) :
    squeezeFold σ C.toProfile C.isFold C.isSmooth hn w ∈
      (birthPart π p Q B IsStarMember d).obj L :=
  have hf : ∀ s, HasBirthForm p Q
      (simplexMembers (squeezeFold σ C.toProfile C.isFold C.isSmooth hn w) s) := fun s ↦
    hasBirthForm_simplexMembers_cutDown σ _ _ _ s (h s)
  mem_birthPart_of_le hB _ (fun s ↦ hasBirthFormNear_of_hasBirthForm _ s (hf s))
    (isStarMember_squeezeFold _ C hn w (hasMemberCharts_of_hasBirthForm _ hf))

include hB hn in
/-- The squeeze onto the profiles stays in the part. -/
theorem squeezeFold_birthFirstMap_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d : SSet).obj L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex ((birthFirstMap hπ hQ hB S hn).app L z))) :
    squeezeFold ((birthFirstMap hπ hQ hB S hn).app L z : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
      C.toProfile C.isFold C.isSmooth hn w ∈ (birthPart π p Q B IsStarMember d).obj L :=
  squeezeFold_mem_birthPart hB _ (hasBirthForm_birthFirstMap hπ hQ hB S hn z) hn C w

/-- **The squeeze on the part at the births.** -/
def birthSqueezeStage : S.Stage :=
  foldSqueezeStage S (birthFirstMap hπ hQ hB S hn)
    (nonempty_foldStar_birthFirstMap hπ hQ hB S hn) hn
    (squeezeFold_birthFirstMap_mem hπ hQ hB S hn)

variable {G₀ : MarkCondition k (n + 1) (Mark k n)}

include hπ hQ in
/-- **The old leg at the births**: given a deformation from the squeezed tangles, keeping those
without new points, into these, the tangles without new points of the part include in it by a
weak equivalence. -/
theorem isWeakEquivalence_birthPart_inf_unmarked (last : S.Stage)
    (hlast₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((birthSqueezeStage hπ hQ hB S hn).deform (fun _ ↦ 1) D) =
        S.toSimplex (last.deform (fun _ ↦ 0) D))
    (hlast : ∀ (L : SimplexCategoryᵒᵖ) (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      (newMarking π G₀).unmarked.Mem (S.toSimplex D).1 →
        (newMarking π G₀).unmarked.Mem (S.toSimplex (last.deform w D)).1)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      (newMarking π G₀).unmarked.Mem (S.toSimplex (last.deform (fun _ ↦ 1) D)).1) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (inf_le_left : birthPart π p Q B IsStarMember d ⊓ (newMarking π G₀).unmarked.set d ≤
        birthPart π p Q B IsStarMember d)) :=
  isWeakEquivalence_inf_unmarked_of_stages S (birthTrimStage hπ hQ hB S hn)
    (fun L D ↦ Subtype.ext
      ((toSimplex_trimStage hπ hQ _ S _ _ D).trans (trimmedAt_zero hπ hQ _ _)))
    (fun L w D h ↦ by
      rw [birthTrimStage, toSimplex_trimStage]
      exact (unmarked_trimTangle_iff _ _ _ _).2 h)
    (fun w z ↦ innerCut_mem_birthPart hB hn w z)
    (nonempty_foldStar_birthFirstMap hπ hQ hB S hn) hn
    (squeezeFold_birthFirstMap_mem hπ hQ hB S hn) last hlast₀ hlast hend

end TangleGeneral.Higher
