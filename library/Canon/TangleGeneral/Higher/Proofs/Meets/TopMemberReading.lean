import Canon.TangleGeneral.Higher.Proofs.Meets.MemberReading
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSignedReading
import Canon.TangleGeneral.Higher.Proofs.Morse.TopSignModels

/-!
# The signed readings of families with moving marks at the top axis

At the top axis a centred step in the middle of a meet reads a family of members with moving marks
by the scaled turns of its frames and the signs of the determinants of its covectors on their
starts.  Where this sign is that of the parameter, this is the reading of the turns with the sign
of the parameters, so a weak equivalence when the turns are read by one.

## Main definitions

* `TangleGeneral.Higher.MemberFamily.covectorDets E μ`: the determinants of a family with marks.
* `TangleGeneral.Higher.MemberFamily.signedReadIn`: the scaled turns with their signs.

## Main results

* `TangleGeneral.Higher.MemberFamily.meetSignedReading_eq_signedReadIn`: **the signed reading
  reads each new value of the family by these.**
* `TangleGeneral.Higher.MemberFamily.isWeakEquivalence_signedReadIn`: **a weak equivalence** over
  parameters with a sign.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open HigherCat (extSimplexTop)
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (newPart chirality)

noncomputable section

namespace TangleGeneral.Higher

/-- A value with the sign of `b` has the sign `b`. -/
theorem signOf_eq_of_chirality_mul_pos {x : ℝ} (hx : x ≠ 0) {b : Bool}
    (h : 0 < chirality b * x) : signOf ⟨x, hx⟩ = b := by
  show decide (0 < x) = b
  cases b <;> simp [chirality] at h ⊢ <;> linarith

variable {k n : ℕ}

namespace MemberFamily

variable {S : SSet.{0}} (E : MemberFamily k (n + 1) S)
  (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))

/-- The determinants of the covectors of the marks on the starts of the turns of a family. -/
def covectorDets {L : SimplexCategoryᵒᵖ} (u : S.obj L) : C(ExtSimplex L.unop.len, ℝ) :=
  covectorDet.comp ((show C(ExtSimplex L.unop.len, Mark k (n + 1)) from μ.app L u).prodMk
    (CapFrames.plane.comp (E.member u).turnFrames))

/-- They pull back along maps of parameters. -/
theorem covectorDets_map {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (u : S.obj L)
    (s : ExtSimplex L'.unop.len) :
    E.covectorDets μ (S.map φ u) s =
      E.covectorDets μ u (ExtSimplex.map φ.unop.toOrderHom s) := by
  refine congrArg covectorDet (Prod.ext ?_ ?_)
  · exact congrArg (fun a : C(ExtSimplex L'.unop.len, Mark k (n + 1)) ↦ a s)
      (NatTrans.naturality_apply μ φ u)
  · exact congrArg CapFrames.plane (Subtype.ext (ContinuousMap.ext fun t ↦
      congrFun (E.member_map φ u).turn (s, t)))

variable {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- The scaled turns with their determinants in the meet. -/
def signedTurnsIn (hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L) (s : ExtSimplex L.unop.len),
    (E.scaledTurns μ u s, E.covectorDets μ u s) ∈ signedTurns g) :
    S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (signedTurns g) where
  app L := ↾fun (u : S.obj L) ↦ show C(ExtSimplex L.unop.len, signedTurns g) from
    ⟨fun s ↦ ⟨_, hmem u s⟩, ((map_continuous (E.scaledTurns μ u)).prodMk
      (map_continuous (E.covectorDets μ u))).subtype_mk (hmem u)⟩
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun u ↦ ContinuousMap.ext fun s ↦
    Subtype.ext (Prod.ext (E.scaledTurns_map μ φ u s) (E.covectorDets_map μ φ u s))

/-- **The scaled turns with their signs**, when they lie in the meet and the signs are defined. -/
def signedReadIn (hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L) (s : ExtSimplex L.unop.len),
    (E.scaledTurns μ u s, E.covectorDets μ u s) ∈ signedTurns g) :
    S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
      ({γ : CapTurn k (n + 1) //
        startDir (CapTurn.frames γ) ∈ meetFrames (Fin.last (n + 1)) g} × Bool) where
  app L := ↾fun (u : S.obj L) ↦
    turnWithSign.comp (show C(ExtSimplex L.unop.len, signedTurns g) from
      (E.signedTurnsIn μ hmem).app L u)
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun u ↦
    congrArg turnWithSign.comp (NatTrans.naturality_apply (E.signedTurnsIn μ hmem) φ u)

variable {G₀ : MarkCondition k (n + 1 + 1) (Mark k (n + 1))}
  {W : Sub (markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1)))}
  (h : IsCentredStep (newMarking (baseMap 0 k (n + 1 + 1)) G₀) W)
  {a : Fin (k + (n + 1 + 1)) → SimplexCategory} {J : ∀ l i, IntSimplex (a i).len l}
  (hJ : ∀ {l l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) i, (J l i).spatial f = J l' i)
  {Y : Diagram (k + (n + 1 + 1))} {ρ : Y ⟶ HigherCat.representable.{0} a}
  (hplaced : E.IsPlacedOver J ρ)
  {A : Set (CapTurn k (n + 1) × ℝ)}
  (hA : ∀ {K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (y : ((markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1))).obj K).obj L)
    (x : (newMarking (baseMap 0 k (n + 1 + 1)) G₀).Point y), W.Mem y →
      (signedTurnValue G₀).value y x ∈ A)

/-- **A centred step reads turns and determinants of a family with moving marks** as those of its
frames. -/
theorem readingIn_signedTurnValue_movingMark {K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((Y ⋙ tensorRight S).obj K).obj L)
    (hz : ((movingMark (E.toTang hJ hplaced) μ).app K).app L z ∈
      (newPart h.mem_of_simplicial K).obj L) (s : ExtSimplex L.unop.len) :
    ((show C(ExtSimplex L.unop.len, A) from
        (h.readingIn (signedTurnValue G₀) hA K).app L ⟨_, hz⟩) s).1 =
      (E.scaledTurns μ z.2 s, E.covectorDets μ z.2 s) :=
  Prod.ext ((E.member z.2).meetTurnValue_movingValue (hplaced z.1 z.2)
      (show C(ExtSimplex L.unop.len, Mark k (n + 1)) from μ.app L z.2)
      ⟨(h.centre ⟨_, hz⟩ s, s), h.isPoint_centre ⟨_, hz⟩ s⟩)
    ((E.member z.2).signedTurnValue_movingValue_snd (hplaced z.1 z.2)
      (show C(ExtSimplex L.unop.len, Mark k (n + 1)) from μ.app L z.2)
      ⟨(h.centre ⟨_, hz⟩ s, s), h.isPoint_centre ⟨_, hz⟩ s⟩)

include h hA in
/-- The turns and determinants at a parameter with a new value lie in each space which holds
those of the step. -/
theorem signedTurns_mem {K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((Y ⋙ tensorRight S).obj K).obj L)
    (hz : ((movingMark (E.toTang hJ hplaced) μ).app K).app L z ∈
      (newPart h.mem_of_simplicial K).obj L) (s : ExtSimplex L.unop.len) :
    (E.scaledTurns μ z.2 s, E.covectorDets μ z.2 s) ∈ A :=
  readingIn_signedTurnValue_movingMark E μ h hJ hplaced hA z hz s ▸ Subtype.prop _

variable {G : MarkCondition k (n + 1 + 1) (Mark k (n + 1))}
  (hone : ∃ i, g i = 1)
  (h₀ : ∀ {U e w},
    (filtrationCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)).Good U e w →
      G₀.Good U e w)
  (hG : ∀ {U e w}, G.Good U e w →
    (middleCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)).Good U e w ∧
      ∀ i, (slopeCondition k (n + 1) (g i) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)).Good U e w)
  (hW : W ≤ markedSub G (baseMap 0 k (n + 1 + 1)))

/-- **The signed reading of a centred step reads each new value of the family by its scaled turns
with their signs.** -/
theorem meetSignedReading_eq_signedReadIn
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L) (s : ExtSimplex L.unop.len),
      (E.scaledTurns μ u s, E.covectorDets μ u s) ∈ signedTurns g)
    {K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((Y ⋙ tensorRight S).obj K).obj L)
    {y : ((markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1))).obj K).obj L}
    (hy : y = ((movingMark (E.toTang hJ hplaced) μ).app K).app L z)
    (hz : y ∈ (newPart h.mem_of_simplicial K).obj L) :
    (meetSignedReading hone h₀ hG hW h K).app L ⟨y, hz⟩ =
      (E.signedReadIn μ hmem).app L z.2 := by
  subst hy
  refine congrArg (fun v : C(ExtSimplex L.unop.len, signedTurns g) ↦ turnWithSign.comp v) ?_
  exact ContinuousMap.ext fun s ↦ (Subtype.ext
    (readingIn_signedTurnValue_movingMark E μ h hJ hplaced
      (fun z x hz ↦ signedTurnValue_mem hone h₀ hG hW z x hz) z hz s))

end MemberFamily

variable {S : SSet.{0}} (E : MemberFamily k (n + 1) (withSign S))
  (μ : withSign S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))
  {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- **Where the signs are those of the parameters** and the turns are read by a weak equivalence,
so are the turns with their signs. -/
theorem MemberFamily.isWeakEquivalence_signedReadIn
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : (withSign S).obj L) (s : ExtSimplex L.unop.len),
      (E.scaledTurns μ u s, E.covectorDets μ u s) ∈ signedTurns g)
    {f : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
      {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames (Fin.last (n + 1)) g}}
    (hf : Canon.IsWeakEquivalence f)
    (hturn : ∀ {L : SimplexCategoryᵒᵖ} (u : (withSign S).obj L) (s : ExtSimplex L.unop.len),
      E.scaledTurns μ u s = ((show C(ExtSimplex L.unop.len, _) from f.app L u.1) s).1)
    (hsign : ∀ {L : SimplexCategoryᵒᵖ} (u : (withSign S).obj L) (s : ExtSimplex L.unop.len),
      0 < chirality (show Bool from u.2) * E.covectorDets μ u s) :
    Canon.IsWeakEquivalence (E.signedReadIn μ hmem) := by
  have happ : ∀ (L : SimplexCategoryᵒᵖ) (u : (withSign S).obj L),
      (E.signedReadIn μ hmem).app L u = (readWithSign f).app L u := fun L u ↦ by
    refine ContinuousMap.ext fun s ↦ Prod.ext (Subtype.ext ?_) ?_
    · exact hturn u s
    · exact signOf_eq_of_chirality_mul_pos (hmem u s).2 (hsign u s)
  have e : E.signedReadIn μ hmem = readWithSign f :=
    NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ (happ L))
  exact e ▸ isWeakEquivalence_readWithSign hf

end TangleGeneral.Higher

end
