import Canon.TangleGeneral.Excision.Proofs.CutTrim
import Canon.TangleGeneral.Higher.Proofs.Birth.Form
import Canon.TangleGeneral.Higher.Proofs.Birth.StarPart
import Canon.TangleGeneral.Higher.Proofs.Pairs.CentredPairs

/-!
# The class of a step of births

A member whose intervals are ordered has the form of a birth near the centred box when it has the
form after some trimming; selected intervals keep this.  The class of a step of births over a
class `B` consists of the tangles of `B` all whose members have this form, together with a middle
class inside `B`; its part at the births is that of the formed tangles all whose members are
stars.  A cell of formed tangles is in this part where its members are stars.

## Main definitions

* `TangleGeneral.Higher.HasBirthFormNear p Q μ`: the form near the centred box.
* `TangleGeneral.Higher.birthStepSub p Q B U`: the class of a step of births.
* `TangleGeneral.Higher.birthPart p Q B S`: its part at the births.

## Main results

* `TangleGeneral.Higher.HasBirthFormNear.restrict`: selected intervals keep the form.
* `TangleGeneral.Higher.birthStepSub_le`, `le_birthStepSub`: the bounds of the class.
* `TangleGeneral.Higher.birthPart_sup`: the part at the births and the middle cover the class.
* `TangleGeneral.Higher.app_mem_birthPart`: moving cells are in the part at the births.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open CobordismGeneral
open TangleGeneral.Excision
open TangleGeneral.Labels (LabelledSimplex pathStart labelModel regridLabels
  label_regridLabels_of_mem label_regridLabels_of_notMem)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous
open TangleGeneral.Generation (IsOnBoundary)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K K' : Fin (k + (n + 1)) → ℕ}

/-- **The form of a birth near the centred box**: the intervals are ordered and some trimming of
the member has the form. -/
def HasBirthFormNear (p : Fin (n + 1)) (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (μ : TangMember (markProj π (Mark k n)) K) : Prop :=
  ((∀ i j, μ.base.lo i j < μ.base.hi i j) ∧ (∀ i, Monotone (μ.base.lo i)) ∧
      ∀ i, Monotone (μ.base.hi i)) ∧
    ∃ c ∈ Ioc (0 : ℝ) 1,
      HasBirthForm p Q ((labelModel (markProj π (Mark k n))).trimMember c μ)

variable {p : Fin (n + 1)} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- **Selected intervals keep the form near the centred box**: the trimmed selection is the
trimmed member in the box of the selected trimmed intervals. -/
theorem HasBirthFormNear.restrict (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    {μ : TangMember (markProj π (Mark k n)) K} (h : HasBirthFormNear p Q μ) :
    HasBirthFormNear p Q (μ.restrict g) := by
  obtain ⟨⟨hlt, hlo, hhi⟩, c, hc, hf⟩ := h
  refine ⟨⟨fun i j ↦ hlt i (g i j), fun i ↦ (hlo i).comp (g i).monotone,
    fun i ↦ (hhi i).comp (g i).monotone⟩, c, hc, ?_⟩
  set a := trimLo c μ.base.lo μ.base.hi
  set b := trimHi c μ.base.lo μ.base.hi
  let a' : ∀ i, Fin (K' i + 1) → ℝ := fun i j ↦ a i (g i j)
  let b' : ∀ i, Fin (K' i + 1) → ℝ := fun i j ↦ b i (g i j)
  have hsub : timesInside a' b' ⊆ selectedTimes g μ.base ∩ timesInside a b := fun e he ↦
    ⟨fun i ↦ ⟨(le_trimLo hc.2 (hlt i _).le).trans_lt (he i).1,
      (he i).2.trans_le (trimHi_le hc.2 (hlt i _).le)⟩,
    fun i ↦ ⟨((monotone_trimLo hc (hlo i) (hhi i)) (Fin.zero_le _)).trans_lt (he i).1,
      (he i).2.trans_le ((monotone_trimHi hc (hlo i) (hhi i)) (Fin.le_last _))⟩⟩
  suffices e : (labelModel (markProj π (Mark k n))).trimMember c (μ.restrict g) =
      regridLabels a' b' (regridLabels a b μ) by
    rw [e]
    exact hf.regrid a' b'
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ ?_)) (funext fun e ↦ ?_)
  · show μ.base.part β ∩ selectedTimes g μ.base ∩ timesInside a' b' =
      μ.base.part β ∩ timesInside a b ∩ timesInside a' b'
    rw [inter_assoc, inter_assoc, inter_eq_right.2 (hsub.trans inter_subset_left),
      inter_eq_right.2 (hsub.trans inter_subset_right)]
  · show (regridLabels a' b' (μ.restrict g)).label e =
      (regridLabels a' b' (regridLabels a b μ)).label e
    by_cases he : e ∈ timesInside a' b'
    · rw [label_regridLabels_of_mem _ he, label_regridLabels_of_mem _ he,
        label_regridLabels_of_mem _ (hsub he).2, TangMember.label_restrict_of_mem g μ (hsub he).1]
    · rw [label_regridLabels_of_notMem _ he, label_regridLabels_of_notMem _ he]

/-- The members of marked tangles have ordered intervals, so for them the form near the centred
box is the form of some trimming. -/
theorem hasBirthFormNear_simplexMembers_iff {l : ℕ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l) (s : ExtSimplex l) :
    HasBirthFormNear p Q (simplexMembers σ s) ↔ ∃ c ∈ Ioc (0 : ℝ) 1,
      HasBirthForm p Q
        ((labelModel (markProj π (Mark k n))).trimMember c (simplexMembers σ s)) := by
  obtain ⟨F, hF⟩ := (isTangFamily_simplexMembers σ).isMemberFamily
  refine and_iff_right ?_
  rw [← congrFun hF s]
  exact ⟨fun i j ↦ F.grid.lo_lt_hi i j s, fun i ↦ F.grid.monotone_lo i s,
    fun i ↦ F.grid.monotone_hi i s⟩

variable (π p Q)

/-- **The formed tangles of a class**: their members have the form near the centred box. -/
abbrev birthFormedSub (B : Sub (markedTangles π (Mark k n))) :
    Sub (markedTangles π (Mark k n)) :=
  formedSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) B

/-- **The class of a step of births**: the formed tangles and the middle. -/
abbrev birthStepSub (B U : Sub (markedTangles π (Mark k n))) :
    Sub (markedTangles π (Mark k n)) :=
  Sub.union (birthFormedSub π p Q B) U

/-- **The part at the births**: the formed tangles all whose members are stars. -/
abbrev birthPart (B : Sub (markedTangles π (Mark k n)))
    (S : ∀ {K : Fin (k + (n + 1)) → ℕ}, TangMember (markProj π (Mark k n)) K → Prop)
    (d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ) :
    ((markedTangles π (Mark k n)).obj d).Subcomplex :=
  starPart (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) B S d

variable {π p Q} {B U : Sub (markedTangles π (Mark k n))}
  {S : ∀ {K : Fin (k + (n + 1)) → ℕ}, TangMember (markProj π (Mark k n)) K → Prop}

/-- The class lies in every class which holds `B` and the middle. -/
theorem birthStepSub_le {W : Sub (markedTangles π (Mark k n))} (hB : B ≤ W) (hU : U ≤ W) :
    birthStepSub π p Q B U ≤ W :=
  fun _ _ _ h ↦ h.elim (fun h ↦ hB _ h.2) fun h ↦ hU _ h

/-- The middle lies in the class. -/
theorem le_birthStepSub : U ≤ birthStepSub π p Q B U :=
  Sub.le_union_right _ _

/-- **The part at the births and the middle cover the class**, when the formed tangles which are
not all stars are middle. -/
theorem birthPart_sup
    (hstar : ∀ {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (σ : ((markedTangles π (Mark k n)).obj d).obj L),
      (birthFormedSub π p Q B).Mem σ → U.Mem σ ∨ σ ∈ (memberwisePart S d).obj L)
    (d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ) :
    birthPart π p Q B S d ⊔ U.set d = (birthStepSub π p Q B U).set d :=
  starPart_sup _ _ B S U hstar d

/-- **Moving cells are in the part at the births off the boundary**, when they are formed at the
identity and their members are stars off the boundary. -/
theorem app_mem_birthPart {a : Fin (k + (n + 1)) → SimplexCategory}
    (ha : HigherCat.cellIndex (k + (n + 1)) (k + (n + 1)) = a) {T : SSet.{0}}
    (φ : HigherCat.representable.{0} a ⋙ tensorRight T ⟶ markedTangles π (Mark k n))
    (hform : ∀ (l : SimplexCategoryᵒᵖ) (u : T.obj l),
      (birthFormedSub π p Q B).Mem ((φ.app (op a)).app l (ULift.up (𝟙 _), u)))
    {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj d).obj l)
    (hstar : ¬ IsOnBoundary a z.1.down → (φ.app d).app l z ∈ (memberwisePart S d).obj l)
    (hz : ¬ IsOnBoundary a z.1.down) :
    (φ.app d).app l z ∈ (birthPart π p Q B S d).obj l := by
  subst ha
  refine ⟨?_, hstar hz⟩
  rw [IsCentredStep.app_eq_map_id φ z]
  exact (birthFormedSub π p Q B).mem_app _ (hform _ _)

end TangleGeneral.Higher

end
