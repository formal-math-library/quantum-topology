import Canon.TangleGeneral.Higher.Proofs.Birth.LegsBirth
import Canon.TangleGeneral.Higher.Proofs.Birth.SqueezeAgain
import Canon.TangleGeneral.Higher.Proofs.StepLocal.BirthNearOpen

/-!
# Moving the paths of planes alone

Families of paths of planes with the ends of the labels of a family of marked tangles replace
these paths: the points, boxes and values stay, so the new family lies in each part at the births
of the old one.  So natural families of such paths, chosen for the times of a deformation, deform
data from the end of a deformation which they continue.

## Main definitions

* `TangleGeneral.Higher.changePaths σ γ`: the family with other paths of planes.
* `TangleGeneral.Higher.PathChoice Z S last`: paths for the times, from the end of a deformation.
* `TangleGeneral.Higher.PathChoice.stage`: **the deformation.**

## Main results

* `TangleGeneral.Higher.IsBirthSubpart.mem_of_values`: the parts at the births keep families with
  the same points and values.
* `TangleGeneral.Higher.IsBirthSubpart.changePaths_mem`: so they keep changed paths.
* `TangleGeneral.Higher.PathChoice.toSimplex_stage_eq_self`: where it starts.
-/

open CategoryTheory Opposite HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l l' : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ}

section Change

variable (σ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
  (γ : C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l, PlanePath k n))

/-- The paths have the ends of the labels at the points. -/
def HasEndsOf : Prop :=
  ∀ q : points σ.M, γ q.1 0 = (σ.label q).1.2 0 ∧ γ q.1 1 = (σ.label q).1.2 1

variable (h : HasEndsOf σ γ)

/-- **The family with the paths of planes replaced**: the points, boxes and values stay. -/
def changePaths : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l where
  toPBordSimplex := σ.toPBordSimplex
  isSubmanifold := σ.isSubmanifold
  label :=
    { toFun := fun q ↦ ⟨((σ.label q).1.1, γ q.1), (h q).2.trans (σ.label q).2⟩
      continuous_toFun :=
        ((continuous_subtype_val.comp σ.label.continuous).fst.prodMk
          (γ.continuous.comp continuous_subtype_val)).subtype_mk _ }
  toSubmodule_label q :=
    Eq.trans (b := ((σ.label q).1.2 0).toSubmodule)
      (congrArg (fun P : Plane k n ↦ P.toSubmodule) (h q).1) (σ.toSubmodule_label q)

/-- With its own paths the family stays. -/
theorem changePaths_eq_self (he : ∀ q : points σ.M, γ q.1 = (σ.label q).1.2) :
    changePaths σ γ h = σ :=
  LabelledSimplex.ext_label rfl fun q hq _ ↦ Subtype.ext (Prod.ext rfl (he ⟨q, hq⟩))

/-- Equal paths at the points of equal families give one family. -/
theorem changePaths_congr
    {σ' : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l}
    {γ' : C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l, PlanePath k n)}
    {h' : HasEndsOf σ' γ'} (hσ : σ = σ') (hγ : ∀ x, γ x = γ' x) :
    changePaths σ γ h = changePaths σ' γ' h' := by
  subst hσ
  exact LabelledSimplex.ext_label rfl fun q _ _ ↦ Subtype.ext (Prod.ext rfl (hγ q))

/-- The new families commute with maps of vertices. -/
theorem changePaths_spatial (φ : Fin (l' + 1) → Fin (l + 1))
    {σ' : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l'}
    {γ' : C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l', PlanePath k n)}
    {h' : HasEndsOf σ' γ'} (hσ : σ' = σ.spatial φ)
    (hγ : ∀ y s, γ' (y, s) = γ (y, ExtSimplex.map φ s)) :
    changePaths σ' γ' h' = (changePaths σ γ h).spatial φ := by
  subst hσ
  exact LabelledSimplex.ext_label rfl fun q _ _ ↦ Subtype.ext (Prod.ext rfl (hγ q.1 q.2))

end Change

section Part

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}

/-- Members of families with the same points, boxes and values have the same values. -/
theorem markValue_simplexMembers_congr {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    {σ σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) K l}
    (hσ : σ'.toPBordSimplex = σ.toPBordSimplex)
    (hv : ∀ q' q, q'.1 = q.1 → (σ'.label q').1.1 = (σ.label q).1.1) (s : ExtSimplex l) :
    (simplexMembers σ' s).base = (simplexMembers σ s).base ∧
      markValue (simplexMembers σ' s) = markValue (simplexMembers σ s) := by
  have hb : (simplexMembers σ' s).base = (simplexMembers σ s).base :=
    congrArg (fun τ ↦ (stableTuple τ).toFamily.member s) hσ
  refine ⟨hb, funext fun e ↦ ?_⟩
  by_cases he : e ∈ (simplexMembers σ s).base.union
  · have he' : e ∈ (simplexMembers σ' s).base.union := hb ▸ he
    rw [markValue, markValue, label_simplexMembers_of_mem σ he,
      label_simplexMembers_of_mem σ' he']
    exact congrArg some (congrArg Prod.snd (hv _ _ rfl))
  · have he' : e ∉ (simplexMembers σ' s).base.union := hb ▸ he
    rw [markValue, markValue, label_simplexMembers_of_notMem σ he,
      label_simplexMembers_of_notMem σ' he']

/-- **The parts at the births keep families with the same points, boxes and values.** -/
theorem IsBirthSubpart.mem_of_values
    (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
    (hZ : IsBirthSubpart π p Q B Z) {L : SimplexCategoryᵒᵖ}
    {ρ ρ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len}
    (hρ : ρ'.toPBordSimplex = ρ.toPBordSimplex)
    (hv : ∀ q' q, q'.1 = q.1 → (ρ'.label q').1.1 = (ρ.label q).1.1) (hmem : ρ ∈ Z.obj L) :
    ρ' ∈ Z.obj L := by
  have hk : ∀ s, (simplexMembers ρ' s).base = (simplexMembers ρ s).base ∧
      markValue (simplexMembers ρ' s) = markValue (simplexMembers ρ s) :=
    fun s ↦ markValue_simplexMembers_congr hρ hv s
  refine hZ.mem_of_points hmem (mem_birthPart_of_le hB _
    (fun s ↦ ((hZ.le L hmem).1.1 s).congr (hk s).1 (hk s).2)
    fun s ↦ by
      have hs := (hZ.le L hmem).2 s
      show IsStarMember (simplexMembers ρ' s)
      simp only [IsStarMember, memberFoldPoints, memberTangents, memberFibre, (hk s).1] at hs ⊢
      exact hs) fun G y s ↦ ?_
  show ((((0 : Fin 0 → ℝ), y, s) ∈ ρ'.toPBordSimplex.M ∧
      ∀ v ∈ verticalSpace ρ'.toPBordSimplex.M ((0 : Fin 0 → ℝ), y, s),
        v.2 (Fin.last (k + n)) = 0) ∧ IsBadAt G (simplexMembers ρ' s) (0, y)) ↔
    ((((0 : Fin 0 → ℝ), y, s) ∈ ρ.toPBordSimplex.M ∧
      ∀ v ∈ verticalSpace ρ.toPBordSimplex.M ((0 : Fin 0 → ℝ), y, s),
        v.2 (Fin.last (k + n)) = 0) ∧ IsBadAt G (simplexMembers ρ s) (0, y))
  rw [hρ]
  refine and_congr_right fun hp ↦ ?_
  have he := mem_union_simplexMembers ρ hp.1
  have he' : ((0, y) : Canon.Bordism.Ambient (k + (n + 1))) ∈
      (simplexMembers ρ' s).base.union := (hk s).1 ▸ he
  simp only [IsBadAt, label_simplexMembers_of_mem _ he', label_simplexMembers_of_mem _ he,
    Option.some.injEq, forall_eq', (hk s).1,
    hv ⟨(toEuclid (k + (n + 1)) (0, y), s), (mem_union_stableTuple.1 he').2⟩
      ⟨(toEuclid (k + (n + 1)) (0, y), s), (mem_union_stableTuple.1 he).2⟩ rfl]

/-- **The parts at the births keep families with other paths of planes.** -/
theorem IsBirthSubpart.changePaths_mem
    (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
    (hZ : IsBirthSubpart π p Q B Z) {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (γ : C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex L.unop.len,
      PlanePath k (n + 1)))
    (h : HasEndsOf (z.1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len) γ) :
    changePaths (z.1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len) γ h ∈ Z.obj L :=
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len := z.1
  hZ.mem_of_values hB (ρ := σ) (ρ' := changePaths σ γ h) rfl
    (fun ⟨_, _⟩ ⟨_, _⟩ e ↦ by cases e; rfl) z.2

end Part

section Choice

variable {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π V).obj d).Subcomplex}

/-- The family at the end of a deformation. -/
abbrev endFamily {S : SimplexData (Z : SSet)} (last : S.Stage) {L : SimplexCategoryᵒᵖ}
    (D : S.Data L) : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
  (S.toSimplex (last.deform (fun _ ↦ 1) D)).1

/-- Paths of planes at given times for data of a part, with the ends of the labels at the end of a
deformation, which depend on the simplices alone, are natural and keep the part. -/
structure PathChoice (Z : ((markedTangles π V).obj d).Subcomplex) (S : SimplexData (Z : SSet))
    (last : S.Stage) where
  /-- The paths. -/
  path : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex L.unop.len, PlanePath k n)
  /-- They have the ends of the labels. -/
  hasEnds : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    HasEndsOf (endFamily last D) (path w D)
  /-- The families with these paths are in the part. -/
  mem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    changePaths _ (path w D) (hasEnds w D) ∈ Z.obj L
  /-- The paths depend on the simplices alone. -/
  congr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → ∀ x, path w D x = path w D' x
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) y
    (s : ExtSimplex L'.unop.len),
    path (w ∘ f.unop.toOrderHom) (S.comap f D) (y, s) =
      path w D (y, ExtSimplex.map f.unop.toOrderHom s)

namespace PathChoice

variable {S : SimplexData (Z : SSet)} {last : S.Stage} (C : PathChoice Z S last)

/-- **The deformation by the paths.** -/
def stage : S.Stage where
  deform w D := S.choose ⟨_, C.mem w D⟩
  congr := fun {_} w {D D'} h ↦ (S.toSimplex_choose _).trans <| Eq.trans
    (Subtype.ext (changePaths_congr (endFamily last D) (C.path w D) (C.hasEnds w D)
      (h' := C.hasEnds w D') (congrArg Subtype.val (last.congr _ h)) (C.congr w h)))
    (S.toSimplex_choose _).symm
  natural := fun {_ _} f w D ↦ (S.toSimplex_choose _).trans <| Eq.trans
    (Subtype.ext (changePaths_spatial (endFamily last D) (C.path w D) (C.hasEnds w D)
      f.unop.toOrderHom (σ' := endFamily last (S.comap f D))
      (h' := C.hasEnds _ (S.comap f D))
      (congrArg Subtype.val (last.natural f (fun _ ↦ 1) D)) (C.natural f w D)))
    (congrArg ((Z : SSet).map f) (S.toSimplex_choose _).symm)

/-- Its values. -/
theorem toSimplex_stage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    (S.toSimplex (C.stage.deform w D)).1 = changePaths _ (C.path w D) (C.hasEnds w D) :=
  congrArg Subtype.val (S.toSimplex_choose ⟨_, C.mem w D⟩)

/-- **It starts at the end of the deformation** where the paths are those of its labels. -/
theorem toSimplex_stage_eq_self {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L)
    (h : ∀ q, C.path w D q.1 = ((endFamily last D).label q).1.2) :
    S.toSimplex (C.stage.deform w D) = S.toSimplex (last.deform (fun _ ↦ 1) D) :=
  Subtype.ext ((C.toSimplex_stage w D).trans (changePaths_eq_self _ _ _ h))

end PathChoice

end Choice

end TangleGeneral.Higher
