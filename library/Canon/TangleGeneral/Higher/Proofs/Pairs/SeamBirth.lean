import Canon.TangleGeneral.Higher.Proofs.Pairs.ExchangeSeam
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ExchangeExport

/-!
# The corner of flat births is that of the cubic

The seam ends at the intervals of the configuration of a pair and at a flat birth over the plane of
the horizontal axes.  So in whatever receives a class with the step two above the number of negative
squares the corner of old data whose values are such a flat birth is joined to that of the cubic.

## Main results

* `TangleGeneral.Values.edgePlane_solidLevel`: the plane of the three directions of the tangles.
* `TangleGeneral.Higher.π₀_mk_eq_corner`: **the corner of flat births.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord
open CobordismLow (MovingGrid)
open CobordismLow.Local (pairIndex pairCorner)
open CobordismLow.Sites (pairGrid)
open CobordismGeneral.Generation (prefixGrid)
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Equal numbers of earlier directions give the same index of the plane. -/
theorem planeIndex_comap {a b : ℕ} (h : a = b) :
    planeIndex a ⋙ Pi.comap (fun _ ↦ SimplexCategory) (Fin.cast (show b + 2 = a + 2 by omega)) =
      planeIndex b := by
  subst h
  rfl

/-- The last two of the three directions of the tangles are the last two. -/
theorem consIndex_comp_solidLevel (j m : ℕ) :
    consIndex (.mk 1) 2 ⋙ solidLevel j m = planeIndex (j + 1 + m) :=
  (congrArg (· ⋙ Pi.comap (fun _ ↦ SimplexCategory) (Fin.cast (solidLevel_count j m)))
    (planeIndex_succ (j + m)).symm).trans (planeIndex_comap (Nat.add_right_comm j m 1))

/-- **The edge plane of the three directions of the tangles is the plane.** -/
theorem edgePlane_solidLevel (j m : ℕ) (X : Local.Diagram (j + 1 + (m + 2))) :
    edgePlane ((solidLevel j m).op ⋙ X) = plane (j + 1 + m) X :=
  congrArg (fun F : (Fin 2 → SimplexCategory) ⥤ (Fin (j + 1 + (m + 2)) → SimplexCategory) ↦
    F.op ⋙ X) (consIndex_comp_solidLevel j m)

variable {p : Fin 2 → SimplexCategory} (D : MovingGrid PUnit.{1} fun r ↦ (p r).len)
  {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op p ⟶ J)

/-- Before the last two directions a face with the cube in front has the walls. -/
theorem prefixGrid_prefixFace_side : ∀ (N : ℕ) (i : Fin (N + 2)), (i : ℕ) < N →
    ∀ t : Fin (((planeIndex N).obj J.unop i).len + 1), ∃ x : Fin 2, (x : ℕ) = t ∧
      (prefixGrid D N).lo i (((prefixFace N f).unop i).toOrderHom t) PUnit.unit =
          (![-9, 8] : Fin 2 → ℝ) x ∧
        (prefixGrid D N).hi i (((prefixFace N f).unop i).toOrderHom t) PUnit.unit =
          (![-8, 9] : Fin 2 → ℝ) x := by
  intro N
  induction N with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro i h t
    induction i using Fin.cases with
    | zero => exact ⟨t, rfl, rfl, rfl⟩
    | succ i => exact ih i (by simpa using h) t

/-- In the last two directions it has the intervals at the vertices of the face. -/
theorem prefixGrid_prefixFace_last : ∀ (N : ℕ) (i : Fin (N + 2)) (r : Fin 2), (i : ℕ) = N + r →
    ∀ t : Fin (((planeIndex N).obj J.unop i).len + 1), ∃ x : Fin ((J.unop r).len + 1),
      (x : ℕ) = t ∧
      (prefixGrid D N).lo i (((prefixFace N f).unop i).toOrderHom t) PUnit.unit =
          D.lo r ((f.unop r).toOrderHom x) PUnit.unit ∧
        (prefixGrid D N).hi i (((prefixFace N f).unop i).toOrderHom t) PUnit.unit =
          D.hi r ((f.unop r).toOrderHom x) PUnit.unit := by
  intro N
  induction N with
  | zero =>
    intro i r h t
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨t, rfl, rfl, rfl⟩
  | succ N ih =>
    intro i r h t
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact ih i r (by simp at h; omega) t

end TangleGeneral.Values

namespace TangleGeneral.Higher

open HigherTangle
open TangleGeneral.Generation (pairIntervals)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous (constMark markedTangles)
open TangleGeneral.Values (edgePlane shape plane planeIndex labelledFace faceValue
  solidLevel memberTangles memberStep exchangeMark cubicCorner
  seamIntervals seamTime_ends seamScale seamGrid_zero seamGrid_one seamGrid_two ModelTheory
  graphDir graphAlong graphTurn prefixFace edgePlane_solidLevel)

variable {j m c : ℕ} {ε : Fin m → ℝ} (h : IsTailSigns ε c)

/-- **At the end of the edge the intervals are those of the configuration of a pair.** -/
theorem seamIntervals_end {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
    (i : Fin (j + 1 + (m + 2))) (t : Fin (((planeIndex (j + 1 + m)).obj J.unop i).len + 1))
    (t' : Fin (((solidLevel j m).obj ((consIndex (.mk 1) 2).obj J.unop) i).len + 1))
    (ht : (t : ℕ) = t') (s : ExtSimplex 0) :
    (pairIntervals (prefixFace (j + 1 + m) f).unop 0 i).a t s =
        ((seamIntervals j m c (seamVertices f) i).spatial fun _ : Fin 1 ↦ 1).a t' s ∧
      (pairIntervals (prefixFace (j + 1 + m) f).unop 0 i).b t s =
        ((seamIntervals j m c (seamVertices f) i).spatial fun _ : Fin 1 ↦ 1).b t' s := by
  set σ := ExtSimplex.map (fun _ : Fin 1 ↦ (1 : Fin 2)) s
  have hσ : σ.1 1 = 1 := by
    have hs := s.2
    rw [Fin.sum_univ_one] at hs
    simp [σ, ExtSimplex.map, ExtSimplex.pushforward, hs]
  show (prefixGrid (pairGrid PUnit.{1}) (j + 1 + m)).lo i
      (((prefixFace (j + 1 + m) f).unop i).toOrderHom t) PUnit.unit =
      (seamIntervals j m c (seamVertices f) i).a t' σ ∧
    (prefixGrid (pairGrid PUnit.{1}) (j + 1 + m)).hi i
      (((prefixFace (j + 1 + m) f).unop i).toOrderHom t) PUnit.unit =
      (seamIntervals j m c (seamVertices f) i).b t' σ
  rcases lt_or_ge (i : ℕ) (j + m) with hi | hi
  · obtain ⟨x, hx, e₁, e₂⟩ :=
      Values.prefixGrid_prefixFace_side (pairGrid PUnit.{1}) f (j + 1 + m) i (by omega) t
    obtain ⟨x', hx', e₃, e₄⟩ := Values.nestedIntervals_side (Values.seamSide m c)
      ((Values.seamGrid.reindex (seamVertices f)).pull ![0, 1]) (j + m)
      (Fin.cast (Values.solidLevel_count j m) i) hi t'
    obtain rfl : x = x' := Fin.ext (by omega)
    have hd : Values.seamStage c (j + m - (i : ℕ)) ≤ 2 := by
      unfold Values.seamStage
      split_ifs <;> omega
    rw [e₁, e₂]
    refine ⟨Eq.symm ((congrFun e₃ σ).trans ?_), Eq.symm ((congrFun e₄ σ).trans ?_)⟩
    all_goals
      simp only [Values.seamSide, IntSimplex.conv, Values.smoothTransition_affine_seamPhase,
        Fin.val_cast, hσ, (seamTime_ends hd).2]
      simp
      rfl
  · obtain ⟨r, hr⟩ : ∃ r : Fin 3, (i : ℕ) = j + m + r :=
      ⟨⟨i - (j + m), by omega⟩, by simp; omega⟩
    obtain ⟨x', hx', e₃, e₄⟩ :=
      (Values.seamIntervals_last (c := c) (seamVertices f) i r hr σ).2 t'
    rw [e₃, e₄, hσ]
    induction r using Fin.cases with
    | zero =>
      simp only [Fin.val_zero] at hr
      obtain ⟨x, hx, e₁, e₂⟩ :=
        Values.prefixGrid_prefixFace_side (pairGrid PUnit.{1}) f (j + 1 + m) i (by omega) t
      obtain rfl : x = x' := Fin.ext (by omega)
      rw [e₁, e₂]
      exact ⟨(seamGrid_zero x 1).1.symm, (seamGrid_zero x 1).2.symm⟩
    | succ r =>
      simp only [Fin.val_succ] at hr
      obtain ⟨x, hx, e₁, e₂⟩ :=
        Values.prefixGrid_prefixFace_last (pairGrid PUnit.{1}) f (j + 1 + m) i r (by omega) t
      obtain rfl : x = x' := Fin.ext (by omega)
      rw [e₁, e₂]
      have hT : seamScale 1 = 1 := by
        rw [seamScale, (seamTime_ends (show 1 ≤ 2 by norm_num)).2]
        norm_num
      fin_cases r
      · exact ⟨(seamGrid_one ((f.unop 0).toOrderHom x) 1).1.symm,
          (seamGrid_one ((f.unop 0).toOrderHom x) 1).2.symm⟩
      · refine ⟨Eq.symm ((seamGrid_two ((f.unop 1).toOrderHom x) 1).1.trans ?_),
          Eq.symm ((seamGrid_two ((f.unop 1).toOrderHom x) 1).2.trans ?_)⟩ <;>
        · rw [hT, one_mul]
          rfl

section Corner

variable {S : Sub (memberTangles j m)} {X : Local.Diagram (j + 1 + (m + 2))}
  (y : S.toDiagram ⟶ X) (hS : memberStep j m (c + 2) ≤ S)
  (v : Mark (j + 1) (m + 1)) {M : Member (j + 1) (m + 1) 0}
  (hM : M.IsFlatBirth h.axis (pairAxisProfile true fun _ ↦ 0))
  (hdir : ∀ s : ExtSimplex 0, M.dir s.1 = graphDir j (m + 1))
  (halong : ∀ s : ExtSimplex 0, M.along s.1 = graphAlong j (m + 1))
  (hturn : ∀ q, M.turn q = graphTurn j (m + 1) q.2)

include hM hdir halong hturn in
/-- A flat birth with this plane and turn has the data of the end of the seam. -/
theorem sameOn_seamMember_one :
    ((seamMember (j := j) h).spatial fun _ : Fin 1 ↦ 1).SameOn M := by
  refine ⟨fun s ↦ (hdir s).symm, fun s ↦ (halong s).symm, fun τ s ↦ ?_,
    funext fun q ↦ (hturn q).symm⟩
  have hb := isFlatBirth_seamHeight (j := j) h (l := 0)
    (fun σ ↦ ExtSimplex.pushforward (fun _ : Fin 1 ↦ (1 : Fin 2)) σ)
    (ExtSimplex.pushforward (fun _ : Fin 1 ↦ (1 : Fin 2))).contDiff fun s ↦ by
      have hs := s.2
      rw [Fin.sum_univ_one] at hs
      simp [ExtSimplex.pushforward, hs]
  refine (hb.height_eq τ s).trans ((hM.height_eq τ s).trans ?_).symm
  rw [hdir]
  rfl

include h hS hM hdir halong hturn in
/-- **The corner of flat births is joined to a corner with the values of the cubic**: that of
every map out of the corner whose values are the member with the mark. -/
theorem π₀_mk_eq_corner {w₀ : Mark (j + 1) (m + 1)} (hw₀ : AllowsCubic h w₀)
    (hp : IsSeamPath h w₀ v)
    (u₀ : (shape pairCorner).toDiagram ⟶ edgePlane ((solidLevel j m).op ⋙ X))
    (hu₀ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      ∃ (hc : Values.IsSolidModel (Values.cubicGrid.reindex (seamVertices f))
          Values.cornerCubicHeight)
        (z : (S.toDiagram.obj (seamIndex j m J)) _⦋0⦌),
        z.1 = (Values.markedMember ε w₀ hc h.abs_eq).app (op ⦋0⦌) (fun _ ↦ (0 : ℝ)) ∧
        faceValue (mapSpace.ofHom u₀) f hf = (y.app _).app (op ⦋0⦌) z)
    {w : (shape pairCorner).toDiagram ⟶ plane (j + 1 + m) X}
    (hw : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
      (hf : labelledFace f ∈ pairCorner),
      ∃ (hT : M.sheet.IsPlaced (pairIntervals (prefixFace (j + 1 + m) f).unop 0))
        (z : (S.toDiagram.obj ((planeIndex (j + 1 + m)).op.obj J)) _⦋0⦌),
        z.1 = ((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌) (M.sheet.tangle hT) ∧
        faceValue (mapSpace.ofHom w) f hf = (y.app _).app (op ⦋0⦌) z) :
    SSet.π₀.mk (mapSpace.ofHom (u₀ ≫ eqToHom (edgePlane_solidLevel j m X))) =
      SSet.π₀.mk (mapSpace.ofHom w) := by
  -- the values of the corner, along equal indices of the plane
  have key : ∀ (P : (Fin 2 → SimplexCategory) ⥤ (Fin (j + 1 + (m + 2)) → SimplexCategory))
      (hP : consIndex (.mk 1) 2 ⋙ solidLevel j m = P)
      (u : (shape pairCorner).toDiagram ⟶ P.op ⋙ X),
      (∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
        (_ : labelledFace f ∈ pairCorner),
        ∃ (T : ∀ i, IntSimplex (P.obj J.unop i).len 0) (hT : M.sheet.IsPlaced T)
          (z : (S.toDiagram.obj (op (P.obj J.unop))) _⦋0⦌) (hf : labelledFace f ∈ pairCorner),
          (∀ i (t : Fin ((P.obj J.unop i).len + 1))
            (t' : Fin (((solidLevel j m).obj ((consIndex (.mk 1) 2).obj J.unop) i).len + 1))
            s, (t : ℕ) = t' →
              (T i).a t s =
                  ((seamIntervals j m c (seamVertices f) i).spatial fun _ : Fin 1 ↦ 1).a t' s ∧
                (T i).b t s =
                  ((seamIntervals j m c (seamVertices f) i).spatial fun _ : Fin 1 ↦ 1).b t' s) ∧
          z.1 = ((constMark (j + 1) (m + 2) v).app (op (P.obj J.unop))).app (op ⦋0⦌)
            (M.sheet.tangle hT) ∧
          faceValue (mapSpace.ofHom u) f hf = (y.app _).app (op ⦋0⦌) z) →
      SSet.π₀.mk (mapSpace.ofHom (u₀ ≫ eqToHom (congrArg
        (fun F : (Fin 2 → SimplexCategory) ⥤ (Fin (j + 1 + (m + 2)) → SimplexCategory) ↦
          F.op ⋙ X) hP))) = SSet.π₀.mk (mapSpace.ofHom u) := by
    rintro P rfl u hu
    refine (congrArg (fun φ ↦ SSet.π₀.mk (mapSpace.ofHom φ))
      (Category.comp_id u₀)).trans ?_
    refine π₀_mk_eq_of_seam h hw₀ v y hS hp u₀ u hu₀ fun f hf ↦ ?_
    obtain ⟨T, hT, z, _, hint, hz, hval⟩ := hu f hf
    refine ⟨M, T, hT, z, sameOn_seamMember_one h hM hdir halong hturn, fun i ↦ ?_, hz, hval⟩
    exact IntSimplex.ext (funext fun t ↦ funext fun s ↦ (hint i t t s rfl).1.symm)
      (funext fun t ↦ funext fun s ↦ (hint i t t s rfl).2.symm)
  refine key _ (Values.consIndex_comp_solidLevel j m) _ fun {J} f hf ↦ ?_
  obtain ⟨hT, z, hz, hval⟩ := hw f hf
  exact ⟨_, hT, z, hf, fun i t t' s ht ↦ seamIntervals_end f i t t' ht s, hz, hval⟩

end Corner

end TangleGeneral.Higher
