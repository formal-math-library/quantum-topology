import Canon.TangleGeneral.Higher.Proofs.Members.MovingMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.BirthCorner
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlippedBirth

/-!
# The covector at the axis turns around over the corner

Over the shifted corner the only critical point of the mirrored configuration in the boxes is a
minimum.  On the first axis a minimum asks nothing of the covectors, so the mark may move from one
which reads the rows to the one with the covector at the axis negated.  So the configurations of
pairs and the flipped mirrored ones have one corner, and are births and mirrored births over it.

## Main definitions

* `TangleGeneral.Higher.flipPath p v`: the marks from one to the flipped one.
* `TangleGeneral.Higher.cornerTurn`: the corner with marks along this path.

## Main results

* `TangleGeneral.Higher.exists_birth_and_mirroredBirth`: **births with one corner.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open CobordismGeneral
open HigherCat (extSimplexTop)
open CobordismLow.Local (pairIndex pairRegion pairCorner)
open CobordismGeneral.Generation (cubeRegion cubeFaces)
open CobordismGeneral.Values (mirrorRegion shiftVertices)
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap ofTang LabelledSimplex pathStart)
open TangleGeneral.Generation (GraphInBox chirality faceIntervals mirrorGrid)
open TangleGeneral.Values (shape shapeMap plane planeIndex cubeReading prefixFace
  prefixFace_mem_cubeFaces labelledFace faceValue cornerSlide_cut cornerStations_time shiftedCorner
  regionCorner IsBirth IsMirroredBirth)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- A critical point of the cubic of the second chirality below an eighth at time zero is a
strict minimum. -/
theorem deriv_deriv_mirroredProfile_pos {l : ℕ} (x : Fin (l + 1) → ℝ) {X : ℝ}
    (hd : deriv (fun t ↦ pairAxisProfile false (fun _ ↦ 0) (t, x)) X = 0)
    (h : pairAxisProfile false (fun _ ↦ 0) (X, x) < 1 / 8) :
    0 < deriv (deriv fun t ↦ pairAxisProfile false (fun _ ↦ 0) (t, x)) X := by
  rw [(deriv_pairAxisProfile false (fun _ ↦ 0) x X).2.1]
  rw [(deriv_pairAxisProfile false (fun _ ↦ 0) x X).1] at hd
  simp [chirality] at hd
  rcases sq_eq_one_iff.1 (show X ^ 2 = 1 by linarith) with rfl | rfl
  · norm_num [pairAxisProfile, chirality, CobordismLow.Sites.pairProfile] at h
  · norm_num [chirality]

variable {k n : ℕ} {p : Fin (n + 2)}

/-- At the first axis the signed squares and a positive square along it are positive definite. -/
theorem axisSquares_pos (hp : (p : ℕ) = 0) {m : ℝ} (hm : 0 < m) {x : Fin (n + 2) → ℝ}
    (hx : x ≠ 0) : 0 < x p * x p * m + ∑ i, 2 * axisSign p i * x i * x i := by
  have hterm : ∀ i, 0 ≤ 2 * axisSign p i * x i * x i := fun i ↦ by
    have : ¬ i < p := fun h ↦ by simp [Fin.lt_def, hp] at h
    rcases eq_or_ne i p with rfl | hi
    · simp [axisSign_self]
    · simp [axisSign, this, hi, mul_assoc, mul_self_nonneg]
  rcases eq_or_ne (x p) 0 with h0 | h0
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hx
    have hbp : b ≠ p := fun e ↦ hb (e ▸ h0)
    have hlt : ¬ b < p := fun h ↦ by simp [Fin.lt_def, hp] at h
    have : 0 < ∑ i, 2 * axisSign p i * x i * x i :=
      Finset.sum_pos' (fun i _ ↦ hterm i) ⟨b, Finset.mem_univ b, by
        simp only [axisSign, hlt, hbp, ↓reduceIte, mul_one, mul_assoc]
        exact mul_pos two_pos (mul_self_pos.2 hb)⟩
    simpa [h0] using this
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_self_pos.2 h0) hm)
      (Finset.sum_nonneg fun i _ ↦ hterm i)

/-- **At the first axis a member with only minima in the boxes lies in the first step with any
mark.** -/
theorem Member.IsFlatBirth.tangle_constMark_mem_of_minima
    {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    {M : Member k (n + 1) L.unop.len} {μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
    {I : ∀ i, IntSimplex (d.unop i).len L.unop.len} (h : M.IsFlatBirth p μ)
    (hμ : ContDiff ℝ ∞ μ) (hP : IsPairPlaced (j := k + n) I μ) (hp : (p : ℕ) = 0)
    (hI : M.sheet.IsPlaced I) (v : Mark k (n + 1)) {i : ℕ} (hi : 1 ≤ i)
    (hmin : ∀ (s : ExtSimplex L.unop.len) X, deriv (fun t ↦ μ (t, s.1)) X = 0 →
      GraphInBox (m := k + n) I s X (μ (X, s.1)) → 0 < deriv (deriv fun t ↦ μ (t, s.1)) X) :
    (markedPart k (n + 1) i).Mem
      (((constMark k (n + 2) v).app d).app L (M.sheet.tangle hI)) := by
  refine Member.tangle_constMark_mem_of_bases hI v fun s ↦ ?_
  obtain ⟨M', A, hA, halign, hflat, hh, hpath⟩ := h.exists_aligned hμ s
  have hI' := (hP.isBirthPlaced halign hflat hh).isPlaced_sheet hμ halign hh
  refine ⟨M', A, hI', hA, hpath, fun s' e z hz f hf c hc hcrit ↦ ?_⟩
  have he := (isTangFamily_simplexMembers _).mem_union hz
  have hbox := ((Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 he).2).1
  obtain ⟨X, T, hx, hd, -, hH, -⟩ := exists_axis_criticalData_birth hμ hh s'
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨τ, hτ⟩ := ((Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hq).2).2
      exact ⟨τ, (congrArg Prod.snd
        ((prependTimesEquiv k (n + 2)).symm_apply_apply q)).trans hτ⟩)
    hf hc hcrit (readLabels z.1.1.2 f)
  rw [coordVector, ContinuousLinearEquiv.symm_apply_apply] at hx
  have hbox' : (M'.point (Pi.single p X, s'.1), s') ∈ boxFamily I := by
    rw [← hx]
    exact hbox
  obtain ⟨-, -, hgraph⟩ := M'.graphInBox_of_slope_eq_zero (I := I) hμ halign hflat hh
    (τ := Pi.single p X) hbox' ((M'.slope_eq_zero_iff_axis hμ hh (Pi.single p X) s'.1).2
      ⟨by simp, by simpa using hd⟩)
  rw [Pi.single_eq_same] at hgraph
  have hm := hmin s' X hd hgraph
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  refine (CriticalData.isInFiltration_succ _).2 (Or.inl ⟨0, by omega,
    isMorse_of_labels (Generation.isRegular_criticalData hc.contDiffAt_snd _) (Nat.zero_le _)
      (f := 0) (fun x hx0 ↦ absurd (funext fun b ↦ b.elim0) hx0) fun u _ hu ↦ ?_⟩)
  rw [hH]
  exact axisSquares_pos hp hm ((map_ne_zero_iff T T.injective).2 hu)

/-- **The marks from one to the one with the covector at the axis negated.** -/
def flipPath (p : Fin (n + 1)) (v : Mark k n) : C(unitInterval, Mark k n) :=
  ⟨fun u ↦ (Function.update v.1 p ((1 - 2 * (u : ℝ)) • v.1 p), v.2),
    (continuous_const.update p
      ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).smul
        continuous_const)).prodMk continuous_const⟩

/-- The path starts at the mark. -/
theorem flipPath_zero (p : Fin (n + 1)) (v : Mark k n) : flipPath p v 0 = v := by
  simp [flipPath]

/-- It ends at the flipped mark. -/
theorem flipPath_one (p : Fin (n + 1)) (v : Mark k n) : flipPath p v 1 = flipAxis p v := by
  norm_num [flipPath, flipAxis]

variable {S : SSet.{0}} (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0})) (v : Mark k (n + 1))

/-- The marks along the edge of the parameters. -/
def flipMarks : (S ⊗ Δ[1] : SSet.{0}) ⟶
    ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)) where
  app L := TypeCat.ofHom fun z ↦ (flipPath p v).comp (Labels.Labelled.param z.2)
  naturality L L' f := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ContinuousMap.ext fun q ↦ ?_
    exact congrArg (fun x ↦ flipPath p v (Set.projIcc (0 : ℝ) 1 zero_le_one x))
      (ExtSimplex.affine_map f.unop.toOrderHom
        (fun j ↦ (((SSet.stdSimplex.objEquiv z.2).toOrderHom j : ℕ) : ℝ)) q).symm

/-- The mirrored configurations with moving marks. -/
def turningTangles :
    (shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight (S ⊗ Δ[1]) ⟶
      markedTangles (k := k) (n := n + 2) (baseMap 0 k (n + 2)) (Mark k (n + 1)) :=
  movingMark (k := k) (n := n + 2)
    (mirrorConfigurationTang (SemiCartesianMonoidalCategory.fst S Δ[1] ≫ ι))
    (flipMarks (p := p) v)

variable (hp : (p : ℕ) = 0)

/-- Over a shifted face of the corner the last intervals of the mirrored configuration end by
an eighth. -/
theorem mirrorCorner_le {j l : ℕ} {J : (Fin 2 → SimplexCategory)ᵒᵖ} (g : op pairIndex ⟶ J)
    (h : labelledFace g ∈ pairCorner) (s : ExtSimplex l) :
    (faceIntervals (mirrorGrid j) (prefixFace j (shiftVertices.op ≫ g)).unop l
      (Fin.last (j + 1))).b (Fin.last _) s ≤ 1 / 8 := by
  obtain ⟨u, hu, hu'⟩ := cornerSlide_cut (prefixFace j g).unop (Fin.last (j + 1)) 1 rfl
    (Fin.last _)
  have e := congrArg (fun T : IntSimplex _ 0 ↦ T.b (Fin.last _) ⟨Pi.single 0 1, by simp⟩)
    (Values.cornerSlide_finish (prefixFace j g).unop (Fin.last (j + 1)))
  rw [← Values.prefixFace_comp_left shiftVertices j g] at e
  refine le_trans (e.symm.trans (hu' _).2).le ?_
  simp only [fun c ↦ (cornerStations_time c u).2]
  rcases (by decide : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1) u
    (Values.lastTime_ne_top (prefixFace_mem_cubeFaces j h) hu) with rfl | rfl <;>
    norm_num <;> linarith

include hp in
/-- Where the last intervals end by an eighth they lie in every step above the first. -/
theorem turningTangles_mem_of_le {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (x : ((shape (cubeFaces (k + n) mirrorRegion)).toDiagram.obj K).obj L)
    (y : (S ⊗ Δ[1] : SSet.{0}).obj L) {i : ℕ} (hi : 1 ≤ i)
    (hx : ∀ s : ExtSimplex L.unop.len, (faceIntervals (mirrorGrid (k + n)) x.1.unop L.unop.len
      (Fin.last (k + n + 1))).b (Fin.last _) s ≤ 1 / 8) :
    (markedPart k (n + 1) i).Mem (((turningTangles ι v).app K).app L (x, y)) := by
  refine Member.tangle_movingMark_mem_of_bases (k := k) (n := n + 1) (d := K) (L := L)
    (M := (pairFamily (SemiCartesianMonoidalCategory.fst S Δ[1] ≫ ι) false).member y)
    (isPlacedOver_mirrorFamily _ x y) ((flipPath p v).comp (Labels.Labelled.param y.2))
    fun s ↦ ⟨_, ContinuousLinearMap.id ℝ _, isPlacedOver_mirrorFamily _ x y,
      Function.surjective_id, fun τ ↦ rfl, ?_⟩
  exact (isFlatBirth_pairFamily _ false y).tangle_constMark_mem_of_minima
    (contDiff_pairAxisProfile false contDiff_const) (isPairPlaced_mirrorGrid _ x.2) hp _ _ hi
    fun s' X hd hX ↦ deriv_deriv_mirroredProfile_pos s'.1 hd (hX.2.2.2.trans_le (hx s'))

include hp in
/-- On the shifted corner they lie in every step above the first. -/
theorem turningTangles_mem {J : (Fin 2 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (g : op pairIndex ⟶ J) (h : labelledFace g ∈ pairCorner) (y : (S ⊗ Δ[1] : SSet.{0}).obj L)
    {i : ℕ} (hi : 1 ≤ i) :
    (markedPart k (n + 1) i).Mem
      (((turningTangles ι v).app ((planeIndex (k + n)).op.obj J)).app L
        (⟨prefixFace (k + n) (shiftVertices.op ≫ g), prefixFace_mem_cubeFaces (k + n)
          (Values.labelledFace_shiftVertices_comp_mem g h)⟩, y)) :=
  turningTangles_mem_of_le ι v hp (K := (planeIndex (k + n)).op.obj J) _ y hi
    (mirrorCorner_le g h)

/-- The faces of the shifted corner in the cube, with a parameter. -/
def shiftedFaces (a : S _⦋0⦌) :
    (shape pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ (planeIndex (k + n)).op ⋙
      ((shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight (S ⊗ Δ[1])) where
  app J :=
    { app := fun L ↦ ↾fun z ↦
        (⟨prefixFace (k + n) (shiftVertices.op ≫ z.1.1), prefixFace_mem_cubeFaces (k + n)
          (Values.labelledFace_shiftVertices_comp_mem z.1.1 z.1.2)⟩,
          (SSet.const a : (Δ[1] : SSet.{0}) ⟶ S).app L z.2, z.2)
      naturality := fun L L' θ ↦ by
        ext z
        exact Prod.ext rfl (Prod.ext
          (NatTrans.naturality_apply (SSet.const a : (Δ[1] : SSet.{0}) ⟶ S) θ z.2) rfl) }
  naturality J J' u := by
    ext L z
    exact Prod.ext (Subtype.ext ((congrArg (prefixFace (k + n))
      (Category.assoc shiftVertices.op z.1.1 u).symm).trans
        (Values.prefixFace_comp_right (k + n) _ u))) rfl

/-- The shifted corner with marks turning around lies in a class on every face. -/
abbrev TurnsIn (a : S _⦋0⦌)
    (W : Local.Sub (markedTangles (k := k) (n := n + 2) (baseMap 0 k (n + 2)) (Mark k (n + 1)))) :
    Prop :=
  ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj J).obj L),
    W.Mem (((turningTangles ι v).app ((planeIndex (k + n)).op.obj J)).app L
      (((shiftedFaces (k := k) (n := n) a).app J).app L z))

variable {a : S _⦋0⦌}
  {W : Local.Sub (markedTangles (k := k) (n := n + 2) (baseMap 0 k (n + 2)) (Mark k (n + 1)))}

/-- A value of the shifted corner with marks turning around. -/
def cornerTurnValue (hW : TurnsIn ι v a W) {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((shape pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj J).obj L) :
    (W.toDiagram.obj ((planeIndex (k + n)).op.obj J)).obj L :=
  ⟨_, hW z⟩

/-- The values are natural in the parameters. -/
theorem cornerTurnValue_map (hW : TurnsIn ι v a W) {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (z : (((shape pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj J).obj L) :
    cornerTurnValue ι v hW
        ((((shape pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj J).map θ z) =
      (W.toDiagram.obj ((planeIndex (k + n)).op.obj J)).map θ (cornerTurnValue ι v hW z) := by
  apply Subtype.ext
  have e := NatTrans.naturality_apply ((turningTangles ι v).app ((planeIndex (k + n)).op.obj J)) θ
    (((shiftedFaces (k := k) (n := n) a).app J).app L z)
  have e' := NatTrans.naturality_apply ((shiftedFaces (k := k) (n := n) a).app J) θ z
  exact (congrArg (((turningTangles ι v).app ((planeIndex (k + n)).op.obj J)).app L') e').trans e

/-- The values are natural in the faces. -/
theorem cornerTurnValue_comp (hW : TurnsIn ι v a W) {J J' : (Fin 2 → SimplexCategory)ᵒᵖ}
    (u : J ⟶ J') {L : SimplexCategoryᵒᵖ}
    (z : (((shape pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj J).obj L) :
    cornerTurnValue ι v hW
        ((((shape pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).map u).app L z) =
      (W.toDiagram.map ((planeIndex (k + n)).op.map u)).app L (cornerTurnValue ι v hW z) := by
  apply Subtype.ext
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((turningTangles ι v).naturality ((planeIndex (k + n)).op.map u)) L)
    (((shiftedFaces (k := k) (n := n) a).app J).app L z)
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((shiftedFaces (k := k) (n := n) a).naturality u) L) z
  exact (congrArg (((turningTangles ι v).app ((planeIndex (k + n)).op.obj J')).app L) e').trans e

/-- **The shifted corner with marks turning around**, in the plane. -/
def cornerTurn (hW : TurnsIn ι v a W) :
    (shape pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      plane (k + n) W.toDiagram where
  app _ :=
    { app := fun _ ↦ TypeCat.ofHom fun z ↦ cornerTurnValue ι v hW z
      naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ (cornerTurnValue_map ι v hW θ) }
  naturality _ _ u := SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ (cornerTurnValue_comp ι v hW u)

/-- At an end of the edge the values are those of the configurations with the mark there. -/
theorem turningTangles_vertex {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
    (x : ((shape (cubeFaces (k + n) mirrorRegion)).toDiagram.obj K) _⦋0⦌) (a : S _⦋0⦌) (b : Fin 2) :
    ((turningTangles ι v).app K).app (op ⦋0⦌)
        (x, a, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ b)) =
      ((mirrorConfigurationTang ι ≫ constMark k (n + 2)
        (if b = 0 then v else flipAxis p v)).app K).app (op ⦋0⦌) (x, a) := by
  refine LabelledSimplex.ext_label rfl fun q hq hq' ↦ Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl)
  show flipPath p v (Labels.Labelled.param _ q.2) = if b = 0 then v else flipAxis p v
  have e : Labels.Labelled.param (L := op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ b)) q.2 =
      Set.projIcc (0 : ℝ) 1 zero_le_one ((b : ℕ) : ℝ) := by
    show Set.projIcc (0 : ℝ) 1 zero_le_one (ExtSimplex.affine _ q.2) = _
    rw [Equiv.apply_symm_apply]
    simp [ExtSimplex.affine, extSimplex_zero_val q.2]
  rw [e]
  fin_cases b
  · simp [flipPath_zero]
  · simp [flipPath_one]

/-- **At an end of the edge the turning corner is the shifted corner of the configurations with
the mark there.** -/
theorem shiftedCorner_comp_eq_cornerTurn (hW : TurnsIn ι v a W) (b : Fin 2)
    {C : (shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight S ⟶ W.toDiagram}
    (hC : C ≫ W.ι = mirrorConfigurationTang ι ≫
      constMark k (n + 2) (if b = 0 then v else flipAxis p v))
    {x : (shape mirrorRegion).toDiagram ⟶ plane (k + n) W.toDiagram}
    (hx : mapSpace.ofHom x =
      (cubeReading (k + n) (S := cubeFaces (k + n) mirrorRegion) le_rfl _).app _
        ((Local.member _ _ S).app (op ⦋0⦌) (a, mapSpace.ofHom C))) :
    shiftedCorner ≫ x = Local.insertAt _ (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ b) : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ cornerTurn ι v hW :=
  Values.ext_of_faceValue fun J g h ↦ by
    have hg' := Values.labelledFace_shiftVertices_comp_mem g h
    refine Eq.trans (show _ = faceValue (mapSpace.ofHom x) (shiftVertices.op ≫ g) hg' from rfl) ?_
    rw [hx]
    refine (Values.faceValue_cubeShapeMaps (k + n) mirrorRegion _ _ _ _).trans ?_
    rw [Values.member_app_vertex, Canon.mapSpace.precomp_ofHom]
    let xc : ((shape (cubeFaces (k + n) mirrorRegion)).toDiagram.obj
        ((planeIndex (k + n)).op.obj J)) _⦋0⦌ :=
      ⟨prefixFace (k + n) (shiftVertices.op ≫ g), prefixFace_mem_cubeFaces (k + n) hg'⟩
    refine Eq.trans (congrArg (fun B ↦ (C.app _).app (op ⦋0⦌) (xc, B))
      (Values.map_const_self a)) (Subtype.ext ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hC
      ((planeIndex (k + n)).op.obj J)) (op ⦋0⦌)) (show (((shape (cubeFaces (k + n)
        mirrorRegion)).toDiagram ⋙ tensorRight S).obj ((planeIndex (k + n)).op.obj J)) _⦋0⦌ from
          (xc, a))).trans ?_
    exact ((turningTangles_vertex ι v xc a b).symm.trans (congrArg
      (fun B ↦ ((turningTangles ι v).app _).app (op ⦋0⦌) (xc, B, _))
        (Values.map_const_self a).symm) :)

variable (hn : (p : ℕ) ≤ n) (hv : ReadsRows p v)

include hp in
/-- **At the first axis the configuration of a pair and the flipped mirrored one are a birth and a
mirrored birth with one corner.** -/
theorem exists_birth_and_mirroredBirth (a : S _⦋0⦌) :
    ∃ (u : (shape pairRegion).toDiagram ⟶
        plane (k + n) (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram)
      (u' : (shape mirrorRegion).toDiagram ⟶
        plane (k + n) (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram),
      mapSpace.ofHom u =
          (cubeReading (k + n) (s := pairRegion) (S := cubeRegion (k + n)) le_rfl _).app _
            ((Local.member _ _ S).app (op ⦋0⦌) (a, mapSpace.ofHom (pairBirthCells ι hn hv))) ∧
        mapSpace.ofHom u' =
          (cubeReading (k + n) (S := cubeFaces (k + n) mirrorRegion) le_rfl _).app _
            ((Local.member _ _ S).app (op ⦋0⦌) (a, mapSpace.ofHom (flippedBirthCells ι hn hv))) ∧
        IsBirth u ∧ IsMirroredBirth u' ∧
          SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ u')) =
            SSet.π₀.mk (regionCorner (mapSpace.ofHom u)) := by
  obtain ⟨u, hu, hbirth⟩ := exists_isBirth_pairBirthCells ι hn hv a
  obtain ⟨u', hu', hmirror⟩ := exists_isMirroredBirth_flippedBirthCells ι hn hv a
  obtain ⟨w, hw⟩ := Canon.mapSpace.ofHom_surjective
    ((cubeReading (k + n) (S := cubeFaces (k + n) mirrorRegion) le_rfl _).app _
      ((Local.member _ _ S).app (op ⦋0⦌) (a, mapSpace.ofHom (mirroredBirthCells ι hn hv))))
  refine ⟨u, u', hu, hu', hbirth, hmirror,
    Eq.trans ?_ (π₀_mk_corner_pairBirthCells ι hn hv a hu hw)⟩
  let G := cornerTurn ι v (a := a) (W := markedPart k (n + 1) ((p : ℕ) + 2))
    fun z ↦ turningTangles_mem ι v hp z.1.1 z.1.2 _ (by omega)
  let e : Fin 2 → ((shape pairCorner).toDiagram ⟶
      plane (k + n) (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram) := fun b ↦
    Local.insertAt _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ b) :
      (Δ[1] : SSet.{0}) _⦋0⦌) ≫ G
  have he : SSet.π₀.mk (mapSpace.ofHom (e 0)) = SSet.π₀.mk (mapSpace.ofHom (e 1)) := by
    refine Canon.mapSpace.π₀_mk_ofHom_of_homotopy G (fun J ↦ ?_) fun J ↦ ?_
    all_goals
      refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      refine congrArg (fun y ↦ (G.app J).app L y) (Prod.ext rfl ?_)
      refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun q ↦ ?_)))
      first
        | exact SSet.ι₀_app_snd_apply x q
        | exact SSet.ι₁_app_snd_apply x q
  rw [shiftedCorner_comp_eq_cornerTurn ι v _ 1 (by simpa using flippedBirthCells_ι ι hn hv) hu',
    shiftedCorner_comp_eq_cornerTurn ι v _ 0 (by simpa using mirroredBirthCells_ι ι hn hv) hw]
  exact he.symm

end TangleGeneral.Higher

end
