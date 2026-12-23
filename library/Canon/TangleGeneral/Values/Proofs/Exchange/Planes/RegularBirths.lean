import Canon.CobordismGeneral.Values.Proofs.LowerUnits.MirroredMember
import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.DegenerateValues
import Canon.TangleGeneral.Values.Proofs.Forced.Members

/-!
# The regular births in the bottom plane

Where models without critical points are allowed, the cubic over the intervals of the
configuration of a cancelling pair gives a map out of the configuration into the bottom plane, and
the reflected cubic one out of the mirrored configuration.  Their regular boxes and their long
boxes are degenerate, the latter after the cubic has lost its turns, and their bottom and top
edges idle.

## Main definitions

* `TangleGeneral.Values.planeBirth`, `planeMirror`: the two maps.

## Main results

* `TangleGeneral.Values.isBirth_planeBirth`, `isMirroredBirth_planeMirror`: **births.**
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherCat.Bridge
open CobordismLow (MovingGrid)
open CobordismLow.Sites (pairGrid pairProfile)
open CobordismLow.Local (pairIndex pairRegion)
open CobordismLow.DimensionTwo.DualPart (pairFace_mem)
open CobordismGeneral.Values (IsTransverse wholeGrid reflectGrid mirrorRegion pairFace_mem_mirror
  isTransverse_pairRegion isTransverse_mirrorRegion isTransverse_longFaces
  isTransverse_reflect_longFaces longBox_mem_longFaces bendingCubic bendingCubic_one_not_critical
  cubic_critical reflectCubic_critical isTransverse_wholeGrid_of_missed)
open CobordismGeneral.Generation (colour)
open Canon (mapSpace)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Values

/-- Transversality depends only on the intervals and the function at each parameter. -/
theorem isTransverse_congr {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {k : Fin 2 → ℕ}
    {D : MovingGrid P k} {f : ℝ × P → ℝ} (h : IsTransverse D f) (φ : Q → P)
    {D' : MovingGrid Q k} {f' : ℝ × Q → ℝ}
    (hD : ∀ r y v, D'.lo r y v = D.lo r y (φ v) ∧ D'.hi r y v = D.hi r y (φ v))
    (hf : ∀ X v, f' (X, v) = f (X, φ v)) : IsTransverse D' f' := by
  have hspan : ∀ v t, t ∈ D'.span v → t ∈ D.span (φ v) := fun v t ht r ↦
    ⟨(hD r 0 v).1 ▸ (ht r).1, (hD r _ v).2 ▸ (ht r).2⟩
  refine ⟨fun y v t ht hy ↦ ?_, fun y v t ht hy hd ↦ ?_, fun v t ht ↦ ?_⟩
  · exact hf (t 0) v ▸ h.first y _ t (hspan v t ht) ((hD 0 y v).1 ▸ (hD 0 y v).2 ▸ hy)
  · exact hf (t 0) v ▸ h.second y _ t (hspan v t ht) ((hD 1 y v).1 ▸ (hD 1 y v).2 ▸ hy)
      (by simpa only [hf] using hd)
  · exact hf (t 0) v ▸ h.bound _ t (hspan v t ht)

/-- Intervals moving to themselves stay. -/
theorem planeMove_self {k : Fin 2 → SimplexCategory} (D : MovingGrid PUnit fun r ↦ (k r).len)
    (r : Fin 2) (y : Fin ((k r).len + 1)) (v : I) :
    (planeMove D D).lo r y v = D.lo r y ⟨⟩ ∧ (planeMove D D).hi r y v = D.hi r y ⟨⟩ := by
  simp only [planeMove, MovingGrid.comap, MovingGrid.mix, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  constructor <;> ring

/-- Intervals which stay are transverse while they stay. -/
theorem isTransverse_planeMove_self {k : Fin 2 → SimplexCategory}
    {D : MovingGrid PUnit fun r ↦ (k r).len} {f : ℝ → ℝ} (h : IsTransverse D fun x ↦ f x.1) :
    IsTransverse (planeMove D D) fun x ↦ f x.1 :=
  isTransverse_congr h (fun _ ↦ ⟨⟩) (fun r y v ↦ planeMove_self D r y v) fun _ _ ↦ rfl

/-- A map out of a multi-index with one label keeps it. -/
theorem isSome_colour_vertexIndex {k k' : Fin 2 → SimplexCategory} (g : k' ⟶ k) :
    (colour (CobordismLow.Local.vertexIndex 1 g)).isSome :=
  (CobordismGeneral.Generation.isSome_colour_iff _).2
    (CobordismLow.Local.mem_labels.2 fun e ↦ Fin.succ_ne_zero (0 : Fin 1) e)

/-- The intervals of a face. -/
abbrev selectedGrid {P : Type} [TopologicalSpace P] {k : Fin 2 → SimplexCategory}
    (D : MovingGrid P fun r ↦ (k r).len) {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op k ⟶ J) :
    MovingGrid P fun r ↦ (J.unop r).len :=
  D.reindex fun r ↦ (f.unop r).toOrderHom

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} {ε : ℝ}

section Face

variable {P : Fin 2 → SimplexCategory} {g : ℝ → ℝ} {t : Faces P}
  {D : MovingGrid PUnit fun r ↦ (P r).len}

/-- **Degenerate values at a face.**  Where the graph may lose its turns and then the intervals
of one direction become whole, the value is degenerate in that direction up to paths. -/
theorem exists_degenerate_face (hτ : τ.AllowsRegular) (hε : |ε| = 1)
    (hm : IsShapeModel τ (appendZeroFunctor 2 1) t (planeSolid D D)
      (movingHeight ε fun x ↦ g x.1))
    {k k' : Fin 2 → SimplexCategory} (f : op P ⟶ op k) (hf : labelledFace f ∈ t)
    (θ : k ⟶ k') (θ' : k' ⟶ k) (s : Fin 2)
    (hid : ∀ r, r ≠ s → ∀ y, (θ' r).toOrderHom ((θ r).toOrderHom y) = y) {g₁ : ℝ × ℝ → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (h₀ : ∀ X, g₁ (X, 0) = g X)
    (htr : IsTransverse (planeMove (selectedGrid D f) (selectedGrid D f))
      fun x ↦ g₁ (x.1, (x.2 : ℝ)))
    (h₁ : IsTransverse (wholeGrid (selectedGrid D f) s) fun x ↦ g₁ (x.1, 1)) :
    ∃ z : ((bottomPlane Z).obj (op k')) _⦋0⦌,
      SSet.π₀.mk (show ((bottomPlane Z).obj (op k)) _⦋0⦌ from
          (hm.faceValues f hf).app (op ⦋0⦌) fun _ ↦ (0 : ℝ)) =
        SSet.π₀.mk (((bottomPlane Z).map θ.op).app (op ⦋0⦌) z) := by
  have hσ0 : ε ≠ 0 := fun e ↦ by simp [e] at hε
  have hb := isSolidModel_planeHeight (D₀ := selectedGrid D f) (D₁ := selectedGrid D f) hg₁ hε htr
  have hba : τ.Allowed (planeSolid (selectedGrid D f) (selectedGrid D f)) (movingHeight ε g₁) :=
    hτ hb fun x z _ _ ↦ ⟨1, by simp [fderiv_movingHeight hg₁, hσ0]⟩
  have hs₀ := Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))
  have hs₁ := Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ))
  obtain ⟨z, hz⟩ := exists_degenerate_plane (g := fun X ↦ g₁ (X, 1)) hτ
    (hg₁.comp (contDiff_id.prodMk contDiff_const)) hε θ θ'
    (isTransverse_planeMove_whole (D := selectedGrid D f) (f := fun X ↦ g₁ (X, 1)) s h₁)
    (fun r y ↦ by
      rcases eq_or_ne r s with rfl | hr
      · simp [wholeGrid]
      · simp [wholeGrid, hr, hid r hr])
    hb hba 1 (fun r y ↦ (planeSolid_ends _ _ r y).2.1) (fun r y ↦ (planeSolid_ends _ _ r y).2.2)
    (fun z ↦ by simp [movingHeight, CobordismGeneral.Values.planeHeight, hs₁])
  refine ⟨z, Eq.trans ?_ hz⟩
  refine (congrArg SSet.π₀.mk (τ.value_app_eq _ _ hb hba (0 : ℝ) (0 : ℝ) (fun r y ↦ ?_)
    (fun r y ↦ ?_) fun z ↦ ?_)).trans (τ.π₀_mk_value_app hb hba 0 1)
  · exact congrArg (fun G : SolidGrid ℝ _ ↦ G.lo r y 0) (planeSolid_reindex D D f.unop)
  · exact congrArg (fun G : SolidGrid ℝ _ ↦ G.hi r y 0) (planeSolid_reindex D D f.unop)
  · simp [movingHeight, CobordismGeneral.Values.planeHeight, hs₀, h₀]

end Face

section Pair

variable {g : ℝ → ℝ} {t : Faces pairIndex} {D : MovingGrid PUnit fun r ↦ (pairIndex r).len}
  (hτ : τ.AllowsRegular) (hε : |ε| = 1)
  (hm : IsShapeModel τ (appendZeroFunctor 2 1) t (planeSolid D D) (movingHeight ε fun x ↦ g x.1))
include hτ hε hm

/-- **A box where the graph may lose its turns is degenerate in the second direction.** -/
theorem isDegenerateBox_memberMap (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋1⦌ ⟶ ⦋2⦌)
    (h : CobordismLow.Local.face
      (d := CobordismLow.Local.Index.mk 1 (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1))
      (CobordismLow.DimensionTwo.DualPart.pairFace α β) ∈ t) {g₁ : ℝ × ℝ → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (h₀ : ∀ X, g₁ (X, 0) = g X)
    (htr : IsTransverse (planeMove (selectedGrid D (pairMap α β)) (selectedGrid D (pairMap α β)))
      fun x ↦ g₁ (x.1, (x.2 : ℝ)))
    (h₁ : IsTransverse (selectedGrid D (pairMap α β)) fun x ↦ g₁ (x.1, 1))
    (hturn : ∀ p z, z ∈ (selectedGrid D (pairMap α β)).span p →
      deriv (fun X ↦ g₁ (X, 1)) (z 0) = 0 → 1 / 100 ≤ |z 1 - g₁ (z 0, 1)|) :
    IsDegenerateBox (hm.memberMap 0) α β h :=
  exists_degenerate_face hτ hε hm (pairMap α β) h
    ((cellIndexFunctor 1 2).map ((𝟙 ⦋1⦌, SimplexCategory.σ (0 : Fin 1)) :
      ((⦋1⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)))
    ((cellIndexFunctor 1 2).map ((𝟙 ⦋1⦌, SimplexCategory.δ (0 : Fin 2)) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌))) 1
    (fun r hr y ↦ by
      obtain rfl : r = 0 := by omega
      rfl)
    hg₁ h₀ htr (h₁.wholeSecond hturn)

/-- **An edge whose box the graph misses is idle.** -/
theorem isIdleEdge_memberMap (hg : ContDiff ℝ ∞ g) (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋0⦌ ⟶ ⦋2⦌) (h)
    (htr : IsTransverse (selectedGrid D (pairMap α β)) fun x ↦ g x.1)
    (hmiss : ∀ p z, z ∈ (selectedGrid D (pairMap α β)).span p → 1 / 100 ≤ |z 1 - g (z 0)|) :
    IsIdleEdge (pairValue (mapSpace.ofHom (hm.memberMap 0)) α β h) :=
  exists_degenerate_face hτ hε hm (pairMap α β) h
    ((cellIndexFunctor 1 2).map ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)))
    ((cellIndexFunctor 1 2).map ((SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) 0
    (fun r hr y ↦ by
      obtain rfl : r = 1 := by omega
      rfl)
    (g₁ := fun x ↦ g x.1) (hg.comp contDiff_fst) (fun _ ↦ rfl) (isTransverse_planeMove_self htr)
    (isTransverse_wholeGrid_of_missed 0 htr hmiss)

end Pair

/-! ### The two births -/

/-- The cubic is smooth. -/
theorem contDiff_pairProfile_zero : ContDiff ℝ ∞ (pairProfile 0) := by
  unfold pairProfile
  fun_prop

/-- The reflected cubic is smooth. -/
theorem contDiff_pairProfile_neg : ContDiff ℝ ∞ fun X ↦ pairProfile 0 (-X) :=
  contDiff_pairProfile_zero.comp contDiff_neg

/-- The cubic is transverse on the faces of the configuration. -/
theorem isTransverse_selected_pairRegion {P : Type} [TopologicalSpace P]
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (hf : labelledFace f ∈ pairRegion) :
    IsTransverse (selectedGrid (pairGrid P) f) fun x ↦ pairProfile 0 x.1 :=
  isTransverse_pairRegion (CobordismLow.Local.vertexIndex 1 f.unop) hf
    (isSome_colour_vertexIndex f.unop)

/-- The reflected cubic is transverse on the faces of the mirrored configuration. -/
theorem isTransverse_selected_mirrorRegion {P : Type} [TopologicalSpace P]
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
    (hf : labelledFace f ∈ mirrorRegion) :
    IsTransverse (selectedGrid (reflectGrid (pairGrid P)) f) fun x ↦ pairProfile 0 (-x.1) :=
  isTransverse_mirrorRegion (CobordismLow.Local.vertexIndex 1 f.unop) hf
    (isSome_colour_vertexIndex f.unop)

variable (hτ : τ.AllowsRegular) (hε : |ε| = 1)

include hτ hε in
/-- The cubic gives models on the configuration. -/
theorem isShapeModel_planeBirth :
    IsShapeModel τ (appendZeroFunctor 2 1) pairRegion
      (planeSolid (pairGrid PUnit) (pairGrid PUnit))
      (movingHeight ε fun x ↦ pairProfile 0 x.1) :=
  isShapeModel_plane (g := fun x ↦ pairProfile 0 x.1) (D₀ := pairGrid PUnit) (D₁ := pairGrid PUnit)
    (contDiff_pairProfile_zero.comp contDiff_fst) hε hτ fun f hf ↦
    isTransverse_planeMove_self (D := selectedGrid (pairGrid PUnit) f)
      (f := pairProfile 0) (isTransverse_selected_pairRegion f hf)

include hτ hε in
/-- The reflected cubic gives models on the mirrored configuration. -/
theorem isShapeModel_planeMirror :
    IsShapeModel τ (appendZeroFunctor 2 1) mirrorRegion
      (planeSolid (reflectGrid (pairGrid PUnit)) (reflectGrid (pairGrid PUnit)))
      (movingHeight ε fun x ↦ pairProfile 0 (-x.1)) :=
  isShapeModel_plane (g := fun x ↦ pairProfile 0 (-x.1)) (D₀ := reflectGrid (pairGrid PUnit))
    (D₁ := reflectGrid (pairGrid PUnit))
    (contDiff_pairProfile_neg.comp contDiff_fst) hε hτ fun f hf ↦
    isTransverse_planeMove_self (D := selectedGrid (reflectGrid (pairGrid PUnit)) f)
      (f := fun X ↦ pairProfile 0 (-X)) (isTransverse_selected_mirrorRegion f hf)

/-- **The birth in the bottom plane.** -/
def planeBirth : (shape pairRegion).toDiagram ⟶ bottomPlane Z :=
  IsShapeModel.memberMap (isShapeModel_planeBirth hτ hε) 0

/-- **The mirrored birth in the bottom plane.** -/
def planeMirror : (shape mirrorRegion).toDiagram ⟶ bottomPlane Z :=
  IsShapeModel.memberMap (isShapeModel_planeMirror hτ hε) 0

/-- **The birth is one.** -/
theorem isBirth_planeBirth : IsBirth (planeBirth hτ hε) where
  left := isDegenerateBox_memberMap hτ hε _ _ _ _ (g₁ := fun x ↦ pairProfile 0 x.1)
    (contDiff_pairProfile_zero.comp contDiff_fst) (fun _ ↦ rfl)
    (isTransverse_planeMove_self (isTransverse_selected_pairRegion _
      (pairFace_mem (by decide) (by decide))))
    (isTransverse_selected_pairRegion _ (pairFace_mem (by decide) (by decide))) fun p t ht hd ↦ by
      obtain ⟨-, hX⟩ : t 0 ∈ Ioo (-4 : ℝ) (-3 / 8) := ht 0
      obtain ⟨-, hT⟩ : t 1 ∈ Ioo (-3 : ℝ) (1 / 8) := ht 1
      rcases cubic_critical (p := p) hd with ⟨e, -⟩ | ⟨-, e⟩
      · linarith
      · exact le_abs.2 (Or.inr (by simp only [e]; linarith))
  right := isDegenerateBox_memberMap hτ hε _ _ _ _ (g₁ := fun x ↦ pairProfile 0 x.1)
    (contDiff_pairProfile_zero.comp contDiff_fst) (fun _ ↦ rfl)
    (isTransverse_planeMove_self (isTransverse_selected_pairRegion _
      (pairFace_mem (by decide) (by decide))))
    (isTransverse_selected_pairRegion _ (pairFace_mem (by decide) (by decide))) fun p t ht hd ↦ by
      obtain ⟨hX, -⟩ : t 0 ∈ Ioo (-1 / 32 : ℝ) 4 := ht 0
      obtain ⟨hT, -⟩ : t 1 ∈ Ioo (1 / 16 : ℝ) 3 := ht 1
      rcases cubic_critical (p := p) hd with ⟨-, e⟩ | ⟨e, -⟩
      · exact le_abs.2 (Or.inl (by simp only [e]; linarith))
      · linarith
  long := by
    have hb := isTransverse_longFaces _ longBox_mem_longFaces
    exact isDegenerateBox_memberMap hτ hε _ _ _ _ (g₁ := fun x ↦ pairProfile x.2 x.1)
      (by unfold pairProfile; fun_prop) (fun _ ↦ rfl)
      (isTransverse_congr hb id (Fin.forall_fin_two.2 ⟨fun y v ↦ planeMove_self _ 0 y v,
        fun y v ↦ planeMove_self _ 1 y v⟩) fun _ _ ↦ rfl)
      (isTransverse_congr hb (fun _ ↦ 1)
        (Fin.forall_fin_two.2 ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩) fun _ _ ↦ rfl)
      fun _ _ _ hd ↦ (bendingCubic_one_not_critical hd).elim
  bottom := isIdleEdge_memberMap hτ hε _ contDiff_pairProfile_zero _ _ _
    (isTransverse_selected_pairRegion _ (pairFace_mem (by decide) (by decide))) fun _ t ht ↦ by
      obtain ⟨hX, -⟩ : t 0 ∈ Ioo (-5 / 8 : ℝ) 4 := ht 0
      obtain ⟨-, hT⟩ : t 1 ∈ Ioo (-3 : ℝ) (-2) := ht 1
      have := CobordismGeneral.Values.neg_one_le_pairProfile (X := t 0) (by linarith)
      exact le_abs.2 (Or.inr (by linarith))
  top := isIdleEdge_memberMap hτ hε _ contDiff_pairProfile_zero _ _ _
    (isTransverse_selected_pairRegion _ (pairFace_mem (by decide) (by decide))) fun _ t ht ↦ by
      obtain ⟨-, hX⟩ : t 0 ∈ Ioo (-4 : ℝ) (-1 / 64) := ht 0
      obtain ⟨hT, -⟩ : t 1 ∈ Ioo (2 : ℝ) 3 := ht 1
      have := CobordismGeneral.Values.pairProfile_le_one (X := t 0) (by linarith)
      exact le_abs.2 (Or.inl (by linarith))

/-- **The mirrored birth is one.** -/
theorem isMirroredBirth_planeMirror : IsMirroredBirth (planeMirror hτ hε) where
  right := isDegenerateBox_memberMap (g := fun X ↦ pairProfile 0 (-X)) hτ hε
    (isShapeModel_planeMirror hτ hε) _ _ _ (g₁ := fun x ↦ pairProfile 0 (-x.1))
    (contDiff_pairProfile_neg.comp contDiff_fst) (fun _ ↦ rfl)
    (isTransverse_planeMove_self (f := fun X ↦ pairProfile 0 (-X))
      (isTransverse_selected_mirrorRegion _ (pairFace_mem_mirror (by decide) (by decide))))
    (isTransverse_selected_mirrorRegion _ (pairFace_mem_mirror (by decide) (by decide)))
    fun p t ht hd ↦ by
      obtain ⟨hX, -⟩ : t 0 ∈ Ioo (-(-3 / 8 : ℝ)) (-(-4)) := ht 0
      obtain ⟨-, hT⟩ : t 1 ∈ Ioo (-3 : ℝ) (1 / 8) := ht 1
      rcases reflectCubic_critical (p := p) hd with ⟨e, -⟩ | ⟨-, e⟩
      · linarith
      · simp only [CobordismGeneral.Values.cubic] at e
        exact le_abs.2 (Or.inr (by rw [e]; linarith))
  left := isDegenerateBox_memberMap (g := fun X ↦ pairProfile 0 (-X)) hτ hε
    (isShapeModel_planeMirror hτ hε) _ _ _ (g₁ := fun x ↦ pairProfile 0 (-x.1))
    (contDiff_pairProfile_neg.comp contDiff_fst) (fun _ ↦ rfl)
    (isTransverse_planeMove_self (f := fun X ↦ pairProfile 0 (-X))
      (isTransverse_selected_mirrorRegion _ (pairFace_mem_mirror (by decide) (by decide))))
    (isTransverse_selected_mirrorRegion _ (pairFace_mem_mirror (by decide) (by decide)))
    fun p t ht hd ↦ by
      obtain ⟨-, hX⟩ : t 0 ∈ Ioo (-(4 : ℝ)) (-(-1 / 32)) := ht 0
      obtain ⟨hT, -⟩ : t 1 ∈ Ioo (1 / 16 : ℝ) 3 := ht 1
      rcases reflectCubic_critical (p := p) hd with ⟨-, e⟩ | ⟨e, -⟩
      · simp only [CobordismGeneral.Values.cubic] at e
        exact le_abs.2 (Or.inl (by rw [e]; linarith))
      · linarith
  long := by
    have hb := isTransverse_reflect_longFaces _ longBox_mem_longFaces
    exact isDegenerateBox_memberMap (g := fun X ↦ pairProfile 0 (-X)) hτ hε
      (isShapeModel_planeMirror hτ hε) _ _ _ (g₁ := fun x ↦ pairProfile x.2 (-x.1))
      (by unfold pairProfile; fun_prop) (fun _ ↦ rfl)
      (isTransverse_congr hb id (Fin.forall_fin_two.2 ⟨fun y v ↦ planeMove_self _ 0 y v,
        fun y v ↦ planeMove_self _ 1 y v⟩) fun _ _ ↦ rfl)
      (isTransverse_congr hb (fun _ ↦ 1)
        (Fin.forall_fin_two.2 ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩) fun _ _ ↦ rfl)
      fun _ t _ hd ↦ (bendingCubic_one_not_critical (X := -t 0) (neg_eq_zero.1
        ((deriv_comp_neg (f := fun Y ↦ bendingCubic (Y, 1)) (x := t 0)).symm.trans hd))).elim
  bottom := isIdleEdge_memberMap hτ hε _ contDiff_pairProfile_neg _ _ _
    (isTransverse_selected_mirrorRegion _ (pairFace_mem_mirror (by decide) (by decide)))
    fun _ t ht ↦ by
      obtain ⟨-, hX⟩ : t 0 ∈ Ioo (-(4 : ℝ)) (-(-5 / 8)) := ht 0
      obtain ⟨-, hT⟩ : t 1 ∈ Ioo (-3 : ℝ) (-2) := ht 1
      have := CobordismGeneral.Values.neg_one_le_pairProfile (X := -t 0) (by linarith)
      exact le_abs.2 (Or.inr (by linarith))
  top := isIdleEdge_memberMap hτ hε _ contDiff_pairProfile_neg _ _ _
    (isTransverse_selected_mirrorRegion _ (pairFace_mem_mirror (by decide) (by decide)))
    fun _ t ht ↦ by
      obtain ⟨hX, -⟩ : t 0 ∈ Ioo (-(-1 / 64 : ℝ)) (-(-4)) := ht 0
      obtain ⟨hT, -⟩ : t 1 ∈ Ioo (2 : ℝ) 3 := ht 1
      have := CobordismGeneral.Values.pairProfile_le_one (X := -t 0) (by linarith)
      exact le_abs.2 (Or.inl (by linarith))

end TangleGeneral.Values

end
