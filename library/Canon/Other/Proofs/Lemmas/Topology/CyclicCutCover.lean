import Canon.Other.Proofs.Manifold.InfiniteCyclicCover
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Basic

/-!
# The infinite cyclic cover of a space cut along a two-sided subspace

A cut is a cover of a space by two open sets, a big piece `M` and a collar `N`, whose intersection
is split into two disjoint open sides `P` and `Q`. Gluing the copies `M × ℤ` and `N × ℤ` by the
identity over `P` and by a shift over `Q` gives an infinite cyclic cover, whose sheets over the two
pieces are the pieces themselves.
-/

noncomputable section

open Set Topology Filter

namespace Canon

/-- A space cut in two: open pieces `M` and `N` covering it and meeting in two disjoint open sides
`P` and `Q`. -/
structure CyclicCut (X : Type) [TopologicalSpace X] where
  /-- The complement of the cut. -/
  M : Set X
  /-- The collar of the cut. -/
  N : Set X
  /-- The side of the collar on which the sheets are glued without a shift. -/
  P : Set X
  /-- The side of the collar on which the sheets are glued with a shift by one. -/
  Q : Set X
  isOpen_M : IsOpen M
  isOpen_N : IsOpen N
  isOpen_P : IsOpen P
  isOpen_Q : IsOpen Q
  union_eq : M ∪ N = univ
  inter_eq : M ∩ N = P ∪ Q
  disjoint : Disjoint P Q

namespace CyclicCut

variable {X : Type} [TopologicalSpace X] (c : CyclicCut X)

/-- The side `P` lies in `M`. -/
lemma P_subset_M : c.P ⊆ c.M := fun x hx ↦
  (show x ∈ c.M ∩ c.N from c.inter_eq ▸ Or.inl hx).1

/-- The side `P` lies in the collar. -/
lemma P_subset_N : c.P ⊆ c.N := fun x hx ↦
  (show x ∈ c.M ∩ c.N from c.inter_eq ▸ Or.inl hx).2

/-- The side `Q` lies in `M`. -/
lemma Q_subset_M : c.Q ⊆ c.M := fun x hx ↦
  (show x ∈ c.M ∩ c.N from c.inter_eq ▸ Or.inr hx).1

/-- The side `Q` lies in the collar. -/
lemma Q_subset_N : c.Q ⊆ c.N := fun x hx ↦
  (show x ∈ c.M ∩ c.N from c.inter_eq ▸ Or.inr hx).2

/-- Off `M` one is in the collar. -/
lemma mem_N_of_notMem_M {x : X} (hx : x ∉ c.M) : x ∈ c.N :=
  (show x ∈ c.M ∪ c.N from c.union_eq ▸ mem_univ x).resolve_left hx

open scoped Classical in
/-- The label of the sheet on the collar against the one on `M`: one on `Q`, zero elsewhere. -/
def shift (x : X) : ℤ := if x ∈ c.Q then 1 else 0

/-- The shift is one on `Q`. -/
lemma shift_of_mem {x : X} (hx : x ∈ c.Q) : c.shift x = 1 := if_pos hx

/-- The shift is zero on `P`. -/
lemma shift_of_mem_P {x : X} (hx : x ∈ c.P) : c.shift x = 0 :=
  if_neg (Set.disjoint_left.1 c.disjoint hx)

/-- The shift is locally constant where the pieces meet. -/
lemma shift_eventually {x : X} (hM : x ∈ c.M) (hN : x ∈ c.N) :
    ∀ᶠ y in 𝓝 x, c.shift y = c.shift x := by
  rcases (show x ∈ c.P ∪ c.Q from c.inter_eq ▸ ⟨hM, hN⟩) with h | h
  · filter_upwards [c.isOpen_P.mem_nhds h] with y hy
    rw [c.shift_of_mem_P hy, c.shift_of_mem_P h]
  · filter_upwards [c.isOpen_Q.mem_nhds h] with y hy
    rw [c.shift_of_mem hy, c.shift_of_mem h]

/-- The change of label from the piece `i` to the piece `j`, `true` standing for `M`. -/
def change : Bool → Bool → X → ℤ
  | true, false, x => c.shift x
  | false, true, x => -c.shift x
  | _, _, _ => 0

open scoped Classical in
/-- The gluing data of the cover. -/
def core : FiberBundleCore Bool X ℤ where
  baseSet i := cond i c.M c.N
  isOpen_baseSet i := by cases i <;> simp [c.isOpen_M, c.isOpen_N]
  indexAt x := decide (x ∈ c.M)
  mem_baseSet_at x := by
    by_cases hx : x ∈ c.M <;> simp [hx, c.mem_N_of_notMem_M]
  coordChange i j x k := k + c.change i j x
  coordChange_self i x _ k := by cases i <;> simp [change]
  coordChange_comp i j l x _ k := by cases i <;> cases j <;> cases l <;> simp [change]
  continuousOn_coordChange i j := by
    rintro ⟨x, k⟩ ⟨⟨hi, hj⟩, -⟩
    have hc : ∀ᶠ y in 𝓝 x, c.change i j y = c.change i j x := by
      cases i <;> cases j
      · exact Eventually.of_forall fun _ ↦ rfl
      · filter_upwards [c.shift_eventually hj hi] with y hy
        simp [change, hy]
      · filter_upwards [c.shift_eventually hi hj] with y hy
        simp [change, hy]
      · exact Eventually.of_forall fun _ ↦ rfl
    refine ((continuousAt_const (y := k + c.change i j x)).congr ?_).continuousWithinAt
    filter_upwards [continuous_fst.continuousAt.eventually hc,
      continuous_snd.continuousAt.eventually
        (show ∀ᶠ l in 𝓝 k, l = k by simp [nhds_discrete])] with q h₁ h₂
    rw [h₁, h₂]

/-- The cut cover. -/
abbrev Cover : Type := c.core.TotalSpace

/-- The projection of the cut cover. -/
def proj : C(c.Cover, X) := ⟨Bundle.TotalSpace.proj, c.core.continuous_proj⟩

/-- The projection of the cut cover is a covering map. -/
lemma isCoveringMap_proj : IsCoveringMap c.proj :=
  FiberBundle.isCoveringMap (F := ℤ) (E := c.core.Fiber)

/-- The label of a point in the piece chosen at its image. -/
def level (e : c.Cover) : ℤ := e.2

/-- The point with a given image and label. -/
def point (x : X) (k : ℤ) : c.Cover := ⟨x, k⟩

/-- A point is determined by its image and its label. -/
lemma point_level (e : c.Cover) : c.point (c.proj e) (c.level e) = e := rfl

/-- The image of a point given by image and label. -/
lemma proj_point (x : X) (k : ℤ) : c.proj (c.point x k) = x := rfl

/-- The label of a point given by image and label. -/
lemma level_point (x : X) (k : ℤ) : c.level (c.point x k) = k := rfl

/-- The label on the piece `i` of a point over it. -/
def label (i : Bool) (e : c.Cover) : ℤ := (c.core.localTriv i e).2

/-- The label on a piece from the label in the piece chosen at the image. -/
lemma label_eq (i : Bool) (e : c.Cover) :
    c.label i e = c.level e + c.change (c.core.indexAt (c.proj e)) i (c.proj e) := rfl

open scoped Classical in
/-- The piece chosen at a point is `M` when the point lies in it. -/
lemma indexAt_eq (x : X) : c.core.indexAt x = decide (x ∈ c.M) := rfl

/-- Over `M` the label on `M` is the chosen one. -/
lemma label_true_eq {e : c.Cover} (he : c.proj e ∈ c.M) : c.label true e = c.level e := by
  simp [label_eq, indexAt_eq, he, change]

/-- Over `M` the label on the collar is shifted on `Q`. -/
lemma label_false_eq {e : c.Cover} (he : c.proj e ∈ c.M) :
    c.label false e = c.level e + c.shift (c.proj e) := by
  simp [label_eq, indexAt_eq, he, change]

/-- Every label occurs over a point of a piece. -/
lemma mem_target {i : Bool} {x : X} (hx : x ∈ c.core.baseSet i) (k : ℤ) :
    (x, k) ∈ (c.core.localTriv i).target :=
  (c.core.localTriv i).mem_target.2 hx

/-- The sheet with label `k` over the piece `i`. -/
def sheet (i : Bool) (k : ℤ) : C(↥(c.core.baseSet i), c.Cover) :=
  ⟨fun x ↦ (c.core.localTriv i).toOpenPartialHomeomorph.symm (x.1, k),
    (c.core.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun x ↦ c.mem_target x.2 k⟩

/-- A sheet lies over its piece. -/
lemma proj_sheet (i : Bool) (k : ℤ) (x : c.core.baseSet i) : c.proj (c.sheet i k x) = x :=
  (c.core.localTriv i).proj_symm_apply (c.mem_target x.2 k)

/-- The label on a sheet is constant. -/
lemma label_sheet (i : Bool) (k : ℤ) (x : c.core.baseSet i) :
    c.label i (c.sheet i k x) = k :=
  congrArg Prod.snd ((c.core.localTriv i).apply_symm_apply (c.mem_target x.2 k))

/-- A point lies in the sheet of its label. -/
lemma sheet_label (i : Bool) {e : c.Cover} (he : c.proj e ∈ c.core.baseSet i) :
    c.sheet i (c.label i e) ⟨c.proj e, he⟩ = e := by
  have h := (c.core.localTriv i).toOpenPartialHomeomorph.left_inv
    ((c.core.localTriv i).mem_source.2 he)
  exact h

/-- A sheet is open and embedded in the cover. -/
lemma isOpenEmbedding_sheet (i : Bool) (k : ℤ) : IsOpenEmbedding (c.sheet i k) := by
  have hproj : Continuous c.proj := c.proj.continuous
  refine ⟨IsEmbedding.of_comp (c.sheet i k).continuous hproj ?_, ?_⟩
  · rw [show c.proj ∘ c.sheet i k = Subtype.val from funext (c.proj_sheet i k)]
    exact IsEmbedding.subtypeVal
  · have hr : range (c.sheet i k) = (c.core.localTriv i).source ∩
        c.core.localTriv i ⁻¹' (univ ×ˢ {k}) := by
      ext e
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨(c.core.localTriv i).mem_source.2 ?_, trivial, c.label_sheet i k x⟩
        exact Set.mem_of_eq_of_mem (c.proj_sheet i k x) x.2
      · rintro ⟨he, -, hk⟩
        have hb : c.proj e ∈ c.core.baseSet i := (c.core.localTriv i).mem_source.1 he
        exact ⟨⟨c.proj e, hb⟩, (show c.label i e = k from hk) ▸ c.sheet_label i hb⟩
    rw [hr]
    exact (c.core.localTriv i).toOpenPartialHomeomorph.isOpen_inter_preimage
      (isOpen_univ.prod (isOpen_discrete _))

/-- The sheets over `M`. -/
def sheetM (k : ℤ) : C(↥c.M, c.Cover) := c.sheet true k

/-- The sheets over the collar. -/
def sheetN (k : ℤ) : C(↥c.N, c.Cover) := c.sheet false k

/-- A sheet of `M` lies over `M`. -/
lemma proj_sheetM (k : ℤ) (x : c.M) : c.proj (c.sheetM k x) = x := c.proj_sheet true k x

/-- A sheet of the collar lies over the collar. -/
lemma proj_sheetN (k : ℤ) (x : c.N) : c.proj (c.sheetN k x) = x := c.proj_sheet false k x

/-- Where the pieces meet the sheets agree up to the shift. -/
lemma sheetM_eq_sheetN (k : ℤ) {x : X} (hM : x ∈ c.M) (hN : x ∈ c.N) :
    c.sheetM k ⟨x, hM⟩ = c.sheetN (k + c.shift x) ⟨x, hN⟩ := by
  have hp : c.proj (c.sheetM k ⟨x, hM⟩) = x := c.proj_sheetM k ⟨x, hM⟩
  have hl : c.label true (c.sheetM k ⟨x, hM⟩) = k := c.label_sheet true k ⟨x, hM⟩
  rw [c.label_true_eq (hp.symm ▸ hM)] at hl
  have hf : c.label false (c.sheetM k ⟨x, hM⟩) = k + c.shift x := by
    rw [c.label_false_eq (hp.symm ▸ hM), hl, hp]
  refine Eq.trans (c.sheet_label false (e := c.sheetM k ⟨x, hM⟩) (hp.symm ▸ hN)).symm ?_
  rw [hf]
  exact congrArg (c.sheetN (k + c.shift x)) (Subtype.ext hp)

/-- Over `P` the sheets of the two pieces agree. -/
lemma sheetM_comp_P (k : ℤ) :
    (c.sheetM k).comp (ContinuousMap.inclusion c.P_subset_M) =
      (c.sheetN k).comp (ContinuousMap.inclusion c.P_subset_N) :=
  ContinuousMap.ext fun x ↦ by
    have h := c.sheetM_eq_sheetN k (c.P_subset_M x.2) (c.P_subset_N x.2)
    rwa [c.shift_of_mem_P x.2, add_zero] at h

/-- Over `Q` the collar sheet is the next one. -/
lemma sheetM_comp_Q (k : ℤ) :
    (c.sheetM k).comp (ContinuousMap.inclusion c.Q_subset_M) =
      (c.sheetN (k + 1)).comp (ContinuousMap.inclusion c.Q_subset_N) :=
  ContinuousMap.ext fun x ↦ by
    have h := c.sheetM_eq_sheetN k (c.Q_subset_M x.2) (c.Q_subset_N x.2)
    rwa [c.shift_of_mem x.2] at h

/-- The translation of the fibres by `n`. -/
def translate (n : ℤ) (e : c.Cover) : c.Cover := c.point (c.proj e) (c.level e + n)

/-- Translation adds to the label. -/
lemma label_translate (n : ℤ) (i : Bool) (e : c.Cover) :
    c.label i (c.translate n e) = c.label i e + n := by
  simp [label_eq, translate, proj_point, level_point, add_right_comm]

/-- Translation permutes the sheets. -/
lemma translate_sheet (n : ℤ) (i : Bool) (k : ℤ) (x : c.core.baseSet i) :
    c.translate n (c.sheet i k x) = c.sheet i (k + n) x := by
  have hp : c.proj (c.translate n (c.sheet i k x)) = x := c.proj_sheet i k x
  refine Eq.trans (c.sheet_label i (e := c.translate n (c.sheet i k x)) (hp.symm ▸ x.2)).symm ?_
  rw [c.label_translate, c.label_sheet]
  exact congrArg (c.sheet i (k + n)) (Subtype.ext hp)

/-- Translations are continuous. -/
lemma continuous_translate (n : ℤ) : Continuous (c.translate n) := by
  refine continuous_iff_continuousAt.2 fun e ↦ ?_
  let i := c.core.indexAt (c.proj e)
  have hi : c.proj e ∈ c.core.baseSet i := c.core.mem_baseSet_at _
  refine ((c.isOpenEmbedding_sheet i (c.label i e)).continuousAt_iff (x := ⟨c.proj e, hi⟩)).1 ?_
    |> fun h ↦ (c.sheet_label i hi) ▸ h
  rw [show c.translate n ∘ c.sheet i (c.label i e) = c.sheet i (c.label i e + n) from
    funext (c.translate_sheet n i _)]
  exact (c.sheet i _).continuous.continuousAt

/-- Translations compose by adding. -/
lemma translate_translate (m n : ℤ) (e : c.Cover) :
    c.translate m (c.translate n e) = c.translate (n + m) e := by
  simp [translate, proj_point, level_point, add_assoc]

/-- Translation by zero is the identity. -/
lemma translate_zero (e : c.Cover) : c.translate 0 e = e := by
  simp [translate, point_level]

/-- The generating deck transformation of the cut cover. -/
def deck : c.Cover ≃ₜ c.Cover where
  toFun := c.translate 1
  invFun := c.translate (-1)
  left_inv e := by rw [c.translate_translate, add_neg_cancel, c.translate_zero]
  right_inv e := by rw [c.translate_translate, neg_add_cancel, c.translate_zero]
  continuous_toFun := c.continuous_translate 1
  continuous_invFun := c.continuous_translate (-1)

/-- Powers of the deck transformation are translations. -/
lemma deck_zpow_apply (n : ℤ) (e : c.Cover) : (c.deck ^ n) e = c.translate n e := by
  induction n using Int.induction_on generalizing e with
  | zero => rw [zpow_zero, c.translate_zero]; rfl
  | succ n ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih]
    exact (c.translate_translate _ _ e).trans (by rw [add_comm])
  | pred n ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih]
    exact (c.translate_translate _ _ e).trans (by rw [neg_add_eq_sub])

/-- The deck transformation carries each sheet to the next. -/
lemma deck_comp_sheetM (k : ℤ) :
    (c.deck : C(c.Cover, c.Cover)).comp (c.sheetM k) = c.sheetM (k + 1) :=
  ContinuousMap.ext (c.translate_sheet 1 true k)

/-- With path-connected pieces and both sides non-empty, the cut cover is path connected. -/
lemma pathConnectedSpace_cover [PathConnectedSpace c.M] [PathConnectedSpace c.N]
    (hP : c.P.Nonempty) (hQ : c.Q.Nonempty) : PathConnectedSpace c.Cover := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  let base : c.Cover := c.sheetN 0 ⟨p, c.P_subset_N hp⟩
  have hM : ∀ k x y, Joined (c.sheetM k x) (c.sheetM k y) := fun k x y ↦
    ⟨(PathConnectedSpace.somePath x y).map (c.sheetM k).continuous⟩
  have hN : ∀ k x y, Joined (c.sheetN k x) (c.sheetN k y) := fun k x y ↦
    ⟨(PathConnectedSpace.somePath x y).map (c.sheetN k).continuous⟩
  have hstep : ∀ k, Joined (c.sheetN k ⟨p, c.P_subset_N hp⟩)
      (c.sheetN (k + 1) ⟨p, c.P_subset_N hp⟩) := fun k ↦ by
    have h₁ : c.sheetM k ⟨p, c.P_subset_M hp⟩ = c.sheetN k ⟨p, c.P_subset_N hp⟩ :=
      ContinuousMap.congr_fun (c.sheetM_comp_P k) ⟨p, hp⟩
    have h₂ : c.sheetM k ⟨q, c.Q_subset_M hq⟩ = c.sheetN (k + 1) ⟨q, c.Q_subset_N hq⟩ :=
      ContinuousMap.congr_fun (c.sheetM_comp_Q k) ⟨q, hq⟩
    have h : Joined (c.sheetN k ⟨p, c.P_subset_N hp⟩) (c.sheetN (k + 1) ⟨q, c.Q_subset_N hq⟩) := by
      rw [← h₁, ← h₂]
      exact hM k _ _
    exact h.trans (hN (k + 1) _ _)
  have hall : ∀ k, Joined base (c.sheetN k ⟨p, c.P_subset_N hp⟩) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => exact Joined.refl _
    | succ n ih => exact ih.trans (hstep _)
    | pred n ih =>
      refine ih.trans (Joined.symm ?_)
      simpa using hstep (-(n : ℤ) - 1)
  refine pathConnectedSpace_iff_eq.2 ⟨base, eq_univ_of_forall fun e ↦ ?_⟩
  show Joined base e
  by_cases he : c.proj e ∈ c.M
  · have hs : c.sheetM (c.label true e) ⟨c.proj e, he⟩ = e := c.sheet_label true he
    rw [← hs]
    refine (hall (c.label true e)).trans ?_
    have h₁ : c.sheetM (c.label true e) ⟨p, c.P_subset_M hp⟩ =
        c.sheetN (c.label true e) ⟨p, c.P_subset_N hp⟩ :=
      ContinuousMap.congr_fun (c.sheetM_comp_P _) ⟨p, hp⟩
    exact h₁ ▸ hM _ _ _
  · have hs : c.sheetN (c.label false e) ⟨c.proj e, c.mem_N_of_notMem_M he⟩ = e :=
      c.sheet_label false (c.mem_N_of_notMem_M he)
    rw [← hs]
    exact (hall _).trans (hN _ _ _)

/-- The cut cover is an infinite cyclic cover. -/
theorem isInfiniteCyclicCover [PathConnectedSpace c.M] [PathConnectedSpace c.N]
    (hP : c.P.Nonempty) (hQ : c.Q.Nonempty) : IsInfiniteCyclicCover c.proj c.deck where
  isCoveringMap := c.isCoveringMap_proj
  surjective x := ⟨c.point x 0, rfl⟩
  pathConnected := c.pathConnectedSpace_cover hP hQ
  comp_eq _ := rfl
  exists_pow e e' (h : c.proj e = c.proj e') := by
    refine ⟨c.level e' - c.level e, ?_⟩
    rw [c.deck_zpow_apply, translate, add_sub_cancel, h, c.point_level]
  free n e h := by
    rw [c.deck_zpow_apply] at h
    simpa [translate, level_point] using congrArg c.level h

end CyclicCut

end Canon
