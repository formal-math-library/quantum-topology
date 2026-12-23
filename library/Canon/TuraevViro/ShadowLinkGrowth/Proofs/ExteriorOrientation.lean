/-
The model of the exterior of a fundamental shadow link is orientable.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorManifold
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorTurns

/-!
# The orientation of the exterior

Off the faces a cell has the coordinates of the barycentric hyperplane, taken positively in one
layer and negatively in the other.  Each chart of the interior has a constant sign against these,
since the gluing changes the layer exactly for even permutations.  So the signed charts agree
where they overlap.

## Main results

* `FundamentalShadowLink.nonempty_orientation_cellSpace`.
-/

noncomputable section

open Set Topology Filter KneserMilnor TopManifold

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

namespace CellFrame

variable (C : CellFrame (g := g))

/-- The coordinates of the chart off the boundary. -/
def innerDomain : Set Space3.{0} :=
  {v | ∃ h : 0 < v.down 0, (⟨v.down, h.le⟩ : EuclideanHalfSpace 3) ∈ C.domain}

/-- A point of the inner coordinates as chart coordinates. -/
def innerPoint (v : C.innerDomain) : C.domain :=
  ⟨⟨v.1.down, v.2.1.le⟩, v.2.2⟩

open Classical in
/-- The inverse chart off the boundary, on all of space. -/
def innerParam (v : Space3.{0}) : D.CellSpace :=
  if h : v ∈ C.innerDomain then C.param D (C.innerPoint ⟨v, h⟩) else D.cellMk C.base

theorem innerParam_eq (v : C.innerDomain) :
    C.innerParam D v = C.param D (C.innerPoint v) :=
  dif_pos v.2

theorem isOpenEmbedding_innerPoint : IsOpenEmbedding C.innerPoint := by
  have hd : Continuous fun v : C.innerDomain => v.1.down :=
    continuous_uliftDown.comp continuous_subtype_val
  refine ⟨IsEmbedding.of_comp ((hd.subtype_mk _).subtype_mk _)
    (continuous_subtype_val.comp continuous_subtype_val) ?_, ?_⟩
  · exact Homeomorph.ulift.isEmbedding.comp IsEmbedding.subtypeVal
  · have : range C.innerPoint = {y : C.domain | 0 < y.1.1 0} := by
      ext y
      exact ⟨fun ⟨v, hv⟩ => hv ▸ v.2.1, fun h => ⟨⟨⟨y.1.1⟩, h, y.2⟩, rfl⟩⟩
    rw [this]
    exact isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp continuous_subtype_val))

theorem isOpenEmbedding_innerParam :
    IsOpenEmbedding (C.innerDomain.domRestrict (C.innerParam D)) := by
  have : C.innerDomain.domRestrict (C.innerParam D) = C.param D ∘ C.innerPoint :=
    funext fun v => C.innerParam_eq D v
  rw [this]
  exact (C.isOpenEmbedding_param D).comp C.isOpenEmbedding_innerPoint

theorem isOpen_innerDomain : IsOpen C.innerDomain := by
  obtain ⟨O, hO, hOd⟩ := IsInducing.subtypeVal.isOpen_iff.1 C.isOpen_domain
  have h0 : Continuous fun v : Space3.{0} => v.down 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_uliftDown
  have : C.innerDomain = {v | 0 < v.down 0} ∩ ULift.down ⁻¹' O := by
    ext v
    exact ⟨fun ⟨h, hd⟩ => ⟨h, (Set.ext_iff.1 hOd ⟨v.down, h.le⟩).2 hd⟩,
      fun ⟨h, hd⟩ => ⟨h, (Set.ext_iff.1 hOd ⟨v.down, (show 0 < v.down 0 from h).le⟩).1 hd⟩⟩
  rw [this]
  exact (isOpen_lt continuous_const h0).inter (hO.preimage continuous_uliftDown)

/-- The sign of the chart against the cells. -/
def sheet : Bool := xor (oddPerm C.order) C.base.2.2

/-- The chart in a quadrant, read in the coordinates of its cell. -/
def leaf (σ τ : Bool) : CoordSpace → CoordSpace :=
  permPoint ((if τ then D.gluing (C.base.1, C.order 0) else 1) * C.order)⁻¹ ∘ flipPoint σ τ

theorem turns_leaf (σ τ : Bool) (r : OctCell) :
    Turns (xor C.sheet (C.cellAt D σ τ r).2.2) (C.leaf D σ τ) := by
  convert (turns_flipPoint σ τ).comp (turns_permPoint
    ((if τ then D.gluing (C.base.1, C.order 0) else 1) * C.order)⁻¹) using 1
  rotate_left
  · rfl
  rw [oddPerm_inv, oddPerm_mul, sheet]
  cases τ
  · cases σ <;> simp [cellAt, oddPerm]
  · simp only [cellAt, acrossCell, flipLayer, if_true, oddPerm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (D.gluing (C.base.1, C.order 0))) with h | h <;>
      cases σ <;> cases C.base.2.2 <;>
      simp [h]

theorem leaf_eq {σ τ : Bool} {r : OctCell} {y : C.domain}
    (h : C.signed σ τ r = fun n => y.1.1 n) :
    C.leaf D σ τ y.1.1 = ofCoords (C.cellAt D σ τ r).2.1.1 := by
  have hflip : flipPoint σ τ y.1.1 = ofCoords (r.1 ∘ C.order) := by
    have e : ∀ n, y.1.1 n = C.signed σ τ r n := fun n => (congrFun h n).symm
    ext n
    fin_cases n <;> simp [flipPoint, ofCoords, e, signed] <;> split_ifs <;> simp
  rw [leaf, Function.comp_apply, hflip,
    permPoint_ofCoords _ (r := r.1 ∘ C.order) ((Equiv.sum_comp C.order _).trans r.2.2)]
  congr 1
  funext n
  cases τ <;> simp [cellAt, acrossCell, permCell, Equiv.Perm.inv_def]

/-- Off the faces no coordinate of the cell is `0` or `1/2`. -/
theorem strict_cellAt {σ τ : Bool} {r : OctCell} {y : C.domain}
    (h : C.signed σ τ r = fun n => y.1.1 n) (h1 : y.1.1 1 ≠ 0) (h2 : y.1.1 2 ≠ 0) (n : Fin 4) :
    (C.cellAt D σ τ r).2.1.1 n ≠ 0 ∧ (C.cellAt D σ τ r).2.1.1 n ≠ 1 / 2 := by
  have hs : ∀ n, r.1 n ≠ 0 ∧ r.1 n ≠ 1 / 2 := by
    intro n
    have hr := C.cell_eq h
    constructor
    · intro hn
      by_cases hk : n = C.order 2
      · subst hk
        apply h1
        rw [← congrFun h 1]
        simp [signed, hn]
      · have := y.2.1.1 n hk
        rw [← show (C.cell y).1 n = C.coords (fun m => y.1.1 m) n from rfl, hr] at this
        linarith
    · intro hn
      by_cases hi : n = C.order 0
      · subst hi
        apply h2
        rw [← congrFun h 2]
        simp [signed, hn]
      · have := y.2.1.2.1 n hi
        rw [← show (C.cell y).1 n = C.coords (fun m => y.1.1 m) n from rfl, hr] at this
        linarith
  cases τ
  · exact hs n
  · exact hs ((D.gluing (C.base.1, C.order 0)).symm n)

theorem sign_unique {σ τ : Bool} {r : OctCell} {y : C.domain}
    (h : C.signed σ τ r = fun n => y.1.1 n) (h1 : y.1.1 1 ≠ 0) (h2 : y.1.1 2 ≠ 0) :
    σ = decide (y.1.1 1 < 0) ∧ τ = decide (y.1.1 2 < 0) := by
  have hk := (r.2.1.1 (C.order 2)).1
  have hi := (r.2.1.1 (C.order 0)).2
  rw [← congrFun h 1] at h1 ⊢
  rw [← congrFun h 2] at h2 ⊢
  constructor
  · cases σ <;> simp [signed] at h1 ⊢
    · exact hk
    · exact lt_of_le_of_ne hk (Ne.symm h1)
  · cases τ <;> simp [signed] at h2 ⊢
    · linarith
    · exact lt_of_le_of_ne (by linarith) fun e => h2 (by linarith)

end CellFrame

/-- Off the faces two points of cells over one point are equal. -/
theorem eq_of_cellMk_eq {x x' : Fin g × OctCell × Bool}
    (hx : ∀ n, x.2.1.1 n ≠ 0 ∧ x.2.1.1 n ≠ 1 / 2) (h : D.cellMk x = D.cellMk x') : x = x' := by
  rcases D.mk_cell_eq_iff.1 h with ⟨h1, h2, h3⟩ | ⟨i, hi, -⟩
  · rcases h3 with h3 | ⟨k, hk⟩
    · exact Prod.ext h1 (Prod.ext h2 h3)
    · exact absurd hk (hx k).1
  · exact absurd hi (hx i).2

/-- Every ball has a point off the planes of the faces. -/
theorem exists_generic_of_isOpen {V : Set Space3.{0}} (hV : IsOpen V) {x : Space3.{0}}
    (hx : x ∈ V) : ∃ y ∈ V, y.down 1 ≠ 0 ∧ y.down 2 ≠ 0 := by
  let w : CoordSpace := WithLp.toLp 2 ![0, 1, 1]
  have hc : Continuous fun t : ℝ => (ULift.up (x.down + t • w) : Space3.{0}) :=
    continuous_uliftUp.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => (ULift.up (x.down + t • w) : Space3.{0})) ⁻¹' V := by
    show ULift.up (x.down + (0 : ℝ) • w) ∈ V
    rw [zero_smul, add_zero]
    exact hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hV.preimage hc) 0 h0
  obtain ⟨t, ht, hne⟩ := (Ioo_infinite hδ).exists_notMem_finset {-x.down 1, -x.down 2}
  refine ⟨⟨x.down + t • w⟩, hball (by simp [abs_of_pos ht.1, ht.2]), ?_, ?_⟩ <;>
    simp [w] at hne ⊢ <;> intro e
  · exact hne.1 (by linarith)
  · exact hne.2 (by linarith)

open CellFrame in
/-- The signed charts agree where they overlap. -/
theorem innerParam_carries_compat (C C' : CellFrame (g := g)) {ν ν' : ClassFamily 3 D.CellSpace}
    (hν : ∀ v ∈ C.innerDomain, Carries (signClass C.sheet) ν (C.innerParam D) v)
    (hν' : ∀ v ∈ C'.innerDomain, Carries (signClass C'.sheet) ν' (C'.innerParam D) v)
    {x x' : Space3.{0}} (hx : x ∈ C.innerDomain) (hx' : x' ∈ C'.innerDomain)
    (hxx : C.innerParam D x = C'.innerParam D x') :
    ν (C.innerParam D x) = ν' (C.innerParam D x) := by
  classical
  have := D.t2Space_cellSpace
  set f := C.innerParam D
  set f' := C'.innerParam D
  have hf := C.isOpenEmbedding_innerParam D
  have hf' := C'.isOpenEmbedding_innerParam D
  have him : IsOpen (f' '' C'.innerDomain) := by
    rw [← range_domRestrict]; exact hf'.isOpen_range
  set O := C.innerDomain ∩ f ⁻¹' (f' '' C'.innerDomain)
  have hO : IsOpen O := (continuousOn_iff_continuous_domRestrict.2 hf.continuous
    ).isOpen_inter_preimage C.isOpen_innerDomain him
  have hxO : x ∈ O := ⟨hx, x', hx', hxx.symm⟩
  set T := fun v => Function.invFunOn f' C'.innerDomain (f v)
  have hTm : ∀ v ∈ O, T v ∈ C'.innerDomain := fun v hv => Function.invFunOn_mem hv.2
  have hTe : ∀ v ∈ O, f' (T v) = f v := fun v hv => Function.invFunOn_eq hv.2
  have hTo : IsOpenEmbedding (O.domRestrict T) := by
    let G : O → C'.innerDomain := fun v => ⟨T v, hTm v v.2⟩
    have hG : IsOpenEmbedding G := by
      refine IsOpenEmbedding.of_comp _ hf' ?_
      have : C'.innerDomain.domRestrict f' ∘ G =
          C.innerDomain.domRestrict f ∘ inclusion (inter_subset_left : O ⊆ _) :=
        funext fun v => hTe v v.2
      rw [this]
      exact hf.comp (IsOpenEmbedding.inclusion _ (hO.preimage continuous_subtype_val))
    exact C'.isOpen_innerDomain.isOpenEmbedding_subtypeVal.comp hG
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage continuous_uliftUp) x.down hxO
  set V : Set Space3.{0} := ULift.down ⁻¹' Metric.ball x.down ε
  have hV : IsOpen V := Metric.isOpen_ball.preimage continuous_uliftDown
  have hVO : V ⊆ O := fun v hv => hball hv
  have hxV : x ∈ V := Metric.mem_ball_self hε
  have hTV : IsOpenEmbedding (V.domRestrict T) :=
    hTo.comp (IsOpenEmbedding.inclusion hVO (hV.preimage continuous_subtype_val))
  -- at a point off the faces
  have hTc : ContinuousOn T V := continuousOn_iff_continuous_domRestrict.2 hTV.continuous
  obtain ⟨x₂, hx₂V, h1, h2⟩ := exists_generic_of_isOpen hV hxV
  have key : ∀ v, v ∈ V → v.down 1 ≠ 0 → v.down 2 ≠ 0 → (T v).down 1 ≠ 0 ∧ (T v).down 2 ≠ 0 ∧
      ∃ r r', C.leaf D (decide (v.down 1 < 0)) (decide (v.down 2 < 0)) v.down =
        C'.leaf D (decide ((T v).down 1 < 0)) (decide ((T v).down 2 < 0)) (T v).down ∧
      (C.cellAt D (decide (v.down 1 < 0)) (decide (v.down 2 < 0)) r).2.2 =
        (C'.cellAt D (decide ((T v).down 1 < 0)) (decide ((T v).down 2 < 0)) r').2.2 := by
    intro v hv hv1 hv2
    have hvW := (hVO hv).1
    have hTW := hTm v (hVO hv)
    let y : C.domain := C.innerPoint ⟨v, hvW⟩
    let y' : C'.domain := C'.innerPoint ⟨T v, hTW⟩
    obtain ⟨σ, τ, hy⟩ := C.exists_signed y
    obtain ⟨σ', τ', hy'⟩ := C'.exists_signed y'
    have hs := C.strict_cellAt D hy hv1 hv2
    have e : C.cellAt D σ τ (C.cell y) = C'.cellAt D σ' τ' (C'.cell y') := by
      refine D.eq_of_cellMk_eq hs ?_
      rw [← C.param_eq D hy, ← C'.param_eq D hy', ← C.innerParam_eq, ← C'.innerParam_eq]
      exact (hTe v (hVO hv)).symm
    have hb : y'.1.1 1 ≠ 0 ∧ y'.1.1 2 ≠ 0 := by
      rw [e] at hs
      constructor <;> intro h
      · rw [← congrFun hy' 1] at h
        have hk : (C'.cell y').1 (C'.order 2) = 0 := by
          revert h; cases σ' <;> simp [CellFrame.signed]
        cases τ'
        · exact (hs (C'.order 2)).1 hk
        · exact (hs (D.gluing (C'.base.1, C'.order 0) (C'.order 2))).1
            ((permCell_symm_apply _ _ _).trans hk)
      · rw [← congrFun hy' 2] at h
        have hk : (C'.cell y').1 (C'.order 0) = 1 / 2 := by
          revert h; cases τ' <;> simp [CellFrame.signed] <;> intro h <;> linarith
        cases τ'
        · exact (hs (C'.order 0)).2 hk
        · exact (hs (D.gluing (C'.base.1, C'.order 0) (C'.order 0))).2
            ((permCell_symm_apply _ _ _).trans hk)
    refine ⟨hb.1, hb.2, C.cell y, C'.cell y', ?_, ?_⟩
    all_goals
      obtain ⟨rfl, rfl⟩ := C.sign_unique hy hv1 hv2
      obtain ⟨rfl, rfl⟩ := C'.sign_unique hy' hb.1 hb.2
    · exact (C.leaf_eq D hy).trans ((congrArg (fun z => ofCoords z.2.1.1) e).trans
        (C'.leaf_eq D hy').symm)
    · exact congrArg (fun z => z.2.2) e
  obtain ⟨h1', h2', r, r', -, hlayer⟩ := key x₂ hx₂V h1 h2
  set σ := decide (x₂.down 1 < 0)
  set τ := decide (x₂.down 2 < 0)
  set σ' := decide ((T x₂).down 1 < 0)
  set τ' := decide ((T x₂).down 2 < 0)
  set b := (C.cellAt D σ τ r).2.2
  have hA : ∀ v, Carries (signClass C.sheet) (signClass b) (liftMap (C.leaf D σ τ)) v := fun v => by
    simpa [b] using (C.turns_leaf D σ τ r).carries C.sheet v
  have hA' : ∀ v, Carries (signClass C'.sheet) (signClass b) (liftMap (C'.leaf D σ' τ')) v :=
    fun v => by
      rw [hlayer]
      simpa using (C'.turns_leaf D σ' τ' r').carries C'.sheet v
  have hnear : ∀ᶠ v in 𝓝 x₂, (liftMap (C'.leaf D σ' τ') ∘ T) v = liftMap (C.leaf D σ τ) v := by
    have hc : ∀ m, ContinuousAt (fun v : Space3.{0} => v.down m) x₂ := fun m =>
      ((PiLp.continuous_apply 2 _ m).comp continuous_uliftDown).continuousAt
    have hc' : ∀ m, ContinuousAt (fun v : Space3.{0} => (T v).down m) x₂ := fun m =>
      (((PiLp.continuous_apply 2 _ m).comp continuous_uliftDown).continuousAt).comp
        (hTc.continuousAt (hV.mem_nhds hx₂V))
    have hs : ∀ {F : Space3.{0} → ℝ}, ContinuousAt F x₂ → F x₂ ≠ 0 →
        ∀ᶠ v in 𝓝 x₂, F v ≠ 0 ∧ decide (F v < 0) = decide (F x₂ < 0) := by
      intro F hF hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hF.eventually (eventually_lt_nhds h)).mono fun v hv => ⟨hv.ne, by simp [h, hv]⟩
      · exact (hF.eventually (eventually_gt_nhds h)).mono fun v hv =>
          ⟨hv.ne', by rw [decide_eq_decide]; exact iff_of_false hv.le.not_gt h.le.not_gt⟩
    filter_upwards [hV.mem_nhds hx₂V, hs (hc 1) h1, hs (hc 2) h2, hs (hc' 1) h1', hs (hc' 2) h2']
      with v hv g1 g2 g3 g4
    obtain ⟨hv1, e1⟩ := g1
    obtain ⟨hv2, e2⟩ := g2
    obtain ⟨-, e1'⟩ := g3
    obtain ⟨-, e2'⟩ := g4
    obtain ⟨-, -, _, _, hle, -⟩ := key v hv hv1 hv2
    rw [e1, e2, e1', e2'] at hle
    exact congrArg ULift.up hle.symm
  have hgood : ∀ v ∈ V, Carries (signClass C.sheet) (signClass C'.sheet) T v := by
    rcases carries_or_carries_neg (isFamilyOn_signClass C.sheet hV)
      (isFamilyOn_signClass C'.sheet C'.isOpen_innerDomain)
      (isPreconnected_preimage_down (convex_ball x.down ε).isPreconnected) hTV
      (fun v hv => hTm v (hVO hv)) with h | h
    · exact h
    · exfalso
      have h3 := ((h x₂ hx₂V).comp (hA' (T x₂)).neg).congr hnear
      refine signClass_ne_not b (liftMap (C.leaf D σ τ) x₂) ?_
      rw [signClass_not]
      exact (hA x₂).unique h3
  have h3 := (hgood x hxV).comp (hν' _ (hTm x hxO))
  have h4 := h3.congr (f' := f) (Filter.mem_of_superset (hV.mem_nhds hxV)
    fun v hv => hTe v (hVO hv))
  exact (hν x hx).unique h4

/-- **The model of the exterior is orientable.** -/
theorem nonempty_orientation_cellSpace : Nonempty (TopManifold.Orientation 3 D.CellSpace) := by
  classical
  have := D.t2Space_cellSpace
  choose ν hν using fun C : CellFrame (g := g) =>
    exists_carries C.isOpen_innerDomain (C.isOpenEmbedding_innerParam D) (signClass C.sheet)
  have hcentre : ∀ z ∉ D.cellBoundary, ∃ v ∈ (D.frameAt z).innerDomain,
      (D.frameAt z).innerParam D v = z := by
    intro z hz
    have e := D.param_frameAt z
    have h0 : 0 < (D.frameAt z).centre.1.1 0 := lt_of_le_of_ne (D.frameAt z).centre.1.2
      fun h => hz (e ▸ ((D.frameAt z).param_mem_cellBoundary_iff D _).2 h.symm)
    refine ⟨⟨(D.frameAt z).centre.1.1⟩, ⟨h0, (D.frameAt z).centre.2⟩, ?_⟩
    exact ((D.frameAt z).innerParam_eq D ⟨_, h0, (D.frameAt z).centre.2⟩).trans e
  let ρ : ClassFamily 3 D.CellSpace := fun z => ν (D.frameAt z) z
  have hfam : IsFamilyOn ρ (manifoldInterior 3 D.CellSpace) := by
    have hI : manifoldInterior 3 D.CellSpace = D.cellBoundaryᶜ := by
      rw [← D.boundary_cellSpace]
      exact Set.ext fun x => ⟨fun hx => hx, fun hx => fun {_} => hx⟩
    have hoff : ∀ (C : CellFrame (g := g)) v, v ∈ C.innerDomain →
        C.innerParam D v ∉ D.cellBoundary := by
      intro C v hv
      rw [C.innerParam_eq D ⟨v, hv⟩, C.param_mem_cellBoundary_iff]
      exact hv.1.ne'
    rw [hI]
    refine IsFamilyOn.of_local fun z hz => ?_
    obtain ⟨v, hv, hvz⟩ := hcentre z hz
    refine ⟨(D.frameAt z).innerParam D '' (D.frameAt z).innerDomain, ⟨v, hv, hvz⟩,
      fun _ ⟨u, hu, e⟩ => e ▸ hoff _ u hu, ?_⟩
    refine (isFamilyOn_signClass _ (D.frameAt z).isOpen_innerDomain).image
      ((D.frameAt z).isOpenEmbedding_innerParam D) fun u hu => (hν _ u hu).congr_target ?_
    obtain ⟨w, hw, hwe⟩ := hcentre _ (hoff (D.frameAt z) u hu)
    exact D.innerParam_carries_compat _ _ (hν _) (hν _) hu hw hwe.symm
  obtain ⟨o, -⟩ := exists_orientation D.isTopologicalManifold_cellSpace hfam
  exact ⟨o⟩

end FundamentalShadowLink

end
