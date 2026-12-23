/-
The triple lines of the dual spine of a gluing.
-/
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpineKinds
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The triple lines of the dual spine

The spine points near a face, those whose smallest coordinate is alone at the label of the face on
one of its two sides, form an open piece of the spine that is a triple line times three half
intervals: the height over the face is the coordinate along the line, the side being its sign.
So the triple line of a face is an open interval and its points have the triple kind.

This file holds proof lemmas only.
-/

noncomputable section

open Equiv Set Topology SpineModel

namespace TetrahedralGluing

/-- The coordinates at height `h` over the face `d`, at given distances into the three wings. -/
def edgeWeights (d : Fin 4) (h : ℝ) (s : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) d (h / 4) fun k => h / 4 + (1 - h) * (1 - s k) / (3 - ∑ l, s l)

/-- The distances into the wings of a point of one wing. -/
def wingVector (k : Fin 3) (s : ℝ) : Fin 3 → ℝ :=
  fun l => if l = k then s else 0

/-- The coordinate at the face is a quarter of the height. -/
theorem edgeWeights_self (d : Fin 4) (h : ℝ) (s : Fin 3 → ℝ) : edgeWeights d h s d = h / 4 := by
  simp [edgeWeights]

/-- The coordinates off the face. -/
theorem edgeWeights_succAbove (d : Fin 4) (h s : ℝ) (k l : Fin 3) :
    edgeWeights d h (wingVector k s) (d.succAbove l) =
      h / 4 + (if l = k then 1 - s else 1) * ((1 - h) / (3 - s)) := by
  rw [edgeWeights, Fin.insertNth_apply_succAbove]
  simp only [wingVector, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

section Weights

variable {h s : ℝ} {k : Fin 3} (d : Fin 4)

/-- No coordinate is below the one at the face. -/
theorem edgeWeights_self_le (hh : h ≤ 1) (hs : s ≤ 1) (c : Fin 4) :
    h / 4 ≤ edgeWeights d h (wingVector k s) c := by
  obtain rfl | hc := eq_or_ne c d
  · rw [edgeWeights_self]
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hc
  rw [edgeWeights_succAbove]
  have : 0 ≤ (1 - h) / (3 - s) := div_nonneg (by linarith) (by linarith)
  split_ifs <;> nlinarith

/-- No coordinate is above the two on the other wings. -/
theorem edgeWeights_le_top (hh : h ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) {l : Fin 3} (hl : l ≠ k)
    (c : Fin 4) :
    edgeWeights d h (wingVector k s) c ≤ edgeWeights d h (wingVector k s) (d.succAbove l) := by
  have h0 : 0 ≤ (1 - h) / (3 - s) := div_nonneg (by linarith) (by linarith)
  rw [edgeWeights_succAbove d h s k l, if_neg hl]
  obtain rfl | hc := eq_or_ne c d
  · rw [edgeWeights_self]
    linarith
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hc
  rw [edgeWeights_succAbove]
  split_ifs <;> nlinarith

/-- The coordinates are those of a point of the simplex. -/
theorem edgeWeights_mem (hh0 : 0 ≤ h) (hh : h ≤ 1) (hs : s ≤ 1) :
    edgeWeights d h (wingVector k s) ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun c => (by positivity : (0 : ℝ) ≤ h / 4).trans (edgeWeights_self_le d hh hs c), ?_⟩
  rw [Fin.sum_univ_succAbove _ d, edgeWeights_self]
  simp only [edgeWeights_succAbove, Fin.sum_univ_three]
  have : (3 : ℝ) - s ≠ 0 := by linarith
  fin_cases k <;> simp <;> field_simp <;> ring

/-- The coordinates are those of a point of a butterfly. -/
theorem isSpinePoint_edgeWeights (hh : h ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    IsSpinePoint (edgeWeights d h (wingVector k s)) := by
  have key : ∀ k : Fin 3, ∃ l m, l ≠ m ∧ l ≠ k ∧ m ≠ k := by decide
  obtain ⟨l, m, hlm, hl, hm⟩ := key k
  refine ⟨d.succAbove l, d.succAbove m, fun e => hlm (Fin.succAbove_right_injective e), ?_,
    edgeWeights_le_top d hh hs hs1 hl⟩
  simp [edgeWeights_succAbove, hl, hm]

/-- Inside the box the coordinate at the face is the smallest alone, and only there. -/
theorem isMinFace_edgeWeights_iff (hh : h ≤ 1) (hs : s ≤ 1) (e : Fin 4) :
    IsMinFace e (edgeWeights d h (wingVector k s)) ↔ e = d ∧ h < 1 ∧ s < 1 := by
  constructor
  · intro he
    obtain rfl : e = d := by_contra fun hne => absurd (he d (Ne.symm hne)) (not_lt.2 (by
      rw [edgeWeights_self]; exact edgeWeights_self_le d hh hs e))
    have hk := he (e.succAbove k) (Fin.succAbove_ne e k)
    rw [edgeWeights_self, edgeWeights_succAbove, if_pos rfl, lt_add_iff_pos_right] at hk
    refine ⟨rfl, hh.lt_of_ne fun h1 => ?_, hs.lt_of_ne fun h1 => ?_⟩ <;> simp [h1] at hk
  · rintro ⟨rfl, hh1, hs1⟩ c hc
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hc
    rw [edgeWeights_self, edgeWeights_succAbove, lt_add_iff_pos_right]
    have : 0 < (1 - h) / (3 - s) := div_pos (by linarith) (by linarith)
    exact mul_pos (by split_ifs <;> linarith) this

/-- Inside the box the point is a triple point exactly on the line. -/
theorem isTriplePoint_edgeWeights_iff (hh : h < 1) (hs : 0 ≤ s) (hs1 : s < 1) :
    IsTriplePoint (edgeWeights d h (wingVector k s)) ↔ s = 0 := by
  have key : ∀ k : Fin 3, ∃ l, l ≠ k := by decide
  obtain ⟨l, hl⟩ := key k
  constructor
  · rintro ⟨e, he⟩
    obtain rfl : d = e := by_contra fun hne =>
      absurd (((isMinFace_edgeWeights_iff d hh.le hs1.le d).2 ⟨rfl, hh, hs1⟩) _
        (Fin.succAbove_ne d k)) (he d hne _).not_gt
    have := he _ (Fin.succAbove_ne d k) (d.succAbove l)
    rw [edgeWeights_succAbove, edgeWeights_succAbove, if_neg hl, if_pos rfl] at this
    have : 0 < (1 - h) / (3 - s) := div_pos (by linarith) (by linarith)
    nlinarith
  · rintro rfl
    refine ⟨d, fun c hc e => ?_⟩
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hc
    refine (edgeWeights_le_top d hh.le le_rfl zero_le_one hl e).trans (le_of_eq ?_)
    simp [edgeWeights_succAbove]

/-- Inside the box a point is known by its coordinates. -/
theorem edgeWeights_inj {h' s' : ℝ} {k' : Fin 3} (hh : h < 1) (hs' : s' ≤ 1)
    (he : edgeWeights d h (wingVector k s) = edgeWeights d h' (wingVector k' s')) :
    h = h' ∧ wingVector k s = wingVector k' s' := by
  obtain rfl : h = h' := by
    have := congrFun he d
    simp only [edgeWeights_self] at this
    linarith
  refine ⟨rfl, funext fun m => ?_⟩
  have key : ∀ k k' : Fin 3, ∃ l, l ≠ k ∧ l ≠ k' := by decide
  obtain ⟨l, hl, hl'⟩ := key k k'
  have hd := congrFun he (d.succAbove l)
  rw [edgeWeights_succAbove, edgeWeights_succAbove, if_neg hl, if_neg hl', one_mul, one_mul,
    add_right_inj] at hd
  have hm := congrFun he (d.succAbove m)
  rw [edgeWeights_succAbove, edgeWeights_succAbove, hd, add_right_inj,
    mul_left_inj' (div_ne_zero (by linarith) (by linarith))] at hm
  simp only [wingVector]
  split_ifs at hm ⊢ <;> linarith

end Weights

/-- Every point with the smallest coordinate alone at `d` has such coordinates. -/
theorem exists_edgeWeights_eq {d : Fin 4} {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    (hp : IsSpinePoint y) (hd : IsMinFace d y) :
    ∃ h s : ℝ, ∃ k, 0 ≤ h ∧ h < 1 ∧ 0 ≤ s ∧ s < 1 ∧ edgeWeights d h (wingVector k s) = y := by
  obtain ⟨a, b, hab, he, hle⟩ := hp
  have had : a ≠ d := by
    rintro rfl
    exact (hd b (Ne.symm hab)).not_ge (hle b)
  have hbd : b ≠ d := by
    rintro rfl
    exact (hd a hab).ne he.symm
  obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq had
  obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hbd
  have key : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ →
      ∃ k, k₁ ≠ k ∧ k₂ ≠ k ∧ ∀ l, l = k₁ ∨ l = k₂ ∨ l = k := by decide
  obtain ⟨k, hk1, hk2, hcov⟩ := key k₁ k₂ fun e => hab (congrArg _ e)
  have hsum := hy.2
  rw [Fin.sum_univ_succAbove _ d] at hsum
  have hsum3 : ∑ l, y (d.succAbove l) = 2 * y (d.succAbove k₁) + y (d.succAbove k) := by
    have h3 : (Finset.univ : Finset (Fin 3)) = {k₁, k₂, k} :=
      (Finset.eq_univ_of_forall fun l => by simpa using hcov l).symm
    have hk12 : k₁ ≠ k₂ := fun e => hab (congrArg _ e)
    rw [h3, Finset.sum_insert (by simp [hk1, hk12]),
      Finset.sum_insert (by simp [hk2]), Finset.sum_singleton, ← he]
    ring
  rw [hsum3] at hsum
  have hD : 0 < y (d.succAbove k₁) - y d := sub_pos.2 (hd _ had)
  have hk := hd _ (Fin.succAbove_ne d k)
  set D := y (d.succAbove k₁) - y d with hDdef
  set s := (y (d.succAbove k₁) - y (d.succAbove k)) / D with hsdef
  have hsD : s * D = y (d.succAbove k₁) - y (d.succAbove k) := div_mul_cancel₀ _ hD.ne'
  have hs1 : s < 1 := by
    rw [hsdef, div_lt_one hD]
    linarith
  have hD' : (1 - 4 * y d) / (3 - s) = D := by
    rw [div_eq_iff (by linarith)]
    linear_combination -hsum - 3 * hDdef + hsD
  refine ⟨4 * y d, s, k, by linarith [hy.1 d], by linarith,
    div_nonneg (sub_nonneg.2 (hle _)) hD.le, hs1, funext fun c => ?_⟩
  obtain rfl | hc := eq_or_ne c d
  · rw [edgeWeights_self]
    ring
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hc
  rw [edgeWeights_succAbove, hD']
  obtain rfl | rfl | rfl := hcov l
  · simp [hk1]; linarith
  · simp [hk2]; linarith
  · simp only [if_true]
    linear_combination hDdef - hsD

/-- A point of the model is known by its height and its wing. -/
theorem exists_tripleLine_eq (z : tripleLine) : ∃ (k : Fin 3) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
    |z.1 0| ≤ 1 ∧ (fun l => TetrahedralCone.wingCoord l z) = wingVector k s ∧
    z.1 = z.1 0 • ![1, 0, 0] + s • wingEnd k ∧ ‖z.1‖ = max |z.1 0| s := by
  obtain ⟨t, k, s, ht, hs, hs1, hz⟩ := z.2
  have h0 : z.1 0 = t := by rw [hz, TetrahedralCone.apply_zero_wing]
  refine ⟨k, s, hs, hs1, h0 ▸ ht, funext fun l => ?_, h0 ▸ hz, ?_⟩
  · rw [hz]
    exact TetrahedralCone.wingCoord_wing t hs k l
  · rw [h0, hz, TetrahedralCone.norm_wing t hs]

/-- The coordinates over the face `d` at a point of the model. -/
def edgePoint (d : Fin 4) (z : tripleLine) : stdSimplex ℝ (Fin 4) :=
  ⟨edgeWeights d |z.1 0| fun l => TetrahedralCone.wingCoord l z, by
    obtain ⟨k, s, -, hs1, hh, hw, -⟩ := exists_tripleLine_eq z
    rw [hw]
    exact edgeWeights_mem d (abs_nonneg _) hh hs1⟩

/-- The coordinates at a point of a wing of the model. -/
theorem edgePoint_eq (d : Fin 4) {z : tripleLine} {k : Fin 3} {s : ℝ}
    (hw : (fun l => TetrahedralCone.wingCoord l z) = wingVector k s) :
    (edgePoint d z : Fin 4 → ℝ) = edgeWeights d |z.1 0| (wingVector k s) :=
  congrArg (edgeWeights d |z.1 0|) hw

/-- The coordinate at the face at a point of the model. -/
theorem edgePoint_self (d : Fin 4) (z : tripleLine) :
    (edgePoint d z : Fin 4 → ℝ) d = |z.1 0| / 4 := by
  obtain ⟨k, s, -, -, -, hw, -⟩ := exists_tripleLine_eq z
  rw [edgePoint_eq d hw, edgeWeights_self]

/-- They are coordinates of points of butterflies. -/
theorem isSpinePoint_edgePoint (d : Fin 4) (z : tripleLine) : IsSpinePoint (edgePoint d z) := by
  obtain ⟨k, s, hs, hs1, hh, hw, -⟩ := exists_tripleLine_eq z
  rw [edgePoint_eq d hw]
  exact isSpinePoint_edgeWeights d hh hs hs1

/-- The coordinate at the face is the smallest alone exactly inside the box. -/
theorem isMinFace_edgePoint_iff (d e : Fin 4) (z : tripleLine) :
    IsMinFace e (edgePoint d z) ↔ e = d ∧ ‖z.1‖ < 1 := by
  obtain ⟨k, s, -, hs1, hh, hw, -, hn⟩ := exists_tripleLine_eq z
  rw [edgePoint_eq d hw, isMinFace_edgeWeights_iff d hh hs1, hn, max_lt_iff]

/-- The coordinates depend continuously on the point. -/
theorem continuous_edgePoint (d : Fin 4) : Continuous (edgePoint d) := by
  refine Continuous.subtype_mk ?_ _
  have hw : ∀ l, Continuous fun z : tripleLine => TetrahedralCone.wingCoord l z := fun l =>
    (TetrahedralCone.continuous_wingCoord l).comp continuous_subtype_val
  have h0 : Continuous fun z : tripleLine => |z.1 0| :=
    ((continuous_apply 0).comp continuous_subtype_val).abs
  refine (h0.div_const 4).finInsertNth _ (continuous_pi fun l => ?_)
  refine (h0.div_const 4).add (((continuous_const.sub h0).mul
    (continuous_const.sub (hw l))).div (continuous_const.sub
      (continuous_finsetSum _ fun m _ => hw m)) fun z => ?_)
  obtain ⟨k, s, -, hs1, -, hwz, -⟩ := exists_tripleLine_eq z
  simp only [congrFun hwz, wingVector, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  linarith

universe u

variable {τ : Type u} (G : TetrahedralGluing τ)

/-- The mate of the mate is the point. -/
theorem mate_mate (t : τ) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    G.mate (G.partner (t, a)).1 (G.partner (t, a)).2 (G.mate t a x).2 = ⟨t, x⟩ := by
  simp only [mate, Prod.mk.eta, G.partner_partner, G.vertexMap_partner]
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext c
  simp

/-- The mate has the smallest coordinate alone at the partner exactly when the point has it alone
at the face. -/
theorem isMinFace_mate_iff (t : τ) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    IsMinFace (G.partner (t, a)).2 (G.mate t a x).2 ↔ IsMinFace a x := by
  rw [← G.vertexMap_self (t, a)]
  constructor
  · intro h c hc
    have := h (G.vertexMap (t, a) c) ((G.vertexMap (t, a)).injective.ne hc)
    simpa [mate] using this
  · intro h c hc
    have := h ((G.vertexMap (t, a))⁻¹ c) fun e => hc (by
      rw [← (G.vertexMap (t, a)).apply_symm_apply c]; exact congrArg _ e)
    simpa [mate] using this

/-- A mate is in a butterfly with the point. -/
theorem isSpinePoint_mate_iff (t : τ) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    IsSpinePoint (G.mate t a x).2 ↔ IsSpinePoint x :=
  isSpinePoint_comp (G.vertexMap (t, a))⁻¹ (x : Fin 4 → ℝ)

/-- A point of the model in the tetrahedron of the face. -/
def edgePre (f : τ × Fin 4) (z : tripleLine) : SpinePre (τ := τ) :=
  ⟨⟨f.1, edgePoint f.2 z⟩, isSpinePoint_edgePoint f.2 z⟩

/-- A point of the model in the tetrahedron across the face. -/
def edgeMatePre (f : τ × Fin 4) (z : tripleLine) : SpinePre (τ := τ) :=
  ⟨G.mate f.1 f.2 (edgePoint f.2 z),
    (G.isSpinePoint_mate_iff _ _ _).2 (isSpinePoint_edgePoint f.2 z)⟩

/-- The model of a triple line over a face, the two sides told by the sign of the height. -/
def edgeMap (f : τ × Fin 4) (z : tripleLine) : G.spineSet :=
  if 0 ≤ z.1 0 then G.spineMk (edgePre f z) else G.spineMk (G.edgeMatePre f z)

/-- The spine points at a face. -/
def edgeSet (f : τ × Fin 4) : Set G.spineSet :=
  G.spineMk '' {q | G.FaceStarPoint f q.1}

/-- The inside of the box. -/
def edgeBall : Set tripleLine :=
  {z | ‖z.1‖ < 1}

/-- The points on the triple lines, the centres with them. -/
def tripleSet : Set G.spineSet :=
  G.spineMk '' {q | IsTriplePoint q.1.2}

/-- Membership in the triple lines is read in any representative. -/
theorem spineMk_mem_tripleSet_iff (p : SpinePre (τ := τ)) :
    G.spineMk p ∈ G.tripleSet ↔ IsTriplePoint p.1.2 :=
  G.spineMk_mem_image_iff (P := fun q => IsTriplePoint q.2)
    (fun _ _ h => (G.isTriplePoint_iff_of_glued h).1) p

/-- On the face the two sides agree. -/
theorem spineMk_edgePre {f : τ × Fin 4} {z : tripleLine} (h : z.1 0 = 0) :
    G.spineMk (edgePre f z) = G.spineMk (G.edgeMatePre f z) :=
  Subtype.ext (Quot.sound (G.glued_mate (by simp [edgePoint_self, h])))

/-- The model maps continuously. -/
theorem continuous_edgeMap (f : τ × Fin 4) : Continuous (G.edgeMap f) := by
  refine Continuous.if_le (G.continuous_spineMk.comp ?_) (G.continuous_spineMk.comp ?_)
    continuous_const ((continuous_apply 0).comp continuous_subtype_val)
    fun z hz => G.spineMk_edgePre hz.symm
  · exact ((continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))).comp
      (continuous_edgePoint f.2)).subtype_mk _
  · exact ((continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))).comp
      ((continuous_relabelPoint _).comp (continuous_edgePoint f.2))).subtype_mk _

/-- The model meets the points at the face exactly inside the box. -/
theorem edgeMap_mem_edgeSet_iff (f : τ × Fin 4) (z : tripleLine) :
    G.edgeMap f z ∈ G.edgeSet f ↔ z ∈ edgeBall := by
  have h1 : G.spineMk (edgePre f z) ∈ G.edgeSet f ↔ z ∈ edgeBall := by
    rw [edgeSet, G.spineMk_mem_image_iff fun p q h => G.faceStarPoint_of_glued h]
    refine ⟨?_, fun hz => .inl ⟨rfl, (isMinFace_edgePoint_iff _ _ z).2 ⟨rfl, hz⟩⟩⟩
    rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact ((isMinFace_edgePoint_iff _ _ z).1 h).2
  have h2 : G.spineMk (G.edgeMatePre f z) ∈ G.edgeSet f ↔ z ∈ edgeBall := by
    rw [edgeSet, G.spineMk_mem_image_iff fun p q h => G.faceStarPoint_of_glued h]
    refine ⟨?_, fun hz => .inr ⟨rfl,
      (G.isMinFace_mate_iff _ _ _).2 ((isMinFace_edgePoint_iff _ _ z).2 ⟨rfl, hz⟩)⟩⟩
    intro h
    obtain ⟨e, he⟩ : ∃ e, IsMinFace e (edgePoint f.2 z) := by
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨(G.vertexMap f)⁻¹ f.2, fun c hc => by
          have := h (G.vertexMap f c) fun e => hc (by simp [← e])
          simpa [edgeMatePre, mate] using this⟩
      · exact ⟨f.2, (G.isMinFace_mate_iff _ _ _).1 h⟩
    exact ((isMinFace_edgePoint_iff _ _ z).1 he).2
  unfold edgeMap
  split_ifs
  exacts [h1, h2]

/-- Inside the box the model is not folded. -/
theorem injOn_edgeMap (f : τ × Fin 4) : InjOn (G.edgeMap f) edgeBall := by
  intro z hz z' hz' h
  have hmin : ∀ w ∈ edgeBall, IsMinFace f.2 (edgePoint f.2 w) := fun w hw =>
    (isMinFace_edgePoint_iff _ _ w).2 ⟨rfl, hw⟩
  have hside : ∀ w ∈ edgeBall, ∀ w' ∈ edgeBall,
      (edgePre f w).1 ≠ (G.edgeMatePre f w').1 := by
    intro w hw w' hw' e
    have h2 := (G.isMinFace_mate_iff f.1 f.2 _).2 (hmin w' hw')
    change (⟨f.1, edgePoint f.2 w⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) = G.mate f.1 f.2 _ at e
    rw [← e] at h2
    exact G.partner_ne f (Prod.ext (congrArg Sigma.fst e).symm (h2.eq (hmin w hw)))
  have hcoord : ∀ w ∈ edgeBall, ∀ w' ∈ edgeBall, edgePoint f.2 w = edgePoint f.2 w' →
      |w.1 0| = |w'.1 0| ∧ (w.1 0 = w'.1 0 → w = w') := by
    intro w hw w' hw' e
    obtain ⟨k, s, -, -, -, hwk, hwe, hn⟩ := exists_tripleLine_eq w
    obtain ⟨k', s', -, hs', -, hwk', hwe', -⟩ := exists_tripleLine_eq w'
    have e' := congrArg (fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ)) e
    simp only [edgePoint_eq _ hwk, edgePoint_eq _ hwk'] at e'
    obtain ⟨hh, hv⟩ := edgeWeights_inj _ ((le_max_left _ _).trans_lt (hn.symm.trans_lt hw)) hs' e'
    refine ⟨hh, fun h0 => Subtype.ext ?_⟩
    rw [hwe, hwe', h0, add_right_inj]
    have hk := congrFun hv k
    simp only [wingVector, if_true] at hk
    split_ifs at hk with hkk
    · rw [hk, hkk]
    · have hk' := congrFun hv k'
      simp only [wingVector, if_true, if_neg (Ne.symm hkk)] at hk'
      simp [hk, ← hk']
  have zero : ∀ w : tripleLine, ((edgePoint f.2 w : Fin 4 → ℝ) f.2) = 0 → w.1 0 = 0 := fun w h0 =>
    by simpa [edgePoint_self] using h0
  simp only [edgeMap] at h
  split_ifs at h with hp hp' hp'
  · rcases G.eq_or_eq_mate_of_mk_eq (hmin z hz) (G.mk_eq_of_spineMk_eq h) with e | ⟨-, e⟩
    · obtain ⟨hh, heq⟩ := hcoord z' hz' z hz (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
      rw [abs_of_nonneg hp, abs_of_nonneg hp'] at hh
      exact (heq hh).symm
    · exact absurd e (hside z' hz' z hz)
  · rcases G.eq_or_eq_mate_of_mk_eq (hmin z hz) (G.mk_eq_of_spineMk_eq h) with e | ⟨h0, e⟩
    · exact absurd e.symm (hside z hz z' hz')
    · have he : edgePoint f.2 z' = edgePoint f.2 z :=
        eq_of_heq (Sigma.mk.inj_iff.1 ((G.mate_mate _ _ _).symm.trans
          ((congrArg (fun p => G.mate (G.partner f).1 (G.partner f).2 p.2) e).trans
            (G.mate_mate _ _ _)))).2
      have := (hcoord z' hz' z hz he).1
      rw [zero z h0, abs_zero, abs_eq_zero] at this
      linarith
  · rcases G.eq_or_eq_mate_of_mk_eq (hmin z' hz') (G.mk_eq_of_spineMk_eq h.symm) with e | ⟨h0, e⟩
    · exact absurd e.symm (hside z' hz' z hz)
    · have he : edgePoint f.2 z = edgePoint f.2 z' :=
        eq_of_heq (Sigma.mk.inj_iff.1 ((G.mate_mate _ _ _).symm.trans
          ((congrArg (fun p => G.mate (G.partner f).1 (G.partner f).2 p.2) e).trans
            (G.mate_mate _ _ _)))).2
      have := (hcoord z hz z' hz' he).1
      rw [zero z' h0, abs_zero, abs_eq_zero] at this
      linarith
  · rcases G.eq_or_eq_mate_of_mk_eq ((G.isMinFace_mate_iff f.1 f.2 _).2 (hmin z hz))
        (G.mk_eq_of_spineMk_eq h) with e | ⟨h0, -⟩
    · have he : edgePoint f.2 z' = edgePoint f.2 z :=
        eq_of_heq (Sigma.mk.inj_iff.1 ((G.mate_mate _ _ _).symm.trans
          ((congrArg (fun p => G.mate (G.partner f).1 (G.partner f).2 p.2) e).trans
            (G.mate_mate _ _ _)))).2
      obtain ⟨hh, heq⟩ := hcoord z' hz' z hz he
      rw [abs_of_neg (not_le.1 hp), abs_of_neg (not_le.1 hp'), neg_inj] at hh
      exact (heq hh).symm
    · refine absurd (zero z ?_) (not_le.1 hp).ne
      simpa [edgeMatePre, mate, ← G.vertexMap_self f] using h0

/-- The model covers the points at the face. -/
theorem image_edgeMap (f : τ × Fin 4) : G.edgeMap f '' edgeBall = G.edgeSet f := by
  refine Subset.antisymm (image_subset_iff.2 fun z hz => (G.edgeMap_mem_edgeSet_iff f z).2 hz) ?_
  rintro _ ⟨⟨⟨t, y⟩, hp⟩, hmem, rfl⟩
  have build : ∀ y : stdSimplex ℝ (Fin 4), IsSpinePoint y → IsMinFace f.2 y → ∀ σ : ℝ, |σ| = 1 →
      ∃ z ∈ edgeBall, edgePoint f.2 z = y ∧ ∃ h, 0 ≤ h ∧ z.1 0 = σ * h := by
    intro y hy hd σ hσ
    obtain ⟨h, s, k, hh0, hh1, hs, hs1, he⟩ := exists_edgeWeights_eq y.2 hy hd
    have ha : |σ * h| = h := by rw [abs_mul, hσ, one_mul, abs_of_nonneg hh0]
    let w : Fin 3 → ℝ := (σ * h) • ![1, 0, 0] + s • wingEnd k
    have hw0 : w 0 = σ * h := TetrahedralCone.apply_zero_wing _ _ k
    refine ⟨⟨w, σ * h, k, s, by rw [ha]; exact hh1.le, hs, hs1.le, rfl⟩, ?_,
      Subtype.ext ?_, h, hh0, hw0⟩
    · change ‖w‖ < 1
      rw [TetrahedralCone.norm_wing _ hs k, ha]
      exact max_lt hh1 hs1
    · refine (edgePoint_eq f.2 (funext fun l => TetrahedralCone.wingCoord_wing _ hs k l)).trans ?_
      change edgeWeights f.2 |w 0| _ = _
      rw [hw0, ha, he]
  rcases hmem with ⟨ht, hd⟩ | ⟨ht, hd⟩ <;> dsimp only at ht hd <;> subst t
  · obtain ⟨z, hz, he, h, hh, h0⟩ := build y hp hd 1 abs_one
    refine ⟨z, hz, ?_⟩
    rw [edgeMap, if_pos (by rw [h0, one_mul]; exact hh)]
    exact congrArg G.spineMk (Subtype.ext (congrArg (Sigma.mk f.1) he))
  · have hback := G.mate_mate (G.partner f).1 (G.partner f).2 y
    have hd' := (G.isMinFace_mate_iff (G.partner f).1 (G.partner f).2 y).2 hd
    have hp' := (G.isSpinePoint_mate_iff (G.partner f).1 (G.partner f).2 y).2 hp
    simp only [Prod.mk.eta, G.partner_partner] at hback hd'
    obtain ⟨z, hz, he, h, hh, h0⟩ := build _ hp' hd' (-1) (by simp)
    refine ⟨z, hz, ?_⟩
    have hm : G.edgeMatePre f z = ⟨⟨(G.partner f).1, y⟩, hp⟩ :=
      Subtype.ext ((congrArg (G.mate f.1 f.2) he).trans hback)
    rw [edgeMap]
    split_ifs with hsgn
    · rw [G.spineMk_edgePre (by linarith), hm]
    · rw [hm]

/-- Inside the box the triple line is the axis. -/
theorem edgeMap_mem_tripleSet_iff (f : τ × Fin 4) {z : tripleLine} (hz : z ∈ edgeBall) :
    G.edgeMap f z ∈ G.tripleSet ↔ z.1 = z.1 0 • ![1, 0, 0] := by
  obtain ⟨k, s, hs, -, -, hw, he, hn⟩ := exists_tripleLine_eq z
  have hlt : |z.1 0| < 1 ∧ s < 1 := max_lt_iff.1 (hn.symm.trans_lt hz)
  have key : IsTriplePoint (edgePoint f.2 z) ↔ z.1 = z.1 0 • ![1, 0, 0] := by
    rw [edgePoint_eq _ hw, isTriplePoint_edgeWeights_iff _ hlt.1 hs hlt.2]
    refine ⟨fun h0 => by rw [h0, zero_smul, add_zero] at he; exact he, fun h => ?_⟩
    have hk := congrFun hw k
    rw [h] at hk
    fin_cases k <;> simp [TetrahedralCone.wingCoord, wingVector] at hk <;> exact hk.symm
  unfold edgeMap
  split_ifs <;> rw [spineMk_mem_tripleSet_iff]
  · exact key
  · exact (isTriplePoint_comp (G.vertexMap f)⁻¹ (edgePoint f.2 z : Fin 4 → ℝ)).trans key

/-- A point of the axis of the model. -/
def axisPoint (a : Metric.ball (0 : ℝ) 1) : tripleLine :=
  ⟨a.1 • ![1, 0, 0], a.1, 0, 0, by
    have := mem_ball_zero_iff.1 a.2
    rw [Real.norm_eq_abs] at this
    exact this.le, le_rfl, zero_le_one, by simp⟩

/-- The axis is inside the box. -/
theorem axisPoint_mem (a : Metric.ball (0 : ℝ) 1) : axisPoint a ∈ edgeBall := by
  have := mem_ball_zero_iff.1 a.2
  rw [Real.norm_eq_abs] at this
  change ‖a.1 • ![(1 : ℝ), 0, 0]‖ < 1
  rw [show a.1 • ![(1 : ℝ), 0, 0] = a.1 • ![1, 0, 0] + (0 : ℝ) • wingEnd 0 by simp,
    TetrahedralCone.norm_wing _ le_rfl]
  exact max_lt this one_pos

/-- The first coordinate of a point of the axis. -/
theorem axisPoint_zero (a : Metric.ball (0 : ℝ) 1) : (axisPoint a).1 0 = a := by
  simp [axisPoint]

/-- The triple line of a face is the image of the axis. -/
theorem range_axis (f : τ × Fin 4) :
    (range fun a => G.edgeMap f (axisPoint a)) = G.edgeSet f ∩ G.tripleSet := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(G.edgeMap_mem_edgeSet_iff f _).2 (axisPoint_mem a),
      (G.edgeMap_mem_tripleSet_iff f (axisPoint_mem a)).2 (by
        rw [axisPoint_zero]; rfl)⟩
  · rintro ⟨hx, hx'⟩
    rw [← G.image_edgeMap f] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have ha : |z.1 0| < 1 := by
      obtain ⟨k, s, -, -, -, -, -, hn⟩ := exists_tripleLine_eq z
      exact (le_max_left _ _).trans_lt (hn.symm.trans_lt hz)
    exact ⟨⟨z.1 0, by simpa using ha⟩, congrArg (G.edgeMap f)
      (Subtype.ext ((G.edgeMap_mem_tripleSet_iff f hz).1 hx').symm)⟩

variable [Finite τ]

/-- The points at a face form an open set. -/
theorem isOpen_edgeSet (f : τ × Fin 4) : IsOpen (G.edgeSet f) :=
  G.isOpen_image_spineMk (fun _ _ h => G.faceStarPoint_of_glued h) (G.isOpen_faceStarPoint f)

/-- Inside the box the model is an open piece of the spine. -/
theorem isOpenEmbedding_edgeMap (f : τ × Fin 4) :
    IsOpenEmbedding (edgeBall.domRestrict (G.edgeMap f)) := by
  have := G.t2Space_space
  have : CompactSpace tripleLine :=
    isCompact_iff_compactSpace.1 TetrahedralCone.isConeModel_tripleLine.isCompact
  refine isOpenEmbedding_domRestrict_of_compact (G.continuous_edgeMap f) (G.injOn_edgeMap f)
    (fun z hz => ?_) (G.image_edgeMap f ▸ G.isOpen_edgeSet f)
  rw [G.image_edgeMap f] at hz
  exact (G.edgeMap_mem_edgeSet_iff f z).1 hz

/-- The triple line of a face is an open interval. -/
theorem nonempty_edgeSet_inter_tripleSet_homeomorph (f : τ × Fin 4) :
    Nonempty (↥(G.edgeSet f ∩ G.tripleSet) ≃ₜ ℝ) := by
  have hin : IsEmbedding fun a : Metric.ball (0 : ℝ) 1 =>
      (⟨axisPoint a, axisPoint_mem a⟩ : edgeBall) := by
    refine IsEmbedding.of_comp ?_ (g := fun z : edgeBall => z.1.1 0) ?_ ?_
    · exact ((continuous_subtype_val.smul continuous_const).subtype_mk _).subtype_mk _
    · exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)
    · rw [show ((fun z : edgeBall => z.1.1 0) ∘ fun a : Metric.ball (0 : ℝ) 1 =>
        (⟨axisPoint a, axisPoint_mem a⟩ : edgeBall)) = Subtype.val from funext axisPoint_zero]
      exact IsEmbedding.subtypeVal
  have hemb : IsEmbedding fun a => G.edgeMap f (axisPoint a) :=
    (G.isOpenEmbedding_edgeMap f).isEmbedding.comp hin
  exact ⟨(Homeomorph.setCongr (G.range_axis f).symm).trans
    (hemb.toHomeomorph.symm.trans Homeomorph.unitBall.symm)⟩

/-- The points of a triple line have the triple kind. -/
theorem kind_of_mem_edgeSet_inter_tripleSet (f : τ × Fin 4) {x : G.spineSet}
    (hx : x ∈ G.edgeSet f ∩ G.tripleSet) : IsSpinePointOfKind G.spineSet tripleLine x := by
  have := G.t2Space_space
  rw [← G.range_axis f] at hx
  obtain ⟨⟨a, ha⟩, rfl⟩ := hx
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ha
  set ε := (1 - |a|) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hmem : ∀ y : tripleLine, a • ![1, 0, 0] + ε • y.1 ∈ tripleLine ∧
      ‖a • ![1, 0, 0] + ε • y.1‖ < 1 := fun y => by
    obtain ⟨t, k, s, ht, hs, hs1, hy⟩ := y.2
    have hab : |a + ε * t| ≤ |a| + ε := by
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul, abs_of_pos hε0]
      exact mul_le_of_le_one_right hε0.le ht
    have hs' : ε * s ≤ ε := mul_le_of_le_one_right hε0.le hs1
    have he : a • ![1, 0, 0] + ε • y.1 = (a + ε * t) • ![1, 0, 0] + (ε * s) • wingEnd k := by
      rw [hy, smul_add, smul_smul, smul_smul, add_smul, add_assoc]
    refine ⟨⟨a + ε * t, k, ε * s, ?_, mul_nonneg hε0.le hs, ?_, he⟩, ?_⟩
    · linarith
    · linarith [abs_nonneg a]
    · rw [he, TetrahedralCone.norm_wing _ (mul_nonneg hε0.le hs)]
      refine max_lt ?_ ?_ <;> linarith [abs_nonneg a]
  refine SpinePointKinds.kind_of_map TetrahedralCone.isConeModel_tripleLine
    (fun y => G.edgeMap f ⟨_, (hmem y).1⟩) ?_ ?_ ?_ ?_
  · exact (G.continuous_edgeMap f).comp ((continuous_const.add
      (continuous_subtype_val.const_smul ε)).subtype_mk _)
  · intro y y' h
    have := congrArg Subtype.val (G.injOn_edgeMap f (hmem y).2 (hmem y').2 h)
    exact Subtype.ext (smul_right_injective _ hε0.ne' (add_left_cancel this))
  · exact congrArg (G.edgeMap f) (Subtype.ext (by simp [axisPoint]))
  · let U : Set edgeBall := {z | ‖z.1.1 - a • ![1, 0, 0]‖ < ε}
    have hU : IsOpen U := isOpen_lt
      ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm
      continuous_const
    refine Filter.mem_of_superset (((G.isOpenEmbedding_edgeMap f).isOpenMap U hU).mem_nhds
      ⟨⟨axisPoint ⟨a, by simpa using ha⟩, axisPoint_mem _⟩, by
        change ‖a • ![(1 : ℝ), 0, 0] - a • ![1, 0, 0]‖ < ε
        rwa [sub_self, norm_zero], rfl⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, s, hs, -, -, -, he, -⟩ := exists_tripleLine_eq z.1
    have hn : max |z.1.1 0 - a| s < ε := by
      rw [← TetrahedralCone.norm_wing (z.1.1 0 - a) hs k, sub_smul, sub_add_eq_add_sub, ← he]
      exact hz
    rw [max_lt_iff] at hn
    have hyz : a • ![1, 0, 0] + ε • (((z.1.1 0 - a) / ε) • ![1, 0, 0] + (s / ε) • wingEnd k) =
        z.1.1 := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hε0.ne', mul_div_cancel₀ _ hε0.ne',
        ← add_assoc, ← add_smul, add_sub_cancel, ← he]
    refine ⟨⟨_, (z.1.1 0 - a) / ε, k, s / ε, ?_, div_nonneg hs hε0.le,
      (div_le_one hε0).2 hn.2.le, rfl⟩, congrArg (G.edgeMap f) (Subtype.ext hyz)⟩
    rw [abs_div, abs_of_pos hε0, div_le_one hε0]
    exact hn.1.le

end TetrahedralGluing

end
