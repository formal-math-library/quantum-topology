/-
The positions of the points of a layout in a cell.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.SimplicialCones

/-!
# Positions

A thin wedge over each two-dimensional cell, inside the cell below, is cleared by pushing the
simplices of that cell inwards along a direction of its level, and the stack of flat tetrahedra is
put into the room so made. Thick points being deep inside the two-dimensional cell, the wedges of
one cell are disjoint, and then the tetrahedra over one cell fill its cone, each point once up to
gluing.

## Main definitions

* `SpineCalculus.Filling.Layout.position`: the map into the cones.
* `SpineCalculus.Filling.IsSlim`: the wedges are thin.
* `SpineCalculus.Filling.Layout.IsOver`: the tetrahedra over a cell.

## Main results

* `SpineCalculus.Filling.IsSlim.exists_position_eq`: the cone is filled.
* `SpineCalculus.Filling.IsSlim.position_injective`: each point once up to gluing.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells
open Finsupp (linearCombination)

namespace SpineCalculus.Filling

variable {ι : Type*} [DecidableEq ι]

namespace Layout

variable (L : Layout ι) (S : Sites ι)

/-- The form of a two-dimensional cell, positive below it. -/
def form (F : Finset ι) : Space →ₗ[ℝ] ℝ := facetForm S (L.below F) (L.above F)

/-- The height of the stage `k` of the stack on a two-dimensional cell. -/
def stackHeight (F : Finset ι) (k : ℕ) (z : Space) : ℝ :=
  offset S.site frameBasis.det (L.dir S F) (L.flip F) k z

open Classical in
/-- The two-dimensional cells on the underside of which the cell lies. -/
def bottoms (A : Finset ι) : Finset (Finset ι) :=
  A.powerset.filter fun F => IsTwoCell S F ∧ L.below F = A

/-- The push of a point away from a two-dimensional cell. -/
def push (κ : ℝ) (F : Finset ι) (z : Space) : ℝ :=
  max 0 (κ * L.stackHeight S F (L.len F) z - L.form S F z / 2)

/-- The position of a point of a tetrahedron, given by its weights. -/
def position (κ : ℝ) : Node ι → (ι →₀ ℝ) → Space
  | Sum.inl (A, _), c => linearCombination ℝ S.site c +
      ∑ F ∈ L.bottoms S A, L.push S κ F (linearCombination ℝ S.site c) • L.dir S F
  | Sum.inr (F, j), c => linearCombination ℝ S.site c +
      (κ * (L.stackHeight S F (L.len F) (linearCombination ℝ S.site c) -
        (L.stackHeight S F j (linearCombination ℝ S.site c) +
          flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) c))) • L.dir S F

/-- The tetrahedron lies over the cell `A`: in it or on a two-dimensional cell above it. -/
def IsOver (A : Finset ι) : Node ι → Prop
  | Sum.inl (B, _) => B = A
  | Sum.inr (F, _) => L.below F = A

omit [DecidableEq ι] in
/-- The heights of the stack are not negative. -/
theorem stackHeight_nonneg (F : Finset ι) (k : ℕ) (z : Space) :
    0 ≤ L.stackHeight S F k z := by
  unfold Layout.stackHeight offset
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- The point is in the wedge of `F`. -/
def InWedge (κ : ℝ) (F : Finset ι) (y : Space) : Prop :=
  InCone S.site (L.below F) y ∧ L.form S F y < 2 * κ * L.stackHeight S F (L.len F) y

end Layout

/-- The wedges are thin: the factor `κ` is small against the depth `ε` of thick points. -/
structure IsSlim (S : Sites ι) (L : Layout ι) (κ ε : ℝ) : Prop where
  isLayout : IsLayout S L
  pos : 0 < κ
  ε_pos : 0 < ε
  deep : ∀ F, IsTwoCell S F → ∀ z, InCone S.site F z →
    InCone S.site F (z - (ε * L.stackHeight S F (L.len F) z) • siteMean S F)
  small : ∀ F, IsTwoCell S F → 4 * κ ≤ ε * L.form S F (siteMean S (L.below F))
  apart : ∀ F G, IsTwoCell S F → IsTwoCell S G → L.below F = L.below G → F ≠ G →
    4 * κ ≤ ε * L.form S F (siteMean S G)

namespace IsLayout

variable {S : Sites ι} {L : Layout ι} (hL : IsLayout S L) {F : Finset ι}

include hL

/-- Membership in the bottoms. -/
theorem mem_bottoms {A : Finset ι} : F ∈ L.bottoms S A ↔ IsTwoCell S F ∧ L.below F = A := by
  classical
  simp only [Layout.bottoms, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.2 ▸ (hL.twoCell_spec h.1).1, h⟩⟩

/-- The form is not negative below and vanishes there only on the two-dimensional cell. -/
theorem form_nonneg (hF : IsTwoCell S F) {y : Space} (hy : InCone S.site (L.below F) y) :
    0 ≤ L.form S F y ∧ (L.form S F y = 0 → InCone S.site F y) := by
  obtain ⟨h1, h2, -, hi⟩ := hL.cells F hF
  obtain ⟨c, hc, rfl⟩ := hy
  have hterm : ∀ a ∈ L.below F, 0 ≤ c a * L.form S F (S.site a) := fun a ha =>
    mul_nonneg (hc.nonneg a) (h1.facetForm_nonneg h2 ha).1
  rw [map_linearCombination_eq_sum _ hc.support_subset]
  refine ⟨Finset.sum_nonneg hterm, fun h0 => ⟨c, ⟨hc.nonneg, fun a ha => ?_⟩, rfl⟩⟩
  have hA := hc.support_subset ha
  rw [← hi, Finset.mem_inter]
  refine ⟨hA, (h1.facetForm_nonneg h2 hA).2.1 ?_⟩
  exact ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0 a hA)).resolve_left
    (Finsupp.mem_support_iff.1 ha))

/-- Two two-dimensional cells above one cell and in one other cell are equal. -/
theorem eq_of_subset_above {G : Finset ι} (hF : IsTwoCell S F) (hG : IsTwoCell S G)
    (he : L.below G = L.below F) (hsub : G ⊆ L.above F) : G = F := by
  obtain ⟨-, h2, hne, hi⟩ := hL.cells F hF
  obtain ⟨-, -, -, hiG⟩ := hL.cells G hG
  rcases hL.eq_below_or_above hG h2 hsub with h | h
  · exact absurd (h.trans he).symm hne
  · rw [← hiG, he, ← h, hi]

/-- The form vanishes on the span of the two-dimensional cell, and only there. -/
theorem form_eq_zero_iff (hF : IsTwoCell S F) {y : Space} :
    L.form S F y = 0 ↔ y ∈ Submodule.span ℝ (S.site '' F) := by
  rw [(hL.twoCell_spec hF).2.2.2.1, LinearMap.mem_ker]
  rfl

/-- The heights do not change along the direction of the two-dimensional cell. -/
theorem stackHeight_add_dir (hF : IsTwoCell S F) {k : ℕ} (hk : k ≤ L.len F) (z : Space) (t : ℝ) :
    L.stackHeight S F k (z + t • L.dir S F) = L.stackHeight S F k z := by
  unfold Layout.stackHeight offset
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne := (hL.isFlipSequence hF).det_ne j ((Finset.mem_range.1 hj).trans_le hk)
  have h : ∀ i : Fin 3, quadCoord S.site frameBasis.det (L.flip F j) (L.dir S F) i.castSucc
      (z + t • L.dir S F) =
        quadCoord S.site frameBasis.det (L.flip F j) (L.dir S F) i.castSucc z := fun i => by
    have h0 := quadCoord_apply hne i.castSucc 3
    rw [if_neg (show (3 : Fin 4) ≠ i.castSucc from (Fin.castSucc_lt_last i).ne')] at h0
    simp only [Matrix.cons_val] at h0
    rw [map_add, map_smul, h0, smul_zero, add_zero]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
    at h0 h1 h2
  simp only [thickness, lowEnd, highEnd, h0, h1, h2]

/-- A point below is a point of the plane pushed along the direction. -/
theorem sub_form_mem_span (hF : IsTwoCell S F) (y : Space) :
    y - L.form S F y • L.dir S F ∈ Submodule.span ℝ (S.site '' F) := by
  rw [← hL.form_eq_zero_iff hF, map_sub, map_smul, smul_eq_mul,
    show L.form S F (L.dir S F) = 1 from (hL.dir_spec hF).2.1, mul_one, sub_self]

/-- Weights on a flat tetrahedron give a point of its two-dimensional cell. -/
theorem inCone_flat (hF : IsTwoCell S F) {j : ℕ} (hj : j < L.len F) {c : ι →₀ ℝ}
    (hc : IsWeights (quadSet (L.flip F j)) c) :
    InCone S.site F (linearCombination ℝ S.site c) :=
  ⟨c, hc.mono ((hL.isFlipSequence hF).quadSet_subset hj), rfl⟩

/-- The height of a point of a flat tetrahedron lies between zero and the total. -/
theorem flat_height_mem (hF : IsTwoCell S F) {j : ℕ} (hj : j < L.len F) {c : ι →₀ ℝ}
    (hc : IsWeights (quadSet (L.flip F j)) c) :
    L.stackHeight S F j (linearCombination ℝ S.site c) +
        flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) c ∈
      Icc 0 (L.stackHeight S F (L.len F) (linearCombination ℝ S.site c)) := by
  have hs := hL.isFlipSequence hF
  have h1 := (hs.isFlip j hj).thickness_eq (hs.det_ne j hj) hc
  have h2 := (hs.isFlip j hj).height_nonneg (hs.det_ne j hj) hc
  set z := linearCombination ℝ S.site c
  have h3 : L.stackHeight S F (j + 1) z ≤ L.stackHeight S F (L.len F) z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun _ _ _ => le_max_left _ _
  have h4 : L.stackHeight S F (j + 1) z = L.stackHeight S F j z +
      thickness S.site frameBasis.det (L.flip F j) (L.dir S F) z := Finset.sum_range_succ _ _
  have h5 := L.stackHeight_nonneg S F j z
  exact ⟨by linarith, by linarith⟩

/-- **The gluings on one two-dimensional cell** relate the carriers of its stack around each
support. -/
theorem exists_layRel (hF : IsTwoCell S F) :
    ∃ node : Finset ι ⊕ ℕ → Node ι, (∀ i, node (Sum.inr i) = Sum.inr (F, i)) ∧
      (∀ t ∈ L.stage F 0, ∃ s ∈ L.tri (L.below F), t ⊆ s ∧
        node (Sum.inl t) = Sum.inl (L.below F, s)) ∧
      IsLayRel (L.flip F) (L.len F) (L.stage F) fun σ x y => L.Conn S σ (node x) (node y) := by
  classical
  obtain ⟨hb, -, -, -⟩ := hL.cells F hF
  have hseq := hL.isFlipSequence hF
  let pick : Finset ι → Finset ι := fun t =>
    if hex : ∃ s ∈ L.tri (L.below F), t ⊆ s then hex.choose else t
  have hpick : ∀ t ∈ L.stage F 0, pick t ∈ L.tri (L.below F) ∧ t ⊆ pick t := fun t ht => by
    rw [hL.stage_zero F hF, hL.mem_faceTrace hF hb] at ht
    simp only [pick, dif_pos ht.2.2]
    exact ht.2.2.choose_spec
  let node : Finset ι ⊕ ℕ → Node ι :=
    Sum.elim (fun t => Sum.inl (L.below F, pick t)) fun i => Sum.inr (F, i)
  refine ⟨node, fun _ => rfl, fun t ht => ⟨_, (hpick t ht).1, (hpick t ht).2, rfl⟩, ?_⟩
  have hR : IsLayRel (L.flip F) (L.len F) (L.stage F)
      fun σ x y => L.Conn S σ (node x) (node y) := by
    refine ⟨fun σ => ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩,
      fun σ t ht t' ht' hσ hσ' => ?_, fun σ k hk t ht hσ => ?_⟩
    · set e := ∑ a ∈ σ, Finsupp.single a (1 : ℝ)
      have he : IsWeights σ e := IsConeTriangulation.isWeights_sum_single σ
      have hsupp : e.support = σ := Finset.Subset.antisymm he.support_subset fun a ha => by
        rw [Finsupp.mem_support_iff, IsConeTriangulation.sum_single_apply ha]
        exact one_ne_zero
      have := hL.conn_solid hb (hpick t ht).1 (hpick t' ht').1
        (he.mono (hσ.trans (hpick t ht).2)) (hsupp.le.trans (hσ'.trans (hpick t' ht').2))
      rwa [hsupp] at this
    · refine .rel _ _ ⟨t, hσ, Or.inl (.lay hF hk ht ?_)⟩
      rw [Layout.IsCarrier.eq_def]
      cases ho : owner (L.flip F) k t with
      | none =>
        have ht0 : t ∈ L.stage F 0 := by
          by_contra hn
          obtain ⟨i, -, hi⟩ := hseq.owner_of_notMem (Nat.zero_le k) hk.le hn
            ((hL.isFlip F hF k hk).old_subset ht)
          rw [ho] at hi
          exact absurd hi (by simp)
        exact ⟨_, (hpick t ht0).1, (hpick t ht0).2, by simp [node, exposedNode, ho]⟩
      | some i => simp [node, exposedNode, ho]
  exact hR

end IsLayout

namespace IsSlim

variable {S : Sites ι} {L : Layout ι} {κ ε : ℝ} (h : IsSlim S L κ ε) {F G A : Finset ι}

include h

/-- Pushed points with thickness below are deep inside the cell below. -/
theorem inCone_sub (hF : IsTwoCell S F) {p : Space} (hp : p ∈ Submodule.span ℝ (S.site '' F))
    (hpos : 0 < L.stackHeight S F (L.len F) p) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * κ * L.stackHeight S F (L.len F) p) :
    InCone S.site (L.below F)
      (p + t • L.dir S F - (ε * L.stackHeight S F (L.len F) p / 2) • siteMean S F) := by
  have hL := h.isLayout
  obtain ⟨hFb, -, -, -, -⟩ := hL.twoCell_spec hF
  have hr : 0 < L.form S F (siteMean S (L.below F)) := (hL.dir_spec hF).1
  set l := L.stackHeight S F (L.len F) p
  set r := L.form S F (siteMean S (L.below F))
  have hmean : ∀ B : Finset ι, InCone S.site B (siteMean S B) := fun B =>
    (InCone.sum B fun a ha => InCone.vertex ha).smul (inv_nonneg.2 (Nat.cast_nonneg _))
  have hp' := (h.deep F hF p ((hL.isFlipSequence hF).inCone_of_offset_pos hp hpos)).mono hFb
  have hcoef : t * r⁻¹ ≤ ε * l / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_right (h.small F hF) hpos.le]
  have e : p + t • L.dir S F - (ε * l / 2) • siteMean S F = (p - (ε * l) • siteMean S F) +
      (ε * l / 2 - t * r⁻¹) • siteMean S F + (t * r⁻¹) • siteMean S (L.below F) := by
    rw [show L.dir S F = r⁻¹ • (siteMean S (L.below F) - siteMean S F) from rfl]
    module
  rw [e]
  exact (hp'.add (((hmean F).mono hFb).smul (sub_nonneg.2 hcoef))).add
    ((hmean _).smul (mul_nonneg ht0 (inv_nonneg.2 hr.le)))

/-- The data of a pushed point. -/
theorem pushed_spec (hF : IsTwoCell S F) {p : Space} (hp : p ∈ Submodule.span ℝ (S.site '' F))
    (hpos : 0 < L.stackHeight S F (L.len F) p) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * κ * L.stackHeight S F (L.len F) p) :
    InCone S.site (L.below F) (p + t • L.dir S F) ∧ L.form S F (p + t • L.dir S F) = t ∧
      L.stackHeight S F (L.len F) (p + t • L.dir S F) = L.stackHeight S F (L.len F) p := by
  have hL := h.isLayout
  refine ⟨?_, ?_, hL.stackHeight_add_dir hF le_rfl p t⟩
  · have h1 := (h.inCone_sub hF hp hpos ht0 ht).add
      ((InCone.sum F fun a ha => InCone.vertex ((hL.twoCell_spec hF).1 ha)).smul
        (mul_nonneg (div_nonneg (mul_nonneg h.ε_pos.le hpos.le) zero_le_two)
          (inv_nonneg.2 (Nat.cast_nonneg F.card))))
    rwa [mul_smul, ← siteMean, sub_add_cancel] at h1
  · rw [map_add, map_smul, (hL.form_eq_zero_iff hF).2 hp,
      show L.form S F (L.dir S F) = 1 from (hL.dir_spec hF).2.1, smul_eq_mul, mul_one, zero_add]

/-- A wedge is where the thickness below is positive. -/
theorem wedge_pos (hF : IsTwoCell S F) {y : Space} (hy : L.InWedge S κ F y) :
    0 < L.stackHeight S F (L.len F) y := by
  by_contra! hle
  have h1 := (h.isLayout.form_nonneg hF hy.1).1
  have := hy.2
  nlinarith [h.pos]

/-- In a wedge the form with another cell exceeds a multiple of the thickness. -/
theorem le_facetForm (hF : IsTwoCell S F) {y : Space} (hy : L.InWedge S κ F y) {B : Finset ι}
    (hB : IsCellSet S B) :
    ε * L.stackHeight S F (L.len F) y / 2 * facetForm S (L.below F) B (siteMean S F) ≤
      facetForm S (L.below F) B y := by
  have hL := h.isLayout
  have hpos := h.wedge_pos hF hy
  obtain ⟨h1, -, -, -⟩ := hL.cells F hF
  set p := y - L.form S F y • L.dir S F with hp
  have hhe : L.stackHeight S F (L.len F) p = L.stackHeight S F (L.len F) y := by
    have := hL.stackHeight_add_dir hF le_rfl p (L.form S F y)
    rwa [hp, sub_add_cancel, eq_comm] at this
  have := h.inCone_sub hF (hL.sub_form_mem_span hF y) (hhe ▸ hpos) (hL.form_nonneg hF hy.1).1
    (hhe.symm ▸ hy.2.le)
  rw [hhe, sub_add_cancel] at this
  obtain ⟨c, hc, e⟩ := this
  have hnn : 0 ≤ facetForm S (L.below F) B
      (y - (ε * L.stackHeight S F (L.len F) y / 2) • siteMean S F) := by
    rw [← e, map_linearCombination_eq_sum _ hc.support_subset]
    exact Finset.sum_nonneg fun a ha => mul_nonneg (hc.nonneg a) (h1.facetForm_nonneg hB ha).1
  rw [map_sub, map_smul, smul_eq_mul] at hnn
  linarith

/-- A wedge touches no cell that does not contain its two-dimensional cell. -/
theorem facetForm_pos (hF : IsTwoCell S F) {y : Space} (hy : L.InWedge S κ F y) {B : Finset ι}
    (hB : IsCellSet S B) (hnot : ¬ F ⊆ B) : 0 < facetForm S (L.below F) B y := by
  obtain ⟨h1, -, -, -⟩ := h.isLayout.cells F hF
  obtain ⟨hFb, -, -, -, -⟩ := h.isLayout.twoCell_spec hF
  refine lt_of_lt_of_le (mul_pos (div_pos (mul_pos h.ε_pos (h.wedge_pos hF hy)) two_pos) ?_)
    (h.le_facetForm hF hy hB)
  obtain ⟨a, ha, haB⟩ := Finset.not_subset.1 hnot
  rw [siteMean, map_smul, map_sum, smul_eq_mul]
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, ha⟩))) ?_
  exact Finset.sum_pos' (fun b hb => (h1.facetForm_nonneg hB (hFb hb)).1) ⟨a, ha,
    (h1.facetForm_nonneg hB (hFb ha)).1.lt_of_ne' fun e =>
      haB ((h1.facetForm_nonneg hB (hFb ha)).2.1 e)⟩

/-- **The wedges of one cell are disjoint.** -/
theorem wedge_unique (hF : IsTwoCell S F) (hG : IsTwoCell S G) (he : L.below F = L.below G)
    {y : Space} (hy : L.InWedge S κ F y) (hy' : L.InWedge S κ G y) : F = G := by
  by_contra hne
  have key : ∀ {F G}, IsTwoCell S F → IsTwoCell S G → L.below F = L.below G → F ≠ G →
      L.InWedge S κ F y → L.InWedge S κ G y →
      L.stackHeight S F (L.len F) y < L.stackHeight S G (L.len G) y :=
        fun {F G} hF hG he hne hy hy' => by
    have h1 := h.le_facetForm hF hy (h.isLayout.cells G hG).2.1
    have h2 := h.apart G F hG hF he.symm (Ne.symm hne)
    have h3 := hy'.2
    rw [Layout.form] at h2 h3
    rw [he] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 (h.wedge_pos hF hy).le, h.pos]
  exact lt_irrefl _ ((key hF hG he hne hy hy').trans (key hG hF he.symm (Ne.symm hne) hy' hy))

/-- The position of a point of a simplex: fixed off the wedges and pushed in them. -/
theorem position_solid {s : Finset ι} {c : ι →₀ ℝ}
    (hz : InCone S.site A (linearCombination ℝ S.site c)) :
    ((∀ F ∈ L.bottoms S A, ¬ L.InWedge S κ F (linearCombination ℝ S.site c)) ∧
        L.position S κ (Sum.inl (A, s)) c = linearCombination ℝ S.site c) ∨
      ∃ F ∈ L.bottoms S A, L.InWedge S κ F (linearCombination ℝ S.site c) ∧
        L.position S κ (Sum.inl (A, s)) c = linearCombination ℝ S.site c +
          (κ * L.stackHeight S F (L.len F) (linearCombination ℝ S.site c) -
            L.form S F (linearCombination ℝ S.site c) / 2) • L.dir S F := by
  have hL := h.isLayout
  set z := linearCombination ℝ S.site c with hzdef
  have hzero : ∀ F ∈ L.bottoms S A, ¬ L.InWedge S κ F z → L.push S κ F z = 0 := fun F hF hn => by
    refine max_eq_left ?_
    obtain ⟨-, rfl⟩ := hL.mem_bottoms.1 hF
    have := not_lt.1 fun hlt => hn ⟨hz, hlt⟩
    linarith
  by_cases hex : ∃ F ∈ L.bottoms S A, L.InWedge S κ F z
  · obtain ⟨F, hF, hw⟩ := hex
    refine Or.inr ⟨F, hF, hw, ?_⟩
    obtain ⟨hF2, hFA⟩ := hL.mem_bottoms.1 hF
    simp only [Layout.position, ← hzdef]
    rw [Finset.sum_eq_single F (fun G hG hne => by
      rw [hzero G hG fun hw' => hne (h.wedge_unique (hL.mem_bottoms.1 hG).1 hF2
        ((hL.mem_bottoms.1 hG).2.trans hFA.symm) hw' hw), zero_smul]) (absurd hF)]
    rw [Layout.push, max_eq_right (by have := hw.2; linarith)]
  · push Not at hex
    refine Or.inl ⟨hex, ?_⟩
    simp only [Layout.position, ← hzdef]
    rw [Finset.sum_eq_zero fun F hF => by rw [hzero F hF (hex F hF), zero_smul], add_zero]

/-- A pushed simplex point stays in its wedge, in the outer half. -/
theorem solid_wedge (hF : IsTwoCell S F) {z : Space} (hw : L.InWedge S κ F z) :
    let y := z + (κ * L.stackHeight S F (L.len F) z - L.form S F z / 2) • L.dir S F
    L.InWedge S κ F y ∧ L.stackHeight S F (L.len F) y = L.stackHeight S F (L.len F) z ∧
      L.form S F y = κ * L.stackHeight S F (L.len F) z + L.form S F z / 2 := by
  intro y
  have hL := h.isLayout
  have hpos := h.wedge_pos hF hw
  have h0 := (hL.form_nonneg hF hw.1).1
  set p := z - L.form S F z • L.dir S F with hp
  set l := L.stackHeight S F (L.len F) z
  have hhe : L.stackHeight S F (L.len F) p = l := by
    have := hL.stackHeight_add_dir hF le_rfl p (L.form S F z)
    rwa [hp, sub_add_cancel, eq_comm] at this
  have ey : y = p + (κ * l + L.form S F z / 2) • L.dir S F := by
    simp only [y, hp]
    module
  obtain ⟨h1, h2, h3⟩ := h.pushed_spec hF (hL.sub_form_mem_span hF z) (t := κ * l + L.form S F z /
      2)
    (hhe ▸ hpos) (by nlinarith [h.pos]) (hhe.symm ▸ by linarith [hw.2] :
      κ * l + L.form S F z / 2 ≤ 2 * κ * L.stackHeight S F (L.len F) p)
  rw [ey]
  refine ⟨⟨h1, ?_⟩, h3.trans hhe, h2⟩
  rw [h2, h3, hhe]
  linarith [hw.2]

/-- A flat point of positive height is in the inner half of the wedge. -/
theorem flat_wedge (hF : IsTwoCell S F) {j : ℕ} (hj : j < L.len F) {c : ι →₀ ℝ}
    (hc : IsWeights (quadSet (L.flip F j)) c)
    (hpos : 0 < L.stackHeight S F (L.len F) (linearCombination ℝ S.site c)) :
    let z := linearCombination ℝ S.site c
    L.InWedge S κ F (L.position S κ (Sum.inr (F, j)) c) ∧
      L.stackHeight S F (L.len F) (L.position S κ (Sum.inr (F, j)) c) =
        L.stackHeight S F (L.len F) z ∧
      L.form S F (L.position S κ (Sum.inr (F, j)) c) = κ * (L.stackHeight S F (L.len F) z -
        (L.stackHeight S F j z + flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) c)) := by
  intro z
  have hL := h.isLayout
  obtain ⟨hh0, hh1⟩ := hL.flat_height_mem hF hj hc
  set t := κ * (L.stackHeight S F (L.len F) z -
    (L.stackHeight S F j z + flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) c))
  have ht0 : 0 ≤ t := mul_nonneg h.pos.le (sub_nonneg.2 hh1)
  have ht : t ≤ κ * L.stackHeight S F (L.len F) z :=
    mul_le_mul_of_nonneg_left (by linarith) h.pos.le
  have hκl : 0 < κ * L.stackHeight S F (L.len F) z := mul_pos h.pos hpos
  obtain ⟨h1, h2, h3⟩ := h.pushed_spec hF (hL.inCone_flat hF hj hc).mem_span hpos ht0
    (by linarith : t ≤ 2 * κ * L.stackHeight S F (L.len F) z)
  show L.InWedge S κ F (z + t • L.dir S F) ∧ _
  refine ⟨⟨h1, ?_⟩, h3, h2⟩
  rw [h2, h3]
  linarith

/-- The tetrahedra over a cell lie in its cone, at the level of the weights. -/
theorem position_mem {u : Node ι} (hu : L.IsTet S u) (hA : L.IsOver A u) {c : ι →₀ ℝ}
    (hc : IsWeights (L.verts u) c) : InCone S.site A (L.position S κ u c) := by
  have hL := h.isLayout
  rcases u with ⟨B, s⟩ | ⟨F, j⟩
  · obtain rfl := hA
    obtain ⟨hB, hs⟩ := hu
    have hz : InCone S.site B (linearCombination ℝ S.site c) :=
      ⟨c, hc.mono ((hL.tri_isTriangulation B hB).subset s hs), rfl⟩
    rcases h.position_solid (s := s) hz with ⟨-, e⟩ | ⟨F, hF, hw, e⟩
    · rwa [e]
    · obtain ⟨hF2, rfl⟩ := hL.mem_bottoms.1 hF
      rw [e]
      exact (h.solid_wedge hF2 hw).1.1
  · obtain ⟨hF, hj⟩ := hu
    obtain rfl := hA
    set z := linearCombination ℝ S.site c with hzdef
    rcases (L.stackHeight_nonneg S F (L.len F) z).eq_or_lt with h0 | hpos
    · obtain ⟨hh0, hh1⟩ := hL.flat_height_mem hF hj hc
      rw [← hzdef, ← h0] at hh1
      simp only [Layout.position, ← hzdef, ← h0,
        le_antisymm hh1 (hh0 : _), sub_zero, mul_zero, zero_smul, add_zero]
      exact (hL.inCone_flat hF hj hc).mono (hL.twoCell_spec hF).1
    · exact (h.flat_wedge hF hj hc hpos).1.1

/-- A flat point at height zero is glued to the point of a simplex below with the same position. -/
theorem exists_solid_of_height_eq_zero (hF : IsTwoCell S F) {j : ℕ} (hj : j < L.len F)
    {c : ι →₀ ℝ} (hc : IsWeights (quadSet (L.flip F j)) c)
    (hh : L.stackHeight S F j (linearCombination ℝ S.site c) +
      flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) c = 0) :
    ∃ s ∈ L.tri (L.below F), c.support ⊆ s ∧
      L.Conn S c.support (Sum.inr (F, j)) (Sum.inl (L.below F, s)) ∧
      L.position S κ (Sum.inl (L.below F, s)) c = L.position S κ (Sum.inr (F, j)) c := by
  classical
  have hL := h.isLayout
  obtain ⟨hb, -, -, -⟩ := hL.cells F hF
  obtain ⟨hFb, -, -, -, -⟩ := hL.twoCell_spec hF
  have hseq := hL.isFlipSequence hF
  obtain ⟨node, hinr, hinl, hR⟩ := hL.exists_layRel hF
  obtain ⟨hw, hrel⟩ := hseq.rel_flat_zero hR hj hc hh
  obtain ⟨⟨t, ht, hct⟩, -⟩ :=
    (hseq.isTriangulation 0 (Nat.zero_le _)).weightsAt_spec (hL.inCone_flat hF hj hc)
  rw [hw] at hct
  obtain ⟨s, hs, hts, hnode⟩ := hinl t ht
  refine ⟨s, hs, hct.support_subset.trans hts, ?_, ?_⟩
  · have := hrel t ht hct.support_subset
    rw [hinr, hnode] at this
    exact .symm _ _ this
  set z := linearCombination ℝ S.site c with hzdef
  have hform : L.form S F z = 0 := (hL.form_eq_zero_iff hF).2 (hL.inCone_flat hF hj hc).mem_span
  have hflat : L.position S κ (Sum.inr (F, j)) c =
      z + (κ * L.stackHeight S F (L.len F) z) • L.dir S F := by
    simp only [Layout.position, ← hzdef, hh, sub_zero]
  rw [hflat]
  have hzA : InCone S.site (L.below F) z := (hL.inCone_flat hF hj hc).mono hFb
  rcases h.position_solid (s := s) hzA with ⟨hno, e⟩ | ⟨G, hG, hwG, e⟩
  · have := not_lt.1 fun hlt => hno F (hL.mem_bottoms.2 ⟨hF, rfl⟩) ⟨hzA, hlt⟩
    have h0 := L.stackHeight_nonneg S F (L.len F) z
    rw [e, ← hzdef, show L.stackHeight S F (L.len F) z = 0 by nlinarith [h.pos], mul_zero,
      zero_smul, add_zero]
  · obtain ⟨hG2, hGA⟩ := hL.mem_bottoms.1 hG
    obtain rfl : G = F := by
      by_contra hne
      have hp := h.facetForm_pos hG2 hwG (hL.cells F hF).2.1 fun hsub =>
        hne (hL.eq_of_subset_above hF hG2 hGA hsub)
      rw [hGA] at hp
      exact hp.ne' hform
    rw [e, ← hzdef, hform, zero_div, sub_zero]

/-- **The cone over a cell is filled.** -/
theorem exists_position_eq (hA : IsCellSet S A) {y : Space} (hy : InCone S.site A y) :
    ∃ u c, L.IsTet S u ∧ L.IsOver A u ∧ IsWeights (L.verts u) c ∧ L.position S κ u c = y := by
  have hL := h.isLayout
  have hsolid : ∀ z, InCone S.site A z → ∃ s c, L.IsTet S (Sum.inl (A, s)) ∧ IsWeights s c ∧
      linearCombination ℝ S.site c = z := fun z hz => by
    obtain ⟨s, hs, c, hc, e⟩ := (hL.tri_isTriangulation A hA).cover z hz
    exact ⟨s, c, ⟨hA, hs⟩, hc, e⟩
  by_cases hex : ∃ F ∈ L.bottoms S A, L.InWedge S κ F y
  · obtain ⟨F, hF, hw⟩ := hex
    obtain ⟨hF2, rfl⟩ := hL.mem_bottoms.1 hF
    set p := y - L.form S F y • L.dir S F with hp
    have hyp : p + L.form S F y • L.dir S F = y := sub_add_cancel _ _
    have hhe : L.stackHeight S F (L.len F) p = L.stackHeight S F (L.len F) y := by
      have := hL.stackHeight_add_dir hF2 le_rfl p (L.form S F y)
      rwa [hyp, eq_comm] at this
    set l := L.stackHeight S F (L.len F) y
    set t := L.form S F y
    have hl : 0 < l := h.wedge_pos hF2 hw
    have ht0 : 0 ≤ t := (hL.form_nonneg hF2 hw.1).1
    rcases le_or_gt (κ * l) t with hbig | hsmall
    · -- the preimage in a simplex
      obtain ⟨h1, h2, h3⟩ := h.pushed_spec hF2 (hL.sub_form_mem_span hF2 y) (t := 2 * (t - κ * l))
        (hhe.symm ▸ hl) (by linarith) (hhe.symm ▸ by linarith [hw.2] :
          2 * (t - κ * l) ≤ 2 * κ * L.stackHeight S F (L.len F) p)
      have hz : L.InWedge S κ F (p + (2 * (t - κ * l)) • L.dir S F) :=
        ⟨h1, by rw [h2, h3, hhe]; linarith [hw.2]⟩
      obtain ⟨s, c, hs, hc, e⟩ := hsolid _ h1
      refine ⟨Sum.inl (_, s), c, hs, rfl, hc, ?_⟩
      rcases h.position_solid (s := s) (e.symm ▸ h1) with ⟨hno, -⟩ | ⟨G, hG, hwG, e'⟩
      · exact absurd (e.symm ▸ hz) (hno F hF)
      · rw [e] at hwG e'
        obtain rfl := h.wedge_unique (hL.mem_bottoms.1 hG).1 hF2 (hL.mem_bottoms.1 hG).2 hwG hz
        rw [e', h2, h3, hhe]
        module
    · -- the preimage in a flat tetrahedron
      have hs0 : 0 < l - t / κ := by
        rw [sub_pos, div_lt_iff₀ h.pos]
        linarith
      obtain ⟨j, hj, c, hc, e, hh⟩ := (hL.isFlipSequence hF2).exists_flat
        (hL.sub_form_mem_span hF2 y) (s := l - t / κ) hs0
        ((sub_le_self l (div_nonneg ht0 h.pos.le)).trans_eq hhe.symm)
      refine ⟨Sum.inr (F, j), c, ⟨hF2, hj⟩, rfl, hc, ?_⟩
      have hh' : L.stackHeight S F j p +
          flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) c = l - t / κ := hh
      simp only [Layout.position, e]
      rw [hhe, hh', sub_sub_cancel, mul_div_cancel₀ _ h.pos.ne', hyp]
  · push Not at hex
    obtain ⟨s, c, hs, hc, e⟩ := hsolid y hy
    refine ⟨Sum.inl (A, s), c, hs, rfl, hc, ?_⟩
    rcases h.position_solid (s := s) (e.symm ▸ hy) with ⟨-, e'⟩ | ⟨F, hF, hw, -⟩
    · rw [e', e]
    · exact absurd (e ▸ hw) (hex F hF)

/-- **Each point over a cell is taken once up to gluing.** -/
theorem position_injective {u u' : Node ι} {c c' : ι →₀ ℝ} (hu : L.IsTet S u)
    (hu' : L.IsTet S u') (hA : L.IsOver A u) (hA' : L.IsOver A u')
    (hc : IsWeights (L.verts u) c) (hc' : IsWeights (L.verts u') c')
    (he : L.position S κ u c = L.position S κ u' c') :
    c = c' ∧ L.Conn S c.support u u' := by
  have hL := h.isLayout
  -- flat points of height zero go to the simplices
  have norm : ∀ (v : Node ι) (d : ι →₀ ℝ), L.IsTet S v → L.IsOver A v → IsWeights (L.verts v) d →
      ∃ v₁, L.IsTet S v₁ ∧ L.IsOver A v₁ ∧ IsWeights (L.verts v₁) d ∧
        L.Conn S d.support v v₁ ∧ L.position S κ v₁ d = L.position S κ v d ∧
        ((∃ s, v₁ = Sum.inl (A, s)) ∨ ∃ F j, v₁ = Sum.inr (F, j) ∧
          0 < L.stackHeight S F j (linearCombination ℝ S.site d) +
            flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) d) := by
    rintro (⟨B, s⟩ | ⟨F, j⟩) d hv hov hd
    · obtain rfl := hov
      exact ⟨_, hv, rfl, hd, .refl _, rfl, Or.inl ⟨s, rfl⟩⟩
    · rcases (hL.flat_height_mem hv.1 hv.2 hd).1.eq_or_lt with h0 | hpos
      · obtain rfl := hov
        obtain ⟨s, hs, hds, hcon, hp⟩ := h.exists_solid_of_height_eq_zero hv.1 hv.2 hd h0.symm
        exact ⟨Sum.inl (L.below F, s), ⟨(hL.cells F hv.1).1, hs⟩, rfl, ⟨hd.nonneg, hds⟩, hcon, hp,
          Or.inl ⟨s, rfl⟩⟩
      · exact ⟨_, hv, hov, hd, .refl _, rfl, Or.inr ⟨F, j, rfl, hpos⟩⟩
  obtain ⟨v, hv, hvo, hvc, hcon, hp, hkind⟩ := norm u c hu hA hc
  obtain ⟨v', hv', hvo', hvc', hcon', hp', hkind'⟩ := norm u' c' hu' hA' hc'
  suffices hmain : c = c' ∧ L.Conn S c.support v v' by
    obtain ⟨rfl, hmid⟩ := hmain
    exact ⟨rfl, .trans _ _ _ hcon (.trans _ _ _ hmid (.symm _ _ hcon'))⟩
  replace he : L.position S κ v c = L.position S κ v' c' := hp.trans (he.trans hp'.symm)
  clear hu hu' hA hA' hc hc' hcon hcon' hp hp'
  wlog hsym : (∃ s, v' = Sum.inl (A, s)) → ∃ s, v = Sum.inl (A, s) generalizing v v' c c'
  · push Not at hsym
    obtain ⟨hcc, hcv⟩ := this v' hv' hvo' hvc' hkind' v hv hvo hvc hkind he.symm fun hs =>
      absurd hs (fun ⟨s, e⟩ => hsym.2 s e)
    exact ⟨hcc.symm, hcc ▸ .symm _ _ hcv⟩
  -- the place of a flat point of positive height
  have flat : ∀ {F j} {d : ι →₀ ℝ}, L.IsTet S (Sum.inr (F, j)) → L.below F = A →
      IsWeights (quadSet (L.flip F j)) d →
      0 < L.stackHeight S F j (linearCombination ℝ S.site d) +
        flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) d →
      L.InWedge S κ F (L.position S κ (Sum.inr (F, j)) d) ∧
      L.form S F (L.position S κ (Sum.inr (F, j)) d) <
        κ * L.stackHeight S F (L.len F) (L.position S κ (Sum.inr (F, j)) d) := by
    intro F j d hv _ hd hpos
    obtain ⟨h1, h2, h3⟩ := h.flat_wedge hv.1 hv.2 hd
      (hpos.trans_le (hL.flat_height_mem hv.1 hv.2 hd).2)
    refine ⟨h1, ?_⟩
    rw [h3, h2]
    exact mul_lt_mul_of_pos_left (sub_lt_self _ hpos) h.pos
  -- the place of a point of a simplex
  have solid : ∀ {s} {d : ι →₀ ℝ}, L.IsTet S (Sum.inl (A, s)) → IsWeights s d → ∀ {F},
      IsTwoCell S F → L.below F = A → L.InWedge S κ F (L.position S κ (Sum.inl (A, s)) d) →
      L.position S κ (Sum.inl (A, s)) d = linearCombination ℝ S.site d +
        (κ * L.stackHeight S F (L.len F) (linearCombination ℝ S.site d) -
          L.form S F (linearCombination ℝ S.site d) / 2) • L.dir S F ∧
      L.stackHeight S F (L.len F) (L.position S κ (Sum.inl (A, s)) d) =
        L.stackHeight S F (L.len F) (linearCombination ℝ S.site d) ∧
      L.form S F (L.position S κ (Sum.inl (A, s)) d) =
        κ * L.stackHeight S F (L.len F) (linearCombination ℝ S.site d) +
          L.form S F (linearCombination ℝ S.site d) / 2 ∧
      κ * L.stackHeight S F (L.len F) (L.position S κ (Sum.inl (A, s)) d) ≤
        L.form S F (L.position S κ (Sum.inl (A, s)) d) := by
    intro s d hv hd F hF hFA hw
    have hz : InCone S.site A (linearCombination ℝ S.site d) :=
      ⟨d, hd.mono ((hL.tri_isTriangulation A hv.1).subset s hv.2), rfl⟩
    rcases h.position_solid (s := s) hz with ⟨hno, e⟩ | ⟨G, hG, hwG, e⟩
    · exact absurd (e ▸ hw) (hno F (hL.mem_bottoms.2 ⟨hF, hFA⟩))
    · obtain ⟨hwy, e1, e2⟩ := h.solid_wedge (hL.mem_bottoms.1 hG).1 hwG
      rw [← e] at hwy e1 e2
      obtain rfl := h.wedge_unique hF (hL.mem_bottoms.1 hG).1
        (hFA.trans (hL.mem_bottoms.1 hG).2.symm) hw hwy
      refine ⟨e, e1, e2, ?_⟩
      rw [e1, e2]
      linarith [(hL.form_nonneg hF hwG.1).1]
  rcases hkind with ⟨s, rfl⟩ | ⟨F, j, rfl, hpos⟩
  · rcases hkind' with ⟨s', rfl⟩ | ⟨F', j', rfl, hpos'⟩
    · -- two simplices
      have hzz : linearCombination ℝ S.site c = linearCombination ℝ S.site c' := by
        have hz : InCone S.site A (linearCombination ℝ S.site c) :=
          ⟨c, hvc.mono ((hL.tri_isTriangulation A hv.1).subset s hv.2), rfl⟩
        have hz' : InCone S.site A (linearCombination ℝ S.site c') :=
          ⟨c', hvc'.mono ((hL.tri_isTriangulation A hv'.1).subset s' hv'.2), rfl⟩
        rcases h.position_solid (s := s) hz with ⟨hno, e⟩ | ⟨F, hF, hwF, e⟩
        · rcases h.position_solid (s := s') hz' with ⟨-, e'⟩ | ⟨G, hG, hwG, e'⟩
          · exact e.symm.trans (he.trans e')
          · have hw := (h.solid_wedge (hL.mem_bottoms.1 hG).1 hwG).1
            rw [← e', ← he, e] at hw
            exact absurd hw (hno G hG)
        · obtain ⟨hF2, hFA⟩ := hL.mem_bottoms.1 hF
          have hw := (h.solid_wedge hF2 hwF).1
          rw [← e] at hw
          obtain ⟨a1, b1, c1, -⟩ := solid hv hvc hF2 hFA hw
          obtain ⟨a2, b2, c2, -⟩ := solid hv' hvc' hF2 hFA (he ▸ hw)
          rw [← he] at a2 b2 c2
          have hl := b1.symm.trans b2
          have hf : L.form S F (linearCombination ℝ S.site c) =
              L.form S F (linearCombination ℝ S.site c') := by
            have := c1.symm.trans c2
            rw [hl] at this
            linarith
          have := a1.symm.trans a2
          rwa [hl, hf, add_left_inj] at this
      obtain rfl := (hL.tri_isTriangulation A hv.1).unique s hv.2 s' hv'.2 c c' hvc hvc' hzz
      exact ⟨rfl, hL.conn_solid hv.1 hv.2 hv'.2 hvc hvc'.support_subset⟩
    · exfalso
      obtain ⟨hw, hlt⟩ := flat hv' hvo' hvc' hpos'
      rw [← he] at hw hlt
      obtain ⟨-, -, -, hle⟩ := solid hv hvc hv'.1 hvo' hw
      linarith
  · rcases hkind' with ⟨s', rfl⟩ | ⟨F', j', rfl, hpos'⟩
    · exact absurd (hsym ⟨s', rfl⟩) (by simp)
    · obtain ⟨hw, -⟩ := flat hv hvo hvc hpos
      obtain ⟨hw', -⟩ := flat hv' hvo' hvc' hpos'
      rw [← he] at hw'
      obtain rfl := h.wedge_unique hv.1 hv'.1 (hvo.trans hvo'.symm) hw hw'
      obtain ⟨-, -, f1⟩ := h.flat_wedge hv.1 hv.2 hvc
        (hpos.trans_le (hL.flat_height_mem hv.1 hv.2 hvc).2)
      obtain ⟨-, -, f2⟩ := h.flat_wedge hv'.1 hv'.2 hvc'
        (hpos'.trans_le (hL.flat_height_mem hv'.1 hv'.2 hvc').2)
      rw [← he] at f2
      have hzz : linearCombination ℝ S.site c = linearCombination ℝ S.site c' := by
        have := he
        simp only [Layout.position] at this
        rwa [← f1, ← f2, add_left_inj] at this
      have hh := mul_left_cancel₀ h.pos.ne' (f1.symm.trans f2)
      rw [← hzz] at hh
      obtain ⟨node, hinr, -, hR⟩ := hL.exists_layRel hv.1
      obtain ⟨rfl, hrel⟩ := (hL.isFlipSequence hv.1).rel_flat hR hv.2 hv'.2 hvc hvc' hzz (by
        unfold Layout.stackHeight at hh
        linarith)
      rw [hinr, hinr] at hrel
      exact ⟨rfl, hrel⟩

end IsSlim

end SpineCalculus.Filling
