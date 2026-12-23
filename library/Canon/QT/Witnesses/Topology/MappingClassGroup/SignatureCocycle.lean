import Canon.Topology.MappingClassGroup.SignatureCocycle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.AddCircle.Real

open Set Filter
open Topology MappingClassGroup
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Topology.MappingClassGroup.SignatureCocycle

instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The circle, as the quotient `ℝ/ℤ`. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- The unique real representative of `z ∈ ℝ/ℤ` lying in `[cut, cut + 1)`. -/
def L (cut : ℝ) (z : Circ) : ℝ := (AddCircle.equivIco 1 cut z : ℝ)

lemma L_mem (a : ℝ) (x : Circ) : L a x ∈ Ico a (a + 1) :=
  (AddCircle.equivIco 1 a x).property

lemma coe_L (a : ℝ) (x : Circ) : ((L a x : ℝ) : Circ) = x := by
  unfold L
  exact AddCircle.coe_equivIco

lemma L_coe {a r : ℝ} (hr : r ∈ Ico a (a + 1)) : L a r = r := by
  unfold L
  exact AddCircle.equivIco_coe_of_mem hr

lemma L_coe_eq (cut t : ℝ) : L cut t = t - toIcoDiv one_pos cut t := by
  unfold L
  simp [AddCircle.equivIco, QuotientAddGroup.equivIcoMod_coe, ← self_sub_toIcoDiv_zsmul]

lemma L_ne {a : ℝ} {x : Circ} (hx : x ≠ a) : L a x ≠ a := by
  intro h
  exact hx ((coe_L a x).symm.trans (congrArg (fun r : ℝ ↦ (r : Circ)) h))

lemma L_lt {a : ℝ} {x : Circ} (hx : x ≠ a) : L a x ∈ Ioo a (a + 1) := by
  have hmem := L_mem a x
  exact ⟨hmem.1.lt_of_ne' (L_ne hx), hmem.2⟩

lemma continuousAt_L {a : ℝ} {x : Circ} (hx : x ≠ a) : ContinuousAt (L a) x := by
  have hequiv := AddCircle.continuousAt_equivIco 1 a hx
  exact continuous_subtype_val.continuousAt.comp hequiv

lemma coe_ne_of_mem {cut t : ℝ} (ht : t ∈ Ioo cut (cut + 1)) : (t : Circ) ≠ cut := by
  intro hcls
  -- Equal classes have equal lifts, which would force `cut = t`.
  have hlift := L_coe (a := cut) (r := t) (Ioo_subset_Ico_self ht)
  rw [hcls, L_coe (a := cut) (r := cut) (left_mem_Ico.2 (lt_add_one cut))] at hlift
  exact ht.1.ne hlift

/-- If `t₀` is not congruent to `cut` modulo `ℤ`, then `t ↦ L cut t` agrees with a translation in
a neighbourhood of `t₀`. -/
lemma L_eventually {cut t₀ : ℝ} (hne : (t₀ : Circ) ≠ cut) :
    ∃ m : ℝ, ∀ᶠ t : ℝ in 𝓝 t₀, L cut (t : Circ) = t - m := by
  have hconst := eventuallyEq_toIcoDiv_nhds one_pos cut
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 hne)
  refine ⟨toIcoDiv one_pos cut t₀, ?_⟩
  filter_upwards [hconst] with t ht
  rw [L_coe_eq, ht]

/-- Where the preferred chart at `z ∈ ℝ/ℤ` cuts the circle: a real lift of the point opposite
to `z`. -/
def base (z : Circ) : ℝ := L 0 z + 1 / 2

lemma ne_base (z : Circ) : z ≠ ((base z : ℝ) : Circ) := by
  have hb : base z ∈ Ioo (L 0 z) (L 0 z + 1) :=
    ⟨by unfold base; linarith, by unfold base; linarith⟩
  have hne := coe_ne_of_mem hb
  rw [coe_L 0 z] at hne
  exact hne.symm

/-- The torus times an interval, `(ℝ/ℤ × ℝ/ℤ) × [0, 1]`. -/
abbrev Slab : Type := (Circ × Circ) × ↥unitInterval

/-- Distance to the chosen end of the interval: this is `t` for the end `T² × 0` (`e = false`) and
`1 - t` for the end `T² × 1` (`e = true`). -/
def fs (e : Bool) (t : ℝ) : ℝ := if e then 1 - t else t

@[simp] lemma fs_false (t : ℝ) : fs false t = t := rfl
@[simp] lemma fs_true (t : ℝ) : fs true t = 1 - t := rfl
@[simp] lemma fs_fs (b : Bool) (s : ℝ) : fs b (fs b s) = s := by
  cases b
  · rfl
  · rw [fs_true, fs_true, sub_sub_cancel]

lemma fs_mem {e : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : fs e t ∈ Icc (0 : ℝ) 1 := by
  cases e
  · rw [fs_false]
    exact ht
  · rw [fs_true]
    exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩

lemma continuous_fs (e : Bool) : Continuous (fs e) := by
  cases e
  · have hfun : fs false = id := funext fs_false
    rw [hfun]
    exact continuous_id
  · have hfun : fs true = fun t ↦ 1 - t := funext fs_true
    rw [hfun]
    exact continuous_const.sub continuous_id

lemma contDiff_fs (e : Bool) : ContDiff ℝ ∞ (fs e) := by
  cases e
  · have hfun : fs false = id := funext fs_false
    rw [hfun]
    exact contDiff_id
  · have hfun : fs true = fun t ↦ 1 - t := funext fs_true
    rw [hfun]
    exact contDiff_const.sub contDiff_id

/-- The point of Euclidean 3-space with coordinates `p`, `q`, `r`. -/
def vec (p q r : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p, q, r]

@[simp] lemma vec_zero (p q r : ℝ) : vec p q r 0 = p := rfl
@[simp] lemma vec_one (p q r : ℝ) : vec p q r 1 = q := rfl
@[simp] lemma vec_two (p q r : ℝ) : vec p q r 2 = r := rfl

lemma vec_eta (v : EuclideanSpace ℝ (Fin 3)) : vec (v 0) (v 1) (v 2) = v := by
  ext j
  fin_cases j
  all_goals rfl

lemma continuous_vec : Continuous fun p : ℝ × ℝ × ℝ ↦ vec p.1 p.2.1 p.2.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd

lemma continuous_coord (i : Fin 3) : Continuous fun y : EuclideanHalfSpace 3 ↦ y.1 i := by
  have hval : Continuous fun y : EuclideanHalfSpace 3 ↦ y.1 := continuous_subtype_val
  exact (PiLp.continuous_apply 2 _ i).comp hval

/-- A chart of `T² × [0, 1]` around one end, `T² × 0` for `e = false` and `T² × 1` for `e = true`,
sending `((x, y), s)` to `(fs e s, L c x, L d y)`. Its domain omits the opposite end and the set
`({c} × S¹ ∪ S¹ × {d}) × [0, 1]`. -/
def schart (c d : ℝ) (e : Bool) : OpenPartialHomeomorph Slab (EuclideanHalfSpace 3) where
  toFun q := ⟨vec (fs e q.2) (L c q.1.1) (L d q.1.2), (fs_mem q.2.2).1⟩
  invFun z := ((((z.1 1 : ℝ) : Circ), ((z.1 2 : ℝ) : Circ)),
    projIcc 0 1 zero_le_one (fs e (z.1 0)))
  source := {q | q.1.1 ≠ c ∧ q.1.2 ≠ d ∧ fs e q.2 < 1}
  target := {z | z.1 0 < 1 ∧ z.1 1 ∈ Ioo c (c + 1) ∧ z.1 2 ∈ Ioo d (d + 1)}
  map_source' q hq := ⟨hq.2.2, L_lt hq.1, L_lt hq.2.1⟩
  map_target' z hz := by
    have hs : fs e (z.1 0) ∈ Icc (0 : ℝ) 1 := fs_mem ⟨z.2, hz.1.le⟩
    refine ⟨coe_ne_of_mem hz.2.1, coe_ne_of_mem hz.2.2, ?_⟩
    show fs e (projIcc 0 1 zero_le_one (fs e (z.1 0)) : ℝ) < 1
    simp only [projIcc_of_mem _ hs, fs_fs]
    exact hz.1
  left_inv' q _ := by
    show ((((L c q.1.1 : ℝ) : Circ), ((L d q.1.2 : ℝ) : Circ)),
      projIcc 0 1 zero_le_one (fs e (fs e q.2))) = q
    refine Prod.ext (Prod.ext (coe_L c q.1.1) (coe_L d q.1.2)) ?_
    simp only [fs_fs, projIcc_val]
  right_inv' z hz := by
    have hs : fs e (z.1 0) ∈ Icc (0 : ℝ) 1 := fs_mem ⟨z.2, hz.1.le⟩
    refine Subtype.ext ?_
    show vec (fs e (projIcc 0 1 zero_le_one (fs e (z.1 0)) : ℝ)) (L c ((z.1 1 : ℝ) : Circ))
      (L d ((z.1 2 : ℝ) : Circ)) = z.1
    rw [L_coe (Ioo_subset_Ico_self hz.2.1), L_coe (Ioo_subset_Ico_self hz.2.2),
      projIcc_of_mem _ hs, fs_fs]
    exact vec_eta z.1
  open_source := by
    have hval : Continuous fun q : Slab ↦ (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hx : IsOpen {q : Slab | q.1.1 ≠ (c : Circ)} :=
      isOpen_ne_fun continuous_fst.fst continuous_const
    have hy : IsOpen {q : Slab | q.1.2 ≠ (d : Circ)} :=
      isOpen_ne_fun continuous_fst.snd continuous_const
    have hs : IsOpen {q : Slab | fs e q.2 < 1} :=
      isOpen_lt ((continuous_fs e).comp hval) continuous_const
    exact hx.inter (hy.inter hs)
  open_target := by
    have h0 : IsOpen {z : EuclideanHalfSpace 3 | z.1 0 < 1} :=
      isOpen_lt (continuous_coord 0) continuous_const
    exact h0.inter ((isOpen_Ioo.preimage (continuous_coord 1)).inter
      (isOpen_Ioo.preimage (continuous_coord 2)))
  continuousOn_toFun := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hx : ContinuousAt (fun q : Slab ↦ L c q.1.1) p :=
      ContinuousAt.comp (g := L c) (f := fun q : Slab ↦ q.1.1) (continuousAt_L hp.1)
        continuous_fst.fst.continuousAt
    have hy : ContinuousAt (fun q : Slab ↦ L d q.1.2) p :=
      ContinuousAt.comp (g := L d) (f := fun q : Slab ↦ q.1.2) (continuousAt_L hp.2.1)
        continuous_fst.snd.continuousAt
    have hs : ContinuousAt (fun q : Slab ↦ fs e q.2) p :=
      ((continuous_fs e).comp (continuous_subtype_val.comp continuous_snd)).continuousAt
    exact ContinuousAt.codRestrict (t := {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0}) _
      (continuous_vec.continuousAt.comp (hs.prodMk (hx.prodMk hy)))
  continuousOn_invFun := by
    apply Continuous.continuousOn
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
    exacts [(AddCircle.continuous_mk' 1).comp (continuous_coord 1),
      (AddCircle.continuous_mk' 1).comp (continuous_coord 2),
      continuous_projIcc.comp ((continuous_fs e).comp (continuous_coord 0))]

/-- Which end of the interval the preferred chart at a point of the thickened torus uses. -/
def side (q : Slab) : Bool := decide ((1 / 2 : ℝ) ≤ q.2)

lemma fs_side_lt (q : Slab) : fs (side q) q.2 < 1 := by
  by_cases h : (1 / 2 : ℝ) ≤ q.2
  · have hside : side q = true := decide_eq_true h
    rw [hside, fs_true]
    linarith
  · have hside : side q = false := decide_eq_false h
    rw [hside, fs_false]
    linarith [not_le.1 h]

instance slabCharted :
    ChartedSpace (EuclideanHalfSpace 3) Slab where
  atlas := range fun r : ℝ × ℝ × Bool ↦ schart r.1 r.2.1 r.2.2
  chartAt q := schart (base q.1.1) (base q.1.2) (side q)
  mem_chart_source q := ⟨ne_base q.1.1, ne_base q.1.2, fs_side_lt q⟩
  chart_mem_atlas q := ⟨(base q.1.1, base q.1.2, side q), rfl⟩

lemma symm_val {w : EuclideanSpace ℝ (Fin 3)} (hw : 0 ≤ w 0) : ((𝓡∂ 3).symm w).1 = w := by
  have hmem : w ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hw
  exact (𝓡∂ 3).right_inv hmem

/-- The affine map `(s, t, u) ↦ (fs e' (fs e s), t + m, u + n)`, the local form of a change of
charts. -/
def aff (e e' : Bool) (m n : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec (fs e' (fs e (v 0))) (v 1 + m) (v 2 + n)

lemma contDiff_aff (e e' : Bool) (m n : ℝ) : ContDiff ℝ ∞ (aff e e' m n) := by
  have hcoord (j : Fin 3) : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 3) ↦ w j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact (contDiff_fs e').comp ((contDiff_fs e).comp (hcoord 0))
  · exact (hcoord 1).add contDiff_const
  · exact (hcoord 2).add contDiff_const

/-- Within the half-space, each change of charts locally coincides with one of the maps `aff`. -/
lemma trans_eventuallyEq (c₁ d₁ c₂ d₂ : ℝ) (e e' : Bool) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v 0 < 1) (hc : ((v 1 : ℝ) : Circ) ≠ c₂) (hd : ((v 2 : ℝ) : Circ) ≠ d₂) :
    ∃ m n, (fun x ↦ ((schart c₂ d₂ e') ((schart c₁ d₁ e).symm ((𝓡∂ 3).symm x))).1)
      =ᶠ[𝓝[{x | 0 ≤ x 0}] v] aff e e' m n := by
  have hlt : ∀ᶠ w : EuclideanSpace ℝ (Fin 3) in 𝓝 v, w 0 < 1 :=
    (PiLp.continuous_apply 2 _ 0).continuousAt.eventually (gt_mem_nhds hv)
  obtain ⟨m, hm⟩ := L_eventually hc
  obtain ⟨n, hn⟩ := L_eventually hd
  refine ⟨-m, -n, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt,
    nhdsWithin_le_nhds ((PiLp.continuous_apply 2 _ 1).continuousAt.eventually hm),
    nhdsWithin_le_nhds ((PiLp.continuous_apply 2 _ 2).continuousAt.eventually hn)]
    with x hpos hx1 hxm hxn
  have hs : fs e (x 0) ∈ Icc (0 : ℝ) 1 := fs_mem ⟨hpos, hx1.le⟩
  have hval := symm_val (w := x) hpos
  show vec (fs e' (projIcc 0 1 zero_le_one (fs e (((𝓡∂ 3).symm x).1 0)) : ℝ))
    (L c₂ ((((𝓡∂ 3).symm x).1 1 : ℝ) : Circ)) (L d₂ ((((𝓡∂ 3).symm x).1 2 : ℝ) : Circ)) = _
  rw [hval, projIcc_of_mem _ hs, hxm, hxn, aff, sub_eq_add_neg, sub_eq_add_neg]

lemma range_eq_halfSpace :
    range (𝓡∂ 3) = {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} :=
  range_modelWithCornersEuclideanHalfSpace _

instance slabManifold :
    IsManifold (𝓡∂ 3) ∞ Slab := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨c₁, d₁, e⟩, rfl⟩ ⟨⟨c₂, d₂, e'⟩, rfl⟩ v ⟨hdom, hran⟩
  rw [OpenPartialHomeomorph.trans_source] at hdom
  obtain ⟨htgt, hsrc⟩ := hdom
  have hval := (𝓡∂ 3).right_inv hran
  simp only [modelWithCornersEuclideanHalfSpace_toFun] at hval
  have h0 : v 0 < 1 := by
    rw [← hval]
    exact htgt.1
  have h1 : ((v 1 : ℝ) : Circ) ≠ c₂ := by
    rw [← hval]
    exact hsrc.1
  have h2 : ((v 2 : ℝ) : Circ) ≠ d₂ := by
    rw [← hval]
    exact hsrc.2.1
  obtain ⟨m, n, hmn⟩ := trans_eventuallyEq c₁ d₁ c₂ d₂ e e' (v := v) h0 h1 h2
  rw [range_eq_halfSpace] at hran
  have hsmooth : ContDiffWithinAt ℝ ∞
      (fun x ↦ ((schart c₂ d₂ e') ((schart c₁ d₁ e).symm ((𝓡∂ 3).symm x))).1)
      {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0} v :=
    (((contDiff_aff e e' m n).contDiffAt (x := v)).contDiffWithinAt).congr_of_eventuallyEq hmn
      (hmn.eq_of_nhdsWithin hran)
  exact hsmooth.mono fun x hx ↦ by
    have hr := hx.2
    rw [range_eq_halfSpace] at hr
    exact hr

/-- The manifold boundary of `T² × [0, 1]` consists of the two ends `T² × {0, 1}`. -/
lemma boundary_slab : (𝓡∂ 3).boundary Slab = {q | (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1} := by
  ext p
  show (𝓡∂ 3).IsBoundaryPoint p ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff]
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  show (0 : ℝ) = fs (side p) p.2 ↔ _
  by_cases h : (1 / 2 : ℝ) ≤ p.2
  · have e : side p = true := decide_eq_true h
    simp only [e, fs_true, mem_ofPred_eq]
    refine ⟨fun q ↦ Or.inr (by linarith), fun q ↦ ?_⟩
    rcases q with q | q <;> linarith
  · have e : side p = false := decide_eq_false h
    have hlt := not_le.1 h
    simp only [e, fs_false, mem_ofPred_eq]
    refine ⟨fun q ↦ Or.inl (by linarith), fun q ↦ ?_⟩
    rcases q with q | q <;> linarith

/-- The surface `Y = T² × {0, 1}`, two disjoint tori, bounding the thickened torus. -/
abbrev TorusPair : Type := ↥{q : Slab | (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1}

lemma isClosed_torusPair : IsClosed {q : Slab | (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1} := by
  have hval : Continuous fun p : Slab ↦ (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have hbot : IsClosed {p : Slab | (p.2 : ℝ) = 0} := isClosed_eq hval continuous_const
  have htop : IsClosed {p : Slab | (p.2 : ℝ) = 1} := isClosed_eq hval continuous_const
  exact hbot.union htop

/-- The map `j : T² ⊔ T² → T² × [0, 1]` including the boundary surface. -/
def boundaryInclusion : C(TorusPair, Slab) where
  toFun := Subtype.val
  continuous_toFun := continuous_subtype_val

/-- `M = T² × [0, 1]`, with the boundary inclusion `j` of `Y = T² ⊔ T²`, is a `LagrangianFilling`
of `Y` for `L = ker(H₁(Y; ℝ) → H₁(M; ℝ))`. This is an instance of Walker's data: a compact
3-manifold `M` having `∂M = Y`, where `L` is the kernel of the map that the inclusion induces on
real `H₁`. -/
def thickenedTorusFilling : LagrangianFilling TorusPair
    (LinearMap.ker (realH1Map boundaryInclusion)) where
  carrier := Slab
  j := boundaryInclusion
  isClosedEmbedding_j := IsClosed.isClosedEmbedding_subtypeVal isClosed_torusPair
  range_j := by
    rw [boundary_slab]
    exact Subtype.range_coe
  ker_eq := rfl

end QT.Witnesses.Topology.MappingClassGroup.SignatureCocycle

