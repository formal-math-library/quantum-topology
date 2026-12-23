import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcIsotopy
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Family
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.LayeredMap
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights

/-!
# Tangles of one arc over a regular shadow

A smooth immersed arc of the surface, inside but for its transversal ends on the boundary, gives
with heights that separate its double points and a framing nowhere tangent a tangle of one arc. So
a regular homotopy of such arcs, the height falling or rising at constant speed, is an isotopy of
vertically framed tangles.

## Main results

* `Canon.Skein.IsProperArc_o.isTangle_oneArc`
* `Canon.Skein.StatedTangle.isIsotopic_linearArc_of_family`
* `Canon.Skein.Tangle.IsUprightArc.exists_linearArc`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A smooth immersed arc, inside the surface but for its ends, which lie transversally on the
boundary. -/
structure IsProperArc_o (x : ℝ → F) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1)
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (x t)
  boundary : ∀ b, (𝓡∂ 2).IsBoundaryPoint (x (endTime b))
  immersed : ∀ t ∈ Icc (0 : ℝ) 1, shadowVelocity x t ≠ 0
  transverse : ∀ b, shadowVelocity x (endTime b) 0 ≠ 0

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Arcs that agree on the unit interval have one velocity there. -/
lemma shadowVelocity_congr {x y : ℝ → F} (h : EqOn y x (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : shadowVelocity y t = shadowVelocity x t :=
  congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℝ))
    (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) h (h ht))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An arc that agrees on the unit interval with a proper arc is proper. -/
lemma IsProperArc_o.congr {x y : ℝ → F} (hx : IsProperArc_o x) (h : EqOn y x (Icc 0 1)) :
    IsProperArc_o y where
  smooth := hx.smooth.congr h
  interior t ht := (h (Ioo_subset_Icc_self ht)).symm ▸ hx.interior t ht
  boundary b := (h (endTime_mem b)).symm ▸ hx.boundary b
  immersed t ht := (shadowVelocity_congr h ht).symm ▸ hx.immersed t ht
  transverse b := (shadowVelocity_congr h (endTime_mem b)).symm ▸ hx.transverse b

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of an arc with given shadow and height. -/
lemma arcVelocity_prodMk {x : ℝ → F} {h : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t)
    (hh : DifferentiableWithinAt ℝ h (Icc 0 1) t) :
    arcVelocity (fun u => (x u, h u)) t = (shadowVelocity x t, derivWithin h (Icc 0 1) t) := by
  rw [arcVelocity, mfderivWithin_prodMk hx (mdifferentiableWithinAt_iff_differentiableWithinAt.2 hh)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))]
  refine Prod.ext rfl ?_
  show mfderivWithin 𝓘(ℝ) 𝓘(ℝ) h (Icc 0 1) t (1 : ℝ) = _
  rw [mfderivWithin_eq_fderivWithin, derivWithin]
  rfl

/-- The strands of one arc. -/
def oneArc (P : ℝ → FramedPoint F) : Strands F 0 1 := fun _ => P

/-- A proper arc with heights that separate its points and a framing nowhere tangent, vertical at
the ends, is a tangle. -/
theorem IsProperArc_o.isTangle_oneArc {x : ℝ → F} (hx : IsProperArc_o x) {h : ℝ → ℝ}
    {V : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} (hh : ContDiffOn ℝ ∞ h (Icc 0 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Ioo (0 : ℝ) 1)
    (hinj : InjOn (fun t => (x t, h t)) (Icc 0 1))
    (hne : SameBoundaryEdge (x 0) (x 1) → h 0 ≠ h 1)
    (hsm : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨(x t, h t), V t⟩ : FramedPoint F)) (Icc 0 1))
    (hli : ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![(shadowVelocity x t, derivWithin h (Icc 0 1) t), V t])
    (hV : ∀ b, ∃ c > (0 : ℝ), V (endTime b) = (0, c)) :
    IsTangle (oneArc fun t => (⟨(x t, h t), V t⟩ : FramedPoint F)) := by
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (x u, h u)) t =
      (shadowVelocity x t, derivWithin h (Icc 0 1) t) := fun t ht =>
    arcVelocity_prodMk ht ((hx.smooth t ht).mdifferentiableWithinAt (by simp))
      ((hh t ht).differentiableWithinAt (by simp))
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    fun _ => hsm, fun i j s hs t ht e => ⟨Subsingleton.elim _ _, hinj hs ht e⟩,
    fun i => i.elim0, fun i => i.elim0, fun _ t ht => hm t ht, fun i => i.elim0,
    fun _ t ht => hx.interior t ht, fun _ b => hx.boundary b, fun _ b => ?_, fun _ t ht => ?_,
    fun _ b => hV b, ?_⟩
  · show (arcVelocity (fun u => (x u, h u)) (endTime b)).1 0 ≠ 0
    rw [hvel _ (endTime_mem b)]
    exact hx.transverse b
  · show LinearIndependent ℝ ![arcVelocity (fun u => (x u, h u)) t, V t]
    rw [hvel t ht]
    exact hli t ht
  · rintro ⟨i, b⟩ ⟨j, c⟩ hpq he
    obtain rfl := Subsingleton.elim i j
    change SameBoundaryEdge (x (endTime b)) (x (endTime c)) at he
    show h (endTime b) ≠ h (endTime c)
    cases b <;> cases c
    · exact absurd rfl hpq
    · exact hne he
    · exact (hne (SameBoundaryEdge.symm he)).symm
    · exact absurd rfl hpq

/-- With vertical framing no condition on the framing is left. -/
theorem IsProperArc_o.isTangle_vertPoint {x : ℝ → F} (hx : IsProperArc_o x) {h l : ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ h (Icc 0 1)) (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hl0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < l t) (hm : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Ioo (0 : ℝ) 1)
    (hinj : InjOn (fun t => (x t, h t)) (Icc 0 1))
    (hne : SameBoundaryEdge (x 0) (x 1) → h 0 ≠ h 1) :
    IsTangle (oneArc fun t => vertPoint (x t) (h t) (l t)) :=
  hx.isTangle_oneArc hh hm hinj hne
    (contMDiffOn_vertPoint hx.smooth hh.contMDiffOn hl.contMDiffOn)
    (fun t ht => linearIndependent_vertical (hx.immersed t ht) (hl0 t ht).ne')
    fun b => ⟨_, hl0 _ (endTime_mem b), rfl⟩

/-- The points of the vertically framed arc over `x` with height at constant speed from `a` to
`b`. -/
def linearPoints (x : ℝ → F) (a b t : ℝ) : FramedPoint F := vertPoint (x t) (a + t * (b - a)) 1

/-- Between two heights at constant speed the height stays between them. -/
lemma linearHeight_mem {a b t : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ Ioo (0 : ℝ) 1 := by
  rw [show a + t * (b - a) = (1 - t) * a + t * b by ring]
  exact Tangle.convexComb_mem ht ha hb

/-- A proper arc with height at constant nonzero speed and vertical framing is a tangle. -/
theorem IsProperArc_o.isTangle_linearPoints {x : ℝ → F} (hx : IsProperArc_o x) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≠ b) :
    IsTangle (oneArc (linearPoints x a b)) :=
  hx.isTangle_vertPoint (by fun_prop) contDiffOn_const (fun _ _ => one_pos)
    (fun _ ht => linearHeight_mem ha hb ht)
    (fun s _ t _ e => mul_right_cancel₀ (sub_ne_zero.2 hab.symm)
      (add_left_cancel (congrArg Prod.snd e)))
    fun _ e => hab (by simpa using e)

namespace StatedTangle

/-- Strands of one arc that agree on the unit interval give isotopic tangles. -/
lemma isIsotopic_oneArc_of_eqOn {P Q : ℝ → FramedPoint F} (hP : IsTangle (oneArc P))
    (hQ : IsTangle (oneArc Q)) (σ : Fin 1 × Bool → ℤˣ) (h : EqOn Q P (Icc 0 1)) :
    (ofStrands _ hP σ).IsIsotopic (ofStrands _ hQ σ) :=
  .rel _ _ (isAdmissibleStep_ofStrands (ι := Empty) (b := nofun) (r := nofun) hP hQ
    (fun c t ht => by rcases c with i | i; exacts [i.elim0, h ht]) fun e => e.elim).isotopyStep

/-- A smooth family of one arc is an isotopy. -/
theorem isIsotopic_oneArc_of_family (σ : Fin 1 × Bool → ℤˣ) (G : ℝ × ℝ → FramedPoint F)
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ G (univ ×ˢ Icc 0 1))
    (hT : ∀ s, IsTangle (oneArc fun t => G (s, t))) :
    (ofStrands _ (hT 0) σ).IsIsotopic (ofStrands _ (hT 1) σ) :=
  isIsotopic_ofStrands_stages σ (fun _ => G)
    (fun c => by rcases c with i | i; exacts [i.elim0, hG]) hT

/-- A regular homotopy of proper arcs, the height at constant speed, is an isotopy. -/
theorem isIsotopic_linearArc_of_family (σ : Fin 1 × Bool → ℤˣ) {g : ℝ × ℝ → F}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (univ ×ˢ Icc 0 1))
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, IsProperArc_o fun t => g (s, t)) {x y : ℝ → F}
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, g (0, t) = x t) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, g (1, t) = y t)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≠ b)
    (hx : IsTangle (oneArc (linearPoints x a b))) (hy : IsTangle (oneArc (linearPoints y a b))) :
    (ofStrands _ hx σ).IsIsotopic (ofStrands _ hy σ) := by
  set S := Real.smoothTransition
  set G : ℝ × ℝ → FramedPoint F := fun q => linearPoints (fun t => g (S q.1, t)) a b q.2
  have hT : ∀ s, IsTangle (oneArc fun t => G (s, t)) := fun s =>
    (hp _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩).isTangle_linearPoints
      ha hb hab
  have hSg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => g (S q.1, q.2))
      (univ ×ˢ Icc 0 1) :=
    hg.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      contDiff_snd).contMDiff.contMDiffOn fun q hq => ⟨trivial, hq.2⟩
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ G (univ ×ˢ Icc 0 1) :=
    contMDiffOn_vertPoint hSg
      (contDiff_const.add (contDiff_snd.mul contDiff_const)).contMDiff.contMDiffOn
      contMDiffOn_const
  refine ((isIsotopic_oneArc_of_eqOn hx (hT 0) σ fun t ht => ?_).trans _ _ _
    (isIsotopic_oneArc_of_family σ G hG hT)).trans _ _ _
    (isIsotopic_oneArc_of_eqOn (hT 1) hy σ fun t ht => ?_)
  · simp only [G, S, linearPoints, Real.smoothTransition.zero, h0 t ht]
  · simp only [G, S, linearPoints, Real.smoothTransition.one, h1 t ht]

end StatedTangle

/-- Turning the time round keeps a tangle of one arc up to isotopy when both signs are equal. -/
lemma StatedTangle.isIsotopic_oneArc_reverse [T2Space F] {P Q : ℝ → FramedPoint F}
    (hP : IsTangle (oneArc P)) (hQ : IsTangle (oneArc Q)) (ε : ℤˣ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Q t = P (1 - t)) :
    (ofStrands _ hP fun _ => ε).IsIsotopic (ofStrands _ hQ fun _ => ε) := by
  have hsymm : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_
  · show (⋃ i : Fin 0, _) ∪ (⋃ _ : Fin 1, P '' Icc 0 1) =
      (⋃ i : Fin 0, _) ∪ ⋃ _ : Fin 1, Q '' Icc 0 1
    simp only [iUnion_of_empty, iUnion_const, empty_union]
    ext z
    refine ⟨fun ⟨t, ht, e⟩ => ⟨1 - t, hsymm t ht, ?_⟩,
      fun ⟨t, ht, e⟩ => ⟨1 - t, hsymm t ht, (h t ht).symm.trans e⟩⟩
    rw [h _ (hsymm t ht), sub_sub_cancel, e]
  · show (range fun p : Fin 1 × Bool => ((P (endTime p.2)).proj, ε)) =
      range fun p : Fin 1 × Bool => ((Q (endTime p.2)).proj, ε)
    ext z
    constructor <;> rintro ⟨⟨i, c⟩, rfl⟩ <;> refine ⟨(i, !c), ?_⟩ <;> cases c <;>
      simp [endTime, h 0 (by simp), h 1 (by simp)]

/-- An upright arc is a proper arc with height at constant speed, up to isotopy. -/
theorem Tangle.IsUprightArc.exists_linearArc [T2Space F] {α : StatedTangle F}
    (hα : α.toTangle.IsUprightArc) {ε : ℤˣ} (hε : ∀ p, α.state p = ε) (i : Fin α.numArcs) :
    ∃ (a b : ℝ) (hT : IsTangle (oneArc (linearPoints (fun t => (α.arc i t).proj.1) a b))),
      IsProperArc_o (fun t => (α.arc i t).proj.1) ∧ a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1 ∧ a ≠ b ∧
      α.IsIsotopic (.ofStrands _ hT fun _ => ε) := by
  set x : ℝ → F := fun t => (α.arc i t).proj.1
  set h : ℝ → ℝ := fun t => (α.arc i t).height
  set l : ℝ → ℝ := fun t => (α.arc i t).vector.2
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, 0 < l t ∧ α.arc i t = vertPoint (x t) (h t) (l t) := fun t ht => by
    obtain ⟨c, hc, e⟩ := hα.upright i t ht
    have e2 : l t = c := congrArg Prod.snd e
    exact ⟨e2 ▸ hc, e2 ▸ eq_vertPoint e⟩
  have hxs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1) :=
    contMDiff_shadow.comp_contMDiffOn (α.isTangleBand.smooth i)
  have hhs : ContDiffOn ℝ ∞ h (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth i))
  have hls : ContDiffOn ℝ ∞ l (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_vectorSnd.comp_contMDiffOn (α.isTangleBand.smooth i))
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1,
      (arcVelocity (fun u => (α.arc i u).proj) t).1 = shadowVelocity x t := fun t ht =>
    arcVelocity_prodMk_fst (x := x) (h := h) ht ((hxs t ht).mdifferentiableWithinAt (by simp))
      (mdifferentiableWithinAt_iff_differentiableWithinAt.2
        ((hhs t ht).differentiableWithinAt (by simp)))
  have hx : IsProperArc_o x := by
    refine ⟨hxs, α.isTangleBand.arc_interior i, α.isTangleBand.end_boundary i, fun t ht => ?_,
      fun b => hvel _ (endTime_mem b) ▸ α.isTangleBand.transverse i b⟩
    obtain ⟨c, hc, e⟩ := hα.upright i t ht
    have h' := α.isTangleBand.independent i t ht
    rw [show (α.arc i t).vector = (0, c) from e] at h'
    exact hvel t ht ▸ fst_ne_zero_of_linearIndependent hc.ne' h'
  obtain ⟨a, b, ha, hb, hab, hord⟩ : ∃ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1 ∧ a ≠ b ∧
      (SameBoundaryEdge (x 0) (x 1) → 0 < (h 0 - h 1) * (a - b)) := by
    have hh : SameBoundaryEdge (x 0) (x 1) → h 0 ≠ h 1 := fun e =>
      α.isTangleBand.heights_ne (i, false) (i, true) (by simp) e
    rcases le_or_gt (h 0) (h 1) with hle | hlt
    · refine ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, fun e => ?_⟩
      exact mul_pos_of_neg_of_neg (sub_neg.2 (hle.lt_of_ne (hh e))) (by norm_num)
    · exact ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num,
        fun _ => mul_pos (sub_pos.2 hlt) (by norm_num)⟩
  refine ⟨a, b, hx.isTangle_linearPoints ha hb hab, hx, ha, hb, hab, ?_⟩
  -- the heights and lengths move straight
  set S := Real.smoothTransition
  have hS : ∀ s, S s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set G : ℝ × ℝ → FramedPoint F := fun q => vertPoint (x q.2)
    ((1 - S q.1) * h q.2 + S q.1 * (a + q.2 * (b - a))) ((1 - S q.1) * l q.2 + S q.1 * 1)
  have hT : ∀ s, IsTangle (oneArc fun t => G (s, t)) := fun s => by
    refine hx.isTangle_vertPoint ?_ ?_
      (fun t ht => Tangle.convexComb_pos (hS s) (hl t ht).1 one_pos)
      (fun t ht => Tangle.convexComb_mem (hS s) (α.isTangleBand.arc_height i t ht)
        (linearHeight_mem ha hb ht))
      (fun u hu t ht e => hα.injOn i hu ht (congrArg Prod.fst e :)) fun e e' => ?_
    · show ContDiffOn ℝ ∞ (fun t => (1 - S s) * h t + S s * (a + t * (b - a))) (Icc 0 1)
      exact (contDiffOn_const.mul hhs).add (contDiffOn_const.mul (by fun_prop))
    · show ContDiffOn ℝ ∞ (fun t => (1 - S s) * l t + S s * 1) (Icc 0 1)
      exact (contDiffOn_const.mul hls).add contDiffOn_const
    · refine Tangle.convexComb_ne_zero (hS s) (hord e) ?_
      norm_num at e'
      linear_combination e'
  have hfs : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc 0 1) →
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.2) (univ ×ˢ Icc 0 1) := fun hf =>
    hf.comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hSq : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => S q.1) (univ ×ˢ Icc 0 1) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ G (univ ×ˢ Icc 0 1) :=
    contMDiffOn_vertPoint (hxs.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
      (((contDiffOn_const.sub hSq).mul (hfs hhs)).add (hSq.mul (by fun_prop))).contMDiffOn
      (((contDiffOn_const.sub hSq).mul (hfs hls)).add (hSq.mul contDiffOn_const)).contMDiffOn
  refine .trans _ (.ofStrands _ (hT 0) fun _ => ε) _ ?_
    ((StatedTangle.isIsotopic_oneArc_of_family _ G hG hT).trans _ _ _
      (StatedTangle.isIsotopic_oneArc_of_eqOn (hT 1) _ _ fun t ht => ?_))
  swap
  · simp [G, S, linearPoints]
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = α.arc i t := fun t ht => by
    simp [G, S, (hl t ht).2]
  refine StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_
  · show α.toTangle.support = (⋃ j : Fin 0, _) ∪ ⋃ _ : Fin 1, (fun t => G (0, t)) '' Icc 0 1
    rw [hα.support_eq i]
    simp only [iUnion_of_empty, iUnion_const, empty_union]
    exact (image_congr h0).symm
  · show (range fun p : α.End => ((α.endPoint p).proj, α.state p)) =
      range fun p : Fin 1 × Bool => ((G (0, endTime p.2)).proj, ε)
    simp only [hε, h0 _ (endTime_mem _), Tangle.endPoint]
    ext z
    constructor
    · rintro ⟨⟨j, c⟩, rfl⟩
      exact ⟨(0, c), by rw [hα.arc_eq j i]⟩
    · rintro ⟨⟨-, c⟩, rfl⟩
      exact ⟨(i, c), rfl⟩

end Canon.Skein

end
