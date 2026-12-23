import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxShift
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxTransfer

/-!
# Mixing two close diagrams on a piece

On a piece of parameters in a box the curves `d` and `e` are mixed by a weight with values in the
unit interval: linearly in the coordinates of the box. When both are close to the diagram, the
mixed curves are close in all boxes, as closeness passes from one box to another.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S}

/-- A smooth weight with values in the unit interval that vanishes outside an interval. -/
structure IsMixWeight (ρ : ℝ → ℝ) (a b : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  mem_Icc : ∀ t, ρ t ∈ Icc (0 : ℝ) 1
  eq_zero : ∀ t ∉ Ioo a b, ρ t = 0

/-- Where a weight is zero or one its derivative vanishes. -/
lemma IsMixWeight.deriv_eq_zero {ρ : ℝ → ℝ} {a b t : ℝ} (hρ : IsMixWeight ρ a b)
    (h : ρ t = 0 ∨ ρ t = 1) : deriv ρ t = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun u =>
        h.le.trans (hρ.mem_Icc u).1)
  · exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun u =>
        (hρ.mem_Icc u).2.trans h.ge)

open Classical in
/-- The mixture of two curves on a piece, linear in the coordinates of a box. -/
def Box.mixPiece (X : Box A B) (d e : Fin B.numCurves → ℝ → S.carrier) (l : ℤ) (ρ : ℝ → ℝ)
    (t : ℝ) : S.carrier :=
  if ρ t = 0 then d X.curve t else if ρ t = 1 then e X.curve t
  else X.region.coords.invFun ((1 - ρ t) • X.point d (t + l) + ρ t • X.point e (t + l))

/-- The curves `d` with a piece mixed with `e`. -/
def Box.mixCurves (X : Box A B) (d e : Fin B.numCurves → ℝ → S.carrier) (l : ℤ) (a b δ : ℝ)
    (ρ : ℝ → ℝ) : Fin B.numCurves → ℝ → S.carrier :=
  replaceCurve B.isArc d X.curve (a - δ) (b + δ) (X.mixPiece d e l ρ)

namespace BoxSystem.IsPiece

variable {W : BoxSystem A B} {x : B.ends ⊕ Fin W.numInner} {l : ℤ} {a b δ : ℝ} {ρ : ℝ → ℝ}

/-- Two close diagrams mixed on a piece give close curves, equal to them where the weight is zero
or one. -/
theorem eventually_mix (hp : W.IsPiece x l a b δ) (hρ : IsMixWeight ρ a b) {T : Set ℝ}
    (hT : IsCompact T) (hTi : T ⊆ Icc a b ∩ innerDomain (B.isArc (W.box x).curve))
    (hTc : ∀ t ∈ T, t + l ∈ (W.box x).core)
    (hρT : ∀ t ∈ paramDomain (B.isArc (W.box x).curve), t ∉ T → ρ t = 0 ∨ ρ t = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d e, B.IsShapedCurves d → B.IsShapedCurves e → ∀ ε' ≥ ε,
      W.IsClose ε' d → W.IsClose ε' e →
      (∀ t ∈ T, ∀ f, f = d ∨ f = e →
        ‖(W.box x).point f (t + l) - (W.box x).point B.curve (t + l)‖ ≤ η ∧
        ‖(W.box x).velocity f (t + l) - (W.box x).velocity B.curve (t + l)‖ ≤ η) →
      ∃ g, B.IsShapedCurves g ∧ W.IsClose ε' g ∧
        (∀ j, ∀ t ∈ paramDomain (B.isArc j),
          (j = (W.box x).curve → ∀ k : ℤ, IsShift (B.isArc j) k → t + k ∈ Ioo a b → ρ (t + k) = 0) →
          g j t = d j t ∧
            curveVelocityWithin S (B.isArc j) (g j) t = curveVelocityWithin S (B.isArc j) (d j) t) ∧
        (∀ t ∈ Ioo a b ∩ paramDomain (B.isArc (W.box x).curve), ρ t = 1 →
          g (W.box x).curve t = e (W.box x).curve t ∧
            curveVelocityWithin S (B.isArc (W.box x).curve) (g (W.box x).curve) t =
              curveVelocityWithin S (B.isArc (W.box x).curve) (e (W.box x).curve) t) ∧
        (∀ t ∈ Ioo a b ∩ paramDomain (B.isArc (W.box x).curve),
          d (W.box x).curve t = e (W.box x).curve t →
          g (W.box x).curve t = e (W.box x).curve t ∧
            (curveVelocityWithin S (B.isArc (W.box x).curve) (d (W.box x).curve) t =
                curveVelocityWithin S (B.isArc (W.box x).curve) (e (W.box x).curve) t →
              curveVelocityWithin S (B.isArc (W.box x).curve) (g (W.box x).curve) t =
                curveVelocityWithin S (B.isArc (W.box x).curve) (e (W.box x).curve) t)) ∧
        ∀ j (t : ℝ), (j = (W.box x).curve → ∀ k : ℤ, IsShift (B.isArc j) k → t + k ∉ Ioo a b) →
          g j t = d j t := by
  set X := W.box x
  set J := (fun t => t + (l : ℝ)) '' T
  have hTI : ∀ t ∈ T, t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc X.curve) := fun t ht =>
    ⟨⟨by linarith [(hTi ht).1.1, hp.pos], by linarith [(hTi ht).1.2, hp.pos]⟩,
      innerDomain_subset _ (hTi ht).2⟩
  have hJ : IsCompact J := hT.image (by fun_prop)
  have hJs : ∀ u ∈ J, u ∈ Ioo X.left X.right ∧ u ∈ paramDomain (B.isArc X.curve) ∧
      (u ∈ innerDomain (B.isArc X.curve) → u ∈ X.core) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hp.mem t (hTI t ht), (hp.mem_domain (hTI t ht)).2, fun _ => hTc t ht⟩
  have hJb : ∀ u ∈ J, X.point B.curve u ∈ bandRegion X.region.a X.region.b X.region.lo
      X.region.hi := by
    rintro _ ⟨t, ht, rfl⟩
    have hu := (hTc t ht).2
    exact ⟨hu, X.mem_band _ (hp.mem_domain (hTI t ht)) (Ioo_subset_Icc_self hu) fun _ => hu.1.ne'⟩
  obtain ⟨η₀, hη₀, hmar⟩ := GraphRegion.exists_margin hJ
    ((X.continuousOn_point B.isShapedCurves X.source).mono fun u hu =>
      ⟨Ioo_subset_Icc_self (hJs u hu).1, (hJs u hu).2.1⟩)
    (G := bandRegion X.region.a X.region.b X.region.lo X.region.hi)
    fun u hu => X.region.isOpen_bandRegion.mem_nhds (hJb u hu)
  obtain ⟨M, hM⟩ := hT.exists_bound_of_continuousOn
    (hρ.contDiff.continuous_deriv (by simp)).continuousOn
  have hscale : ∀ᶠ η in 𝓝[>] (0 : ℝ), (1 + 2 * |M|) * η ≤ η₀ := by
    filter_upwards [eventually_le_of_pos (show 0 < η₀ / (1 + 2 * |M|) by positivity)] with η hη
    rw [le_div_iff₀ (by positivity)] at hη
    linarith
  have htr : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c → ∀ y, (W.box y).curve = X.curve →
      ∀ k : ℤ, IsShift (B.isArc X.curve) k → ∀ t ∈ (W.box y).domain, t + k ∈ J →
        c X.curve (t + k) ∈ X.region.coords.source →
        ‖X.point c (t + k) - X.point B.curve (t + k)‖ ≤ (1 + 2 * |M|) * η →
        ‖X.velocity c (t + k) - X.velocity B.curve (t + k)‖ ≤ (1 + 2 * |M|) * η →
        c (W.box y).curve t ∈ (W.box y).region.coords.source ∧
          ‖(W.box y).point c t - (W.box y).point B.curve t‖ ≤ ε ∧
          ‖(W.box y).velocity c t - (W.box y).velocity B.curve t‖ ≤ ε := by
    have ht : Tendsto (fun η : ℝ => (1 + 2 * |M|) * η) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0
        (mul_zero _)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact mul_pos (show (0 : ℝ) < 1 + 2 * |M| by positivity) hη
    exact ht.eventually (W.eventually_transfer x hJ hJs hε)
  filter_upwards [hscale, htr, self_mem_nhdsWithin] with η hsc htr hη0 d e hd he ε' hεε' hcd
      hce hnear
  set g := X.mixCurves d e l a b δ ρ
  set P := fun t => (1 - ρ t) • X.point d (t + l) + ρ t • X.point e (t + l)
  have hI : ∀ t ∈ Ioo (a - δ) (b + δ) ∩ paramDomain (B.isArc X.curve),
      t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc X.curve) := fun t ht =>
    ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  have hsd := fun t ht => (hcd.isCloseOn x _ (hp.mem_domain (t := t) ht)).1
  have hse := fun t ht => (hce.isCloseOn x _ (hp.mem_domain (t := t) ht)).1
  -- the convex combinations are close on `T`
  have hPT : ∀ t ∈ T, ‖P t - X.point B.curve (t + l)‖ ≤ η := fun t ht => by
    obtain ⟨h0, h1⟩ := hρ.mem_Icc t
    obtain ⟨hd1, -⟩ := hnear t ht d (.inl rfl)
    obtain ⟨he1, -⟩ := hnear t ht e (.inr rfl)
    calc ‖P t - X.point B.curve (t + l)‖
        = ‖(1 - ρ t) • (X.point d (t + l) - X.point B.curve (t + l)) +
            ρ t • (X.point e (t + l) - X.point B.curve (t + l))‖ := by
          congr 1; simp only [P]; module
      _ ≤ (1 - ρ t) * η + ρ t * η := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
            rw [norm_smul, Real.norm_of_nonneg (by linarith)] <;>
            exact mul_le_mul_of_nonneg_left (by assumption) (by linarith)
      _ = η := by ring
  have htar : ∀ t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc X.curve),
      P t ∈ X.region.coords.target := fun t ht => by
    by_cases htT : t ∈ T
    · refine X.region.closedBand_subset_target (X.region.bandRegion_subset_closedBand
        (hmar (t + l) ⟨t, htT, rfl⟩ _ ((hPT t htT).trans ?_)))
      nlinarith [abs_nonneg M, show (0 : ℝ) < η from hη0]
    · rcases hρT t ht.2 htT with h | h
      · simp only [P, h, sub_zero, one_smul, zero_smul, add_zero]
        exact X.region.coords.map_source (hsd t ht)
      · simp only [P, h, sub_self, zero_smul, one_smul, zero_add]
        exact X.region.coords.map_source (hse t ht)
  have hpiece : ∀ t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc X.curve),
      X.mixPiece d e l ρ t = X.region.coords.invFun (P t) := fun t ht => by
    simp only [Box.mixPiece, P]
    split_ifs with h h'
    · rw [h, sub_zero, one_smul, zero_smul, add_zero, Box.point, hd.apply_add hp.shift]
      exact (X.region.coords.left_inv (hd.apply_add hp.shift t ▸ hsd t ht)).symm
    · rw [h', sub_self, zero_smul, one_smul, zero_add, Box.point, he.apply_add hp.shift]
      exact (X.region.coords.left_inv (he.apply_add hp.shift t ▸ hse t ht)).symm
    · rfl
  have hmem : ∀ t ∈ Ioo (a - δ) (b + δ), g X.curve t = X.mixPiece d e l ρ t := fun t ht => by
    rw [show g = X.mixCurves d e l a b δ ρ from rfl, Box.mixCurves, replaceCurve,
      Function.update_self, replacePiece_of_mem hp.length (k := 0) (fun _ => rfl)
          (by simpa using ht)]
    simp
  have hagree : ∀ u ∈ Ioo (a - δ) (a - δ + δ) ∪ Ioo (b + δ - δ) (b + δ),
      X.mixPiece d e l ρ u = d X.curve u := fun u hu =>
    if_pos (hρ.eq_zero u fun h => by
      rcases hu with h' | h'
      · linarith [h.1, h'.2]
      · linarith [h.2, h'.1])
  have hpt : ∀ t ∈ paramDomain (B.isArc X.curve), t ∈ Ioo (a - δ) (b + δ) →
      g X.curve t ∈ X.region.coords.source ∧ X.region.coords (g X.curve t) = P t := fun t htP ht =>
          by
    rw [hmem t ht, hpiece t (hI t ⟨ht, htP⟩)]
    exact ⟨X.region.coords.map_target (htar t (hI t ⟨ht, htP⟩)),
      X.region.coords.right_inv (htar t (hI t ⟨ht, htP⟩))⟩
  have hg : B.IsShapedCurves g := by
    refine ⟨fun i hi => ?_, fun i => ?_⟩ <;> by_cases h : i = X.curve
    · subst h
      simp only [g, Box.mixCurves, replaceCurve, Function.update_self]
      exact periodic_replacePiece hp.length hi (hd.periodic _ hi)
    · simp only [g, Box.mixCurves, replaceCurve, Function.update_of_ne h]
      exact hd.periodic i hi
    · subst h
      simp only [g, Box.mixCurves, replaceCurve, Function.update_self]
      refine contMDiffOn_replacePiece₁ hp.length hp.pos (hd.periodic _) (hd.contMDiffOn _) ?_
        fun u _ hu => hagree u hu
      have hdom : MapsTo (fun t : ℝ => t + l) (paramDomain (B.isArc X.curve) ∩ Ioo (a - δ) (b + δ))
          X.domain := fun t ht => hp.mem_domain (hI t ⟨ht.2, ht.1⟩)
      have hP : ContDiffOn ℝ ∞ P (paramDomain (B.isArc X.curve) ∩ Ioo (a - δ) (b + δ)) :=
        (((contDiff_const.sub hρ.contDiff).contDiffOn.smul
          ((X.contDiffOn_point hd fun u hu => (hcd.isCloseOn x u hu).1).comp
            (contDiff_id.add contDiff_const).contDiffOn hdom))).add
        (hρ.contDiff.contDiffOn.smul
          ((X.contDiffOn_point he fun u hu => (hce.isCloseOn x u hu).1).comp
            (contDiff_id.add contDiff_const).contDiffOn hdom))
      exact (X.region.coords.contMDiffOn_symm_comp hP fun t ht => htar t (hI t ⟨ht.2, ht.1⟩)).congr
        fun t ht => hpiece t (hI t ⟨ht.2, ht.1⟩)
    · simp only [g, Box.mixCurves, replaceCurve, Function.update_of_ne h]
      exact hd.contMDiffOn i
  -- the coordinates of the velocity on the piece
  have hvel : ∀ t ∈ paramDomain (B.isArc X.curve), t ∈ Ioo (a - δ) (b + δ) →
      X.region.coords.differential (g X.curve t)
          (curveVelocityWithin S (B.isArc X.curve) (g X.curve) t) =
        (1 - ρ t) • X.velocity d (t + l) + ρ t • X.velocity e (t + l) +
          deriv ρ t • (X.point e (t + l) - X.point d (t + l)) := by
    intro t htP ht
    refine PlaneCoords.differential_velocity_eq (hg.contMDiffOn _) htP (hpt t htP ht).1 ?_
    refine (hasDerivWithinAt_inter (isOpen_Ioo.mem_nhds ht)).1 ?_
    set D := paramDomain (B.isArc X.curve) ∩ Ioo (a - δ) (b + δ)
    have hd' : ∀ f, B.IsShapedCurves f → W.IsClose ε' f →
        HasDerivWithinAt (fun u => X.point f (u + l)) (X.velocity f (t + l)) D t := fun f hf hcf =>
            by
      have := (X.hasDerivWithinAt_point hf (hp.mem_domain (hI t ⟨ht, htP⟩))
        (hcf.isCloseOn x _ (hp.mem_domain (hI t ⟨ht, htP⟩))).1).scomp t
        ((hasDerivWithinAt_id t D).add_const (l : ℝ))
        fun u hu => hp.mem_domain (hI u ⟨hu.2, hu.1⟩)
      simpa [Function.comp_def] using this
    have hρd : HasDerivWithinAt ρ (deriv ρ t) D t :=
      ((hρ.contDiff.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt
    refine ((((hρd.const_sub 1).smul (hd' d hd hcd)).add (hρd.smul (hd' e he hce))).congr_deriv ?_
      ).congr (fun u hu => ?_) ?_
    · simp only [neg_smul]; module
    · rw [Function.comp_apply, (hpt u hu.1 hu.2).2]; rfl
    · rw [Function.comp_apply, (hpt t htP ht).2]; rfl
  -- where the weight is zero or one the place is one of `d` or `e`
  have hswap : ∀ t ∈ paramDomain (B.isArc X.curve), t ∈ Ioo (a - δ) (b + δ) →
      ∀ f, B.IsShapedCurves f → W.IsClose ε' f → (f = d ∧ ρ t = 0 ∨ f = e ∧ ρ t = 1) →
      g X.curve t = f X.curve t ∧ curveVelocityWithin S (B.isArc X.curve) (g X.curve) t =
        curveVelocityWithin S (B.isArc X.curve) (f X.curve) t := by
    intro t htP ht f hf hcf hcase
    have heq : g X.curve t = f X.curve t := by
      rw [hmem t ht]
      rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact if_pos h
      · exact (if_neg (by rw [h]; exact one_ne_zero)).trans (if_pos h)
    refine ⟨heq, X.region.coords.injective_differential (hpt t htP ht).1 ?_⟩
    rw [hvel t htP ht, heq]
    rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rw [hρ.deriv_eq_zero (by simp [h]), h] <;>
      simp [Box.velocity, hf.apply_add (i := X.curve) hp.shift, hf.velocity_add (i :=
          X.curve) hp.shift]
  have hoffpt : ∀ j (t : ℝ), (j = X.curve → ∀ k : ℤ, IsShift (B.isArc j) k → t + k ∈ Ioo a b →
      ρ (t + k) = 0) → g j t = d j t := by
    intro j t h
    by_cases hj : j = X.curve
    · subst hj
      simp only [g, Box.mixCurves, replaceCurve, Function.update_self]
      rcases offPiece_or_exists (B.isArc X.curve) (a - δ) (b + δ) t with ho | ⟨k, hk, hm⟩
      · rw [replacePiece_of_offPiece ho]
      · rw [replacePiece_of_mem hp.length hk hm, Box.mixPiece, if_pos, hd.apply_add hk]
        by_cases hab : t + k ∈ Ioo a b
        · exact h rfl k hk hab
        · exact hρ.eq_zero _ hab
    · simp only [g, Box.mixCurves, replaceCurve, Function.update_of_ne hj]
  have hoffvel : ∀ j, ∀ t ∈ paramDomain (B.isArc j),
      (j = X.curve → ∀ k : ℤ, IsShift (B.isArc j) k → t + k ∈ Ioo a b → ρ (t + k) = 0) →
      curveVelocityWithin S (B.isArc j) (g j) t = curveVelocityWithin S (B.isArc j) (d j) t := by
    intro j t ht h
    by_cases hj : j = X.curve
    swap
    · rw [show g j = d j from Function.update_of_ne hj ..]
    subst hj
    rcases offPiece_or_exists (B.isArc X.curve) (a - δ) (b + δ) t with ho | ⟨k, hk, hm⟩
    · simp only [g, Box.mixCurves, replaceCurve, Function.update_self]
      exact velocity_replacePiece_of_offPiece hp.length hp.pos (hd.periodic _)
        (fun u _ hu => hagree u hu) ho
    · rw [← hg.velocity_add hk, ← hd.velocity_add hk]
      refine (hswap _ (add_mem_paramDomain hk ht) hm d hd hcd (.inl ⟨rfl, ?_⟩)).2
      by_cases hab : t + k ∈ Ioo a b
      · exact h rfl k hk hab
      · exact hρ.eq_zero _ hab
  have hsame : ∀ t ∈ paramDomain (B.isArc X.curve), t ∈ Ioo (a - δ) (b + δ) →
      d X.curve t = e X.curve t → g X.curve t = e X.curve t ∧
        (curveVelocityWithin S (B.isArc X.curve) (d X.curve) t =
            curveVelocityWithin S (B.isArc X.curve) (e X.curve) t →
          curveVelocityWithin S (B.isArc X.curve) (g X.curve) t =
            curveVelocityWithin S (B.isArc X.curve) (e X.curve) t) := by
    intro t htP ht hde
    have hde' : d X.curve (t + l) = e X.curve (t + l) := by
      rw [hd.apply_add (i := X.curve) hp.shift, he.apply_add (i := X.curve) hp.shift, hde]
    have hP : P t = X.point e (t + l) := by
      simp only [P, Box.point, hde']; module
    have heq : g X.curve t = e X.curve t := by
      rw [hmem t ht, hpiece t (hI t ⟨ht, htP⟩), hP, Box.point, he.apply_add (i := X.curve) hp.shift]
      exact X.region.coords.left_inv
        (he.apply_add (i := X.curve) hp.shift t ▸ hse t (hI t ⟨ht, htP⟩))
    refine ⟨heq, fun hv => X.region.coords.injective_differential (hpt t htP ht).1 ?_⟩
    rw [hvel t htP ht, heq]
    simp only [Box.velocity, Box.point, hd.velocity_add (i := X.curve) hp.shift,
      he.velocity_add (i := X.curve) hp.shift, hd.apply_add (i := X.curve) hp.shift,
      he.apply_add (i := X.curve) hp.shift, hde, hv]
    module
  refine ⟨g, hg, ⟨fun i hi => ?_, fun y t ht => ?_⟩, fun j t ht h => ⟨hoffpt j t h,
      hoffvel j t ht h⟩,
    fun t ht h => hswap t ht.2 ⟨by linarith [ht.1.1, hp.pos], by linarith [ht.1.2, hp.pos]⟩ e he hce
      (.inr ⟨rfl, h⟩),
    fun t ht => hsame t ht.2 ⟨by linarith [ht.1.1, hp.pos], by linarith [ht.1.2, hp.pos]⟩,
    fun j t h => hoffpt j t fun hj k hk hm => absurd hm (h hj k hk)⟩
  · -- the ends do not move
    have hia := (Finset.mem_filter.1 hi).2
    by_cases h : i.1 = X.curve ∧ endParam i.2 ∈ Ioo a b ∧ ρ (endParam i.2) = 1
    · obtain ⟨hc, hm, h1⟩ := h
      rw [hc] at hia
      have htP : endParam i.2 ∈ paramDomain (B.isArc X.curve) := by
        rw [hia]; exact endParam_mem_paramDomain _
      rw [hc, (hswap _ htP ⟨by linarith [hm.1, hp.pos], by linarith [hm.2, hp.pos]⟩ e he hce
        (.inr ⟨rfl, h1⟩)).1, ← hc]
      exact hce.1 i hi
    · rw [hoffpt _ _ fun hc k hk hm => ?_]
      · exact hcd.1 i hi
      rw [hc] at hia hk
      rw [hk hia, Int.cast_zero, add_zero] at hm ⊢
      refine (hρT _ (by rw [hia]; exact endParam_mem_paramDomain _) fun hT' => ?_).resolve_right
        fun h1 => h ⟨hc, hm, h1⟩
      have := (hTi hT').2
      rw [hia] at this
      rcases Bool.eq_false_or_eq_true i.2 with hb | hb <;> simp [innerDomain, endParam, hb] at this
  · set Y := W.box y
    change t ∈ Y.domain at ht
    show g Y.curve t ∈ Y.region.coords.source ∧ ‖Y.point g t - Y.point B.curve t‖ ≤ ε' ∧
      ‖Y.velocity g t - Y.velocity B.curve t‖ ≤ ε'
    by_cases hin : Y.curve = X.curve ∧ ∃ m : ℤ, IsShift (B.isArc X.curve) m ∧ t + m ∈ T
    · obtain ⟨hY, m, hm, hmT⟩ := hin
      have hml : IsShift (B.isArc X.curve) (m + l) := fun h => by rw [hm h, hp.shift h, add_zero]
      have hd1 := hp.mem_domain (hTI _ hmT)
      have hmI : t + m ∈ Ioo (a - δ) (b + δ) :=
        ⟨by linarith [(hTi hmT).1.1, hp.pos], by linarith [(hTi hmT).1.2, hp.pos]⟩
      have hmP := innerDomain_subset _ (hTi hmT).2
      have e1 : t + ((m + l : ℤ) : ℝ) = t + m + l := by push_cast; ring
      refine (htr g hg y hY (m + l) hml t ht ?_ ?_ ?_ ?_).imp id
        (And.imp (fun h => h.trans hεε') fun h => h.trans hεε')
      · rw [e1]; exact ⟨_, hmT, rfl⟩
      · rw [e1, hg.apply_add hp.shift]; exact (hpt _ hmP hmI).1
      · rw [e1, Box.point, hg.apply_add hp.shift, (hpt _ hmP hmI).2]
        refine (hPT _ hmT).trans ?_
        nlinarith [abs_nonneg M, show (0 : ℝ) < η from hη0]
      · rw [e1, Box.velocity, hg.apply_add hp.shift, hg.velocity_add hp.shift, hvel _ hmP hmI]
        obtain ⟨h0, h1⟩ := hρ.mem_Icc (t + m)
        obtain ⟨hdp, hdv⟩ := hnear _ hmT d (.inl rfl)
        obtain ⟨hep, hev⟩ := hnear _ hmT e (.inr rfl)
        set u := t + (m : ℝ) + l
        calc _ = ‖(1 - ρ (t + m)) • (X.velocity d u - X.velocity B.curve u) +
              ρ (t + m) • (X.velocity e u - X.velocity B.curve u) +
              deriv ρ (t + m) • ((X.point e u - X.point B.curve u) -
                (X.point d u - X.point B.curve u))‖ := by congr 1; module
          _ ≤ (1 - ρ (t + m)) * η + ρ (t + m) * η + |M| * (η + η) := by
              refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                (add_le_add ?_ ?_)) ?_)
              · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
                exact mul_le_mul_of_nonneg_left hdv (by linarith)
              · rw [norm_smul, Real.norm_of_nonneg h0]
                exact mul_le_mul_of_nonneg_left hev h0
              · rw [norm_smul]
                exact mul_le_mul ((hM _ hmT).trans (le_abs_self M))
                  ((norm_sub_le _ _).trans (add_le_add hep hdp)) (norm_nonneg _) (abs_nonneg M)
          _ = _ := by ring
    · -- a place of one of the two diagrams
      push Not at hin
      obtain ⟨f, hcf, e0, ev⟩ : ∃ f, W.IsClose ε' f ∧ g Y.curve t = f Y.curve t ∧
          curveVelocityWithin S (B.isArc Y.curve) (g Y.curve) t =
            curveVelocityWithin S (B.isArc Y.curve) (f Y.curve) t := by
        by_cases hone : Y.curve = X.curve ∧ ∃ k : ℤ, IsShift (B.isArc X.curve) k ∧
            t + k ∈ Ioo a b ∧ ρ (t + k) ≠ 0
        · obtain ⟨hY, k, hk, hm, hne⟩ := hone
          have htP : t + k ∈ paramDomain (B.isArc X.curve) := add_mem_paramDomain hk (hY ▸ ht.2)
          have h1 := (hρT _ htP (hin hY k hk)).resolve_left hne
          obtain ⟨r1, r2⟩ := hswap _ htP ⟨by linarith [hm.1, hp.pos], by linarith [hm.2, hp.pos]⟩
            e he hce (.inr ⟨rfl, h1⟩)
          rw [hg.velocity_add hk, he.velocity_add hk] at r2
          rw [hg.apply_add hk, he.apply_add hk] at r1
          exact ⟨e, hce, by rw [hY]; exact r1, by rw [hY]; exact r2⟩
        · push Not at hone
          exact ⟨d, hcd, hoffpt _ _ fun hY k hk hm => hone hY k (hY ▸ hk) hm,
            hoffvel _ _ ht.2 fun hY k hk hm => hone hY k (hY ▸ hk) hm⟩
      obtain ⟨h1, h2, h3⟩ := hcf.isCloseOn y t ht
      refine ⟨e0 ▸ h1, ?_, ?_⟩
      · rw [Box.point, e0]; exact h2
      · rw [Box.velocity, e0, ev]; exact h3

end BoxSystem.IsPiece

end Canon.MarkedSurface.CurveDiagram

end
