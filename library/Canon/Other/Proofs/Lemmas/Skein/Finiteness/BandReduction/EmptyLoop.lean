import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.BoxMoves
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Turn

/-!
# A loop round nothing

A round loop in a plane across the axis, radially framed, that can travel and change its radius
without meeting the rest of a link until a small window round its disc is free, is a trivial
circle: it may be left out at the price `-(A² + A⁻²)`. So may a meridian of a box whose disc meets
nothing else.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)
open Closure (cn sn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M}
  {R : Type*} [CommRing R] {A : Rˣ} {φ : Space → M} {C : Set (TangentBundle I M)}
  {Q : Set (Space × Space)} {L L₀ : FramedLink I M}

/-- The point at a time of the round loop of radius `r` across the axis at the level `l`. -/
def loopPoint (r l t : ℝ) : Space := !₂[r * cn t, l, -(r * sn t)]

/-- The vector at a time of a loop framed with weight `w` along the axis and the rest outwards. -/
def loopVector (η w t : ℝ) : Space := !₂[(1 - w) * cn t, w * η, -((1 - w) * sn t)]

/-- A radially framed round loop at a level, of radius three quarters, is the meridian there. -/
lemma meridianAt_eq_range (η τ : ℝ) :
    meridianAt τ = range fun t => (loopPoint (3 / 4) τ t, loopVector η 0 t) := by
  have e : ∀ t, (loopPoint (3 / 4) τ t, loopVector η 0 t) =
      ((!₂[3 / 4 * Real.cos (2 * Real.pi * t), τ, -(3 / 4 * Real.sin (2 * Real.pi * t))] : Space),
        circlePt 1 (2 * Real.pi * t)) := fun t => by
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [loopPoint, loopVector, circlePt, cn, sn]
  rw [meridianAt, show (fun t => (loopPoint (3 / 4) τ t, loopVector η 0 t)) =
    (fun s => ((!₂[3 / 4 * Real.cos s, τ, -(3 / 4 * Real.sin s)] : Space), circlePt 1 s)) ∘
      (2 * Real.pi * ·) from funext e]
  exact (((mul_left_surjective₀ (by positivity : 2 * Real.pi ≠ 0))).range_comp _).symm

variable {r l w : ℝ → ℝ}

omit [T2Space M] in
/-- Round loops depending smoothly on a parameter form a smooth family of knots in the manifold. -/
lemma isSmoothFamily_loop (hφ : IsPositiveEmbedding o φ) (hr : ContDiff ℝ ∞ r)
    (hl : ContDiff ℝ ∞ l) (hw : ContDiff ℝ ∞ w) (hr0 : ∀ s, 0 < r s) {η : ℝ} (hη : η ≠ 0) :
    FramedLink.IsSmoothFamily (I := I) (fun (_ : Fin 1) (x : ℝ × ℝ) =>
      framed I φ (loopPoint (r x.1) (l x.1) x.2, loopVector η (w x.1) x.2)) := by
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => cn x.2 := Closure.contDiff_cn.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => sn x.2 := Closure.contDiff_sn.comp contDiff_snd
  have hr' : ContDiff ℝ ∞ fun x : ℝ × ℝ => r x.1 := hr.comp contDiff_fst
  have hw' : ContDiff ℝ ∞ fun x : ℝ × ℝ => w x.1 := hw.comp contDiff_fst
  have hP : ContDiff ℝ ∞ fun x : ℝ × ℝ => loopPoint (r x.1) (l x.1) x.2 :=
    contDiff_euclidean.2 fun i => by
      fin_cases i
      exacts [hr'.mul hc, hl.comp contDiff_fst, (hr'.mul hs).neg]
  have hU : ContDiff ℝ ∞ fun x : ℝ × ℝ => loopVector η (w x.1) x.2 :=
    contDiff_euclidean.2 fun i => by
      fin_cases i
      exacts [(contDiff_const.sub hw').mul hc, hw'.mul contDiff_const,
        ((contDiff_const.sub hw').mul hs).neg]
  refine ⟨fun _ => contMDiff_chartPoint hφ hP hU, fun s => ?_⟩
  have hline : ContDiff ℝ ∞ fun t : ℝ => (s, t) := contDiff_const.prodMk contDiff_id
  refine ⟨fun _ => contMDiff_chartPoint hφ (hP.comp hline) (hU.comp hline), fun _ t => ?_,
    fun i j a b hab => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · simp only [loopPoint, loopVector, Closure.cn_add_one, Closure.sn_add_one]
  · have e : loopPoint (r s) (l s) a = loopPoint (r s) (l s) b := hφ.1.injective hab
    have e0 := congrArg (fun v : Space => v 0) e
    have e2 := congrArg (fun v : Space => v 2) e
    simp [loopPoint, (hr0 s).ne'] at e0 e2
    exact Closure.exists_eq_add_int e2 e0
  · refine linearIndependent_chartPoint hφ (U := fun u => loopVector η (w s) u)
      ((hP.comp hline).differentiable (by simp) t) ?_
    have hd : HasDerivAt (fun u => loopPoint (r s) (l s) u)
        (!₂[r s * -(2 * Real.pi * sn t), 0, -(r s * (2 * Real.pi * cn t))] : Space) t :=
      LineKink.hasDerivAt_of_coords fun j => by
        fin_cases j
        exacts [(Closure.hasDerivAt_cn t).const_mul _, hasDerivAt_const t _,
          ((Closure.hasDerivAt_sn t).const_mul _).neg]
    rw [hd.deriv, LinearIndependent.pair_iff]
    intro a b hab
    have e0 := congrArg (fun v : Space => v 0) hab
    have e1 := congrArg (fun v : Space => v 1) hab
    have e2 := congrArg (fun v : Space => v 2) hab
    simp [loopVector, -mul_eq_zero] at e0 e1 e2
    have hu := Closure.sn_sq_add_cn_sq t
    have hb' : b * (1 - w s) = 0 := by
      linear_combination (cn t) * e0 - (sn t) * e2 - b * (1 - w s) * hu
    have hb1 : b * w s = 0 := by
      rw [← mul_assoc] at e1
      exact (mul_eq_zero.1 e1).resolve_right hη
    have hb : b = 0 := by linarith [show b * (1 - w s) + b * w s = b by ring]
    subst hb
    have h0 : a * (2 * Real.pi * r s) = 0 := by
      linear_combination (-sn t) * e0 - cn t * e2 - a * (2 * Real.pi * r s) * hu
    exact ⟨(mul_eq_zero.1 h0).resolve_right (by have := hr0 s; positivity), rfl⟩

/-- The window about a disc at a level, its vertical along the axis. -/
def discWindow (τ η : ℝ) (p : Space) : Space := !₂[3 / 5 * p 0, τ + η * p 2, -(3 / 5 * p 1)]

omit [T2Space M] in
/-- A scaled window is a positive embedding of space, with constant differential. -/
lemma isPositiveEmbedding_comp_discWindow (hφ : IsPositiveEmbedding o φ) (τ : ℝ) {η : ℝ}
    (hη : 0 < η) : IsPositiveEmbedding o (φ ∘ discWindow τ η) ∧
      ∀ p, fderiv ℝ (discWindow τ η) p vertical = !₂[0, η, 0] := by
  let T : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[3 / 5 * p 0, η * p 2, -(3 / 5 * p 1)]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }
  have heq : discWindow τ η = fun p => (!₂[0, τ, 0] : Space) + T p := by
    funext p; ext i; fin_cases i <;> simp [discWindow, T]
  have hd : ∀ p, HasFDerivAt (discWindow τ η) T p := fun p => by
    rw [heq]; exact T.hasFDerivAt.const_add _
  refine ⟨hφ.comp_of_det_pos (heq ▸ contDiff_const.add T.contDiff) (fun p q h => ?_) fun p => ?_,
    fun p => ?_⟩
  · ext i
    fin_cases i
    · simpa [discWindow] using congrArg (fun v : Space => v 0) h
    · simpa [discWindow] using congrArg (fun v : Space => v 2) h
    · simpa [discWindow, hη.ne'] using congrArg (fun v : Space => v 1) h
  · rw [(hd p).fderiv]
    simp [Matrix.det_fin_three, T]
    positivity
  · rw [(hd p).fderiv]
    ext i; fin_cases i <;> simp [T, vertical]

/-- **A trivial loop.** A radially framed round loop that travels off the rest of the link to
radius three tenths, its framing turning to the axis, with a window round the last disc free, is a
trivial circle. -/
theorem mk_eq_smul_of_loop (hφ : IsPositiveEmbedding o φ) (hr : ContDiff ℝ ∞ r)
    (hl : ContDiff ℝ ∞ l) (hw : ContDiff ℝ ∞ w) (hr0 : ∀ s, 0 < r s) (hw0 : w 0 = 0)
    (hw1 : w 1 = 1) (hr1 : r 1 = 3 / 10) {η : ℝ} (hη : 0 < η)
    (hL : L.support = L₀.support ∪
      framed I φ '' range fun t => (loopPoint (r 0) (l 0) t, loopVector η 0 t))
    (havoid : ∀ s t, φ (loopPoint (r s) (l s) t) ∉ L₀.image)
    (hwin : ∀ p : Space, |p 0| ≤ 3 / 5 → |p 1 - l 1| < η → |p 2| ≤ 3 / 5 → φ p ∉ L₀.image) :
    SkeinModule.mk o R A L =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk o R A L₀ := by
  have hfam := isSmoothFamily_loop (I := I) hφ hr hl hw hr0 hη.ne'
  have hd : ∀ s, Disjoint ((FramedLink.isSmoothFamily_const L₀).member s).image
      (hfam.member s).image := fun s => by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx'
    exact havoid s t hx
  have hone : ∀ b : Fin 1 → ℝ → TangentBundle I M, (⋃ i, range (b i)) = range (b 0) := fun b =>
    subset_antisymm (iUnion_subset fun i => by rw [Subsingleton.elim i 0])
      (subset_iUnion (fun i => range (b i)) 0)
  -- the loop at the start
  have hstart : L.IsIsotopic
      (((FramedLink.isSmoothFamily_const L₀).member 0).union (hfam.member 0) (hd 0)) := by
    refine FramedLink.isIsotopic_of_support_eq ?_
    rw [FramedLink.support_union, hL]
    congr 1
    rw [FramedLink.support, show (⋃ i, range ((hfam.member 0).band i)) =
      range ((hfam.member 0).band (0 : Fin 1)) from hone _, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    show _ = framed I φ (loopPoint (r 0) (l 0) t, loopVector η (w 0) t)
    rw [hw0]
    rfl
  -- at the end it is a trivial circle
  obtain ⟨hψ, hv⟩ := isPositiveEmbedding_comp_discWindow hφ (l 1) hη
  have hbox : ∀ p ∈ modelBox, φ (discWindow (l 1) η p) ∉ L₀.image := fun p hp => by
    refine hwin _ ?_ ?_ ?_
    · show |3 / 5 * p 0| ≤ 3 / 5
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]; linarith [hp 0]
    · show |l 1 + η * p 2 - l 1| < η
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hη]
      exact mul_lt_of_lt_one_right hη (hp 2)
    · show |-(3 / 5 * p 1)| ≤ 3 / 5
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]; linarith [hp 1]
  have hend : IsTrivialCircleExtension o ((FramedLink.isSmoothFamily_const L₀).member 1)
      (((FramedLink.isSmoothFamily_const L₀).member 1).union (hfam.member 1) (hd 1)) := by
    refine ⟨φ ∘ discWindow (l 1) η, hψ, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro x hx ⟨p, hp, rfl⟩
      exact hbox p hp hx
    · rw [FramedLink.support_union]
      congr 1
      rw [FramedLink.support, show (⋃ i, range ((hfam.member 1).band i)) =
        range ((hfam.member 1).band (0 : Fin 1)) from hone _, localPiece]
      have hs : ContDiff ℝ ∞ (discWindow (l 1) η) := contDiff_euclidean.2 fun i => by
        have hp : ∀ i, ContDiff ℝ ∞ fun p : Space => p i := contDiff_euclidean.1 contDiff_id
        fin_cases i
        exacts [contDiff_const.mul (hp 0), contDiff_const.add (contDiff_const.mul (hp 2)),
          (contDiff_const.mul (hp 1)).neg]
      have hT : ∀ p, tangentMap (𝓡 3) I (φ ∘ discWindow (l 1) η) ⟨p, vertical⟩ =
          framed I φ (discWindow (l 1) η p, !₂[0, η, 0]) := fun p => by
        rw [tangentMap_comp_at _ (hφ.2.1.mdifferentiableAt (by simp))
          (hs.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
        refine congrArg (tangentMap (𝓡 3) I φ) (TotalSpace.ext rfl (heq_of_eq ?_))
        show mfderiv (𝓡 3) (𝓡 3) (discWindow (l 1) η) p vertical = _
        rw [mfderiv_eq_fderiv]
        exact hv p
      have hpt : ∀ t, (loopPoint (r 1) (l 1) t, loopVector η (w 1) t) =
          (discWindow (l 1) η !₂[cn t / 2, sn t / 2, 0], (!₂[0, η, 0] : Space)) := fun t => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
          simp [loopPoint, loopVector, discWindow, hr1, hw1] <;> ring
      simp only [hT]
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨!₂[cn t / 2, sn t / 2, 0], ⟨⟨?_, by simp⟩, fun i => ?_⟩, ?_⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination (1 / 4 : ℝ) * Closure.sn_sq_add_cn_sq t
        · have hu := Closure.sn_sq_add_cn_sq t
          fin_cases i <;> simp [abs_div] <;>
            nlinarith [sq_abs (cn t), sq_abs (sn t), abs_nonneg (cn t), abs_nonneg (sn t)]
        · exact congrArg (framed I φ) (hpt t).symm
      · rintro ⟨p, ⟨⟨h01, h2⟩, -⟩, rfl⟩
        obtain ⟨t, hs, hc⟩ := Closure.exists_sn_cn (S := 2 * p 1) (C := 2 * p 0)
          (by linear_combination 4 * h01)
        refine ⟨t, (congrArg (framed I φ) (hpt t)).trans ?_⟩
        have hp : (!₂[cn t / 2, sn t / 2, 0] : Space) = p := by
          ext i; fin_cases i <;> simp [hs, hc, h2]
        rw [hp]
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (o := o) (R := R) (A := A) (hstart.trans _ _ _
    (LineKink.union_isIsotopic (FramedLink.isSmoothFamily_const L₀) hfam hd)),
    SkeinModule.mk_trivialCircleExtension hend]
  rfl

/-- The radius of a meridian shrinking to three tenths. -/
def shrinkRadius (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition s) * (3 / 4) + Real.smoothTransition s * (3 / 10)

/-- **A loop round nothing.** A meridian at a level near which the other framed points of the box
keep off its disc is a trivial circle. -/
theorem HoldsInBox.mk_eq_smul_of_meridianAt (hφ : IsPositiveEmbedding o φ) {τ ε : ℝ}
    (h : HoldsInBox φ C (Q ∪ meridianAt τ) L) (h₀ : HoldsInBox φ C Q L₀) (hε : 0 < ε)
    (hτ : |τ| < 1) (hQ : ∀ q ∈ Q, |q.1 1 - τ| < ε → 49 / 64 < axisRadiusSq q.1) :
    SkeinModule.mk o R A L =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk o R A L₀ := by
  have hr : ∀ s, shrinkRadius s ∈ Icc (3 / 10 : ℝ) (3 / 4) := fun s => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    constructor <;> · unfold shrinkRadius; linarith
  have h0 : shrinkRadius 0 = 3 / 4 := by simp [shrinkRadius, Real.smoothTransition.zero]
  set η := min ε (1 - |τ|)
  have hη : 0 < η := lt_min hε (sub_pos.2 hτ)
  -- a point of the box near the disc is not on the rest of the link
  have hoff : ∀ p : Space, |p 0| < 1 → |p 1 - τ| < η → |p 2| < 1 → axisRadiusSq p ≤ 49 / 64 →
      φ p ∉ L₀.image := by
    rintro p hp0 hp1 hp2 hle ⟨z, hz, e⟩
    have hp : p ∈ modelBox := fun i => by
      fin_cases i
      exacts [hp0, show |p 1| < 1 by
        linarith [abs_sub_abs_le_abs_sub (p 1) τ, min_le_right ε (1 - |τ|)], hp2]
    obtain ⟨v, hv, -⟩ := h₀.mem_of_proj hφ.1.injective hz hp e
    exact (hQ _ hv (hp1.trans_le (min_le_left _ _))).not_ge hle
  have hcircle : ∀ s t, axisRadiusSq (loopPoint (shrinkRadius s) τ t) = shrinkRadius s ^ 2 :=
    fun s t => by
      show (shrinkRadius s * cn t) ^ 2 + (-(shrinkRadius s * sn t)) ^ 2 = _
      linear_combination shrinkRadius s ^ 2 * Closure.sn_sq_add_cn_sq t
  have hcoord : ∀ s t, |loopPoint (shrinkRadius s) τ t 0| < 1 ∧
      |loopPoint (shrinkRadius s) τ t 2| < 1 := fun s t => by
    have e := hcircle s t
    have hsq : shrinkRadius s ^ 2 < 1 := by nlinarith [(hr s).1, (hr s).2]
    rw [axisRadiusSq] at e
    rw [← sq_lt_one_iff_abs_lt_one, ← sq_lt_one_iff_abs_lt_one]
    constructor <;> nlinarith
  refine mk_eq_smul_of_loop hφ (r := shrinkRadius) (l := fun _ => τ) (w := Real.smoothTransition)
    (η := η) ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const |>.add
      (Real.smoothTransition.contDiff.mul contDiff_const)) contDiff_const
    Real.smoothTransition.contDiff (fun s => lt_of_lt_of_le (by norm_num) (hr s).1)
    Real.smoothTransition.zero Real.smoothTransition.one
    (by simp [shrinkRadius, Real.smoothTransition.one]) hη ?_ (fun s t => ?_) fun p h0 h1 h2 => ?_
  · rw [h0, ← meridianAt_eq_range, h.2, show inBox (Q ∪ meridianAt τ) =
      inBox Q ∪ inBox (meridianAt τ) from ext fun q => or_and_right, image_union, ← union_assoc,
      ← h₀.2]
    refine congrArg (fun X => L₀.support ∪ framed I φ '' X)
      (subset_antisymm (fun q hq => hq.1) fun q hq => ⟨hq, ?_⟩)
    rw [meridianAt_eq_range η] at hq
    obtain ⟨t, rfl⟩ := hq
    intro i
    fin_cases i
    exacts [h0 ▸ (hcoord 0 t).1, hτ, h0 ▸ (hcoord 0 t).2]
  · refine hoff _ (hcoord s t).1 ?_ (hcoord s t).2 ?_
    · show |τ - τ| < η
      rwa [sub_self, abs_zero]
    · rw [hcircle]; nlinarith [(hr s).1, (hr s).2]
  · refine hoff p (h0.trans_lt (by norm_num)) h1 (h2.trans_lt (by norm_num)) ?_
    show p 0 ^ 2 + p 2 ^ 2 ≤ _
    nlinarith [sq_abs (p 0), sq_abs (p 2), abs_nonneg (p 0), abs_nonneg (p 2)]

end Canon.Skein.Encircling

end
