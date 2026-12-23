import Canon.Other.Proofs.Lemmas.Analysis.PointMoves
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SubBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.LocalMoves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moving what a link holds in a box

A compactly supported isotopy of space inside the cube moves a link to one that holds the moved
framed points in the box. The cases used are shifts along the axis of the box, cut off by the
distance from the axis: they carry meridians from level to level and fix the strands near the
axis, or carry everything inside a tube.
-/

noncomputable section

open Set Function Bundle Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Encircling

open LineKink (Space framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M}
  {φ : Space → M} {C : Set (TangentBundle I M)} {Q Q₀ Q₁ : Set (Space × Space)}
  {L : FramedLink I M}

/-- An isotopy of space supported in the cube carries a link to one that holds the moved framed
points in the box. -/
theorem HoldsInBox.exists_move (hφ : IsPositiveEmbedding o φ) (h : HoldsInBox φ C Q L)
    {g : ℝ → Space → Space} (hg : ContDiff ℝ ∞ fun p : ℝ × Space => g p.1 p.2) {B : Set Space}
    (hB : IsCompact B) (hsub : B ⊆ modelBox) (hgB : ∀ s q, q ∉ B → g s q = q)
    (hinj : ∀ s, Injective (g s)) (himm : ∀ s q, Injective (fderiv ℝ (g s) q))
    (h0 : ∀ q, g 0 q = q) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ HoldsInBox φ C (chartPush (g 1) Q) L' := by
  obtain ⟨L', hiso, hL'⟩ := FramedLink.exists_isIsotopic_extendById hφ.2.1 hφ.1
    hφ.bijective_mfderiv hg hB hgB h0 hinj himm L
    (K := C) (P := (fun q : Space × Space => (⟨q.1, q.2⟩ : TangentBundle (𝓡 3) Space)) '' inBox Q)
    (fun p hp hm => h.1.notMem_of_mem_left (mem_image_of_mem _ hp) (image_mono hsub hm))
    (by rw [h.2, image_image]; rfl)
  refine ⟨L', hiso, h.1, ?_⟩
  have hmem : ∀ q ∈ chartPush (g 1) Q, q.1 ∈ modelBox := by
    rintro _ ⟨q, hq, rfl⟩
    by_contra hb
    have := hinj 1 (hgB 1 _ fun hm => hb (hsub hm))
    refine hb ?_
    show g 1 q.1 ∈ modelBox
    rw [this]
    exact hq.2
  have hbox : inBox (chartPush (g 1) Q) = chartPush (g 1) Q :=
    subset_antisymm (fun q hq => hq.1) fun q hq => ⟨hq, hmem q hq⟩
  rw [hL', hbox, chartPush, image_image, image_image, image_image]
  refine congrArg (C ∪ ·) (image_congr fun q _ => congrArg (tangentMap (𝓡 3) I φ) ?_)
  exact TotalSpace.ext rfl (heq_of_eq (by rw [tangentMap, mfderiv_eq_fderiv]; rfl))

/-- The squared distance from the axis of the box. -/
def axisRadiusSq (p : Space) : ℝ := p 0 ^ 2 + p 2 ^ 2

/-- A framed point with its level along the axis changed by a function. -/
def levelMove (ψ : ℝ → ℝ) (q : Space × Space) : Space × Space :=
  (!₂[q.1 0, ψ (q.1 1), q.1 2], q.2)

/-- A function that is one for radii squared between `b` and `c` and zero up to `a` and near
one. -/
def tubeCutoff (a b c : ℝ) (p : Space) : ℝ :=
  Real.smoothTransition ((axisRadiusSq p - a) / ((b - a) / 2)) *
    Real.smoothTransition (((c + 2) / 3 - axisRadiusSq p) / ((1 - c) / 3))

/-- The shift along the axis by the displacement of `ψ`, cut off by the tube, at time `s`. -/
def levelShift (a b c : ℝ) (ψ : ℝ → ℝ) (s : ℝ) (p : Space) : Space :=
  !₂[p 0, p 1 + Real.smoothTransition s * tubeCutoff a b c p * (ψ (p 1) - p 1), p 2]

variable {a b c : ℝ} {ψ : ℝ → ℝ}

/-- The cutoff is between zero and one. -/
lemma tubeCutoff_mem (a b c : ℝ) (p : Space) : tubeCutoff a b c p ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The cutoff is smooth. -/
lemma contDiff_tubeCutoff (a b c : ℝ) : ContDiff ℝ ∞ (tubeCutoff a b c) := by
  have hr : ContDiff ℝ ∞ axisRadiusSq :=
    ((contDiff_euclidean.1 contDiff_id 0).pow 2).add ((contDiff_euclidean.1 contDiff_id 2).pow 2)
  exact (Real.smoothTransition.contDiff.comp ((hr.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hr).div_const _))

/-- The shifts form a smooth family. -/
lemma contDiff_levelShift (a b c : ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ fun x : ℝ × Space => levelShift a b c ψ x.1 x.2 := by
  have hp : ∀ i, ContDiff ℝ ∞ fun x : ℝ × Space => x.2 i := contDiff_euclidean.1 contDiff_snd
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [hp 0, (hp 1).add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((contDiff_tubeCutoff a b c).comp contDiff_snd)).mul ((hψ.comp (hp 1)).sub (hp 1))), hp 2]

/-- A smooth function moved part of the way towards one with positive derivative has positive
derivative. -/
lemma hasDerivAt_blend_pos (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ t, 0 < deriv ψ t) {k : ℝ}
    (hk : k ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => t + k * (ψ t - t)) d t := by
  refine ⟨1 + k * (deriv ψ t - 1), ?_, (hasDerivAt_id t).add
    ((((hψ.differentiable (by simp)) t).hasDerivAt.sub (hasDerivAt_id t)).const_mul k)⟩
  rcases hk.1.eq_or_lt with rfl | hk0
  · norm_num
  · nlinarith [hψ' t, hk.2]

/-- The shifts are injective. -/
lemma injective_levelShift (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ t, 0 < deriv ψ t) (s : ℝ) :
    Injective (levelShift a b c ψ s) := fun p q h => by
  have h0 : p 0 = q 0 := by simpa [levelShift] using congrArg (fun v : Space => v 0) h
  have h2 : p 2 = q 2 := by simpa [levelShift] using congrArg (fun v : Space => v 2) h
  have hc : tubeCutoff a b c q = tubeCutoff a b c p := by simp [tubeCutoff, axisRadiusSq, h0, h2]
  have hk : Real.smoothTransition s * tubeCutoff a b c p ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (tubeCutoff_mem a b c p).1,
      mul_le_one₀ (Real.smoothTransition.le_one _) (tubeCutoff_mem a b c p).1
        (tubeCutoff_mem a b c p).2⟩
  have hmono : StrictMono fun t => t + Real.smoothTransition s * tubeCutoff a b c p * (ψ t - t) :=
    strictMono_of_deriv_pos fun t => by
      obtain ⟨d, hd, hd'⟩ := hasDerivAt_blend_pos hψ hψ' hk t
      exact hd'.deriv.symm ▸ hd
  have h1 : p 1 = q 1 := hmono.injective <| by
    simpa [levelShift, hc] using congrArg (fun v : Space => v 1) h
  ext i
  fin_cases i <;> assumption

/-- The shifts are immersions. -/
lemma injective_fderiv_levelShift (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ t, 0 < deriv ψ t) (s : ℝ)
    (p : Space) : Injective (fderiv ℝ (levelShift a b c ψ s) p) := by
  have hd : HasFDerivAt (levelShift a b c ψ s) (fderiv ℝ (levelShift a b c ψ s) p) p :=
    (((contDiff_levelShift a b c hψ).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) p).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hline : HasDerivAt (fun h : ℝ => levelShift a b c ψ s (p + h • v)) 0 0 := by
    have := hd.comp_hasDerivAt_of_eq (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
      (by simp)
    simpa [hv, comp_def] using this
  have hcoord : ∀ i : Fin 3, HasDerivAt (fun h : ℝ => p i + h * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  have hev : ∀ i : Fin 3, HasDerivAt (fun h : ℝ => levelShift a b c ψ s (p + h • v) i) 0 0 :=
    fun i => by simpa [comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 hline
  have h0 : v 0 = 0 := (hcoord 0).unique (by simpa [levelShift] using hev 0)
  have h2 : v 2 = 0 := (hcoord 2).unique (by simpa [levelShift] using hev 2)
  obtain ⟨d, hd0, hd'⟩ := hasDerivAt_blend_pos hψ hψ'
    (k := Real.smoothTransition s * tubeCutoff a b c p)
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (tubeCutoff_mem a b c p).1,
      mul_le_one₀ (Real.smoothTransition.le_one _) (tubeCutoff_mem a b c p).1
        (tubeCutoff_mem a b c p).2⟩ (p 1)
  have h1 : d * v 1 = 0 := by
    refine (hd'.comp_of_eq (0 : ℝ) (hcoord 1) (by simp)).unique ?_
    simpa [levelShift, tubeCutoff, axisRadiusSq, h0, h2, comp_def] using hev 1
  ext i
  fin_cases i
  exacts [h0, (mul_eq_zero.1 h1).resolve_left hd0.ne', h2]

/-- The shifts fix what lies off a compact subset of the cube. -/
lemma levelShift_eq_self (hc : c < 1) (hout : ∀ t, 3 / 4 ≤ |t| → ψ t = t) (s : ℝ) {p : Space}
    (hp : ¬∀ i, |p i| ≤ max (3 / 4) (((c + 2) / 3 + 1) / 2)) : levelShift a b c ψ s p = p := by
  obtain ⟨i, hi⟩ := not_forall.1 hp
  have hi' := max_lt_iff.1 (not_le.1 hi)
  have hzero : Real.smoothTransition s * tubeCutoff a b c p * (ψ (p 1) - p 1) = 0 := by
    rcases eq_or_ne i 1 with rfl | hne
    · rw [hout _ hi'.1.le, sub_self, mul_zero]
    · have hu : (c + 2) / 3 ≤ axisRadiusSq p := by
        have hsq : p i ^ 2 ≤ axisRadiusSq p := by
          fin_cases i
          exacts [le_add_of_nonneg_right (sq_nonneg _), absurd rfl hne,
            le_add_of_nonneg_left (sq_nonneg _)]
        nlinarith [sq_abs (p i), sq_nonneg ((c + 2) / 3 - 1), sq_nonneg (|p i|), hi'.2, hi'.1]
      rw [tubeCutoff, Real.smoothTransition.zero_of_nonpos (x := ((c + 2) / 3 - _) / _)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, mul_zero,
        zero_mul]
  ext j
  fin_cases j <;> simp [levelShift, hzero]

/-- A map of space that agrees near a framed point with the shift of all levels pushes it to the
moved one, if its vector is level. -/
lemma push_eq_levelMove {g : Space → Space} {q : Space × Space} (hψ : ContDiff ℝ ∞ ψ)
    (hg : g =ᶠ[𝓝 q.1] fun p => !₂[p 0, ψ (p 1), p 2]) (hq : q.2 1 = 0) :
    (g q.1, fderiv ℝ g q.1 q.2) = levelMove ψ q := by
  refine Prod.ext hg.self_of_nhds ?_
  have hS : ContDiff ℝ ∞ fun p : Space => !₂[p 0, ψ (p 1), p 2] := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiff_euclidean.1 contDiff_id 0, hψ.comp (contDiff_euclidean.1 contDiff_id 1),
      contDiff_euclidean.1 contDiff_id 2]
  show fderiv ℝ g q.1 q.2 = q.2
  rw [hg.fderiv_eq]
  have hd : HasDerivAt (fun h : ℝ => (!₂[(q.1 + h • q.2) 0, ψ ((q.1 + h • q.2) 1),
      (q.1 + h • q.2) 2] : Space)) q.2 0 := by
    have e : (fun h : ℝ => (!₂[(q.1 + h • q.2) 0, ψ ((q.1 + h • q.2) 1), (q.1 + h • q.2) 2] :
        Space)) = fun h => (!₂[q.1 0, ψ (q.1 1), q.1 2] : Space) + h • q.2 := by
      funext h; ext i; fin_cases i <;> simp [hq]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q.2).const_add
      (!₂[q.1 0, ψ (q.1 1), q.1 2] : Space)
  have hl := ((hS.differentiable (by simp)) q.1).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const q.2).const_add q.1) (by simp)
  rw [one_smul] at hl
  exact hl.unique hd

/-- **Level shift.** Framed points in a tube round the axis, with level vectors, slide along the
axis by any diffeomorphism of the levels fixed near the faces, keeping their vectors; what is
nearer to the axis stays. -/
theorem HoldsInBox.exists_moveLevels (hφ : IsPositiveEmbedding o φ)
    (h : HoldsInBox φ C (Q₀ ∪ Q₁) L) (hab : a < b) (hc : c < 1)
    (h₀ : ∀ q ∈ Q₀, axisRadiusSq q.1 ≤ a)
    (h₁ : ∀ q ∈ Q₁, b ≤ axisRadiusSq q.1 ∧ axisRadiusSq q.1 ≤ c ∧ q.2 1 = 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ t, 0 < deriv ψ t) (hout : ∀ t, 3 / 4 ≤ |t| → ψ t = t) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ HoldsInBox φ C (Q₀ ∪ levelMove ψ '' Q₁) L' := by
  set r : ℝ := max (3 / 4) (((c + 2) / 3 + 1) / 2) with hr
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  have hB : IsCompact {p : Space | ∀ i, |p i| ≤ r} := isCompact_closedCube r
  obtain ⟨L', hiso, hL'⟩ := h.exists_move hφ (g := levelShift a b c ψ)
      (contDiff_levelShift a b c hψ)
    hB (fun p hp i => (hp i).trans_lt hr1) (fun s q hq => levelShift_eq_self hc hout s hq)
    (injective_levelShift hψ hψ') (injective_fderiv_levelShift hψ hψ')
    (fun q => by ext i; fin_cases i <;> simp [levelShift, Real.smoothTransition.zero])
  have hfix : ∀ q ∈ Q₀, (levelShift a b c ψ 1 q.1, fderiv ℝ (levelShift a b c ψ 1) q.1 q.2) = q :=
      by
    intro q hq
    have hu := h₀ q hq
    have hcut : ∀ p, axisRadiusSq p ≤ a → tubeCutoff a b c p = 0 := fun p hp => by
      rw [tubeCutoff, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
    have hd : HasFDerivAt (tubeCutoff a b c) (0 : Space →L[ℝ] ℝ) q.1 := by
      have hmin : IsLocalMin (tubeCutoff a b c) q.1 := Eventually.of_forall fun p => by
        rw [hcut _ hu]; exact (tubeCutoff_mem a b c p).1
      have := hmin.fderiv_eq_zero
      exact this ▸ (((contDiff_tubeCutoff a b c).differentiable (by simp)) q.1).hasFDerivAt
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp [levelShift, hcut _ hu]
    · have h1 := ((hd.const_mul (Real.smoothTransition 1)).mul
        (((hψ.differentiable (by simp)) (q.1 1)).hasFDerivAt.comp q.1
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt |>.sub
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt))
      have hg : HasFDerivAt (levelShift a b c ψ 1) (ContinuousLinearMap.id ℝ Space) q.1 := by
        rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
        intro i
        rw [hasFDerivWithinAt_univ]
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
        · simpa [levelShift, hcut _ hu, comp_def] using
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.fun_add h1
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      rw [hg.fderiv]
      rfl
  have hmove : ∀ q ∈ Q₁, (levelShift a b c ψ 1 q.1,
      fderiv ℝ (levelShift a b c ψ 1) q.1 q.2) = levelMove ψ q := by
    intro q hq
    obtain ⟨hb, hc', hv⟩ := h₁ q hq
    refine push_eq_levelMove hψ ?_ hv
    have hcont : ContinuousAt axisRadiusSq q.1 := by
      unfold axisRadiusSq; fun_prop
    filter_upwards [hcont.eventually (Ioo_mem_nhds
      (show (a + b) / 2 < axisRadiusSq q.1 by linarith)
      (show axisRadiusSq q.1 < (2 * c + 1) / 3 by linarith))] with p hp
    have hone : tubeCutoff a b c p = 1 := by
      rw [tubeCutoff, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
        one_mul]
      · rw [one_le_div (by linarith)]; linarith [hp.2]
      · rw [one_le_div (by linarith)]; linarith [hp.1]
    simp only [levelShift, hone, Real.smoothTransition.one, one_mul, add_sub_cancel]
  refine ⟨L', hiso, hL'.congr ?_⟩
  ext q
  constructor
  · rintro ⟨⟨p, ⟨hp | hp, hb⟩, rfl⟩, hbox⟩
    · exact ⟨.inl (by simpa only [hfix p hp] using hp), hbox⟩
    · exact ⟨.inr ⟨p, hp, (hmove p hp).symm⟩, hbox⟩
  · have hin : ∀ p : Space, levelShift a b c ψ 1 p ∈ modelBox → p ∈ modelBox := fun p hp => by
      by_contra hn
      rw [levelShift_eq_self hc hout 1 fun hle => hn fun i => (hle i).trans_lt hr1] at hp
      exact hn hp
    rintro ⟨hq | ⟨p, hp, rfl⟩, hbox⟩
    · exact ⟨⟨q, ⟨.inl hq, hbox⟩, hfix q hq⟩, hbox⟩
    · refine ⟨⟨p, ⟨.inr hp, hin _ ?_⟩, hmove p hp⟩, hbox⟩
      rw [show levelShift a b c ψ 1 p.1 = _ from congrArg Prod.fst (hmove p hp)]
      exact hbox

/-- The meridian of radius three quarters at a level, framed outwards. -/
def meridianAt (τ : ℝ) : Set (Space × Space) :=
  range fun t => (!₂[3 / 4 * Real.cos t, τ, -(3 / 4 * Real.sin t)], circlePt 1 t)

/-- The meridian at level zero is the round one. -/
lemma meridianAt_zero : meridianAt 0 = meridianSet (3 / 4) := rfl

/-- The meridians lie at squared radius `9 / 16`, with level vectors. -/
lemma axisRadiusSq_of_mem_meridianAt {τ : ℝ} {q : Space × Space} (hq : q ∈ meridianAt τ) :
    axisRadiusSq q.1 = 9 / 16 ∧ q.1 1 = τ ∧ q.2 1 = 0 := by
  obtain ⟨t, rfl⟩ := hq
  refine ⟨?_, rfl, rfl⟩
  show (3 / 4 * Real.cos t) ^ 2 + (-(3 / 4 * Real.sin t)) ^ 2 = _
  linear_combination (9 / 16 : ℝ) * Real.sin_sq_add_cos_sq t

/-- A change of levels carries meridians to meridians. -/
lemma levelMove_image_meridianAt (ψ : ℝ → ℝ) (τ : ℝ) :
    levelMove ψ '' meridianAt τ = meridianAt (ψ τ) := by
  rw [meridianAt, meridianAt, ← range_comp]
  exact congrArg range (funext fun t => rfl)

/-- Loops round what lies within radius five eighths slide from any levels to any others, as many,
by an isotopy. -/
theorem HoldsInBox.exists_meridiansAt (hφ : IsPositiveEmbedding o φ) {T T' : Finset ℝ}
    (h : HoldsInBox φ C (Q₀ ∪ ⋃ τ ∈ T, meridianAt τ) L)
    (h₀ : ∀ q ∈ Q₀, axisRadiusSq q.1 ≤ 25 / 64) (hcard : T'.card = T.card)
    (hT : ∀ τ ∈ T, |τ| < 3 / 4) (hT' : ∀ τ ∈ T', |τ| < 3 / 4) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧
      HoldsInBox φ C (Q₀ ∪ ⋃ τ ∈ T', meridianAt τ) L' := by
  obtain ⟨ψ, hψ, hψ', hout, himg⟩ := exists_move_finset _ (p := -(3 / 4)) (q := 3 / 4) rfl hcard
    (fun τ hτ => abs_lt.1 (hT τ hτ)) fun τ hτ => abs_lt.1 (hT' τ hτ)
  obtain ⟨L', hiso, hL'⟩ := h.exists_moveLevels hφ (a := 25 / 64) (b := 1 / 2) (c := 9 / 16)
    (by norm_num) (by norm_num) h₀ (fun q hq => by
      simp only [mem_iUnion, exists_prop] at hq
      obtain ⟨τ, -, hq⟩ := hq
      obtain ⟨e, -, hv⟩ := axisRadiusSq_of_mem_meridianAt hq
      exact ⟨by linarith, e.le, hv⟩)
    hψ hψ' fun t ht => hout t fun hm => ht.not_gt (abs_lt.2 hm)
  refine ⟨L', hiso, ?_⟩
  convert hL' using 2
  rw [← himg, Finset.set_biUnion_finset_image, image_iUnion₂]
  simp only [levelMove_image_meridianAt]

/-- Level framed points inside a tube round the axis slide along it by any diffeomorphism of the
levels fixed near the faces. -/
theorem HoldsInBox.exists_moveLevels_all (hφ : IsPositiveEmbedding o φ) (h : HoldsInBox φ C Q L)
    (hc : c < 1) (hQ : ∀ q ∈ Q, axisRadiusSq q.1 ≤ c ∧ q.2 1 = 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ t, 0 < deriv ψ t) (hout : ∀ t, 3 / 4 ≤ |t| → ψ t = t) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ HoldsInBox φ C (levelMove ψ '' Q) L' := by
  obtain ⟨L', hiso, hL'⟩ := (h.congr (congrArg inBox (empty_union Q).symm)).exists_moveLevels hφ
    (a := -1) (b := 0) (by norm_num) hc (fun q hq => hq.elim)
    (fun q hq => ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), hQ q hq⟩) hψ hψ' hout
  exact ⟨L', hiso, hL'.congr (congrArg inBox (empty_union _))⟩

end Canon.Skein.Encircling

end
