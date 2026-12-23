import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipChart
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# A loop over a tip

A loop at the height `1 / 2` over the middle of a tip is lowered to the height zero, apart from a
bump at the crossing, without meeting the link.

## Main results

* `Canon.Skein.ShellTip.exists_crossing_link`
-/

noncomputable section

open Real Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.ShellTip

open LineKink (Space framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Torus × openUnitInterval → M}

variable (I) in
/-- A point at a level of a shell, framed vertically. -/
def flatPoint (ι : Torus × openUnitInterval → M) (x : ℝ × ℝ) (z : ℝ) : TangentBundle I M :=
  shellFramed I ι (!₂[x.1, x.2, z], vertical)

variable (I) in
/-- The loop of slope `u` through `c` at the heights `ℓ`. -/
def loopAt (ι : Torus × openUnitInterval → M) (u : ℤ × ℤ) (c : ℝ × ℝ) (ℓ : ℝ → ℝ) (t : ℝ) :
    TangentBundle I M :=
  flatPoint I ι (c + t • dir u) (ℓ t)

lemma shellFramed_shellLine (u : ℤ × ℤ) (c : ℝ × ℝ) :
    (fun t => shellFramed I ι (shellLine u c t)) = loopAt I ι u c fun _ => 1 / 2 := by
  funext t
  simp [loopAt, flatPoint, shellLine, dir]

/-- The tip along the step `v` in the coordinates of the crossing in its middle. -/
lemma stdTip_fst (p v : ℝ × ℝ) (u : ℤ × ℤ) (t : ℝ) :
    (stdTip p v t).1 = !₂[(gridPoint (p + (1 / 2 : ℝ) • v) u v (0, progress t - 1 / 2)).1,
      (gridPoint (p + (1 / 2 : ℝ) • v) u v (0, progress t - 1 / 2)).2, legHeight t] := by
  ext k
  fin_cases k <;> simp [stdTip, straightTip, tipArc, gridPoint] <;> ring

lemma gridPoint_zero (c : ℝ × ℝ) (u : ℤ × ℤ) (v : ℝ × ℝ) (t : ℝ) :
    gridPoint c u v (t, 0) = c + t • dir u := by
  simp [gridPoint]

/-- A loop over the middle of a tip meets it only where both are at the crossing at the same
height. -/
lemma eq_zero_of_loop_meets_tip {u : ℤ × ℤ} {v : ℝ × ℝ} (h : IsCross u v) {p : ℝ × ℝ} {X z t : ℝ}
    (hz : 0 ≤ z) (e : shellPoint !₂[(p + (1 / 2 : ℝ) • v + X • dir u).1,
      (p + (1 / 2 : ℝ) • v + X • dir u).2, z] = shellPoint (stdTip p v t).1) :
    z = 0 ∧ ∃ k : ℤ, X = k := by
  rw [stdTip_fst p v u t, ← gridPoint_zero] at e
  have hlev : z = legHeight t := by simpa using (shellPoint_eq_iff.1 e).2
  refine ⟨le_antisymm (hlev ▸ legHeight_nonpos t) hz, ?_⟩
  have ht : |progress t - 1 / 2| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [progress_nonneg t, progress_le_one t]
  obtain ⟨-, ⟨k, hk⟩, -⟩ := h.of_shellPoint_eq
    (show |(0 : ℝ) - (progress t - 1 / 2)| < 1 by rwa [zero_sub, abs_neg]) e
  exact ⟨k, by simpa using hk⟩

variable [IsManifold I ∞ M]
  (hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ ι) (hi : Function.Injective ι)
  (hd : ∀ q, Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ι q))
include hs hi hd

/-- A loop at periodic heights is a framed curve. -/
lemma isFramedLinkBand_loopAt {u : ℤ × ℤ}
    (hu : IsCoprime u.1 u.2) (c : ℝ × ℝ) {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ ∞ ℓ)
    (hper : ∀ t, ℓ (t + 1) = ℓ t) :
    IsFramedLinkBand fun _ : Fin 1 => loopAt I ι u c ℓ := by
  have hφ : ContMDiff (𝓡 3) I ∞ (ι ∘ shellPoint) := hs.comp contMDiff_shellPoint
  have himm : ∀ p, Function.Injective (mfderiv (𝓡 3) I (ι ∘ shellPoint) p) := fun p => by
    rw [mfderiv_comp p (hs.mdifferentiableAt (by simp))
      (contMDiff_shellPoint.mdifferentiableAt (by simp))]
    exact (hd _).comp (injective_mfderiv_shellPoint p)
  have hγ : ContDiff ℝ ∞ fun t : ℝ =>
      (!₂[(c + t • dir u).1, (c + t • dir u).2, ℓ t] : Space) :=
    contDiff_point (contDiff_const.add (contDiff_id.smul contDiff_const)).fst
      (contDiff_const.add (contDiff_id.smul contDiff_const)).snd hℓ
  refine ⟨fun _ => (LineKink.contMDiff_framed hφ).comp
      (hγ.prodMk contDiff_const).contMDiff, fun _ t => ?_, fun i j s t e => ?_, fun _ t => ?_⟩
  · refine shellFramed_congr hs (shellPoint_eq_iff.2 ⟨⟨⟨u.1, ?_⟩, u.2, ?_⟩, ?_⟩) <;>
      simp [dir, hper] <;> ring
  · refine ⟨Subsingleton.elim _ _, ?_⟩
    obtain ⟨⟨⟨m, hm⟩, n, hn⟩, -⟩ := shellPoint_eq_iff.1 (hi e)
    simp [dir] at hm hn
    obtain ⟨a, b, hab⟩ := hu
    refine ⟨-(a * m + b * n), ?_⟩
    have hab' : (a : ℝ) * u.1 + b * u.2 = 1 := by exact_mod_cast hab
    push_cast
    linear_combination -(a : ℝ) * hm - (b : ℝ) * hn + (s - t) * hab'
  · have hd' : HasDerivAt (fun t : ℝ => (!₂[(c + t • dir u).1, (c + t • dir u).2, ℓ t] : Space))
        !₂[(u.1 : ℝ), u.2, deriv ℓ t] t := by
      have := hasDerivAt_point (((hasDerivAt_id t).mul_const (u.1 : ℝ)).const_add c.1)
        (((hasDerivAt_id t).mul_const (u.2 : ℝ)).const_add c.2)
        (hℓ.differentiable (by simp) t).hasDerivAt
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp [dir]
    refine LineKink.linearIndependent_framed hφ himm hd' ?_
    rw [LinearIndependent.pair_iff]
    intro x y e
    have e0 : x * (u.1 : ℝ) = 0 := by simpa [vertical] using congrArg (fun w : Space => w 0) e
    have e1 : x * (u.2 : ℝ) = 0 := by simpa [vertical] using congrArg (fun w : Space => w 1) e
    have e2 : x * deriv ℓ t + y = 0 := by
      simpa [vertical] using congrArg (fun w : Space => w 2) e
    have hx : x = 0 := by
      obtain ⟨a, b, hab⟩ := hu
      have hab' : (a : ℝ) * u.1 + b * u.2 = 1 := by exact_mod_cast hab
      linear_combination (a : ℝ) * e0 + (b : ℝ) * e1 - x * hab'
    exact ⟨hx, by simpa [hx] using e2⟩

/-- **Lowering a loop.** A loop at the height `1 / 2` across the middle of a tip may be lowered to
the height zero apart from a bump over the crossing. -/
theorem exists_crossing_link [T2Space M] {C : Set (TangentBundle I M)} {u : ℤ × ℤ} {p v : ℝ × ℝ}
    (h : IsCross u v) {L : FramedLink I M}
    (hL : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p v t)) L) :
    ∃ Lf Lx : FramedLink I M,
      Lf.support = L.support ∪
        range (fun t => shellFramed I ι (shellLine u (p + (1 / 2 : ℝ) • v) t)) ∧
      Lx.support = L.support ∪ range (loopAt I ι u (p + (1 / 2 : ℝ) • v) loopBump) ∧
      Lf.IsIsotopic Lx := by
  set c := p + (1 / 2 : ℝ) • v
  set ℓ : ℝ → ℝ → ℝ := fun s t =>
    (1 - smoothTransition s) / 2 + smoothTransition s * loopBump t with hℓdef
  have hℓ2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ℓ q.1 q.2 :=
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).div_const 2).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_loopBump.comp contDiff_snd))
  have hband : ∀ s, IsFramedLinkBand fun _ : Fin 1 => loopAt I ι u c (ℓ s) := fun s =>
    isFramedLinkBand_loopAt hs hi hd h.coprime c
      (hℓ2.comp (contDiff_const.prodMk contDiff_id)) fun t => by
        simp only [ℓ]; rw [show loopBump (t + 1) = loopBump t by
          simpa using loopBump_add_int t 1]
  have hΦ : FramedLink.IsSmoothFamily fun (_ : Fin 1) (q : ℝ × ℝ) =>
      loopAt I ι u c (ℓ q.1) q.2 :=
    ⟨fun _ => (LineKink.contMDiff_framed (hs.comp contMDiff_shellPoint)).comp
      ((contDiff_point (contDiff_const.add (contDiff_snd.smul contDiff_const)).fst
        (contDiff_const.add (contDiff_snd.smul contDiff_const)).snd hℓ2).prodMk
          contDiff_const).contMDiff, hband⟩
  have hdisj : ∀ s, Disjoint ((FramedLink.isSmoothFamily_const L).member s).image
      (hΦ.member s).image := fun s => by
    refine disjoint_left.2 ?_
    rintro x ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    obtain ⟨i, t, rfl⟩ : ∃ i t, L.band i t = z := by
      simpa [FramedLink.support, FramedLink.IsSmoothFamily.member] using hz
    obtain ⟨X, rfl⟩ : ∃ X, loopAt I ι u c (ℓ s) X = w := by
      simpa [FramedLink.support, FramedLink.IsSmoothFamily.member] using hw
    have h0 : 0 ≤ ℓ s X ∧ ℓ s X ≤ 1 := by
      have := smoothTransition.nonneg s
      have := smoothTransition.le_one s
      obtain ⟨b0, b1⟩ := loopBump_mem X
      constructor <;> simp only [ℓ] <;> nlinarith
    rcases hL.2.subset (mem_iUnion.2 ⟨i, t, rfl⟩) with hC | ⟨σ, hσ, e'⟩
    · refine hL.1.notMem_of_mem_left (mem_image_of_mem _ hC) (e ▸ ?_)
      show ι (shellPoint _) ∈ _
      rw [mem_cap_iff hi (by simp [abs_le]; constructor <;> linarith)]
      simp
      linarith
    · rw [← e'] at e
      obtain ⟨hz0, k, rfl⟩ := eq_zero_of_loop_meets_tip h h0.1 (hi e)
      have hb : loopBump k = loopBump 0 := by simpa using loopBump_add_int 0 k
      have hb0 := loopBump_zero_pos
      simp only [ℓ, hb] at hz0
      rcases (smoothTransition.nonneg s).eq_or_lt with h1 | h1
      · rw [← h1] at hz0; norm_num at hz0
      · nlinarith [smoothTransition.le_one s]
  have hfam := (FramedLink.isSmoothFamily_const L).append hΦ hdisj
  have hsup : ∀ s, (hfam.member s).support = L.support ∪ range (loopAt I ι u c (ℓ s)) := fun s => by
    rw [show (hfam.member s).support = (((FramedLink.isSmoothFamily_const L).member s).union
      (hΦ.member s) (hdisj s)).support from ?_, FramedLink.support_union]
    · refine congrArg₂ (· ∪ ·) rfl ?_
      show (⋃ _ : Fin 1, range (loopAt I ι u c (ℓ s))) = _
      exact iUnion_const _
    · refine iUnion_congr fun i => congrArg range ?_
      funext t
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [FramedLink.IsSmoothFamily.member, FramedLink.union]
      · simp [FramedLink.IsSmoothFamily.member, FramedLink.union]
  refine ⟨hfam.member 0, hfam.member 1, ?_, ?_, hfam.isIsotopic⟩
  · rw [hsup, shellFramed_shellLine]
    simp [ℓ]
  · rw [hsup]
    simp [ℓ]

end Canon.Skein.ShellTip
