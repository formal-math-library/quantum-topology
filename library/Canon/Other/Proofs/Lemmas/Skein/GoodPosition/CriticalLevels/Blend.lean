import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Profile

/-!
# Blends in windows

In a window the coordinates of a strand are blended by a bump into those of another curve. If all
blends by fractions of the bump stay disjoint and transversally framed, this keeps the lines.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The curve `f` blended into `g` by a fraction of the bump of radius `r`. -/
def blendCurve {E : Type*} [AddCommGroup E] [Module ℝ E] (r l : ℝ) (f g : ℝ → E) (u : ℝ) : E :=
  f u + (l * centreBump r u) • (g u - f u)

/-- Near the centre the blend is the second curve. -/
lemma eventually_blendCurve_one {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℝ} (hr : 0 < r)
    (f g : ℝ → E) {u : ℝ} (hu : |u| < r / 2) : blendCurve r 1 f g =ᶠ[𝓝 u] g := by
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with x hx
  simp [blendCurve, centreBump_one hr hx.le]

/-- Where the bump vanishes the blend is the first curve. -/
lemma blendCurve_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] {r l : ℝ} (hr : 0 < r)
    (f g : ℝ → E) {u : ℝ} (hu : r ≤ |u|) : blendCurve r l f g u = f u := by
  simp [blendCurve, centreBump_zero hr hu]

/-- A mixture with a full blend is a partial blend. -/
lemma mix_blendCurve {E : Type*} [AddCommGroup E] [Module ℝ E] (r l : ℝ) (f g : ℝ → E) (u : ℝ) :
    (1 - l) • f u + l • blendCurve r 1 f g u = blendCurve r l f g u := by
  simp only [blendCurve, one_mul]
  module

/-- Blends of curves in the closed ball stay there. -/
lemma dist_blendCurve_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r l R : ℝ} {q : E}
    (hl : l ∈ Icc (0 : ℝ) 1) {f g : ℝ → E} {u : ℝ} (hf : dist (f u) q ≤ R) (hg : dist (g u) q ≤ R) :
    dist (blendCurve r l f g u) q ≤ R :=
  (convex_closedBall q R).add_smul_sub_mem (x := f u) (y := g u) hf hg
    ⟨mul_nonneg hl.1 (centreBump_mem r u).1, mul_le_one₀ hl.2 (centreBump_mem r u).1
      (centreBump_mem r u).2⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ : Strands F n m}

/-- The coordinates in a window of a tangle are smooth. -/
lemma IsWindowAt.contDiffAt_windowCurve {b : LevelBand F} {k₀ : Fin n ⊕ Fin m} {s₀ η R : ℝ}
    {q : ℝ × ℂ} (W : IsWindowAt b γ k₀ s₀ η q R) (hT : IsTangle γ) {u : ℝ}
    (hu : u ∈ Ioo (-η) η) : ContDiffAt ℝ ∞ (windowCurve b γ k₀ s₀) u := by
  obtain ⟨hi, hr⟩ := W.mem u (Ioo_subset_Icc_self hu)
  exact (hT.contDiffAt_coords (innerTimes_subset_times _ hi) hr).comp (f := fun x => s₀ + x) u
    (contDiffAt_const.add contDiffAt_id)

variable {ι : Type*} [Finite ι] [DecidableEq ι] {B : ι → LevelBand F} {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (B e).range)} {v : StatedTangle F → V} {e : ι} {y y' : ℝ}
  {σ : Fin m × Bool → ℤˣ} {k₀ : Fin n ⊕ Fin m} {s₀ η R r : ℝ} {q : ℝ × ℂ}
  {g : ℝ → (ℝ × ℂ) × (ℝ × ℂ)}

/-- **Blends keep the lines**: the strands blended into `g` by the bump of radius `r`. -/
theorem exists_keepsLines_blend (hP : IsStepInvariant B v) (hT : IsTangle γ)
    (hA : IsAdmissible B (lineLevels e y) γ) (hA' : IsAdmissible B (lineLevels e y') γ)
    (W : IsWindowAt (B e) γ k₀ s₀ η q R) (hy : y < q.1 - R) (hy' : q.1 + R < y')
    (hz : (k₀, s₀) ∈ critTimes (B e) y y' γ) (hr : 0 < r) (hrη : r < η)
    (hg : ∀ u ∈ Ioo (-η) η, ContDiffAt ℝ ∞ g u)
    (hold : ∀ u, |u| < r → dist (windowCurve (B e) γ k₀ s₀ u).1 q ≤ R)
    (hnew : ∀ u, |u| < r → dist (g u).1 q ≤ R)
    (hvalid : ∀ l ∈ Icc (0 : ℝ) 1,
      InjOn (fun u => (blendCurve r l (windowCurve (B e) γ k₀ s₀) g u).1) (Ioo (-η) η) ∧
      ∀ u ∈ Ioo (-η) η, LinearIndependent ℝ
        ![deriv (fun x => (blendCurve r l (windowCurve (B e) γ k₀ s₀) g x).1) u,
          (blendCurve r l (windowCurve (B e) γ k₀ s₀) g u).2])
    (hzero : ∀ u ∈ Ioo (-η) η, u ≠ 0 → deriv (fun x => (windowCurve (B e) γ k₀ s₀ x).1.1) u ≠ 0)
    (hzero' : ∀ u ∈ Ioo (-η) η, u ≠ 0 →
      deriv (fun x => (blendCurve r 1 (windowCurve (B e) γ k₀ s₀) g x).1.1) u ≠ 0)
    (hg0 : deriv (fun x => (g x).1.1) 0 = 0) (hg2 : deriv (deriv fun x => (g x).1.1) 0 ≠ 0) :
    ∃ δ, KeepsLines hb v e y y' σ hT δ ∧ IsWindowAt (B e) δ k₀ s₀ η q R ∧
      EqOn (windowCurve (B e) δ k₀ s₀) (blendCurve r 1 (windowCurve (B e) γ k₀ s₀) g)
        (Ioo (-η) η) ∧
      ∀ k, ∀ s ∈ times k, ¬InWindow k₀ s₀ η k s → δ k s = γ k s := by
  set f₀ := windowCurve (B e) γ k₀ s₀
  have hsm : ∀ l, ∀ u ∈ Ioo (-η) η, ContDiffAt ℝ ∞ (blendCurve r l f₀ g) u := fun l u hu =>
    (W.contDiffAt_windowCurve hT hu).add
      ((contDiffAt_const.mul (contDiff_centreBump r).contDiffAt).smul
        ((hg u hu).sub (W.contDiffAt_windowCurve hT hu)))
  have hdata : ∀ l ∈ Icc (0 : ℝ) 1, IsWindowData (B e) γ k₀ s₀ η r q R
      fun u => (1 - l) • f₀ u + l • blendCurve r 1 f₀ g u := fun l hl => by
    rw [funext (mix_blendCurve r l f₀ g)]
    exact ⟨hrη, hsm l, fun u _ h => blendCurve_of_le hr f₀ g h, hold, fun u hu =>
      dist_blendCurve_le (f := fun u => (f₀ u).1) (g := fun u => (g u).1) hl (hold u hu)
        (hnew u hu), (hvalid l hl).1, (hvalid l hl).2⟩
  have hev : (fun x => (blendCurve r 1 f₀ g x).1.1) =ᶠ[𝓝 0] fun x => (g x).1.1 :=
    (eventually_blendCurve_one hr f₀ g (by simpa using half_pos hr)).mono fun x hx =>
      congrArg (fun p => p.1.1) hx
  obtain ⟨H, hK⟩ := keepsLines_windowStrands (hb := hb) (σ := σ) hP hT hA hA' W hy hy' hdata hz
    hzero hzero' (hev.deriv_eq.trans hg0) fun _ => by rwa [hev.deriv.deriv_eq]
  exact ⟨_, hK, H.isWindowAt W hT, fun u hu => H.coords_eq W hT hu,
    fun k s hs h => H.eq_self W hT hs h⟩

omit [Finite ι] [DecidableEq ι] in
/-- Moves in a window keep the levels at the other critical times. -/
lemma strandLevel_eq_of_window (hT : IsTangle γ) {δ : Strands F n m}
    (hδ : ∀ k, ∀ s ∈ times k, ¬InWindow k₀ s₀ η k s → δ k s = γ k s) (hs₀ : s₀ ∈ Ico (0 : ℝ) 1)
    (hzero : ∀ u ∈ Ioo (-η) η, u ≠ 0 → deriv (fun x => (windowCurve (B e) γ k₀ s₀ x).1.1) u ≠ 0)
    {z : (Fin n ⊕ Fin m) × ℝ} (hz : z ∈ critTimes (B e) y y' γ) (hne : z ≠ (k₀, s₀)) :
    strandLevel (B e) (δ z.1) z.2 = strandLevel (B e) (γ z.1) z.2 := by
  rw [strandLevel, strandLevel, hδ z.1 z.2 (Icc_subset_times _ (Ico_subset_Icc_self hz.1))
    fun hw => hne (eq_centre_of_critical hT hs₀ hzero hz.1 hw hz.2.2)]

end Canon.Skein
