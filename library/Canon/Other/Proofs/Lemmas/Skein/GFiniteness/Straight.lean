import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion

/-!
# Ribbon graphs that are straight across the middle of a slab

Over an interval of levels of a slab a graph is straight when it consists of segments parallel to
the axis at equally spaced places of height zero, framed horizontally to the left of their
directions, and has no coupons there. The places may be squeezed by a factor towards the axis.

## Main definitions

* `Canon.Skein.GraphModel.IsStraightOver`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The `j`-th of `n` equally spaced places across the middle of a slab. -/
def lanePlace (n : ℕ) (j : Fin n) : ℝ := -(1 / 2) + ((j : ℕ) + 1) / (n + 1)

/-- The places lie in the middle half of the width. -/
lemma abs_lanePlace_lt (n : ℕ) (j : Fin n) : |lanePlace n j| < 1 / 2 := by
  have h1 : ((j : ℕ) : ℝ) + 1 < n + 1 := by
    have : ((j : ℕ) : ℝ) < n := by exact_mod_cast j.2
    linarith
  have h2 : ((j : ℕ) + 1 : ℝ) / (n + 1) < 1 := (div_lt_one (by positivity)).2 h1
  have h3 : (0 : ℝ) < ((j : ℕ) + 1) / (n + 1) := by positivity
  rw [lanePlace, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Places further on lie further across the slab. -/
lemma lanePlace_strictMono (n : ℕ) : StrictMono (lanePlace n) := fun i j h => by
  have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
  simp only [lanePlace]
  gcongr

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

namespace GraphModel

variable (Γ : GraphModel o)

/-- Over the levels in `[lo, hi]` of the slab of `e` the graph consists of `n` segments parallel
to the axis at the equally spaced places of height zero, squeezed by `ρ`, each framed horizontally
to the left of its direction, and there are no coupons. -/
structure IsStraightOver (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) (e : Γ.Edge) (lo hi : ℝ)
    (n : ℕ) (ρ : ℝ) : Prop where
  coupon_notMem : ∀ c, ∀ x ∈ Icc (0 : ℝ × ℝ) 1, ∀ q ∈ closedSlab, q 0 ∈ Icc lo hi →
    T.coupon c x ≠ Γ.tube e q
  exists_place : ∀ a, ∀ s ∈ T.domain a, ∀ q ∈ closedSlab, q 0 ∈ Icc lo hi →
    T.curve a s = Γ.tube e q → q 2 = 0 ∧ (∃ j, q 1 = ρ * lanePlace n j) ∧
      ∃ v b : ℝ, 0 < v * b ∧
        T.velocity a s = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q (v • EuclideanSpace.single 0 1) ∧
        (T.band a s).2 = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q (b • EuclideanSpace.single 1 1)
  exists_param : ∀ j, ∀ r ∈ Icc lo hi, ∃ a, ∃ s ∈ T.domain a,
    T.curve a s = Γ.tube e !₂[r, ρ * lanePlace n j, 0]

variable {Γ} {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M} {e : Γ.Edge} {lo hi ρ : ℝ} {n : ℕ}

/-- A graph straight over an interval is so over every smaller one. -/
lemma IsStraightOver.mono (h : Γ.IsStraightOver T e lo hi n ρ) {lo' hi' : ℝ} (hl : lo ≤ lo')
    (hh : hi' ≤ hi) : Γ.IsStraightOver T e lo' hi' n ρ :=
  ⟨fun c x hx q hq hq' => h.coupon_notMem c x hx q hq (Icc_subset_Icc hl hh hq'),
    fun a s hs q hq hq' => h.exists_place a s hs q hq (Icc_subset_Icc hl hh hq'),
    fun j r hr => h.exists_param j r (Icc_subset_Icc hl hh hr)⟩

/-- A motion that fixes a neighbourhood of the interval of levels keeps a graph straight there. -/
lemma IsStraightOver.map (h : Γ.IsStraightOver T e lo hi n ρ) {f : M → M}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (hI : Icc lo hi ⊆ Icc (-2) 2) (hρ : |ρ| ≤ 1)
    (hfix : ∀ q ∈ closedSlab, q 0 ∈ Icc lo hi → f =ᶠ[𝓝 (Γ.tube e q)] id) :
    Γ.IsStraightOver (T.map hf hinj himm) e lo hi n ρ := by
  have hback : ∀ q ∈ closedSlab, q 0 ∈ Icc lo hi → ∀ x, f x = Γ.tube e q → x = Γ.tube e q :=
    fun q hq hq' x hx => hinj (hx.trans (hfix q hq hq').self_of_nhds.symm)
  refine ⟨fun c x hx q hq hq' hxq => h.coupon_notMem c x hx q hq hq' (hback q hq hq' _ hxq),
    fun a s hs q hq hq' hsq => ?_, fun j r hr => ?_⟩
  · have hsq' := hback q hq hq' _ ((T.curve_map hf hinj himm a s).symm.trans hsq)
    obtain ⟨h2, h1, v, b, hvb, hv, hb⟩ := h.exists_place a s hs q hq hq' hsq'
    have hid : mfderiv (𝓡 3) (𝓡 3) f (T.curve a s) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [hsq', (hfix q hq hq').mfderiv_eq, mfderiv_id]
      rfl
    refine ⟨h2, h1, v, b, hvb, ?_, ?_⟩
    · refine (T.velocity_map hf hinj himm a hs).trans ?_
      rw [hid, ← hv]
      rfl
    · refine (congrArg (fun z => z.2) (T.band_map hf hinj himm a s)).trans ?_
      show mfderiv (𝓡 3) (𝓡 3) f (T.curve a s) (T.band a s).2 = _
      rw [hid, ← hb]
      rfl
  · obtain ⟨a, s, hs, has⟩ := h.exists_param j r hr
    refine ⟨a, s, hs, (T.curve_map hf hinj himm a s).trans ?_⟩
    rw [has]
    refine (hfix _ ⟨?_, ?_, ?_⟩ (by simpa using hr)).self_of_nhds
    · simpa [abs_le] using hI hr
    · simpa [abs_mul] using mul_le_one₀ hρ (abs_nonneg _)
        ((abs_lanePlace_lt n j).le.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
    · simp

end GraphModel

end Canon.Skein
