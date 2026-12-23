/-
From covered windows on the flat cover to the displacement of pseudo-Anosov classes.
-/
import Canon.StandardForms.CurveGraph.Statements
import Canon.Bridge.Proofs.Surface.FlatCover.Universal
import Canon.Lemmas.StandardForms.CurveGraph.Growth
import Canon.Lemmas.Geometry.Hyperbolic.Graph.TranslationLength
import Canon.Surface.CurveGraph.Proofs.SlimHyperbolic

/-!
# The rate of a pseudo-Anosov class

The square of a pseudo-Anosov homeomorphism lifts to a stretch map of an irreducible flat cover.
If its windows are covered after `N` steps then the deck transformations of the vertices of the
curve graph give the nesting, so the stable translation length of the class is at least
`1 / (2 N)`.

* `StandardForms.CurveGraph.IsFlatCoverOf`: the flat covers which occur.
* `StandardForms.CurveGraph.le_translationLength_of_covers`: the rate.
-/

open Filter Topology Set
open Surface Surface.FlatCover
open scoped Manifold

namespace StandardForms.CurveGraph

/-- The surface has `D` for the flat structure of a universal cover with deck group `G`, with a
special point, irreducible and with a stretch map by `c`. -/
structure IsFlatCoverOf (S : Type) [TopologicalSpace S] {G X : Type} [Group G] [MulAction G X]
    [TopologicalSpace X] (D : FlatCover G X) (p : X → S) (Φ : X ≃ₜ X) (θ : G ≃* G) (c : ℝ) :
    Prop where
  covering : IsQuotientCoveringMap p G
  irreducible : D.IsIrreducible
  nonempty_special : Nonempty D.Special
  one_lt : 1 < c
  stretch : D.IsStretch Φ θ c
  stretch_symm : D.IsStretch Φ.symm θ.symm c⁻¹

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {ι : S → Sbar} {g n : ℕ}

/-- **The rate of a pseudo-Anosov class** from covered windows. -/
theorem le_translationLength_of_covers [IsManifold (𝓡 2) 1 S]
    {o : Manifold.Orientation (𝓡 2) S} (hS : IsPuncturedSurface ι g n) (hgn : 5 ≤ 3 * g + n)
    {N : ℕ} (hN : 0 < N)
    (hcov : ∀ {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
      [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X]
      (D : FlatCover G X) (p : X → S) (Φ : X ≃ₜ X) (θ : G ≃* G) (c : ℝ),
      IsFlatCoverOf S D p Φ θ c → ∃ (κ κ' : Type) (r : κ → ℝ → X) (w : κ' → ℝ → X),
        Finite κ ∧ Finite κ' ∧ IsProngBasis D r ∧ IsProngBasis D.rotate w ∧ CoversWindows D Φ c N)
    {h : HomeoMod o (∅ : Set S)} (hh : IsPseudoAnosovClass ι h) (hG : (curveGraph S).Connected)
    {τ : ℝ} (hlim : ∀ γ : EssentialCurveClass S, Tendsto
      (fun k : ℕ => ((curveGraph S).dist γ (curveGraphAction o (h ^ k) γ) : ℝ) / k) atTop (𝓝 τ)) :
    1 / (2 * N : ℝ) ≤ τ := by
  obtain ⟨-, φ', rfl, -, c, F, hc, hφ⟩ := hh
  set φ : S ≃ₜ S := φ'.1
  obtain ⟨X, tX, G, gG, act, p, hp, hsc, hlpc, ht2, htf, D, Φ, θ, hΦ, hst, hst', hns, hns', hnl,
    hnl', hne, hcusp⟩ := hS.exists_flatCover_stretch hgn hc hφ
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have := hp.toContinuousConstSMul
  have := D.locallyCompactSpace
  have P : D.IsIrreducible := ⟨hns, hnl, FlatCover.isMinimal_of_noSaddle hns hnl, hns', hnl',
    FlatCover.isMinimal_of_noSaddle hns' hnl'⟩
  have hc2 : 1 < c ^ 2 := one_lt_pow₀ hc two_ne_zero
  obtain ⟨κ, κ', r, w, hκ, hκ', hr, hw, hcw⟩ :=
    hcov D p Φ θ (c ^ 2) ⟨hp, P, hne, hc2, hst, hst'⟩
  have h1 : ∀ v, ∀ γ ∈ deckSet G p v, γ ≠ 1 := fun v γ hγ e =>
    not_isOfFinOrder_of_mem_deckSet hp hS hγ (e ▸ IsOfFinOrder.one)
  have hfix : ∀ v, ∀ γ ∈ deckSet G p v, ∀ q, D.point q = none → ¬ D.Fixes γ q :=
    fun v γ hγ q hq => not_fixes_of_mem_deckSet hp hS (by omega) (hcusp q hq) hγ
  have hsepar : ∀ v, ∀ γ ∈ deckSet G p v, ∃ l, D.IsHSeg l univ ∧ Separates γ (range l) := by
    intro v γ hγ
    by_contra hno
    obtain ⟨q, hq⟩ := exists_fixes_of_not_separates
      (fun l hl hs => hno ⟨l, hl, hs⟩) P (not_isOfFinOrder_of_isMulTorsionFree (h1 v γ hγ))
    cases hpt : D.point q with
    | none => exact hfix v γ hγ q hpt hq
    | some x => exact h1 v γ hγ (eq_one_of_fixes hpt hq)
  obtain ⟨ε₀, hε₀, hdich⟩ := exists_anchor_threshold P.rotate
    fun γ hγ => not_isOfFinOrder_of_isMulTorsionFree hγ
  have hbdd : ∀ D' : FlatCover G X, D' = D ∨ D' = D.rotate →
      ∀ v, ∃ H, ∀ γ ∈ deckSet G p v, ¬ D'.HLong γ H := by
    intro D' hD' v
    obtain ⟨δ, hδ⟩ := deckSet_nonempty hp v
    obtain ⟨H, hH⟩ : ∃ H, ¬ D'.HLong δ H := by
      rcases hD' with rfl | rfl
      · exact FlatCover.exists_not_hLong P δ
      · have : Nonempty D.rotate.Special := hne
        exact FlatCover.exists_not_hLong P.rotate δ
    refine ⟨H, fun γ hγ hl => hH ?_⟩
    obtain ⟨j, rfl | rfl⟩ := exists_conj_eq_of_mem_deckSet hp hγ hδ
    exacts [hl.conj j, hl.inv.conj j]
  have hdich' : ∀ v, ∀ γ ∈ deckSet G p v, D.rotate.HLong γ (ε₀ / 2) ∨ D.HLong γ (ε₀ / 2) := by
    intro v γ hγ
    rcases hdich ε₀ ⟨hε₀, le_rfl⟩ γ (h1 v γ hγ) with hl | ha | ⟨q, hq, hf⟩
    · exact Or.inl (hl.mono (half_le_self hε₀.le))
    · exact Or.inr (hLong_of_rotate_vAnchor hε₀ ha)
    · exact absurd (fixes_rotate.1 hf) (hfix v γ hγ q hq)
  obtain ⟨v, b, hb⟩ := exists_div_sub_le_dist P hr hw hG (curveGraphMap S (φ * φ)) hc2 hst hst'
    (deckSet_nonempty hp) (fun v γ hγ => map_mem_deckSet (φ := φ * φ) hΦ hst.1 hγ)
    (fun v γ hγ => symm_map_mem_deckSet (φ := φ * φ) hΦ hst.1 hγ)
    (fun v w hvw α hα β hβ => exists_disjoint_lines hp hvw hα hβ) hsepar (half_pos hε₀) hdich'
    (hbdd D (Or.inl rfl)) (hbdd D.rotate (Or.inr rfl)) hN hcw
  have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k two_pos) tendsto_id
  refine le_of_tendsto_of_tendsto (f := fun k : ℕ => (1 / N - b / k : ℝ) / 2) ?_
    ((hlim v).comp h2) ?_
  · have := (tendsto_const_nhds (x := (1 / N : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat b)
    simpa [div_eq_mul_inv, mul_comm] using this.div_const 2
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkk := hb k
    rw [show (curveGraphMap S (φ * φ) ^ k) = curveGraphAction o ((QuotientGroup.mk φ') ^ (2 * k))
      by rw [pow_mul, map_pow, map_pow, pow_two,
        show curveGraphAction o (QuotientGroup.mk φ') = curveGraphMap S φ from rfl,
        ← map_mul]] at hkk
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    rw [le_div_iff₀ (by positivity)]
    calc (1 / N - b / k : ℝ) / 2 * (2 * k) = k / N - b := by field_simp
      _ ≤ _ := hkk

end StandardForms.CurveGraph
