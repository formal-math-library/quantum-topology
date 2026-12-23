/-
Weighted sums of the turnings of the rim of a triangle.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ChartFlags
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.SquareTurning

/-!
# The rim as a weighted polygon

The rim of the square inside a chart of the block of a triangle consists of two segments for each
flag.  With weights that cancel round edges and vertices their turnings add up to the weight of one
flag times the turning round a point of its triangle near the middle.

## Main results

* `ShadowSignature.sum_rimTurn_eq`: the sum.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet)
open Canon.MarkedSphere (toComplex)
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {X : Set E}
  {σ : Finset E} {hc₁ : IsCentreMap (derived K c hc) c₁} {g : (Fin 4 → ℝ) → E}
  {α β : (Fin 2 → ℝ) → E}

/-- A value of small coordinates has norm less than one. -/
theorem norm_toComplex_lt_one {p : Fin 2 → ℝ} (hp : ‖p‖ < 1 / 2) : ‖toComplex p‖ < 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have h0 := (norm_le_pi_norm p 0).trans_lt hp
  have h1 := (norm_le_pi_norm p 1).trans_lt hp
  rw [Real.norm_eq_abs] at h0 h1
  simp only [toComplex]
  simp
  linarith

/-- A value on the boundary of the square has norm at least one. -/
theorem one_le_norm_toComplex {p : Fin 2 → ℝ} (hp : p ∈ plSphere 1) : 1 ≤ ‖toComplex p‖ := by
  obtain ⟨i, hi⟩ := hp.2
  fin_cases i
  · exact (show (1 : ℝ) = |(toComplex p).re| by simpa [toComplex] using hi.symm).le.trans
      (Complex.abs_re_le_norm _)
  · exact (show (1 : ℝ) = |(toComplex p).im| by simpa [toComplex] using hi.symm).le.trans
      (Complex.abs_im_le_norm _)

omit [DecidableEq E] in
/-- The coordinate of a square is continuous and injective on its image. -/
theorem continuousOn_injOn_squareCoord {U : Set E}
    (hα : IsPiecewiseAffineBijOn α (plBall 2) U) :
    ContinuousOn (squareCoord α) U ∧ InjOn (squareCoord α) U := by
  rw [← hα.bijOn.image_eq]
  refine ⟨toComplex.continuous.comp_continuousOn (Jordan.continuousOn_invFunOn
    (by rw [plBall_eq_closedBall]; exact isCompact_closedBall 0 1)
    hα.isPiecewiseAffineOn.1 hα.bijOn.injOn), fun x hx y hy e => ?_⟩
  rw [← Function.invFunOn_eq hx, ← Function.invFunOn_eq hy,
    toComplex.injective (show toComplex _ = toComplex _ from e)]

/-- **The weighted rim.** -/
theorem sum_rimTurn_eq [FiniteDimensional ℝ E] (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3)
    (hg : IsTriangleChart hc₁ X σ g α β) {S : Finset (Fin 3 → E)}
    (hS : ∀ t ∈ S, ∃ (v : E) (e : Finset E), {v} ∈ K.faces ∧ e ∈ K.faces ∧ {v} ⊂ e ∧ e ⊂ σ ∧
      t = ![c {v}, c e, c σ])
    {w : (Fin 3 → E) → ℝ}
    (hw : ∀ j : Fin 3, j ≠ 2 → ∀ k, ∑ t ∈ S with t ∘ j.succAbove = k, w t = 0)
    {t₁ : Fin 3 → E} (ht₁ : t₁ ∈ S) {y₀ : E}
    (hy₀ : y₀ ∈ openFace ({t₁ 2, c₁ {t₁ 2, t₁ 1}, c₁ {t₁ 2, t₁ 1, t₁ 0}} : Finset E))
    (hn₀ : ‖Function.invFunOn α (plBall 2) y₀‖ < 1 / 2) :
    ∑ t ∈ S, w t * (Complex.segTurn (squareCoord α) (c₁ {t 2, t 1}) (c₁ {t 2, t 1, t 0}) +
          Complex.segTurn (squareCoord α) (c₁ {t 2, t 1, t 0}) (c₁ {t 2, t 0})) =
      w t₁ * turn3 (squareCoord α) y₀ (t₁ 2) (c₁ {t₁ 2, t₁ 1}) (c₁ {t₁ 2, t₁ 1, t₁ 0}) := by
  classical
  have ht2 : ∀ t ∈ S, t 2 = c σ := fun t ht => by
    obtain ⟨v, e, -, -, -, -, rfl⟩ := hS t ht
    rfl
  have hp₁ : ({c σ} : Finset E) ∈ (derived K c hc).faces := singleton_mem_derived.2 ⟨σ, hσ, rfl⟩
  have hO : c₁ {c σ} = c σ := hc₁.apply_singleton hp₁
  -- the faces of the flags
  have hflag : ∀ t ∈ S, ({t 2, t 1, t 0} : Finset E) ∈ (derived K c hc).faces ∧
      ({t 2, t 1, t 0} : Finset E) ∈ lowChains K c σ ∧ t 0 ≠ t 1 ∧ t 0 ≠ t 2 ∧ t 1 ≠ t 2 := by
    intro t ht
    obtain ⟨v, e, hv, he, hve, heσ, rfl⟩ := hS t ht
    simp only [Matrix.cons_val]
    refine ⟨mem_derived.2 ⟨{σ, e, {v}}, ⟨by simp [hv, he, hσ], by
      simp [hve.subset (Finset.mem_singleton_self v), heσ.subset,
        heσ.subset (hve.subset (Finset.mem_singleton_self v))]⟩, by simp, by simp⟩,
      ⟨by simp, fun r hr hm => ?_⟩, fun h => hve.ne (hc.injOn hv he h),
      fun h => (hve.trans heσ).ne (hc.injOn hv hσ h), fun h => heσ.ne (hc.injOn he hσ h)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    exacts [(hc.injOn hr hσ h).le, hc.injOn hr he h ▸ heσ.subset,
      hc.injOn hr hv h ▸ (hve.trans heσ).subset]
  have hsub : ∀ t ∈ S, ∀ r : Finset E, r ⊆ {t 2, t 1, t 0} → t 2 ∈ r →
      r ∈ (derived K c hc).faces ∧ r ∈ lowChains K c σ := fun t ht r hr h2 =>
    ⟨(derived K c hc).down_closed (hflag t ht).1 hr ⟨_, h2⟩, ht2 t ht ▸ h2,
      fun τ hτ hm => (hflag t ht).2.1.2 τ hτ (hr hm)⟩
  have hchain : ∀ t ∈ S, ∀ x, x ∈ ({t 0, t 1} : Finset E) →
      IsFaceChain (derived K c hc) {{c σ}, {t 2, x}, {t 2, t 1, t 0}} ∧
        ↑({{c σ}, {t 2, x}, {t 2, t 1, t 0}} : Finset (Finset E)) ⊆ lowChains K c σ := by
    intro t ht x hx
    have hx' : ({t 2, x} : Finset E) ⊆ {t 2, t 1, t 0} := Finset.insert_subset (by simp)
      (Finset.singleton_subset_iff.2 (by simp at hx ⊢; tauto))
    have h2 := ht2 t ht
    have hs1 : ({c σ} : Finset E) ⊆ {t 2, x} := by simp [h2]
    have hs2 : ({c σ} : Finset E) ⊆ {t 2, t 1, t 0} := by simp [h2]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hp₁, (hsub t ht _ hx' (by simp)).1, (hflag t ht).1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨.inl subset_rfl, .inl hs1, .inl hs2⟩, ⟨.inr hs1, .inl subset_rfl, .inl hx'⟩,
        .inr hs2, .inr hx', .inl subset_rfl⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨singleton_mem_lowChains hc hσ, (hsub t ht _ hx' (by simp)).2, (hflag t ht).2.1⟩
  have himg : ∀ t ∈ S, ∀ x, ({{c σ}, {t 2, x}, {t 2, t 1, t 0}} : Finset (Finset E)).image c₁ =
      {c σ, c₁ {t 2, x}, c₁ {t 2, t 1, t 0}} := fun t _ x => by simp [hO]
  have hface : ∀ t ∈ S, ∀ x, x ∈ ({t 0, t 1} : Finset E) →
      ({c σ, c₁ {t 2, x}, c₁ {t 2, t 1, t 0}} : Finset E) ∈
          (derived (derived K c hc) c₁ hc₁).faces ∧
        convexHull ℝ (({c σ, c₁ {t 2, x}, c₁ {t 2, t 1, t 0}} : Finset E) : Set E) ⊆
          chainSet (derived K c hc) c₁ (lowChains K c σ) := fun t ht x hx => by
    rw [← himg t ht x]
    exact ⟨mem_derived.2 ⟨_, (hchain t ht x hx).1, by simp, rfl⟩,
      fun y hy => mem_iUnion₂.2 ⟨_, hchain t ht x hx, hy⟩⟩
  have hswap : ∀ t : Fin 3 → E, ({c σ, c₁ {t 2, t 1, t 0}, c₁ {t 2, t 0}} : Finset E) =
      {c σ, c₁ {t 2, t 0}, c₁ {t 2, t 1, t 0}} := fun t => by ext; simp; tauto
  -- the sums at the ends
  have hsum : ∀ (j : Fin 3), j ≠ 2 → ∀ k : (Fin 2 → E) → ℝ,
      ∑ t ∈ S, w t * k (t ∘ j.succAbove) = 0 := fun j hj k =>
    sum_mul_comp_eq_zero (hw j hj) k
  have key := sum_segTurn_eq_turn3 (F := squareCoord α) (S := S) (w := w) (O := c σ)
    (P := fun t => c₁ {t 2, t 1}) (Q := fun t => c₁ {t 2, t 1, t 0})
    (R := fun t => c₁ {t 2, t 0}) (U := chainSet (derived K c hc) c₁ (lowChains K c σ)) (t₁ := t₁)
    (y₀ := y₀)
    (fun t ht => (hface t ht _ (by simp)).1) (fun t ht => hswap t ▸ (hface t ht _ (by simp)).1)
    (continuousOn_injOn_squareCoord hg.bijOn_low).1 (continuousOn_injOn_squareCoord hg.bijOn_low).2
    ?_ ?_ ?_ ht₁ (by simpa [ht2 t₁ ht₁] using hy₀) ?_ ?_ ?_ ?_
  · rwa [ht2 t₁ ht₁] at key ⊢
  · rintro s - ⟨t, ht, rfl | rfl⟩
    exacts [(hface t ht _ (by simp)).2, hswap t ▸ (hface t ht _ (by simp)).2]
  · intro φ
    have h := hsum 0 (by decide) fun q => φ (c₁ {q 1, q 0})
    simpa using h
  · intro φ
    have h := hsum 1 (by decide) fun q => φ (c₁ {q 1, q 0})
    simpa [show (1 : Fin 3).succAbove 1 = 2 by decide,
      show (1 : Fin 3).succAbove 0 = 0 by decide] using h
  · -- three points
    obtain ⟨hF, -, h01, h02, h12⟩ := hflag t₁ ht₁
    rw [← himg t₁ ht₁, Finset.card_image_of_injOn (hc₁.injOn.mono fun r hr =>
      (hchain t₁ ht₁ (t₁ 1) (by simp)).1.1 r hr)]
    have h3 : ({t₁ 2, t₁ 1, t₁ 0} : Finset E).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, h12.symm, h02.symm, h01.symm, rfl⟩
    refine Finset.card_eq_three.2 ⟨_, _, _, fun e => ?_, fun e => ?_, fun e => ?_, rfl⟩
    · simpa [ht2 t₁ ht₁, Finset.card_pair (ht2 t₁ ht₁ ▸ h12).symm] using congrArg Finset.card e
    · simpa [h3] using congrArg Finset.card e
    · simpa [h3, Finset.card_pair h12.symm] using congrArg Finset.card e
  all_goals
    have hc3 : ∀ t ∈ S, ({t 2, t 1, t 0} : Finset E).card = 3 ∧ ∀ x ∈ ({t 0, t 1} : Finset E),
        ({t 2, x} : Finset E).card = 2 := fun t ht => by
      obtain ⟨-, -, h01, h02, h12⟩ := hflag t ht
      refine ⟨Finset.card_eq_three.2 ⟨_, _, _, h12.symm, h02.symm, h01.symm, rfl⟩, fun x hx =>
        Finset.card_pair ?_⟩
      simp at hx
      rcases hx with rfl | rfl
      exacts [h02.symm, h12.symm]
    have hin : ∀ t ∈ S, ∀ t' ∈ S, ∀ r, r ∈ (derived K c hc).faces →
        c₁ r ∈ ({c σ, c₁ {t' 2, t' 1}, c₁ {t' 2, t' 1, t' 0}} : Finset E) →
        r = {c σ} ∨ r = {t' 2, t' 1} ∨ r = {t' 2, t' 1, t' 0} := fun t _ t' ht' r hr hm => by
      rw [← himg t' ht', Finset.mem_image] at hm
      obtain ⟨q, hq, e⟩ := hm
      obtain rfl := hc₁.injOn ((hchain t' ht' _ (by simp)).1.1 q hq) hr e
      simpa using hq
  · intro t ht e
    obtain ⟨hF, -, -, -, -⟩ := hflag t ht
    have h2 := (hsub t ht {t 2, t 1} (by simp [Finset.insert_subset_iff]) (by simp)).1
    rcases hin t ht t₁ ht₁ _ h2 (by rw [← e]; simp) with h | h | h <;>
      have hcd := congrArg Finset.card h <;>
      simp only [(hc3 t ht).2 _ (show t 1 ∈ ({t 0, t 1} : Finset E) by simp),
        (hc3 t₁ ht₁).2 _ (show t₁ 1 ∈ ({t₁ 0, t₁ 1} : Finset E) by simp), (hc3 t₁ ht₁).1,
        Finset.card_singleton] at hcd <;> try omega
    have h1 : t 1 = t₁ 1 := by
      have : t 1 ∈ ({t₁ 2, t₁ 1} : Finset E) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left fun e => (hflag t ht).2.2.2.2 (e.trans ((ht2 t₁ ht₁).trans (ht2 t ht).symm))
    rcases hin t ht t₁ ht₁ _ hF (by rw [← e]; simp) with h' | h' | h' <;>
      have hcd := congrArg Finset.card h' <;>
      simp only [(hc3 t ht).1, (hc3 t₁ ht₁).2 _ (show t₁ 1 ∈ ({t₁ 0, t₁ 1} : Finset E) by simp),
        (hc3 t₁ ht₁).1, Finset.card_singleton] at hcd <;> try omega
    have h0 : t 0 = t₁ 0 := by
      have : t 0 ∈ ({t₁ 2, t₁ 1, t₁ 0} : Finset E) := h' ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e0 | e0 | e0
      exacts [absurd (e0.trans ((ht2 t₁ ht₁).trans (ht2 t ht).symm)) (hflag t ht).2.2.2.1,
        absurd (e0.trans h1.symm) (hflag t ht).2.2.1, e0]
    funext i
    fin_cases i
    exacts [h0, h1, (ht2 t ht).trans (ht2 t₁ ht₁).symm]
  · intro t ht e
    have h2 := (hsub t ht {t 2, t 0} (by simp [Finset.insert_subset_iff]) (by simp)).1
    rcases hin t ht t₁ ht₁ _ h2 (by rw [← e]; simp) with h | h | h <;>
      have hcd := congrArg Finset.card h <;>
      simp only [(hc3 t ht).2 _ (show t 0 ∈ ({t 0, t 1} : Finset E) by simp),
        (hc3 t₁ ht₁).2 _ (show t₁ 1 ∈ ({t₁ 0, t₁ 1} : Finset E) by simp), (hc3 t₁ ht₁).1,
        Finset.card_singleton] at hcd <;> try omega
    have : t 0 ∈ ({t₁ 2, t₁ 1} : Finset E) := h ▸ (by simp)
    obtain ⟨v, e', hv, he', hve, heσ, rfl⟩ := hS t ht
    obtain ⟨v₁, e₁, hv₁, he₁, hve₁, heσ₁, rfl⟩ := hS t₁ ht₁
    have hcard := Finset.card_lt_card hve₁
    simp only [Finset.mem_insert, Finset.mem_singleton, Matrix.cons_val] at this
    rcases this with h | h
    · have := congrArg Finset.card (hc.injOn hv hσ h)
      simp at this; omega
    · have := congrArg Finset.card (hc.injOn hv he₁ h)
      simp at this hcard; omega
  · intro t ht u hu
    obtain ⟨v, e, hv, he, hve, heσ, rfl⟩ := hS t ht
    simp only [Matrix.cons_val] at hu
    have hswap' : ({c σ, c e, c {v}} : Finset E) = {c {v}, c e, c σ} := by ext; simp; tauto
    rw [hswap'] at hu
    refine lt_of_lt_of_le (norm_toComplex_lt_one hn₀) ?_
    rcases hu with hu | hu
    · obtain ⟨hs, -⟩ := hg.squareCoord_arc he hσ heσ
        (segment_subset_arc hv he hσ hve heσ (.inr rfl) hu)
      simpa [squareCoord] using one_le_norm_toComplex hs
    · rw [segment_symm] at hu
      obtain ⟨hs, -⟩ := hg.squareCoord_arc hv hσ (hve.trans heσ)
        (segment_subset_arc hv he hσ hve heσ (.inl rfl) hu)
      simpa [squareCoord] using one_le_norm_toComplex hs

end ShadowSignature
