import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramedCrossing
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingAtHit

/-!
# A single regular hit applies the involution of a pair invariant

Before and after a single regular hit of a family with a fixed link the values of a pair invariant
differ by its involution: both links are first reframed along the time velocity near the hit,
which does not change the value.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open FramedLink (IsSmoothFamily)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] {o : ManifoldOrientation I M} {α : Type*} {τ : α → α}
  {f : ∀ L K : FramedLink I M, Disjoint L.image K.image → α} {n : ℕ}
  {Φ : Fin n → ℝ × ℝ → TangentBundle I M}

omit [T2Space M] in
/-- A pair invariant is the same at both ends of a family avoiding the second link between
them. -/
lemma IsPairInvariant.eq_of_family_left (hf : IsPairInvariant o f τ) (hΦ : IsSmoothFamily Φ)
    (K : FramedLink I M) {a b : ℝ} (hd : ∀ s ∈ uIcc a b, Disjoint (hΦ.member s).image K.image)
    (ha : Disjoint (hΦ.member a).image K.image) (hb : Disjoint (hΦ.member b).image K.image) :
    f (hΦ.member a) K ha = f (hΦ.member b) K hb := by
  set σ : ℝ → ℝ := fun r => a + (b - a) * Real.smoothTransition r
  have hσ : ContDiff ℝ ∞ σ :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hmem : ∀ r, σ r ∈ uIcc a b := fun r => by
    have h0 := Real.smoothTransition.nonneg r
    have h1 := Real.smoothTransition.le_one r
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab]; constructor <;> simp only [σ] <;> nlinarith
    · rw [uIcc_of_ge hab]; constructor <;> simp only [σ] <;> nlinarith
  refine (pair_congr f ?_ rfl _ (hd _ (hmem 0))).trans ((hf.family _ _ _ _ (hΦ.comp_time hσ)
    (FramedLink.isSmoothFamily_const K) (fun r => hd _ (hmem r)) fun _ => rfl).trans
        (pair_congr f ?_ rfl _ hb))
  · simp [IsSmoothFamily.member, σ, Real.smoothTransition.zero]
  · simp [IsSmoothFamily.member, σ, Real.smoothTransition.one]

omit [T2Space M] in
/-- A pair invariant is the same at both ends of a family of second links avoiding the first and
occupying the same points. -/
lemma IsPairInvariant.eq_of_family_right (hf : IsPairInvariant o f τ) (hΦ : IsSmoothFamily Φ)
    (L : FramedLink I M) (a b : ℝ) (hd : ∀ s, Disjoint L.image (hΦ.member s).image)
    (hc : ∀ s s', (hΦ.member s).image = (hΦ.member s').image) :
    f L (hΦ.member a) (hd a) = f L (hΦ.member b) (hd b) := by
  have h := hΦ.comp_time (σ := fun r => a + r * (b - a)) (by fun_prop)
  have key := hf.family _ _ _ _ (FramedLink.isSmoothFamily_const L) h
    (fun r => hd (a + r * (b - a))) fun r => hc (a + r * (b - a)) (a + 0 * (b - a))
  refine (pair_congr f (L := L) (L' := (FramedLink.isSmoothFamily_const L).member 0)
    (K' := h.member 0) rfl ?_ _ _).trans (key.trans (pair_congr f rfl ?_ _ _)) <;>
    simp [IsSmoothFamily.member]

/-- A single regular hit of a family with a fixed link changes a pair invariant by its
involution. -/
theorem IsPairInvariant.eq_of_single_hit (hf : IsPairInvariant o f τ) (hE : finrank ℝ E = 3)
    (hΦ : IsSmoothFamily Φ)
    (K : FramedLink I M) {i₀ : Fin n} {j₀ : Fin K.numComponents} {s₀ t₀ u₀ ε : ℝ} (hε : 0 < ε)
    (hhit : (Φ i₀ (s₀, t₀)).proj = K.curve j₀ u₀)
    (hreg : IsRegularHit I (Φ i₀) (K.curve j₀) (s₀, t₀, u₀))
    (honly : ∀ i s t j u, |s - s₀| ≤ ε → (Φ i (s, t)).proj = K.curve j u →
      s = s₀ ∧ i = i₀ ∧ j = j₀ ∧ (∃ k : ℤ, t = t₀ + k) ∧ ∃ k : ℤ, u = u₀ + k)
    (hd : Disjoint (hΦ.member (s₀ - ε)).image K.image)
    (hd' : Disjoint (hΦ.member (s₀ + ε)).image K.image) :
    f (hΦ.member (s₀ - ε)) K hd = τ (f (hΦ.member (s₀ + ε)) K hd') := by
  set x := K.curve j₀ u₀
  obtain ⟨ρ, ν, hbox⟩ := exists_isHitBox hE o (hΦ.1 i₀) (K.contMDiff_curve j₀) hhit hreg
  change IsHitBox o x (Φ i₀) (K.curve j₀) (s₀, t₀, u₀) ρ ν at hbox
  set C : ℝ × ℝ → E := fun q => (tangentCoord I x (Φ i₀ q)).1
  have hν : ν ≠ 0 := by rcases hbox.sign with h | h <;> simp [h]
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have htriple : LinearIndependent ℝ ![fderiv ℝ C (s₀, t₀) (1, 0), fderiv ℝ C (s₀, t₀) (0, 1),
      deriv (extChartAt I x ∘ K.curve j₀) u₀] :=
    linearIndependent_coord_of_hit (Φ := Φ i₀) (k := K.curve j₀) (q := (s₀, t₀, u₀)) (hΦ.1 i₀)
      (K.contMDiff_curve j₀) hhit hreg
  have hpair : ∀ {a b c : E}, LinearIndependent ℝ ![a, b, c] →
      LinearIndependent ℝ ![b, ν • a] ∧ LinearIndependent ℝ ![c, ν • a] := fun {a b c} h => by
    rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff]
    constructor <;> intro p q hpq
    · have := Fintype.linearIndependent_iff.1 h ![q * ν, p, 0] (by
        simp [Fin.sum_univ_three, mul_smul, ← hpq, add_comm])
      exact ⟨by simpa using this 1, by simpa [hν] using this 0⟩
    · have := Fintype.linearIndependent_iff.1 h ![q * ν, 0, p] (by
        simp [Fin.sum_univ_three, mul_smul, ← hpq, add_comm])
      exact ⟨by simpa using this 2, by simpa [hν] using this 0⟩
  have hCper : ∀ (p : ℝ × ℝ) (k : ℤ), C (p.1, p.2 - k) = C p := fun p k => by
    simp [C, apply_sub_int hΦ i₀ p k]
  -- the moving link
  obtain ⟨Ψ, hΨ, hproj, hout, r₁, hr₁, hin⟩ := exists_framing_at hE hΦ i₀ (x := x)
    (W := fun p => ν • fderiv ℝ C p (1, 0)) hε (t₀ := t₀) (s₀ := s₀) (hhit ▸ hx)
    (fun p hp => (((contDiffAt_tangentCoord (hΦ.1 i₀ p) hp).fst.fderiv_right (m := ∞) le_rfl
      ).clm_apply contDiffAt_const).const_smul ν)
    (fun p k => by simp only [fderiv_sub_int hCper p k]) (hpair htriple).1
  -- the fixed link
  have hK := FramedLink.isSmoothFamily_const K
  obtain ⟨Θ, hΘ, hprojK, houtK, r₂, hr₂, hinK⟩ := exists_framing_at hE hK j₀ (x := x)
    (W := fun _ => ν • fderiv ℝ C (s₀, t₀) (1, 0)) one_pos (s₀ := s₀) (t₀ := u₀) hx
    (fun p _ => contDiffAt_const) (fun p k => rfl) (by
      have hd : HasFDerivAt (fun q : ℝ × ℝ => (tangentCoord I x (K.band j₀ q.2)).1)
          ((fderiv ℝ (extChartAt I x ∘ K.curve j₀) u₀).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
          (s₀, u₀) := by
        have hκ : DifferentiableAt ℝ (extChartAt I x ∘ K.curve j₀) u₀ :=
          (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (by
            rwa [← extChartAt_source I])).comp u₀ (K.contMDiff_curve j₀ u₀))).differentiableAt
              (by simp)
        exact hκ.hasFDerivAt.comp (f := Prod.snd) (s₀, u₀) (hasFDerivAt_snd (p := (s₀, u₀)))
      rw [hd.fderiv]
      simpa using (hpair htriple).2)
  set K' := hΘ.member s₀
  have hcurve : K'.curve = K.curve := funext fun j => funext fun u => hprojK j (s₀, u)
  have himage : ∀ s, (hΘ.member s).image = K.image := fun s => Set.ext fun y => by
    simp only [FramedLink.mem_image, IsSmoothFamily.member, hprojK]
  set r := min r₁ r₂ / 4
  have hr : 0 < r := div_pos (lt_min hr₁ hr₂) (by norm_num)
  have hr1 : r ≤ r₁ / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hr2 : r ≤ r₂ / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have honly' : ∀ i s t j u, |s - s₀| ≤ ε → (Ψ i (s, t)).proj = K'.curve j u →
      s = s₀ ∧ i = i₀ ∧ j = j₀ ∧ (∃ k : ℤ, t = t₀ + k) ∧ ∃ k : ℤ, u = u₀ + k :=
    fun i s t j u hs e => honly i s t j u hs ((hproj i _).symm.trans (e.trans (hprojK j (s₀, u))))
  have hCΨ : (fun q => (tangentCoord I x (Ψ i₀ q)).1) = C :=
    funext fun q => congrArg (extChartAt I x) (hproj i₀ q)
  have hbox' : IsHitBox o (K'.curve j₀ u₀) (Ψ i₀) (K'.curve j₀) (s₀, t₀, u₀) ρ ν := by
    rw [hcurve]; exact hbox.congr (hproj i₀)
  have hx' : K'.curve j₀ u₀ = x := by rw [hcurve]
  obtain ⟨σ, hσ, hσε, hσeq⟩ := hf.eq_of_framed_hit (K := K') hΨ hε hr hbox'
    ((hproj _ _).trans (hhit.trans (congrFun (congrFun hcurve j₀) u₀).symm)) honly'
    (fun a c ha hc => by
      rw [hx', hCΨ]
      exact (hin _ (mem_periodicSquare hr₁ (hc.trans_le hr1) (ha.trans_le hr1))).2)
    fun b hb => by
      rw [hx', hCΨ]
      have := (hinK (s₀ + 0, u₀ + b) (mem_periodicSquare hr₂ (by simpa using by positivity)
        (hb.trans_le hr2))).2
      rw [add_zero] at this
      exact this
  have hfree : ∀ s, |s - s₀| ≤ ε → s ≠ s₀ →
      Disjoint (hΨ.member s).image K'.image := fun s hs hne =>
    hΨ.disjoint_member_image K' fun i t j u e => hne (honly' i s t j u hs e).1
  have hK'K : K'.image = K.image := himage s₀
  have step : ∀ s (h : Disjoint (hΦ.member s).image K.image), ε ≤ |s - s₀| →
      ∃ h' : Disjoint (hΨ.member s).image K'.image,
        f (hΦ.member s) K h = f (hΨ.member s) K' h' := by
    intro s h hs
    have hΘd : ∀ r, Disjoint (hΦ.member s).image (hΘ.member r).image := fun r => by
      rw [himage]; exact h
    have e0 : hΘ.member (s₀ + 1) = K := by
      have : ∀ j u, Θ j (s₀ + 1, u) = K.band j u := fun j u => houtK j (s₀ + 1, u) (by simp)
      simp [IsSmoothFamily.member, this]
    have e1 : hΨ.member s = hΦ.member s := by
      simp [IsSmoothFamily.member, fun j u => hout j (s, u) hs]
    have h' : Disjoint (hΨ.member s).image K'.image := by rw [e1, hK'K]; exact h
    refine ⟨h', (pair_congr f rfl e0.symm _ (hΘd _)).trans
      ((hf.eq_of_family_right hΘ _ (s₀ + 1) s₀ hΘd fun r r' =>
        (himage r).trans (himage r').symm).trans (pair_congr f e1.symm rfl _ _))⟩
  have habs : ∀ {a : ℝ}, 0 < a → |s₀ - a - s₀| = a ∧ |s₀ + a - s₀| = a := fun {a} ha => by
    simp [abs_of_pos ha]
  obtain ⟨h₁, e₁⟩ := step _ hd (habs hε).1.ge
  obtain ⟨h₂, e₂⟩ := step _ hd' (habs hε).2.ge
  have g₁ : ∀ s ∈ uIcc (s₀ - ε) (s₀ - σ), Disjoint (hΨ.member s).image K'.image := fun s hs => by
    rw [uIcc_of_le (by linarith)] at hs
    exact hfree s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (by linarith [hs.2] : s < s₀).ne
  have g₂ : ∀ s ∈ uIcc (s₀ + σ) (s₀ + ε), Disjoint (hΨ.member s).image K'.image := fun s hs => by
    rw [uIcc_of_le (by linarith)] at hs
    exact hfree s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (by linarith [hs.1] : s₀ < s).ne'
  rw [e₁, e₂, hf.eq_of_family_left hΨ K' g₁ h₁ (g₁ _ right_mem_uIcc),
    hσeq (g₁ _ right_mem_uIcc) (g₂ _ left_mem_uIcc),
    hf.eq_of_family_left hΨ K' g₂ (g₂ _ left_mem_uIcc) h₂]

end Canon.Skein
