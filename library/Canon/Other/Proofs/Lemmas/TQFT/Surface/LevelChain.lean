import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelProduct
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelPreserving
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Chains of level products

Two level products over overlapping ranges of values glue to one over the union, which is the
first below the overlap and the second, precomposed with a diffeomorphism of the levels, above it.
So two level products with no critical value between them are linked by one.

## Main results

* `LevelProduct.exists_glue`: gluing across an overlap;
* `LevelProduct.exists_chain`: linking across an interval without critical values.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

variable {X Y L M : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {a₀ a₁ b₀ b₁ : ℝ}

/-- Two level products glue across an overlap of their ranges. -/
theorem LevelProduct.exists_glue (P : LevelProduct W f L a₀ a₁) (Q : LevelProduct W f M b₀ b₁)
    {c d : ℝ} (hcd : c < d) (hca : a₀ ≤ c) (hda : d ≤ a₁) (hcb : b₀ ≤ c) (hdb : d ≤ b₁) :
    ∃ σ : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier,
      IsOrientationPreserving L.orientation M.orientation σ ∧
      ∃ R : LevelProduct W f L a₀ b₁, (∀ x t, t ≤ c → R.toFun (x, t) = P.toFun (x, t)) ∧
        ∀ x t, d ≤ t → R.toFun (x, t) = Q.toFun (σ x, t) := by
  set m := (c + d) / 2 with hm_def
  set c₁ := (c + m) / 2 with hc₁_def
  set d₁ := (m + d) / 2 with hd₁_def
  have hm : m ∈ Ioo c d := ⟨by linarith, by linarith⟩
  have hsA : ∀ s ∈ Ioo c d, s ∈ Ioo a₀ a₁ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsB : ∀ s ∈ Ioo c d, s ∈ Ioo b₀ b₁ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set SQ := (univ : Set M.carrier) ×ˢ Ioo b₀ b₁
  have hsurj : ∀ x, ∀ s ∈ Ioo c d, ∃ y : M.carrier, Q.toFun (y, s) = P.toFun (x, s) := by
    intro x s hs
    have hP : f (P.toFun (x, s)) = s := P.apply_toFun (x, s) ⟨trivial, hsA s hs⟩
    obtain ⟨⟨y, s'⟩, hq, hqe⟩ := Q.bijOn.surjOn
      (show P.toFun (x, s) ∈ f ⁻¹' Ioo b₀ b₁ by rw [mem_preimage, hP]; exact hsB s hs)
    obtain rfl : s' = s := (Q.apply_toFun _ hq).symm.trans ((congrArg f hqe).trans hP)
    exact ⟨y, hqe⟩
  have key : ∀ p : L.carrier × ℝ, ∃ y : M.carrier, p.2 ∈ Ioo c d →
      Q.toFun (y, p.2) = P.toFun p := fun p => by
    by_cases hp : p.2 ∈ Ioo c d
    · exact (hsurj p.1 p.2 hp).imp fun _ h _ => h
    · obtain ⟨y, -⟩ := hsurj p.1 m hm
      exact ⟨y, fun h => absurd h hp⟩
  choose k hk using key
  set T : L.carrier × ℝ → M.carrier × ℝ := fun p => (k p, p.2)
  have hTQ : ∀ p : L.carrier × ℝ, p.2 ∈ Ioo c d → T p ∈ SQ := fun p hp => ⟨trivial, hsB _ hp⟩
  have hev : ∀ p : L.carrier × ℝ, p.2 ∈ Ioo c d → Q.toFun ∘ T =ᶠ[𝓝 p] P.toFun := fun p hp =>
    eventually_of_mem ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp) hk
  have hTl : ∀ p : L.carrier × ℝ, p.2 ∈ Ioo c d →
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ T p := by
    intro p hp
    have : Nonempty (M.carrier × ℝ) := ⟨T p⟩
    have hq := isLocalDiffeomorphAt_invFunOn (isOpen_univ.prod isOpen_Ioo) Q.bijOn.injOn
      (hTQ p hp) (Q.isLocalDiffeomorphOn ⟨_, hTQ p hp⟩)
    rw [show Q.toFun (T p) = P.toFun p from hk p hp] at hq
    refine ((P.isLocalDiffeomorphOn ⟨p, trivial, hsA _ hp⟩).comp
      (K := (𝓡 1).prod 𝓘(ℝ, ℝ)) (P := M.carrier × ℝ) hq).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hp] with p' hp'
    show T p' = invFunOn Q.toFun SQ (P.toFun p')
    rw [← hk p' hp']
    exact (Q.bijOn.injOn.leftInvOn_invFunOn (hTQ p' hp')).symm
  have hks : ∀ p : L.carrier × ℝ, p.2 ∈ Ioo c d →
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ k p := fun p hp =>
    contMDiffAt_fst.comp p (hTl p hp).contMDiffAt
  have hkor : ∀ s ∈ Ioo c d, ∀ x,
      PreservesOrientationAt L.orientation M.orientation (fun y => k (y, s)) x := by
    intro s hs x
    have hTor : PreservesOrientationAt (L.orientation.prod ManifoldOrientation.real)
        (M.orientation.prod ManifoldOrientation.real) T (x, s) :=
      PreservesOrientationAt.of_comp_left (g := Q.toFun)
        (Q.preservesOrientation _ (hTQ (x, s) hs))
        ((show PreservesOrientationAt (L.orientation.prod ManifoldOrientation.real) W.orientation
          P.toFun (x, s) from P.preservesOrientation _ ⟨trivial, hsA s hs⟩).congr (hev (x, s) hs))
        ((Q.isLocalDiffeomorphOn ⟨_, hTQ (x, s) hs⟩).mdifferentiableAt (by simp))
        ((hTl (x, s) hs).mdifferentiableAt (by simp))
    exact (preservesOrientationAt_levelPreserving_iff rfl (χ := id)
      ((hTl (x, s) hs).mdifferentiableAt (by simp)) (Eventually.of_forall fun _ => rfl)
      (by simp)).1 hTor
  have hkb : ∀ s ∈ Ioo c d, Bijective fun y => k (y, s) := by
    intro s hs
    refine ⟨fun x x' h => congrArg Prod.fst (P.bijOn.injOn (x₁ := (x, s)) (x₂ := (x', s))
      ⟨trivial, hsA s hs⟩ ⟨trivial, hsA s hs⟩ ?_), fun z => ?_⟩
    · rw [← hk (x, s) hs, ← hk (x', s) hs, show k (x, s) = k (x', s) from h]
    · have hQ : f (Q.toFun (z, s)) = s := Q.apply_toFun (z, s) ⟨trivial, hsB s hs⟩
      obtain ⟨⟨x, s'⟩, hp, hpe⟩ := P.bijOn.surjOn
        (show Q.toFun (z, s) ∈ f ⁻¹' Ioo a₀ a₁ by rw [mem_preimage, hQ]; exact hsA s hs)
      obtain rfl : s' = s := (P.apply_toFun _ hp).symm.trans ((congrArg f hpe).trans hQ)
      exact ⟨x, congrArg Prod.fst (Q.bijOn.injOn (x₁ := (k (x, s'), s')) (x₂ := (z, s'))
        (hTQ (x, s') hs) ⟨trivial, hsB s' hs⟩ ((hk (x, s') hs).trans hpe))⟩
  set φ : ℝ → ℝ := fun t => Real.smoothTransition ((t - c₁) / (d₁ - c₁))
  set τ : ℝ → ℝ := fun t => (1 - φ t) * t + φ t * m
  have hτs : ContDiff ℝ ∞ τ := by
    have hφ : ContDiff ℝ ∞ φ :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact ((contDiff_const.sub hφ).mul contDiff_id).add (hφ.mul contDiff_const)
  have hτ₀ : ∀ t ≤ c₁, τ t = t := fun t ht => by
    have h : φ t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hm.1, hm.2]))
    simp [τ, h]
  have hτ₁ : ∀ t, d₁ ≤ t → τ t = m := fun t ht => by
    have h : φ t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith [hm.1, hm.2])).2 (by linarith))
    simp [τ, h]
  have hτmem : ∀ t, c < t → τ t ∈ Ioo c d := fun t ht => by
    rcases le_or_gt d₁ t with h | h
    · rw [hτ₁ t h]; exact hm
    · exact (convex_Ioo c d) ⟨ht, by linarith [hm.2]⟩ hm
        (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
        (by ring)
  set G : L.carrier × ℝ → M.carrier × ℝ := fun p => (k (p.1, τ p.2), p.2)
  have hGs : ∀ p : L.carrier × ℝ, c < p.2 →
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ G p := fun p hp =>
    ((hks (p.1, τ p.2) (hτmem _ hp)).comp (f := fun q : L.carrier × ℝ => (q.1, τ q.2)) p
      (contMDiffAt_fst.prodMk (hτs.contMDiff.contMDiffAt.comp p contMDiffAt_snd))).prodMk
      contMDiffAt_snd
  have hGor : ∀ p : L.carrier × ℝ, c < p.2 →
      PreservesOrientationAt (L.orientation.prod ManifoldOrientation.real)
        (M.orientation.prod ManifoldOrientation.real) G p := fun p hp =>
    (preservesOrientationAt_levelPreserving_iff rfl (χ := id)
      ((hGs p hp).mdifferentiableAt (by simp)) (Eventually.of_forall fun _ => rfl)
      (by simp)).2 (hkor _ (hτmem _ hp) p.1)
  have hGl : ∀ p : L.carrier × ℝ, c < p.2 →
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ G p := fun p hp =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint ((isOpen_Ioi.preimage continuous_snd).mem_nhds hp)
      (fun q hq => (hGs q hq).contMDiffWithinAt)
          (PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 1) × ℝ)
        (F := EuclideanSpace ℝ (Fin 1) × ℝ) (hGor p hp))
  have hσs : ContMDiff (𝓡 1) (𝓡 1) ∞ fun y => k (y, m) := fun y =>
    (hks (y, m) hm).comp (f := fun y : L.carrier => (y, m)) y
      (contMDiffAt_id.prodMk contMDiffAt_const)
  let σ := (isLocalDiffeomorph_of_bijective_mfderiv hσs fun y =>
    PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin 1)) (hkor m hm y)).diffeomorphOfBijective (hkb m hm)
  set R : L.carrier × ℝ → W.carrier := fun p =>
    if p.2 ≤ c₁ then P.toFun p else Q.toFun (G p)
  have hRP : ∀ p : L.carrier × ℝ, p.2 ≤ c₁ → R p = P.toFun p := fun p hp => if_pos hp
  have hRQ : ∀ p : L.carrier × ℝ, c < p.2 → R p = Q.toFun (G p) := fun p hp => by
    simp only [R]
    split_ifs with h
    · simp only [G, hτ₀ _ h]
      exact (hk p ⟨hp, by linarith [hm.2]⟩).symm
    · rfl
  have hA : ∀ p : L.carrier × ℝ, p.2 ≤ c₁ → a₀ < p.2 →
      p ∈ (univ : Set L.carrier) ×ˢ Ioo a₀ a₁ := fun p hp hp' =>
    ⟨trivial, hp', by linarith [hm.2]⟩
  have hB : ∀ p : L.carrier × ℝ, c < p.2 → p.2 < b₁ → G p ∈ SQ := fun p hp hp' =>
    ⟨trivial, lt_of_le_of_lt hcb hp, hp'⟩
  have hevP : ∀ p : L.carrier × ℝ, p.2 ≤ c → R =ᶠ[𝓝 p] P.toFun := fun p hp =>
    eventually_of_mem ((isOpen_Iio.preimage continuous_snd).mem_nhds
      (show p.2 < c₁ by linarith [hm.1])) fun q (hq : q.2 < c₁) => hRP q hq.le
  have hevQ : ∀ p : L.carrier × ℝ, c < p.2 → R =ᶠ[𝓝 p] Q.toFun ∘ G := fun p hp =>
    eventually_of_mem ((isOpen_Ioi.preimage continuous_snd).mem_nhds hp) hRQ
  have hfR : ∀ p ∈ (univ : Set L.carrier) ×ˢ Ioo a₀ b₁, f (R p) = p.2 := fun p hp => by
    rcases le_or_gt p.2 c₁ with h | h
    · rw [hRP p h]; exact P.apply_toFun p (hA p h hp.2.1)
    · have hc : c < p.2 := by linarith [hm.1]
      rw [hRQ p hc]; exact Q.apply_toFun _ (hB p hc hp.2.2)
  refine ⟨σ, fun y => hkor m hm y, ⟨R, hfR, ⟨fun p hp => ?_, ?_, fun w hw => ?_⟩, fun p => ?_,
    fun p hp => ?_⟩, fun x t ht => hRP (x, t) (show t ≤ c₁ by linarith [hm.1]), fun x t ht => ?_⟩
  · show f (R p) ∈ Ioo a₀ b₁
    rw [hfR p hp]
    exact hp.2
  · rintro ⟨x, t⟩ hp ⟨x', t'⟩ hp' heq
    obtain rfl : t = t' := (hfR _ hp).symm.trans ((congrArg f heq).trans (hfR _ hp'))
    rcases le_or_gt t c₁ with h | h
    · rw [hRP _ h, hRP _ h] at heq
      exact P.bijOn.injOn (hA _ h hp.2.1) (hA _ h hp.2.1) heq
    · have hc : c < t := by linarith [hm.1]
      rw [hRQ _ hc, hRQ _ hc] at heq
      have h1 := congrArg Prod.fst (Q.bijOn.injOn (hB (x, t) hc hp.2.2) (hB (x', t) hc hp.2.2) heq)
      rw [show x = x' from (hkb _ (hτmem t hc)).1 h1]
  · rcases le_or_gt (f w) c₁ with h | h
    · obtain ⟨p, hp, rfl⟩ := P.bijOn.surjOn
        (show w ∈ f ⁻¹' Ioo a₀ a₁ from ⟨hw.1, by linarith [hm.2]⟩)
      have hpf := P.apply_toFun p hp
      exact ⟨p, ⟨trivial, hpf ▸ hw⟩, hRP p (hpf ▸ h)⟩
    · have hc : c < f w := by linarith [hm.1]
      obtain ⟨⟨z, t⟩, hq, rfl⟩ := Q.bijOn.surjOn
        (show w ∈ f ⁻¹' Ioo b₀ b₁ from ⟨lt_of_le_of_lt hcb hc, hw.2⟩)
      have hqf : f (Q.toFun (z, t)) = t := Q.apply_toFun _ hq
      rw [hqf] at hc
      obtain ⟨x, hx⟩ := (hkb _ (hτmem t hc)).2 z
      refine ⟨(x, t), ⟨trivial, hqf ▸ hw⟩, (hRQ (x, t) hc).trans ?_⟩
      exact congrArg (fun y => Q.toFun (y, t)) hx
  · rcases le_or_gt p.1.2 c with h | h
    · exact (P.isLocalDiffeomorphOn ⟨p.1, hA p.1 (by linarith [hm.1]) p.2.2.1⟩
        ).congr_of_eventuallyEq (hevP p.1 h)
    · exact ((hGl p.1 h).comp (K := collarModel 1) (P := W.carrier)
        (Q.isLocalDiffeomorphOn ⟨G p.1, hB p.1 h p.2.2.2⟩)).congr_of_eventuallyEq (hevQ p.1 h)
  · show PreservesOrientationAt (L.orientation.prod ManifoldOrientation.real) W.orientation R p
    rcases le_or_gt p.2 c with h | h
    · exact PreservesOrientationAt.congr
        (P.preservesOrientation p (hA p (by linarith [hm.1]) hp.2.1)) (hevP p h)
    · exact (PreservesOrientationAt.comp (Q.preservesOrientation _ (hB p h hp.2.2)) (hGor p h)
        ((Q.isLocalDiffeomorphOn ⟨G p, hB p h hp.2.2⟩).mdifferentiableAt (by simp))
        ((hGl p h).mdifferentiableAt (by simp))).congr (hevQ p h)
  · refine (hRQ (x, t) (show c < t by linarith)).trans ?_
    show Q.toFun (k (x, τ t), t) = _
    rw [hτ₁ t (by linarith [hm.2])]
    rfl

/-- Two level products are linked by one when there is no critical value between a value of
either. -/
theorem LevelProduct.exists_chain
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)
    (P : LevelProduct W f L a₀ a₁) (Q : LevelProduct W f M b₀ b₁) {a b : ℝ}
    (ha : a ∈ Ioo a₀ a₁) (hb : b ∈ Ioo b₀ b₁) (hab : a < b) (ha0 : 0 ≤ a) (hb1 : b < 1)
    (hreg : ∀ z, IsCriticalPoint (collarModel 1) f z → f z ∉ Ioc a b) :
    ∃ σ : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier,
      IsOrientationPreserving L.orientation M.orientation σ ∧
      ∃ R : LevelProduct W f L a₀ b₁, (∀ x, ∀ t ≤ a, R.toFun (x, t) = P.toFun (x, t)) ∧
        ∀ x t, b ≤ t → R.toFun (x, t) = Q.toFun (σ x, t) := by
  set S := {s ∈ Icc a b | ∃ e, s < e ∧ ∃ R : LevelProduct W f L a₀ e,
    ∀ x, ∀ t ≤ a, R.toFun (x, t) = P.toFun (x, t)}
  have haS : a ∈ S := ⟨left_mem_Icc.2 hab.le, a₁, ha.2, P, fun _ _ _ => rfl⟩
  have hbdd : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  have hstep : ∀ s ∈ Ioc a b, (∀ r < s, ∃ r' ∈ S, r < r') → s ∈ S := by
    intro s hs hbelow
    obtain ⟨n, u, v, hu, hv, ⟨Qs⟩⟩ := exists_levelProduct hf
      ⟨lt_of_le_of_lt ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩ fun z hz h => hreg z hz (h ▸ hs)
    obtain ⟨r, ⟨hr, e, hre, R, hR⟩, hur⟩ := hbelow (max a u) (max_lt hs.1 hu)
    refine ⟨⟨hs.1.le, hs.2⟩, ?_⟩
    rcases lt_or_ge s e with hse | hse
    · exact ⟨e, hse, R, hR⟩
    obtain ⟨-, -, R', hR', -⟩ := R.exists_glue Qs (c := max a u) (d := e) (hur.trans hre)
      (le_max_of_le_left ha.1.le) le_rfl (le_max_right a u) (hse.trans hv.le)
    exact ⟨v, hv, R', fun x t ht => (hR' x t (le_max_of_le_left ht)).trans (hR x t ht)⟩
  have hb' : b ∈ S := by
    have hs₀ : sSup S ∈ Icc a b := ⟨le_csSup hbdd haS, csSup_le ⟨a, haS⟩ fun s hs => hs.1.2⟩
    have hs₀S : sSup S ∈ S := by
      rcases hs₀.1.eq_or_lt with h | h
      · exact h ▸ haS
      · exact hstep _ ⟨h, hs₀.2⟩ fun r hr => exists_lt_of_lt_csSup ⟨a, haS⟩ hr
    obtain ⟨-, e, he, R, hR⟩ := hs₀S
    rcases lt_or_ge b e with hbe | hbe
    · exact ⟨right_mem_Icc.2 hab.le, e, hbe, R, hR⟩
    · exfalso
      obtain ⟨t, ht, hte⟩ := exists_between he
      exact not_lt.2 (le_csSup hbdd
        (show t ∈ S from ⟨⟨hs₀.1.trans ht.le, hte.le.trans hbe⟩, e, hte, R, hR⟩)) ht
  obtain ⟨-, e, he, R, hR⟩ := hb'
  obtain ⟨σ, hσ, R', hR', hR'Q⟩ := R.exists_glue Q (c := max a b₀) (d := b) (max_lt hab hb.1)
    (le_max_of_le_left ha.1.le) he.le (le_max_right a b₀) hb.2.le
  exact ⟨σ, hσ, R', fun x t ht => (hR' x t (le_max_of_le_left ht)).trans (hR x t ht), hR'Q⟩

end Canon.TQFT
