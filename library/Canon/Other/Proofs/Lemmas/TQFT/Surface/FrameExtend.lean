import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelEnds
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelPreserving
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SegmentMatching
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ThinFrame

/-!
# From a thin slab to the whole bordism

The map of two thin slabs given by matched frames extends over the regular parts below and above,
along the products from the ends, to a diffeomorphism of the bordisms which near either end is a
diffeomorphism of that end times the collar coordinate.

## Main results

* `exists_value_shift`: an increasing function moving one value to another, fixed near `0` and `1`;
* `exists_productExtension`: extending a map of slabs along two level products;
* `ThinFrame.Matches.exists_comparison`: matched frames make two bordisms differ by
  diffeomorphisms of their ends.
-/

open Set Filter Function CategoryTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

/-- An increasing smooth function fixed near `0` and near `1` which near `c` is the translation
taking `c` to `c'`. -/
theorem exists_value_shift {c c' : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hc' : c' ∈ Ioo (0 : ℝ) 1) :
    ∃ χ : ℝ → ℝ, ∃ ε > 0, ContDiff ℝ ∞ χ ∧ (∀ t, 0 < deriv χ t) ∧ (∀ t ≤ ε, χ t = t) ∧
      (∀ t, 1 - ε ≤ t → χ t = t) ∧ ∀ t, |t - c| ≤ ε → χ t = t + (c' - c) := by
  set m := min (min c (1 - c)) (min c' (1 - c')) / 4 with hm_def
  have hm : 0 < m := div_pos (lt_min (lt_min hc.1 (by linarith [hc.2]))
    (lt_min hc'.1 (by linarith [hc'.2]))) (by norm_num)
  have hb1 : 4 * m ≤ c ∧ 4 * m ≤ 1 - c ∧ 4 * m ≤ c' ∧ 4 * m ≤ 1 - c' := by
    have h1 := min_le_left (min c (1 - c)) (min c' (1 - c'))
    have h2 := min_le_right (min c (1 - c)) (min c' (1 - c'))
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left c (1 - c), min_le_right c (1 - c), min_le_left c' (1 - c'),
        min_le_right c' (1 - c')]
  obtain ⟨ν, hν, -, hν0, hν1⟩ := exists_smooth_step (show m < 2 * m by linarith)
  set β : ℝ → ℝ := fun t => ν t * ν (1 - t)
  have hβ : ContDiff ℝ ∞ β := hν.mul (hν.comp (contDiff_const.sub contDiff_id))
  have hβ0 : ∀ t, t ≤ m ∨ 1 - m ≤ t → β t = 0 := fun t ht => by
    rcases ht with h | h
    · simp [β, hν0 t h]
    · simp [β, hν0 (1 - t) (by linarith)]
  have hβ1 : ∀ t ∈ Icc (2 * m) (1 - 2 * m), β t = 1 := fun t ht => by
    simp [β, hν1 t ht.1, hν1 (1 - t) (by linarith [ht.2])]
  have hsupp : HasCompactSupport β :=
    HasCompactSupport.intro (isCompact_Icc (a := m) (b := 1 - m)) fun t ht => hβ0 t <| by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      exact ht.imp le_of_lt le_of_lt
  obtain ⟨C, hC⟩ := hsupp.deriv.exists_bound_of_continuous (hβ.continuous_deriv (by simp))
  obtain ⟨N, hN⟩ := exists_nat_gt (|c' - c| * C)
  have hN0 : (0 : ℝ) < N :=
    lt_of_le_of_lt (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hC 0))) hN
  set d := (c' - c) / N
  set step : ℝ → ℝ := fun t => t + d * β t
  have hstep : ContDiff ℝ ∞ step := contDiff_id.add (contDiff_const.mul hβ)
  have hstepd : ∀ t, 0 < deriv step t := fun t => by
    have h : HasDerivAt step (1 + d * deriv β t) t :=
      (hasDerivAt_id t).add (((hβ.differentiable (by simp) t).hasDerivAt).const_mul d)
    rw [h.deriv]
    have h1 : |d * deriv β t| ≤ |c' - c| * C / N := by
      rw [abs_mul, abs_div, abs_of_pos hN0, div_mul_eq_mul_div]
      gcongr
      exact hC t
    have h2 : |c' - c| * C / N < 1 := (div_lt_one hN0).2 hN
    linarith [neg_abs_le (d * deriv β t)]
  have hiter : ∀ k, ContDiff ℝ ∞ step^[k] ∧ (∀ t, 0 < deriv step^[k] t) ∧
      ∀ t, t ≤ m ∨ 1 - m ≤ t → step^[k] t = t := by
    intro k
    induction k with
    | zero => exact ⟨contDiff_id, fun t => by simp, fun t _ => rfl⟩
    | succ k ih =>
      rw [iterate_succ']
      refine ⟨hstep.comp ih.1, fun t => ?_, fun t ht => ?_⟩
      · rw [deriv_comp t (hstep.differentiable (by simp) _) (ih.1.differentiable (by simp) t)]
        exact mul_pos (hstepd _) (ih.2.1 t)
      · rw [Function.comp_apply, ih.2.2 t ht]
        simp [step, hβ0 t ht]
  have htr : ∀ t, |t - c| ≤ m → ∀ k ≤ N, step^[k] t = t + k * d := by
    intro t ht k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ', Function.comp_apply, ih (by omega)]
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      have hk0 : (0 : ℝ) ≤ k / N := by positivity
      have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast (Nat.le_of_succ_le hk))
      have hk : (k : ℝ) * d = k / N * (c' - c) := by simp only [d]; ring
      have : t + k * d ∈ Icc (2 * m) (1 - 2 * m) := by
        rw [hk]
        obtain ⟨e1, e2, e3, e4⟩ := hb1
        constructor
        · nlinarith [mul_nonneg hk0 (sub_nonneg.2 hk1)]
        · nlinarith [mul_nonneg hk0 (sub_nonneg.2 hk1)]
      simp only [step, hβ1 _ this]
      push_cast
      ring
  refine ⟨step^[N], m, hm, (hiter N).1, (hiter N).2.1, fun t ht => (hiter N).2.2 t (.inl ht),
    fun t ht => (hiter N).2.2 t (.inr ht), fun t ht => ?_⟩
  rw [htr t ht N le_rfl]
  simp only [d]
  rw [mul_div_cancel₀ _ hN0.ne']

variable {X Y X' Y' L L' : ClosedOrientedManifold 1} {W : Bordism X Y} {W' : Bordism X' Y'}
  {f : W.carrier → ℝ} {f' : W'.carrier → ℝ}

/-- A map of slabs, read in two level products over which the slab ends, extends over the whole of
both products, and is the product of a diffeomorphism with the change of value where the modified
value is constant. -/
theorem exists_productExtension {a b a' b' u v t₀ : ℝ} (P : LevelProduct W f L a b)
    (P' : LevelProduct W' f' L' a' b') {χ κ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχd : ∀ t, 0 < deriv χ t) (hχa : χ a = a') (hχb : χ b = b') (hu : a ≤ u) (hv : v ≤ b)
    (ht₀ : t₀ ∈ Ioo u v) (hκ : ContDiff ℝ ∞ κ) (hκm : ∀ t ∈ Ioo a b, κ t ∈ Ioo u v)
    {T : W.carrier → W'.carrier}
    (hT : ∀ w, f w ∈ Ioo u v → f' (T w) = χ (f w) ∧
      IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ T w ∧
      PreservesOrientationAt W.orientation W'.orientation T w)
    (hTbij : BijOn T (f ⁻¹' Ioo u v) (f' ⁻¹' Ioo (χ u) (χ v))) :
    ∃ (σ : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier) (Φ : W.carrier → W'.carrier),
      IsOrientationPreserving L.orientation L'.orientation σ ∧
      BijOn Φ (f ⁻¹' Ioo a b) (f' ⁻¹' Ioo a' b') ∧
      (∀ w, f w ∈ Ioo a b → f' (Φ w) = χ (f w) ∧
        IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ Φ w ∧
        PreservesOrientationAt W.orientation W'.orientation Φ w) ∧
      (∀ w, f w ∈ Ioo a b → κ (f w) = f w → Φ w = T w) ∧
      ∀ x t, t ∈ Ioo a b → κ t = t₀ → Φ (P.toFun (x, t)) = P'.toFun (σ x, χ t) := by
  rcases isEmpty_or_nonempty L.carrier with hL | hL
  · have he : ∀ w, f w ∉ Ioo a b := fun w hw => by
      obtain ⟨p, -, -⟩ := P.bijOn.surjOn hw
      exact hL.elim p.1
    have hsub : f ⁻¹' Ioo u v = ∅ :=
      eq_empty_iff_forall_notMem.2 fun w hw => he w (Ioo_subset_Ioo hu hv hw)
    have hL' : IsEmpty L'.carrier := ⟨fun y => by
      have h : P'.toFun (y, χ t₀) ∈ f' ⁻¹' Ioo (χ u) (χ v) := by
        have hmono := strictMono_of_deriv_pos hχd
        rw [mem_preimage, P'.apply_toFun (y, χ t₀) ⟨trivial, hχa ▸ hmono (hu.trans_lt ht₀.1),
          hχb ▸ hmono (ht₀.2.trans_le hv)⟩]
        exact ⟨hmono ht₀.1, hmono ht₀.2⟩
      obtain ⟨w, hw, -⟩ := hTbij.surjOn h
      rw [hsub] at hw
      exact hw⟩
    have : IsEmpty (ConnectedComponents L.carrier) := ⟨fun c => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
      exact hL.elim x⟩
    have : IsEmpty (ConnectedComponents L'.carrier) := ⟨fun c => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
      exact hL'.elim x⟩
    obtain ⟨σ, hσ⟩ := exists_diffeomorph_of_componentCount_eq (X := L) (X' := L')
      (by simp [componentCount])
    refine ⟨σ, T, hσ, ?_, fun w hw => absurd hw (he w), fun w hw => absurd hw (he w),
      fun x => hL.elim x⟩
    have h1 : f ⁻¹' Ioo a b = ∅ := eq_empty_iff_forall_notMem.2 he
    have h2 : f' ⁻¹' Ioo a' b' = ∅ := eq_empty_iff_forall_notMem.2 fun w hw => by
      obtain ⟨p, -, -⟩ := P'.bijOn.surjOn hw
      exact hL'.elim p.1
    rw [h1, h2]
    exact bijOn_empty _
  have hmono := strictMono_of_deriv_pos hχd
  have hne : Nonempty (L.carrier × ℝ) := ⟨(hL.some, 0)⟩
  set S : Set (L.carrier × ℝ) := univ ×ˢ Ioo a b
  set S' : Set (L'.carrier × ℝ) := univ ×ˢ Ioo a' b'
  set U : Set (L.carrier × ℝ) := univ ×ˢ Ioo u v
  have hUS : U ⊆ S := prod_mono Subset.rfl (Ioo_subset_Ioo hu hv)
  have hUo : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hSo : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hS'o : IsOpen S' := isOpen_univ.prod isOpen_Ioo
  have hmemT : ∀ p ∈ U, T (P.toFun p) ∈ f' ⁻¹' Ioo (χ u) (χ v) := fun p hp =>
    hTbij.mapsTo (show f (P.toFun p) ∈ Ioo u v by rw [P.apply_toFun p (hUS hp)]; exact hp.2)
  have hmemT' : ∀ p ∈ U, T (P.toFun p) ∈ f' ⁻¹' Ioo a' b' := fun p hp =>
    Ioo_subset_Ioo (hχa ▸ hmono.monotone hu) (hχb ▸ hmono.monotone hv) (hmemT p hp)
  have hne' : Nonempty (L'.carrier × ℝ) :=
    ⟨(P'.bijOn.surjOn (hmemT' (hL.some, t₀) ⟨trivial, ht₀⟩)).choose⟩
  set Q : W'.carrier → L'.carrier × ℝ := invFunOn P'.toFun S'
  have hQ : ∀ w, f' w ∈ Ioo a' b' → Q w ∈ S' ∧ P'.toFun (Q w) = w := fun w hw =>
    ⟨invFunOn_mem (P'.bijOn.surjOn hw), invFunOn_eq (P'.bijOn.surjOn hw)⟩
  have hQ2 : ∀ w, f' w ∈ Ioo a' b' → (Q w).2 = f' w := fun w hw => by
    conv_rhs => rw [← (hQ w hw).2]
    exact (P'.apply_toFun _ (hQ w hw).1).symm
  have hQl : ∀ w, f' w ∈ Ioo a' b' →
      IsLocalDiffeomorphAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Q w ∧
      PreservesOrientationAt W'.orientation (L'.orientation.prod ManifoldOrientation.real) Q w := by
    intro w hw
    obtain ⟨hp, hpw⟩ := hQ w hw
    have hev : Q ∘ P'.toFun =ᶠ[𝓝 (Q w)] id :=
      eventually_of_mem (hS'o.mem_nhds hp) fun q hq => P'.bijOn.injOn.leftInvOn_invFunOn hq
    have hl := P'.isLocalDiffeomorphOn ⟨Q w, hp⟩
    have h1 : IsLocalDiffeomorphAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Q (P'.toFun (Q w)) :=
      IsLocalDiffeomorphAt.of_comp_right hl
        (((Diffeomorph.refl ((𝓡 1).prod 𝓘(ℝ, ℝ)) (L'.carrier × ℝ) ∞).isLocalDiffeomorph
          _).congr_of_eventuallyEq hev)
    have h2 : PreservesOrientationAt W'.orientation
        (L'.orientation.prod ManifoldOrientation.real) Q (P'.toFun (Q w)) :=
      (show PreservesOrientationAt _ _ P'.toFun (Q w) from P'.preservesOrientation _ hp)
        |>.of_comp_right ((preservesOrientationAt_id _).congr hev) (h1.mdifferentiableAt (by simp))
          (hl.mdifferentiableAt (by simp))
    rw [hpw] at h1 h2
    exact ⟨h1, h2⟩
  set G : L.carrier × ℝ → L'.carrier × ℝ := Q ∘ T ∘ P.toFun
  have hGl : ∀ p ∈ U,
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ G p ∧
      PreservesOrientationAt (L.orientation.prod ManifoldOrientation.real)
        (L'.orientation.prod ManifoldOrientation.real) G p := by
    intro p hp
    have hpS := hUS hp
    obtain ⟨-, hTl, hTo⟩ :=
      hT (P.toFun p) (by rw [P.apply_toFun p hpS]; exact hp.2)
    obtain ⟨hQl', hQo⟩ := hQl _ (hmemT' p hp)
    have hPl : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ P.toFun p :=
      P.isLocalDiffeomorphOn ⟨p, hpS⟩
    have h12 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ (T ∘ P.toFun) p :=
      hPl.comp _ _ hTl
    exact ⟨h12.comp _ _ hQl', PreservesOrientationAt.comp (f := T ∘ P.toFun) (g := Q) hQo
      (hTo.comp (P.preservesOrientation p hpS) (hTl.mdifferentiableAt (by simp))
        (hPl.mdifferentiableAt (by simp))) (hQl'.mdifferentiableAt (by simp))
      (h12.mdifferentiableAt (by simp))⟩
  have hG2 : ∀ p ∈ U, (G p).2 = χ p.2 := fun p hp => by
    simp only [G, Function.comp_apply, hQ2 _ (hmemT' p hp)]
    rw [(hT (P.toFun p) (by rw [P.apply_toFun p (hUS hp)]; exact hp.2)).1,
      P.apply_toFun p (hUS hp)]
  have hGT : ∀ p ∈ U, P'.toFun ((G p).1, χ p.2) = T (P.toFun p) := fun p hp => by
    rw [← hG2 p hp]
    exact (hQ _ (hmemT' p hp)).2
  set g : ℝ → L.carrier → L'.carrier := fun t x => (G (x, t)).1
  have hgbij : ∀ t ∈ Ioo u v, Bijective (g t) := fun t ht => by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · have hx : (x, t) ∈ U := ⟨trivial, ht⟩
      have hy : (y, t) ∈ U := ⟨trivial, ht⟩
      have hPx : P.toFun (x, t) = P.toFun (y, t) := hTbij.injOn
        (by rw [mem_preimage, P.apply_toFun _ (hUS hx)]; exact ht)
        (by rw [mem_preimage, P.apply_toFun _ (hUS hy)]; exact ht)
        (by rw [← hGT _ hx, ← hGT _ hy, show (G (x, t)).1 = (G (y, t)).1 from hxy])
      exact congrArg Prod.fst (P.bijOn.injOn (hUS hx) (hUS hy) hPx)
    · have hz : (z, χ t) ∈ S' :=
        ⟨trivial, hχa ▸ hmono (hu.trans_lt ht.1), hχb ▸ hmono (ht.2.trans_le hv)⟩
      obtain ⟨w, hw, hwz⟩ := hTbij.surjOn (show P'.toFun (z, χ t) ∈ f' ⁻¹' Ioo (χ u) (χ v) by
        rw [mem_preimage, P'.apply_toFun _ hz]; exact ⟨hmono ht.1, hmono ht.2⟩)
      obtain ⟨p, hp, rfl⟩ := P.bijOn.surjOn (Ioo_subset_Ioo hu hv hw : f w ∈ Ioo a b)
      have hft : p.2 = t := hmono.injective <| by
        have h := (hT _ hw).1
        rw [hwz, P'.apply_toFun _ hz, P.apply_toFun p hp] at h
        exact h.symm
      obtain ⟨x, s⟩ := p
      obtain rfl : s = t := hft
      refine ⟨x, ?_⟩
      show (Q (T (P.toFun (x, s)))).1 = z
      rw [hwz]
      exact congrArg Prod.fst (P'.bijOn.injOn.leftInvOn_invFunOn hz)
  have hgo : ∀ t ∈ Ioo u v, ∀ x, PreservesOrientationAt L.orientation L'.orientation (g t) x :=
    fun t ht x => (preservesOrientationAt_levelPreserving_iff rfl
      ((hGl (x, t) ⟨trivial, ht⟩).1.mdifferentiableAt (by simp))
      (eventually_of_mem (hUo.mem_nhds ⟨trivial, ht⟩) hG2) (hχd t)).1
      (hGl (x, t) ⟨trivial, ht⟩).2
  have hgs : ∀ t ∈ Ioo u v, ContMDiff (𝓡 1) (𝓡 1) ∞ (g t) := fun t ht x => by
    have hi : ContMDiffAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (fun y : L.carrier => (y, t)) x :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hG : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ G (x, t) :=
      (hGl (x, t) ⟨trivial, ht⟩).1.contMDiffAt
    have hGi := ContMDiffAt.comp (g := G) (f := fun y : L.carrier => (y, t)) x hG hi
    exact ContMDiffAt.comp (g := Prod.fst) x contMDiffAt_fst hGi
  have hgl : ∀ t ∈ Ioo u v, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (g t) := fun t ht =>
    isLocalDiffeomorph_of_bijective_mfderiv (hgs t ht) fun x => (hgo t ht x).bijective
  set σ := (hgl t₀ ht₀).diffeomorphOfBijective (hgbij t₀ ht₀)
  set Ψ : L.carrier × ℝ → L'.carrier × ℝ := fun p => (g (κ p.2) p.1, χ p.2)
  have hΨs : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Ψ S := fun p hp => by
    have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : L.carrier × ℝ => (q.1, κ q.2)) p :=
      contMDiffAt_fst.prodMk (hκ.contMDiff.contMDiffAt.comp p contMDiffAt_snd)
    exact ((contMDiffAt_fst.comp p ((hGl (p.1, κ p.2) ⟨trivial, hκm _ hp.2⟩).1.contMDiffAt.comp p
      h1)).prodMk (hχ.contMDiff.contMDiffAt.comp p contMDiffAt_snd)).contMDiffWithinAt
  have hΨbij : BijOn Ψ S S' := by
    refine ⟨fun p hp => ⟨trivial, hχa ▸ hmono hp.2.1, hχb ▸ hmono hp.2.2⟩,
      fun p hp q hq hpq => ?_, fun q hq => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
      have h3 : p.2 = q.2 := hmono.injective h2
      simp only [Ψ, ← h3] at h1
      exact Prod.ext ((hgbij _ (hκm _ hp.2)).1 h1) h3
    · obtain ⟨t, ht, htq⟩ : ∃ t ∈ Ioo a b, χ t = q.2 :=
        intermediate_value_Ioo (hmono.le_iff_le.1 (hχa.symm ▸ hχb.symm ▸ (hq.2.1.trans hq.2.2).le))
          hχ.continuous.continuousOn (hχa ▸ hχb ▸ hq.2)
      obtain ⟨x, hx⟩ := (hgbij _ (hκm t ht)).2 q.1
      exact ⟨(x, t), ⟨trivial, ht⟩, Prod.ext hx htq⟩
  have hΨo : ∀ p ∈ S, PreservesOrientationAt (L.orientation.prod ManifoldOrientation.real)
      (L'.orientation.prod ManifoldOrientation.real) Ψ p := fun p hp =>
    (preservesOrientationAt_levelPreserving_iff rfl
      ((hΨs.contMDiffAt (hSo.mem_nhds hp)).mdifferentiableAt (by simp))
      (Eventually.of_forall fun q => rfl) (hχd p.2)).2 (hgo _ (hκm _ hp.2) p.1)
  have hΨl : ∀ p ∈ S,
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Ψ p := fun p hp =>
    isLocalDiffeomorphAt_of_injOn hSo hΨs hΨbij.injOn (fun q hq => (hΨo q hq).bijective) hp
  set R : W.carrier → L.carrier × ℝ := invFunOn P.toFun S
  set Φ : W.carrier → W'.carrier := P'.toFun ∘ Ψ ∘ R
  have hΦP : ∀ p ∈ S, Φ (P.toFun p) = P'.toFun (Ψ p) := fun p hp => by
    show P'.toFun (Ψ (R (P.toFun p))) = P'.toFun (Ψ p)
    rw [show R (P.toFun p) = p from P.bijOn.injOn.leftInvOn_invFunOn hp]
  refine ⟨σ, Φ, fun x => hgo t₀ ht₀ x, ⟨fun w hw => ?_, fun w hw w' hw' h => ?_, fun w' hw' => ?_⟩,
    fun w hw => ?_, fun w hw hκw => ?_, fun x t ht hκt => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := P.bijOn.surjOn hw
    rw [hΦP p hp]
    exact P'.bijOn.mapsTo (hΨbij.mapsTo hp)
  · obtain ⟨p, hp, rfl⟩ := P.bijOn.surjOn hw
    obtain ⟨q, hq, rfl⟩ := P.bijOn.surjOn hw'
    rw [hΦP p hp, hΦP q hq] at h
    rw [hΨbij.injOn hp hq (P'.bijOn.injOn (hΨbij.mapsTo hp) (hΨbij.mapsTo hq) h)]
  · obtain ⟨q, hq, rfl⟩ := P'.bijOn.surjOn hw'
    obtain ⟨p, hp, rfl⟩ := hΨbij.surjOn hq
    exact ⟨P.toFun p, P.bijOn.mapsTo hp, hΦP p hp⟩
  · obtain ⟨p, hp, rfl⟩ := P.bijOn.surjOn hw
    have hev : Φ ∘ P.toFun =ᶠ[𝓝 p] P'.toFun ∘ Ψ :=
      eventually_of_mem (hSo.mem_nhds hp) hΦP
    have hPl := P.isLocalDiffeomorphOn ⟨p, hp⟩
    have hΨp := hΨl p hp
    have hP'l := P'.isLocalDiffeomorphOn ⟨Ψ p, hΨbij.mapsTo hp⟩
    have hc : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ (P'.toFun ∘ Ψ) p :=
      hΨp.comp _ _ hP'l
    have hl : IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ Φ (P.toFun p) :=
      IsLocalDiffeomorphAt.of_comp_right hPl (hc.congr_of_eventuallyEq hev)
    refine ⟨?_, hl, ?_⟩
    · rw [hΦP p hp, P'.apply_toFun _ (hΨbij.mapsTo hp), P.apply_toFun p hp]
    · exact (show PreservesOrientationAt _ _ P.toFun p from P.preservesOrientation p hp)
        |>.of_comp_right ((PreservesOrientationAt.comp (f := Ψ) (g := P'.toFun)
          (P'.preservesOrientation _ (hΨbij.mapsTo hp)) (hΨo p hp)
          (hP'l.mdifferentiableAt (by simp)) (hΨp.mdifferentiableAt (by simp))).congr hev)
        (hl.mdifferentiableAt (by simp)) (hPl.mdifferentiableAt (by simp))
  · obtain ⟨p, hp, rfl⟩ := P.bijOn.surjOn hw
    rw [P.apply_toFun p hp] at hκw
    have hpU : p ∈ U := ⟨trivial, hκw ▸ hκm _ hp.2⟩
    rw [hΦP p hp]
    simp only [Ψ, g, hκw]
    exact hGT p hpU
  · rw [hΦP (x, t) ⟨trivial, ht⟩]
    simp only [Ψ, hκt]
    rfl

variable {r σ τ η : ℝ} {B : CriticalBox W f r σ τ} {B' : CriticalBox W' f' r σ τ}
  {F : ThinFrame B L η} {F' : ThinFrame B' L' η}
  {s : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier}

/-- Bordisms with matched frames of thin slabs around their single critical levels differ by
diffeomorphisms of their ends. -/
theorem ThinFrame.Matches.exists_comparison (hη : 0 < η) (h : Matches F F' s) :
    ∃ (σ₀ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier)
      (hσ₀ : IsOrientationPreserving X.orientation X'.orientation σ₀)
      (σ₁ : Y'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
      (hσ₁ : IsOrientationPreserving Y'.orientation Y.orientation σ₁),
      Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W =
        Bord.ofDiffeomorph (X := ⟨X⟩) (Y := ⟨X'⟩) σ₀ hσ₀ ≫
          Bord.homMk (X := ⟨X'⟩) (Y := ⟨Y'⟩) W' ≫
            Bord.ofDiffeomorph (X := ⟨Y'⟩) (Y := ⟨Y⟩) σ₁ hσ₁ := by
  set c := f B.centre with hc_def
  set c' := f' B'.centre with hc'_def
  have hc : c ∈ Ioo (0 : ℝ) 1 :=
    B.standard.adapted.criticalValue_mem_Ioo ((B.critical_iff _).2 rfl)
  have hc' : c' ∈ Ioo (0 : ℝ) 1 :=
    B'.standard.adapted.criticalValue_mem_Ioo ((B'.critical_iff _).2 rfl)
  obtain ⟨χ, ε, hε, hχ, hχd, hχlo, hχhi, hχc⟩ := exists_value_shift hc hc'
  have hmono := strictMono_of_deriv_pos hχd
  have hχ0 : χ 0 = 0 := hχlo 0 hε.le
  have hχ1 : χ 1 = 1 := hχhi 1 (by linarith)
  set m := min (min η ε) (min (min c (1 - c)) (min c' (1 - c'))) / 2 with hm_def
  have hm : 0 < m := div_pos (lt_min (lt_min hη hε) (lt_min (lt_min hc.1 (by linarith [hc.2]))
    (lt_min hc'.1 (by linarith [hc'.2])))) two_pos
  obtain ⟨hmη, hmε, hm1, hm2, hm3, hm4⟩ : m < η ∧ m < ε ∧ m < c ∧ m < 1 - c ∧ m < c' ∧
      m < 1 - c' := by
    have h1 := min_le_left (min η ε) (min (min c (1 - c)) (min c' (1 - c')))
    have h2 := min_le_right (min η ε) (min (min c (1 - c)) (min c' (1 - c')))
    have h3 := min_le_left (min c (1 - c)) (min c' (1 - c'))
    have h4 := min_le_right (min c (1 - c)) (min c' (1 - c'))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left η ε, min_le_right η ε, min_le_left c (1 - c), min_le_right c (1 - c),
        min_le_left c' (1 - c'), min_le_right c' (1 - c')]
  have hχt : ∀ t ∈ Icc (c - m) (c + m), χ t = t + (c' - c) := fun t ht =>
    hχc t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hm' := h.restrict hmη.le
  set T := ThinFrame.transfer (F.restrict hmη.le) (F'.restrict hmη.le) s
  set T' := ThinFrame.transfer (F'.restrict hmη.le) (F.restrict hmη.le) s.symm
  have habs : ∀ x t : ℝ, t ∈ Ioo (x - m) (x + m) → |t - x| < m := fun x t ht =>
    abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hTf : ∀ w, f w ∈ Ioo (c - m) (c + m) → f' (T w) = χ (f w) ∧
      IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ T w ∧
      PreservesOrientationAt W.orientation W'.orientation T w ∧ T' (T w) = w := fun w hw => by
    obtain ⟨h1, h2, h3, h4⟩ := hm'.transfer_facts (habs c _ hw)
    refine ⟨?_, h3, h4, h2⟩
    rw [hχt _ ⟨hw.1.le, hw.2.le⟩]
    linarith
  have hTinv : ∀ w', f' w' ∈ Ioo (c' - m) (c' + m) →
      f (T' w') - c = f' w' - c' ∧ T (T' w') = w' := fun w' hw' => by
    obtain ⟨h1, h2, -, -⟩ := hm'.symm.transfer_facts (habs c' _ hw')
    exact ⟨h1, h2⟩
  have hTbij : ∀ u v, c - m ≤ u → u < v → v ≤ c + m →
      BijOn T (f ⁻¹' Ioo u v) (f' ⁻¹' Ioo (χ u) (χ v)) := fun u v hu huv hv => by
    have hsub : Ioo u v ⊆ Ioo (c - m) (c + m) := Ioo_subset_Ioo hu hv
    refine ⟨fun w hw => ?_, fun w hw w' hw' he => ?_, fun w' hw' => ?_⟩
    · rw [mem_preimage, (hTf w (hsub hw)).1]
      exact ⟨hmono hw.1, hmono hw.2⟩
    · rw [← (hTf w (hsub hw)).2.2.2, he, (hTf w' (hsub hw')).2.2.2]
    · rw [mem_preimage, hχt u ⟨hu, by linarith⟩, hχt v ⟨by linarith, hv⟩] at hw'
      obtain ⟨h1, h2⟩ := hTinv w' ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
      exact ⟨T' w', ⟨by linarith [hw'.1], by linarith [hw'.2]⟩, h2⟩
  obtain ⟨Pl, dl, hdl, hPl⟩ := exists_levelProduct_inCollar B.standard (b := c - m / 4)
    ⟨by linarith, by linarith [hc.2]⟩
    fun z hz => by rw [(B.critical_iff z).1 hz, ← hc_def]; linarith
  obtain ⟨Pl', dl', hdl', hPl'⟩ := exists_levelProduct_inCollar B'.standard (b := c' - m / 4)
    ⟨by linarith, by linarith [hc'.2]⟩
    fun z hz => by rw [(B'.critical_iff z).1 hz, ← hc'_def]; linarith
  obtain ⟨Pu, du, hdu, hPu⟩ := exists_levelProduct_outCollar B.standard (b := c + m / 4)
    ⟨by linarith [hc.1], by linarith⟩
    fun z hz => by rw [(B.critical_iff z).1 hz, ← hc_def]; linarith
  obtain ⟨Pu', du', hdu', hPu'⟩ := exists_levelProduct_outCollar B'.standard (b := c' + m / 4)
    ⟨by linarith [hc'.1], by linarith⟩
    fun z hz => by rw [(B'.critical_iff z).1 hz, ← hc'_def]; linarith
  have hl4 : χ (c - m / 4) = c' - m / 4 := by rw [hχt _ ⟨by linarith, by linarith⟩]; ring
  have hu4 : χ (c + m / 4) = c' + m / 4 := by rw [hχt _ ⟨by linarith, by linarith⟩]; ring
  obtain ⟨ν, hν, hνm, hν0, hν1⟩ := exists_smooth_step
    (show c - 3 * m / 4 < c - m / 2 by linarith)
  obtain ⟨μ, hμ, hμm, hμ0, hμ1⟩ := exists_smooth_step
    (show c + m / 2 < c + 3 * m / 4 by linarith)
  set κl : ℝ → ℝ := fun t => c - 3 * m / 4 + (t - (c - 3 * m / 4)) * ν t
  set κu : ℝ → ℝ := fun t => c + 3 * m / 4 + (t - (c + 3 * m / 4)) * (1 - μ t)
  have hν01 : ∀ t, ν t ∈ Icc (0 : ℝ) 1 := fun t => by
    refine ⟨?_, ?_⟩
    · rw [← hν0 _ (min_le_right t (c - 3 * m / 4))]; exact hνm (min_le_left _ _)
    · rw [← hν1 _ (le_max_right t (c - m / 2))]; exact hνm (le_max_left _ _)
  have hμ01 : ∀ t, μ t ∈ Icc (0 : ℝ) 1 := fun t => by
    refine ⟨?_, ?_⟩
    · rw [← hμ0 _ (min_le_right t (c + m / 2))]; exact hμm (min_le_left _ _)
    · rw [← hμ1 _ (le_max_right t (c + 3 * m / 4))]; exact hμm (le_max_left _ _)
  obtain ⟨σ₀, Φl, hσ₀, hΦlb, hΦl, hΦlT, hΦlP⟩ := exists_productExtension Pl Pl'
    (u := c - m) (v := c - m / 4) (t₀ := c - 3 * m / 4) (κ := κl) hχ hχd hχ0 hl4 (by linarith)
    le_rfl ⟨by linarith, by linarith⟩
    (contDiff_const.add ((contDiff_id.sub contDiff_const).mul hν))
    (fun t ht => by
      simp only [κl]
      rcases le_or_gt t (c - 3 * m / 4) with h1 | h1
      · rw [hν0 t h1]; exact ⟨by linarith, by linarith⟩
      · have hb := hν01 t
        constructor <;> nlinarith [ht.2, hb.1, hb.2])
    (fun w hw => ⟨(hTf w ⟨hw.1, by linarith [hw.2]⟩).1, (hTf w ⟨hw.1, by linarith [hw.2]⟩).2.1,
      (hTf w ⟨hw.1, by linarith [hw.2]⟩).2.2.1⟩)
    (hTbij _ _ le_rfl (by linarith) (by linarith))
  obtain ⟨σ₁, Φu, hσ₁, hΦub, hΦu, hΦuT, hΦuP⟩ := exists_productExtension Pu Pu'
    (u := c + m / 4) (v := c + m) (t₀ := c + 3 * m / 4) (κ := κu) hχ hχd hu4 hχ1 le_rfl
    (by linarith) ⟨by linarith, by linarith⟩
    (contDiff_const.add ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub hμ)))
    (fun t ht => by
      simp only [κu]
      rcases le_or_gt (c + 3 * m / 4) t with h1 | h1
      · rw [hμ1 t h1]; exact ⟨by linarith, by linarith⟩
      · have hb := hμ01 t
        constructor <;> nlinarith [ht.1, hb.1, hb.2])
    (fun w hw => ⟨(hTf w ⟨by linarith [hw.1], hw.2⟩).1, (hTf w ⟨by linarith [hw.1], hw.2⟩).2.1,
      (hTf w ⟨by linarith [hw.1], hw.2⟩).2.2.1⟩)
    (hTbij _ _ (by linarith) (by linarith) le_rfl)
  classical
  have hin0 : ∀ x, f (W.inCollar (x, 0)) = 0 := fun x =>
    B.standard.adapted.preimage_zero.ge (show W.inCollar (x, 0) ∈ W.inBoundary from ⟨x, rfl⟩)
  have hout1 : ∀ y, f (W.outCollar (y, 0)) = 1 := fun y =>
    B.standard.adapted.preimage_one.ge (show W.outCollar (y, 0) ∈ W.outBoundary from ⟨y, rfl⟩)
  have hin0' : ∀ x, f' (W'.inCollar (x, 0)) = 0 := fun x =>
    B'.standard.adapted.preimage_zero.ge (show W'.inCollar (x, 0) ∈ W'.inBoundary from ⟨x, rfl⟩)
  have hout1' : ∀ y, f' (W'.outCollar (y, 0)) = 1 := fun y =>
    B'.standard.adapted.preimage_one.ge (show W'.outCollar (y, 0) ∈ W'.outBoundary from ⟨y, rfl⟩)
  have hzero : ∀ w, f w = 0 → ∃ x, W.inCollar (x, 0) = w := fun w hw =>
    B.standard.adapted.preimage_zero.le (show w ∈ f ⁻¹' {0} from hw)
  have hone : ∀ w, f w = 1 → ∃ y, W.outCollar (y, 0) = w := fun w hw =>
    B.standard.adapted.preimage_one.le (show w ∈ f ⁻¹' {1} from hw)
  set Φ : W.carrier → W'.carrier := fun w =>
    if hw0 : f w = 0 then W'.inCollar (σ₀ (hzero w hw0).choose, 0)
    else if hw1 : f w = 1 then W'.outCollar (σ₁ (hone w hw1).choose, 0)
    else if f w < c - m / 2 then Φl w else if f w ≤ c + m / 2 then T w else Φu w
  have hΦ0 : ∀ x, Φ (W.inCollar (x, 0)) = W'.inCollar (σ₀ x, 0) := fun x => by
    have hex := hzero _ (hin0 x)
    simp only [Φ, dif_pos (hin0 x)]
    rw [show hex.choose = x from congrArg Prod.fst
      (W.isOpenEmbedding_inCollar.injective hex.choose_spec)]
  have hΦ1 : ∀ y, Φ (W.outCollar (y, 0)) = W'.outCollar (σ₁ y, 0) := fun y => by
    have hex := hone _ (hout1 y)
    simp only [Φ, dif_neg (show ¬f (W.outCollar (y, 0)) = 0 by rw [hout1 y]; norm_num),
      dif_pos (hout1 y)]
    rw [show hex.choose = y from congrArg Prod.fst
      (W.isOpenEmbedding_outCollar.injective hex.choose_spec)]
  have hΦlo : ∀ w, f w ∈ Ioo 0 (c - m / 4) → Φ w = Φl w := fun w hw => by
    simp only [Φ, dif_neg hw.1.ne', dif_neg (show ¬f w = 1 by linarith [hw.2, hc.2])]
    split_ifs with h1 h2
    · rfl
    · exact (hΦlT w hw (by simp only [κl]; rw [hν1 _ (not_lt.1 h1)]; ring)).symm
    · linarith [hw.2, not_le.1 h2]
  have hΦhi : ∀ w, f w ∈ Ioo (c + m / 4) 1 → Φ w = Φu w := fun w hw => by
    simp only [Φ, dif_neg (show ¬f w = 0 by linarith [hw.1, hc.1]), dif_neg hw.2.ne]
    split_ifs with h1 h2
    · linarith [hw.1, h1]
    · exact (hΦuT w hw (by simp only [κu]; rw [hμ0 _ h2]; ring)).symm
    · rfl
  have hΦmid : ∀ w, f w ∈ Ioo (c - m / 2) (c + m / 2) → Φ w = T w := fun w hw => by
    simp only [Φ, dif_neg (show ¬f w = 0 by linarith [hw.1]),
      dif_neg (show ¬f w = 1 by linarith [hw.2]), if_neg (not_lt.2 hw.1.le), if_pos hw.2.le]
  have hregion : ∀ w : W.carrier, f w = 0 ∨ f w = 1 ∨ f w ∈ Ioo 0 (c - m / 4) ∨
      f w ∈ Ioo (c - m / 2) (c + m / 2) ∨ f w ∈ Ioo (c + m / 4) 1 := fun w => by
    obtain ⟨h0, h1⟩ := B.standard.adapted.mem_Icc w
    rcases h0.eq_or_lt with h0 | h0
    · exact .inl h0.symm
    rcases h1.eq_or_lt with h1 | h1
    · exact .inr (.inl h1)
    rcases lt_or_ge (f w) (c - m / 4) with h2 | h2
    · exact .inr (.inr (.inl ⟨h0, h2⟩))
    rcases lt_or_ge (f w) (c + m / 2) with h3 | h3
    · exact .inr (.inr (.inr (.inl ⟨by linarith, h3⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by linarith, h1⟩)))
  have hsubm : Ioo (c - m / 2) (c + m / 2) ⊆ Ioo (c - m) (c + m) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hval : ∀ w, f' (Φ w) = χ (f w) := fun w => by
    rcases hregion w with hw | hw | hw | hw | hw
    · obtain ⟨x, rfl⟩ := hzero w hw
      rw [hΦ0, hin0', hin0, hχ0]
    · obtain ⟨y, rfl⟩ := hone w hw
      rw [hΦ1, hout1', hout1, hχ1]
    · rw [hΦlo w hw]; exact (hΦl w hw).1
    · rw [hΦmid w hw]; exact (hTf w (hsubm hw)).1
    · rw [hΦhi w hw]; exact (hΦu w hw).1
  have hbij : Bijective Φ := by
    refine ⟨fun w w' he => ?_, fun w' => ?_⟩
    · have hf : f w = f w' := hmono.injective (by rw [← hval w, ← hval w', he])
      rcases hregion w with hw | hw | hw | hw | hw
      · obtain ⟨x, rfl⟩ := hzero w hw
        obtain ⟨x', rfl⟩ := hzero w' (hf ▸ hw)
        rw [hΦ0, hΦ0] at he
        rw [σ₀.injective (congrArg Prod.fst (W'.isOpenEmbedding_inCollar.injective he) :)]
      · obtain ⟨y, rfl⟩ := hone w hw
        obtain ⟨y', rfl⟩ := hone w' (hf ▸ hw)
        rw [hΦ1, hΦ1] at he
        rw [σ₁.injective (congrArg Prod.fst (W'.isOpenEmbedding_outCollar.injective he) :)]
      · rw [hΦlo w hw, hΦlo w' (hf ▸ hw)] at he
        exact hΦlb.injOn hw (hf ▸ hw : f w' ∈ Ioo 0 (c - m / 4)) he
      · rw [hΦmid w hw, hΦmid w' (hf ▸ hw)] at he
        rw [← (hTf w (hsubm hw)).2.2.2, he, (hTf w' (hsubm (hf ▸ hw))).2.2.2]
      · rw [hΦhi w hw, hΦhi w' (hf ▸ hw)] at he
        exact hΦub.injOn hw (hf ▸ hw : f w' ∈ Ioo (c + m / 4) 1) he
    · obtain ⟨h0, h1⟩ := B'.standard.adapted.mem_Icc w'
      rcases h0.eq_or_lt with h0 | h0
      · obtain ⟨x, rfl⟩ : w' ∈ W'.inBoundary :=
          B'.standard.adapted.preimage_zero.le (show w' ∈ f' ⁻¹' {0} from h0.symm)
        exact ⟨W.inCollar (σ₀.symm x, 0), by rw [hΦ0, σ₀.apply_symm_apply]⟩
      rcases h1.eq_or_lt with h1 | h1
      · obtain ⟨y, rfl⟩ : w' ∈ W'.outBoundary :=
          B'.standard.adapted.preimage_one.le (show w' ∈ f' ⁻¹' {1} from h1)
        exact ⟨W.outCollar (σ₁.symm y, 0), by rw [hΦ1, σ₁.apply_symm_apply]⟩
      rcases lt_or_ge (f' w') (c' - m / 4) with h2 | h2
      · obtain ⟨w, hw, he⟩ := hΦlb.surjOn (show w' ∈ f' ⁻¹' Ioo 0 (c' - m / 4) from ⟨h0, h2⟩)
        exact ⟨w, (hΦlo w hw).trans he⟩
      rcases lt_or_ge (c' + m / 4) (f' w') with h3 | h3
      · obtain ⟨w, hw, he⟩ := hΦub.surjOn (show w' ∈ f' ⁻¹' Ioo (c' + m / 4) 1 from ⟨h3, h1⟩)
        exact ⟨w, (hΦhi w hw).trans he⟩
      · obtain ⟨e1, e2⟩ := hTinv w' ⟨by linarith, by linarith⟩
        exact ⟨T' w', by rw [hΦmid _ ⟨by linarith, by linarith⟩, e2]⟩
  set dl₀ := min (min dl dl') (min (c - m / 4) (min ε (c - 3 * m / 4)))
  set du₀ := min (min du du') (min (1 - (c + m / 4)) (min ε (1 - (c + 3 * m / 4))))
  have hdl₀ : 0 < dl₀ := lt_min (lt_min hdl hdl') (lt_min (by linarith) (lt_min hε (by linarith)))
  have hdu₀ : 0 < du₀ := lt_min (lt_min hdu hdu') (lt_min (by linarith) (lt_min hε (by linarith)))
  have hbdl : dl₀ ≤ dl ∧ dl₀ ≤ dl' ∧ dl₀ ≤ c - m / 4 ∧ dl₀ ≤ ε ∧ dl₀ ≤ c - 3 * m / 4 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hbdu : du₀ ≤ du ∧ du₀ ≤ du' ∧ du₀ ≤ 1 - (c + m / 4) ∧ du₀ ≤ ε ∧
      du₀ ≤ 1 - (c + 3 * m / 4) :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hinev : ∀ x, Φ ∘ W.inCollar =ᶠ[𝓝 (x, 0)] W'.inCollar ∘ Prod.map σ₀ id := fun x => by
    filter_upwards [(continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds (show (halfLineCoord ∘ Prod.snd) ((x, 0) : X.Collar) < dl₀ by
        simpa using hdl₀))] with q (hq : halfLineCoord q.2 < dl₀)
    obtain ⟨y, z⟩ := q
    rcases (halfLineCoord_nonneg z).eq_or_lt with hz | hz
    · obtain rfl := halfLineCoord_eq_zero.1 hz.symm
      exact hΦ0 y
    set t := halfLineCoord z with ht_def
    obtain ⟨b1, b2, b3, b4, b5⟩ := hbdl
    have htI : t ∈ Ioo 0 (c - m / 4) := ⟨hz, by linarith⟩
    have hw : W.inCollar (y, z) = Pl.toFun (y, t) := by
      rw [hPl y t ⟨hz, by linarith⟩, ht_def, halfLineMk_coord]
    have hft : f (W.inCollar (y, z)) = t := by
      rw [hw]; exact Pl.apply_toFun _ ⟨trivial, htI⟩
    show Φ (W.inCollar (y, z)) = W'.inCollar (σ₀ y, z)
    rw [hΦlo _ (by rw [hft]; exact htI), hw,
      hΦlP y t htI (by simp only [κl]; rw [hν0 t (by linarith)]; ring), hχlo t (by linarith),
      hPl' _ t ⟨hz, by linarith⟩, ht_def, halfLineMk_coord]
  have houtev : ∀ y, Φ ∘ W.outCollar =ᶠ[𝓝 (y, 0)] W'.outCollar ∘ Prod.map σ₁ id := fun y => by
    filter_upwards [(continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds (show (halfLineCoord ∘ Prod.snd) ((y, 0) : Y.Collar) < du₀ by
        simpa using hdu₀))] with q (hq : halfLineCoord q.2 < du₀)
    obtain ⟨x, z⟩ := q
    rcases (halfLineCoord_nonneg z).eq_or_lt with hz | hz
    · obtain rfl := halfLineCoord_eq_zero.1 hz.symm
      exact hΦ1 x
    set t := halfLineCoord z with ht_def
    obtain ⟨b1, b2, b3, b4, b5⟩ := hbdu
    have htI : 1 - t ∈ Ioo (c + m / 4) 1 := ⟨by linarith, by linarith⟩
    have hw : W.outCollar (x, z) = Pu.toFun (x, 1 - t) := by
      rw [hPu x t ⟨hz, by linarith⟩, ht_def, halfLineMk_coord]
    have hft : f (W.outCollar (x, z)) = 1 - t := by
      rw [hw]; exact Pu.apply_toFun _ ⟨trivial, htI⟩
    show Φ (W.outCollar (x, z)) = W'.outCollar (σ₁ x, z)
    rw [hΦhi _ (by rw [hft]; exact htI), hw,
      hΦuP x _ htI (by simp only [κu]; rw [hμ1 _ (by linarith)]; ring), hχhi _ (by linarith),
      hPu' _ t ⟨hz, by linarith⟩, ht_def, halfLineMk_coord]
  have hfs : Continuous f := B.standard.adapted.isMorse.1.continuous
  have hl0 : ∀ p : X.Collar, IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞
      (W'.inCollar ∘ Prod.map σ₀ id) p := fun p =>
    ((σ₀.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
      (W'.isLocalDiffeomorph_inCollar _)
  have hl1 : ∀ p : Y.Collar, IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞
      (W'.outCollar ∘ Prod.map σ₁ id) p := fun p =>
    ((σ₁.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
      (W'.isLocalDiffeomorph_outCollar _)
  have hΦloc : ∀ w, IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ Φ w ∧
      PreservesOrientationAt W.orientation W'.orientation Φ w := by
    intro w
    rcases hregion w with hw | hw | hw | hw | hw
    · obtain ⟨x, rfl⟩ := hzero w hw
      have hd := W.isLocalDiffeomorph_inCollar (x, 0)
      have hl : IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ Φ (W.inCollar (x, 0)) :=
        hd.of_comp_right ((hl0 _).congr_of_eventuallyEq (hinev x))
      refine ⟨hl, (show PreservesOrientationAt _ _ W.inCollar (x, 0) from
        W.isOrientationPreserving_inCollar _).of_comp_right ?_ (hl.mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))⟩
      exact PreservesOrientationAt.congr (W'.isOrientationPreserving_inCollar.comp
        (hσ₀.prodMap (isOrientationPreserving_id _) (σ₀.mdifferentiable (by simp))
          mdifferentiable_id)
        (W'.isLocalDiffeomorph_inCollar.mdifferentiable (by simp))
        ((σ₀.mdifferentiable (by simp)).prodMap mdifferentiable_id) (x, 0)) (hinev x)
    · obtain ⟨y, rfl⟩ := hone w hw
      have hd := W.isLocalDiffeomorph_outCollar (y, 0)
      have hl : IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ Φ (W.outCollar (y, 0)) :=
        hd.of_comp_right ((hl1 _).congr_of_eventuallyEq (houtev y))
      refine ⟨hl, preservesOrientationAt_neg_neg_iff.1 ?_⟩
      refine (show PreservesOrientationAt _ _ W.outCollar (y, 0) from
        W.isOrientationReversing_outCollar _).of_comp_right ?_ (hl.mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))
      exact PreservesOrientationAt.congr
        ((show IsOrientationPreserving Y'.collarOrientation (-W'.orientation) W'.outCollar from
          W'.isOrientationReversing_outCollar).comp
        (hσ₁.prodMap (isOrientationPreserving_id _) (σ₁.mdifferentiable (by simp))
          mdifferentiable_id)
        (W'.isLocalDiffeomorph_outCollar.mdifferentiable (by simp))
        ((σ₁.mdifferentiable (by simp)).prodMap mdifferentiable_id) (y, 0)) (houtev y)
    · have hev : Φ =ᶠ[𝓝 w] Φl :=
        eventually_of_mem ((isOpen_Ioo.preimage hfs).mem_nhds hw) fun v hv => hΦlo v hv
      exact ⟨(hΦl w hw).2.1.congr_of_eventuallyEq hev, (hΦl w hw).2.2.congr hev⟩
    · have hev : Φ =ᶠ[𝓝 w] T :=
        eventually_of_mem ((isOpen_Ioo.preimage hfs).mem_nhds hw) fun v hv => hΦmid v hv
      exact ⟨(hTf w (hsubm hw)).2.1.congr_of_eventuallyEq hev,
        (hTf w (hsubm hw)).2.2.1.congr hev⟩
    · have hev : Φ =ᶠ[𝓝 w] Φu :=
        eventually_of_mem ((isOpen_Ioo.preimage hfs).mem_nhds hw) fun v hv => hΦhi v hv
      exact ⟨(hΦu w hw).2.1.congr_of_eventuallyEq hev, (hΦu w hw).2.2.congr hev⟩
  refine ⟨σ₀, hσ₀, σ₁.symm, IsOrientationPreserving.symm_diffeomorph hσ₁, ?_⟩
  rw [Bord.homMk_comp_ofDiffeomorph, Bord.ofDiffeomorph_comp_homMk]
  refine Bord.homMk_sound ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun w => (hΦloc w).1) hbij,
    fun w => (hΦloc w).2, fun x => hinev x, fun y => ?_⟩
  exact houtev y

end Canon.TQFT
