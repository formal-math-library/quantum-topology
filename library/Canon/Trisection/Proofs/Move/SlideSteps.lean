/-
Neutral steps of cut systems as isotopies and handle slides.
-/
import Canon.Manifold3.Handlebody
import Canon.Other.Proofs.Lemmas.Manifold.BallEmbedding
import Canon.Trisection.Proofs.Move.SideRegion

/-!
# Neutral steps as slides

The replacement of a curve of a maximal cut system by one missing the system is a chain of
isotopies and slides.  The holes of a side of the new curve are put about `0` and about the points
`12 ^ k`, so that the circles of radius `3 * 12 ^ k` about `0` cut it into pairs of pants, two
annuli at the ends apart.

## Main definitions and results

* `HandleCalculus.IsSlideStep`: one curve of a maximal cut system is slid over another.
* `HandleCalculus.reflTransGen_of_isNeutralStep`.
-/

open Set Function Metric Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The points of the plane as complex numbers. -/
private abbrev plane : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

variable {F : Type} [TopologicalSpace F] [ChartedSpace E2 F] {g : ℕ}

/-- The curve `i` is slid over another curve `j`, after which the curves are renumbered: the old
two curves and the band sum bound a pair of pants which meets no further curve. -/
def IsSlideStep (x y : CutVertex g F) : Prop :=
  ∃ (i j : Fin g) (σ : Equiv.Perm (Fin g)) (P : ℂ → F), i ≠ j ∧
    IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ P (Manifold3.discWithHoles 2) ∧
    InjOn P (Manifold3.discWithHoles 2) ∧
    P '' sphere (0 : ℂ) (1 / 4) = (x.curve i).range ∧
    P '' sphere (1 : ℂ) (1 / 4) = (x.curve j).range ∧
    (∀ l, l ≠ i → l ≠ j → Disjoint (P '' Manifold3.discWithHoles 2) (x.curve l).range) ∧
    P '' sphere (0 : ℂ) 3 = (y.curve (σ i)).range ∧
    ∀ l, l ≠ i → (x.curve l).range = (y.curve (σ l)).range

/-- A round annulus which misses the other curves gives an isotopy. -/
theorem isIsotopyStep_of_annulus [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex g F} {i : Fin g}
    {σ : Equiv.Perm (Fin g)} {e : E2 → F} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hloc : ∀ v ∈ closedBall (0 : E2) b \ ball 0 a, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e v)
    (hinj : InjOn e (closedBall (0 : E2) b \ ball 0 a))
    (hmiss : ∀ v ∈ closedBall (0 : E2) b \ ball 0 a, ∀ l, l ≠ i → e v ∉ (x.curve l).range)
    (hxi : e '' sphere 0 a = (x.curve i).range) (hyi : e '' sphere 0 b = (y.curve (σ i)).range)
    (hrest : ∀ l, l ≠ i → (x.curve l).range = (y.curve (σ l)).range) :
    x.IsIsotopyStep y := by
  have hU : IsOpen (⋃ (l) (_ : l ≠ i), (x.curve l).range)ᶜ :=
    (isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
      (x.curve l).isCompact_range.isClosed).isOpen_compl
  obtain ⟨h, hh, he⟩ := exists_isIsotopicToIdIn_sphere_starPoint o (c := (0 : E2)) (ρ := a)
    (z := 0) (r := fun _ => b) hloc hinj hU
    (fun v hv hm => by
      obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
      exact hmiss v hv l hl hm)
    contDiff_const (fun _ => rfl) (fun _ => ha.trans_le hab) (by simpa using ha)
    (fun t s hs h1 h2 => by
      have hn : ‖turnPolar (t, s)‖ = s := by rw [norm_turnPolar, abs_of_pos hs]
      simp only [zero_add, sub_zero, hn] at h1 h2
      simp only [zero_add, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, hn, not_lt]
      exact ⟨h1.elim (fun h => h.trans hab) id, h2.elim id fun h => hab.trans h⟩)
  rw [range_starPoint_const 0 (ha.trans_le hab), hxi, hyi] at he
  refine ⟨h, σ, hh.isCompactlyIsotopicToId, fun l => ?_⟩
  rcases eq_or_ne l i with rfl | hl
  · exact he
  obtain ⟨Φ, -, -, -, rfl, K, -, hKU, hK⟩ := hh
  have hfix : ∀ w ∈ (x.curve l).range, Φ 1 w = w := fun w hw => hK 1 w fun hwK =>
    hKU hwK (mem_iUnion₂.2 ⟨l, hl, hw⟩)
  rw [image_congr hfix, image_id']
  exact hrest l hl

/-- A round disc with two round holes, the second perhaps small, gives a slide. -/
theorem isSlideStep_of_disc {x y : CutVertex g F} {i j : Fin g} {σ : Equiv.Perm (Fin g)}
    {e : E2 → F} {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (hRs : 4 * R ≤ s) (hij : i ≠ j)
    (hloc : ∀ v ∈ (closedBall (0 : E2) (3 * s) \ ball 0 (s / 4)) \ ball (plane s) R,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e v)
    (hinj : InjOn e ((closedBall (0 : E2) (3 * s) \ ball 0 (s / 4)) \ ball (plane s) R))
    (hmiss : ∀ v ∈ (closedBall (0 : E2) (3 * s) \ ball 0 (s / 4)) \ ball (plane s) R,
      ∀ l, l ≠ i → l ≠ j → e v ∉ (x.curve l).range)
    (hxi : e '' sphere 0 (s / 4) = (x.curve i).range)
    (hxj : e '' sphere (plane s) R = (x.curve j).range)
    (hyi : e '' sphere 0 (3 * s) = (y.curve (σ i)).range)
    (hrest : ∀ l, l ≠ i → (x.curve l).range = (y.curve (σ l)).range) :
    IsSlideStep x y := by
  set c : E2 := plane s with hc
  have hcn : ‖c‖ = s := by simp [hc, hs.le]
  obtain ⟨G, hGin, hGout⟩ := exists_radialContraction (n := 2) (a := s / 4) (b := s / 3)
    (δ := 4 * R / s) (by positivity) (by linarith) (by positivity)
    ((div_le_one hs).2 hRs)
  let Tc : E2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ E2 :=
    ⟨Equiv.addRight c, (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩
  let Θ : E2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ E2 := (Tc.symm.trans G).trans Tc
  have hΘ : ∀ v, Θ v = G (v - c) + c := fun v => by
    show G (v + -c) + c = _
    rw [← sub_eq_add_neg]
  have hout : ∀ v, v ∉ closedBall c (s / 3) → Θ v = v := fun v hv => by
    rw [hΘ, hGout _ (fun h => hv (mem_closedBall_iff_norm.2 (mem_closedBall_zero_iff.1 h))),
      sub_add_cancel]
  have hin : ∀ v ∈ closedBall c (s / 4), Θ v - c = (4 * R / s) • (v - c) := fun v hv => by
    rw [hΘ, add_sub_cancel_right,
      hGin _ (mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 hv))]
  have hΘi : Injective (⇑Θ : E2 → E2) := Θ.injective
  have hstay : ∀ v ∈ closedBall c (s / 3), Θ v ∈ closedBall c (s / 3) := fun v hv => by
    by_contra hn
    exact hn (by rwa [hΘi (hout _ hn)])
  have hnorm : ∀ v ∈ closedBall c (s / 3), 2 * s / 3 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * s / 3 := fun v hv => by
    have h := (abs_norm_sub_norm_le v c).trans (mem_closedBall_iff_norm.1 hv)
    rw [hcn, abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  set A : Set E2 := closedBall 0 (3 * s) \ ball 0 (s / 4) with hA
  have hΘA : ∀ v ∈ A \ ball c (s / 4), Θ v ∈ A \ ball c R := fun v hv => by
    refine ⟨?_, fun hm => hv.2 ?_⟩
    · by_cases hvb : v ∈ closedBall c (s / 3)
      · obtain ⟨h1, h2⟩ := hnorm _ (hstay v hvb)
        exact ⟨mem_closedBall_zero_iff.2 (by linarith),
          fun h => by linarith [mem_ball_zero_iff.1 h]⟩
      · rw [hout v hvb]
        exact hv.1
    -- the small disc comes from the round one
    have hmem : c + (s / (4 * R)) • (Θ v - c) ∈ ball c (s / 4) := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      calc s / (4 * R) * ‖Θ v - c‖ < s / (4 * R) * R :=
            mul_lt_mul_of_pos_left (mem_ball_iff_norm.1 hm) (by positivity)
        _ = s / 4 := by field_simp
    rw [show v = c + (s / (4 * R)) • (Θ v - c) from hΘi ?_]
    · exact hmem
    rw [← sub_left_inj (a := c), hin _ (ball_subset_closedBall hmem), add_sub_cancel_left,
      smul_smul, show 4 * R / s * (s / (4 * R)) = 1 by field_simp, one_smul]
  let m : ℂ ≃L[ℝ] E2 :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne')).trans plane.toContinuousLinearEquiv
  have hm : ∀ z, m z = plane (s • z) := fun z => rfl
  have hmn : ∀ z w, ‖m z - m w‖ = s * ‖z - w‖ := fun z w => by
    rw [hm, hm, ← map_sub, LinearIsometryEquiv.norm_map, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hs.le]
  have hm0 : m 0 = 0 := map_zero m
  have hm1 : m 1 = c := by
    rw [hm, hc]
    simp
  have hmimg : ∀ (w : ℂ) (t : ℝ), m '' sphere w t = sphere (m w) (s * t) := fun w t => by
    ext v
    obtain ⟨z, rfl⟩ := m.surjective v
    rw [m.injective.mem_set_image, mem_sphere_iff_norm, mem_sphere_iff_norm, hmn,
      mul_right_inj' hs.ne']
  have hmD : ∀ z ∈ Manifold3.discWithHoles 2, m z ∈ A \ ball c (s / 4) := fun z hz => by
    have h0 := hz.2 0 (by norm_num)
    have h1 := hz.2 1 (by norm_num)
    have e0 := hmn z 0
    have e1 := hmn z 1
    have h3 := hz.1
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at h0 h1 h3 e0
    rw [hm0, sub_zero] at e0
    rw [hm1] at e1
    refine ⟨⟨?_, fun h => ?_⟩, fun h => ?_⟩
    · rw [mem_closedBall_zero_iff, e0]
      nlinarith
    · rw [mem_ball_zero_iff, e0] at h
      nlinarith
    · rw [mem_ball_iff_norm, e1] at h
      nlinarith
  have hsph : ∀ t, (∀ v ∈ sphere (0 : E2) t, v ∉ closedBall c (s / 3)) →
      Θ '' sphere 0 t = sphere 0 t := fun t h => by
    rw [image_congr fun v hv => hout v (h v hv), image_id']
  refine ⟨i, j, σ, e ∘ Θ ∘ m, hij, fun z => ?_, ?_, ?_, ?_, fun l hli hlj => ?_, ?_, hrest⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (m.toDiffeomorph.isLocalDiffeomorph z.1)
        (Θ.isLocalDiffeomorph _))
      (hloc _ (hΘA _ (hmD z z.2)))
  · exact hinj.comp (hΘi.comp m.injective).injOn fun z hz => hΘA _ (hmD z hz)
  · rw [image_comp, image_comp, hmimg, hm0, show s * (1 / 4) = s / 4 by ring,
      hsph _ fun v hv hvc => by linarith [(hnorm v hvc).1, mem_sphere_zero_iff_norm.1 hv], hxi]
  · rw [image_comp, image_comp, hmimg, hm1, ← hxj, show s * (1 / 4) = s / 4 by ring]
    refine congrArg _ (Subset.antisymm ?_ fun v hv => ?_)
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_sphere_iff_norm, hin v (sphere_subset_closedBall hv), norm_smul,
        mem_sphere_iff_norm.1 hv, Real.norm_of_nonneg (by positivity)]
      field_simp
    have hw : c + (s / (4 * R)) • (v - c) ∈ sphere c (s / 4) := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, mem_sphere_iff_norm.1 hv,
        Real.norm_of_nonneg (by positivity)]
      field_simp
    refine ⟨_, hw, ?_⟩
    rw [← sub_left_inj (a := c), hin _ (sphere_subset_closedBall hw), add_sub_cancel_left,
      smul_smul, show 4 * R / s * (s / (4 * R)) = 1 by field_simp, one_smul]
  · refine disjoint_left.2 fun w ⟨z, hz, e'⟩ hw => hmiss _ (hΘA _ (hmD z hz)) l hli hlj ?_
    rw [← e'] at hw
    exact hw
  · rw [image_comp, image_comp, hmimg, hm0, mul_comm s 3,
      hsph _ fun v hv hvc => by linarith [(hnorm v hvc).2, mem_sphere_zero_iff_norm.1 hv], hyi]

namespace IsSlideChart

variable {n : ℕ} {x y : CutVertex g F} {T : SimpleClosedCurve (𝓡 2) F} {idx : Fin n → Fin g}
  {q : Fin n → E2} {R r : ℝ} {e : E2 → F}

/-- Closed regions of the side which meet inner circles only where they are allowed to. -/
theorem injOn_of_subset (h : IsSlideChart x T idx q R e) {j : Fin n} {A : Set E2}
    (hA : A ⊆ openHoledDisc q R ∪ sphere (q j) R) : InjOn e A := fun u hu v hv huv => by
  rcases hA hu with hu | hu <;> rcases hA hv with hv | hv
  · exact h.injOn hu hv huv
  · exact absurd ((h.image_inner j).le (mem_image_of_mem e hv))
      (huv ▸ (h.notMem u hu).1 (idx j))
  · exact absurd ((h.image_inner j).le (mem_image_of_mem e hu))
      (huv.symm ▸ (h.notMem v hv).1 (idx j))
  · exact h.injOn_inner j hu hv huv

/-- Such a region misses the other curves. -/
theorem notMem_of_subset (h : IsSlideChart x T idx q R e) {j : Fin n} {A : Set E2}
    (hA : A ⊆ openHoledDisc q R ∪ sphere (q j) R) {v : E2} (hv : v ∈ A) {l : Fin g}
    (hl : l ≠ idx j) : e v ∉ (x.curve l).range := fun hm => by
  rcases hA hv with hv | hv
  · exact (h.notMem v hv).1 l hm
  · exact disjoint_left.1 (x.isCutSystem.1 hl) hm
      ((h.image_inner j).le (mem_image_of_mem e hv))

end IsSlideChart

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F]

/-- A neutral step is a chain of isotopies and slides. -/
theorem reflTransGen_of_isNeutralStep (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex g F}
    (h : x.IsNeutralStep y) :
    Relation.ReflTransGen (fun a b => a.IsIsotopyStep b ∨ IsSlideStep a b) x y := by
  classical
  rcases h with h | ⟨i, σ, hi, hrest⟩
  · exact .single (.inl h)
  set T := y.curve (σ i) with hT
  have hxT : ∀ l, Disjoint (x.curve l).range T.range := fun l => by
    rcases eq_or_ne l i with rfl | hl
    · exact hi
    · exact hrest l hl ▸ y.isCutSystem.1 fun he => hl (σ.injective he)
  have hy : IsPreconnected (replacedSet x T i)ᶜ := by
    have : replacedSet x T i = ⋃ l, (y.curve l).range := by
      refine Subset.antisymm (union_subset (subset_iUnion_of_subset (σ i) subset_rfl)
        (iUnion₂_subset fun l hl => (hrest l hl).le.trans (subset_iUnion_of_subset _ subset_rfl)))
        (iUnion_subset fun l => ?_)
      obtain ⟨l, rfl⟩ := σ.surjective l
      rcases eq_or_ne l i with rfl | hl
      · exact subset_union_left
      · exact fun w hw => .inr (mem_iUnion₂.2 ⟨l, hl, (hrest l hl).ge hw⟩)
    rw [this]
    exact y.isCutSystem.2.isPreconnected
  obtain ⟨p, hp⟩ : ((⋃ l, (x.curve l).range)ᶜ \ T.range).Nonempty :=
    nonempty_iff_ne_empty.2 fun he => x.maximal T hxT (he ▸ isPreconnected_empty)
  obtain ⟨n, idx, hlay⟩ :=
    x.exists_sideChart o hxT (IsCutSystem.not_boundsDisc o y.isCutSystem (σ i)) hp
  set s : ℕ → ℝ := fun k => 12 ^ k / 12 ^ n with hs
  have hs0 : ∀ k, 0 < s k := fun k => by positivity
  have hs12 : ∀ k l, k < l → 12 * s k ≤ s l := fun k l hkl => by
    rw [hs, ← mul_div_assoc, ← pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkl) (by positivity)
  have hmono : ∀ k l, k ≤ l → s k ≤ s l := fun k l hkl =>
    div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkl) (by positivity)
  have hs1 : ∀ k, k < n → 12 * s k ≤ 1 := fun k hk =>
    (hs12 k n hk).trans_eq (div_self (by positivity))
  have hsn : ∀ k, k ≤ n → s k ≤ 1 := fun k hk => (hmono k n hk).trans_eq (div_self (by positivity))
  set pos : ℕ → E2 := fun k => if k = 0 then 0 else plane (s k) with hpos
  have hposn : ∀ k, ‖pos k‖ ≤ s k ∧ (k ≠ 0 → ‖pos k‖ = s k) := fun k => by
    by_cases hk : k = 0
    · simp [hpos, hk, (hs0 0).le]
    · simp [hpos, hk, abs_of_pos (hs0 k)]
  have hfar : ∀ k l, k < l → 4 * s 0 ≤ dist (pos l) (pos k) := fun k l hkl => by
    have h1 : s l = ‖pos l‖ := ((hposn l).2 (by omega)).symm
    have h2 := norm_sub_norm_le (pos l) (pos k)
    rw [dist_eq_norm]
    linarith [(hposn k).1, hs12 k l hkl, hmono 0 k (Nat.zero_le _), hs0 0]
  -- the chart of the side for a numbering of the holes
  have hchart : ∀ τ : Equiv.Perm (Fin n), ∃ e : E2 → F,
      IsSlideChart x T idx (fun l => pos (τ l)) (s 0) e := fun τ => by
    obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := hlay (fun l => pos (τ l)) (s 0) (2 * s 0) (hs0 0)
      (by linarith [hs0 0])
      (fun l => ball_subset_ball' (by
        rw [dist_zero_right]
        linarith [(hposn (τ l)).1, hs1 _ (τ l).isLt, hmono 0 (τ l) (Nat.zero_le _), hs0 0]))
      (fun a b hab => ball_disjoint_ball (by
        rcases lt_or_gt_of_ne (fun he => hab (τ.injective (Fin.ext he)) :
          ((τ a : Fin n) : ℕ) ≠ τ b) with hlt | hlt
        · rw [dist_comm]
          linarith [hfar _ _ hlt]
        · linarith [hfar _ _ hlt]))
    exact ⟨e, h1, h2, fun z hz => by
      have := connectedComponentIn_subset _ _ (h3 (mem_image_of_mem e hz))
      exact ⟨fun l hl => this.1 (mem_iUnion.2 ⟨l, hl⟩), this.2⟩,
      h4, h5, fun l => (h6 l).1, fun l => (h6 l).2⟩
  have hball : ∀ (τ : Equiv.Perm (Fin n)) (l : Fin n), ball (pos (τ l)) (2 * s 0) ⊆ ball 0 3 :=
    fun τ l => ball_subset_ball' (by
      rw [dist_zero_right]
      linarith [(hposn (τ l)).1, hs1 _ (τ l).isLt, hmono 0 (τ l) (Nat.zero_le _), hs0 0])
  have hball' : ∀ τ : Equiv.Perm (Fin n),
      Pairwise (Disjoint on fun l => ball (pos (τ l)) (2 * s 0)) := fun τ a b hab =>
    ball_disjoint_ball (by
      rcases lt_or_gt_of_ne (fun he => hab (τ.injective (Fin.ext he)) :
        ((τ a : Fin n) : ℕ) ≠ τ b) with hlt | hlt
      · rw [dist_comm]
        linarith [hfar _ _ hlt]
      · linarith [hfar _ _ hlt])
  have hR : 0 < s 0 ∧ s 0 < 2 * s 0 := ⟨hs0 0, by linarith [hs0 0]⟩
  obtain ⟨e₀, he₀⟩ := hchart 1
  obtain ⟨l₀, hl₀, hl₀u⟩ : ∃! l, idx l = i := by
    refine he₀.existsUnique_hole hxT hy hR.1 hR.2 (hball 1) (hball' 1)
      ⟨plane ((5 / 2 : ℝ) : ℂ), ?_, fun hm => ?_⟩
    · rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, Complex.norm_real]
      norm_num
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    have h1 := (norm_sub_norm_le (plane ((5 / 2 : ℝ) : ℂ)) (pos l)).trans
      (mem_closedBall_iff_norm.1 hl)
    rw [LinearIsometryEquiv.norm_map, Complex.norm_real] at h1
    norm_num at h1
    linarith [(hposn l).1, hs1 _ l.isLt, hmono 0 l (Nat.zero_le _)]
  have : NeZero n := ⟨fun h => absurd l₀.isLt (by omega)⟩
  set τ : Equiv.Perm (Fin n) := Equiv.swap l₀ 0 with hτ
  obtain ⟨e, he⟩ := hchart τ
  set q : Fin n → E2 := fun l => pos (τ l) with hq
  have hq0 : q l₀ = 0 := by simp [hq, hτ, hpos]
  -- the circles replacing the curve
  have hcirc : ∀ k : Fin n, ∃ z : CutVertex g F, (z.curve i).range = e '' sphere 0 (3 * s k) ∧
      ∀ l, l ≠ i → z.curve l = x.curve l := fun k => by
    refine he.exists_cutVertex_circle hxT hy o hR.1 hR.2 (hball τ) (hball' τ) hl₀ hq0
      (by linarith [hmono 0 k (Nat.zero_le _), hs0 0]) (by linarith [hs1 k k.isLt, hs0 k])
      fun l => ?_
    rcases le_or_gt ((τ l : Fin n) : ℕ) k with hle | hlt
    · refine .inl (ball_subset_ball' ?_)
      rw [dist_zero_right]
      linarith [(hposn (τ l)).1, hmono _ _ hle, hmono 0 k (Nat.zero_le _)]
    · refine .inr (ball_disjoint_closedBall ?_)
      rw [dist_zero_right, (hposn (τ l)).2 (by omega)]
      linarith [hs12 _ _ hlt, hmono 0 k (Nat.zero_le _), hs0 k]
  choose z hzi hzl using hcirc
  -- the parts of the side between the circles
  have hann : ∀ a b : ℝ, 0 < a → b ≤ 3 → closedBall (0 : E2) b \ ball 0 a ⊆ closedBall 0 3 :=
    fun a b _ hb v hv => closedBall_subset_closedBall hb hv.1
  have hlast : n - 1 < n := Nat.sub_lt (NeZero.pos n) one_pos
  have hA₀ : closedBall (0 : E2) (3 * s 0) \ ball 0 (s 0) ⊆
      openHoledDisc q (s 0) ∪ sphere (q l₀) (s 0) := fun v hv => by
    have h1 := mem_closedBall_zero_iff.1 hv.1
    rcases (not_lt.1 fun h => hv.2 (mem_ball_zero_iff.2 h)).lt_or_eq with h2 | h2
    swap
    · exact .inr (by rw [hq0, mem_sphere_zero_iff_norm, h2])
    refine .inl ⟨mem_ball_zero_iff.2 (by linarith [hs1 0 (NeZero.pos n)]), fun hm => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    have hl' := mem_closedBall_iff_norm.1 hl
    rcases eq_or_ne ((τ l : Fin n) : ℕ) 0 with h0 | h0
    · have : q l = 0 := (congrArg pos h0).trans (if_pos rfl)
      rw [this, sub_zero] at hl'
      linarith
    · have := norm_sub_norm_le (q l) v
      rw [norm_sub_rev] at hl'
      linarith [(hposn (τ l)).2 h0, hs12 0 (τ l) (Nat.pos_of_ne_zero h0), hs0 0]
  have hA₁ : closedBall (0 : E2) 3 \ ball 0 (3 * s (n - 1)) ⊆
      openHoledDisc q (s 0) ∪ sphere 0 3 := fun v hv => by
    rcases (mem_closedBall_zero_iff.1 hv.1).lt_or_eq with h2 | h2
    swap
    · exact .inr (mem_sphere_zero_iff_norm.2 h2)
    refine .inl ⟨mem_ball_zero_iff.2 h2, fun hm => hv.2 (mem_ball_zero_iff.2 ?_)⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    have hl' := (norm_sub_norm_le v (q l)).trans (mem_closedBall_iff_norm.1 hl)
    linarith [(hposn (τ l)).1, hmono (τ l) (n - 1) (by omega), hmono 0 (n - 1) (Nat.zero_le _),
      hs0 0]
  have hfirst : x.IsIsotopyStep (z 0) := by
    refine isIsotopyStep_of_annulus o (σ := 1) (i := i) hR.1 (by linarith [hs0 0])
      (fun v hv => he.isLocalDiffeomorphAt v
        ⟨hann _ _ hR.1 (by linarith [hsn 0 (Nat.zero_le _)]) hv,
        fun hm => ?_⟩)
      (he.injOn_of_subset hA₀) (fun v hv l hl => he.notMem_of_subset hA₀ hv (hl₀ ▸ hl))
      (by rw [← hq0, he.image_inner l₀, hl₀]) (hzi 0).symm fun l hl => by simp [hzl 0 l hl]
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    rcases hA₀ hv with h1 | h1
    · exact h1.2 (mem_iUnion.2 ⟨l, ball_subset_closedBall hl⟩)
    rcases eq_or_ne l l₀ with rfl | hne
    · exact (mem_ball.1 hl).ne h1
    · exact disjoint_left.1 (hball' τ hne) (ball_subset_ball hR.2.le hl)
        (closedBall_subset_ball hR.2 (sphere_subset_closedBall h1))
  have hfinal : (z ⟨n - 1, hlast⟩).IsIsotopyStep y := by
    refine isIsotopyStep_of_annulus o (σ := σ) (i := i) (e := e)
      (by linarith [hs0 (n - 1)]) (by linarith [hs1 (n - 1) hlast, hs0 (n - 1)])
      (fun v hv => he.isLocalDiffeomorphAt v ⟨hv.1, fun hm => ?_⟩) (fun u hu v hv huv => ?_)
      (fun v hv l hl => ?_) (hzi _).symm he.image_outer fun l hl => by
        rw [hzl _ l hl]
        exact hrest l hl
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      rcases hA₁ hv with h1 | h1
      · exact h1.2 (mem_iUnion.2 ⟨l, ball_subset_closedBall hl⟩)
      · exact (mem_ball.1 (hball τ l (ball_subset_ball hR.2.le hl))).ne h1
    · rcases hA₁ hu with hu | hu <;> rcases hA₁ hv with hv | hv
      · exact he.injOn hu hv huv
      · exact absurd (he.image_outer.le (mem_image_of_mem e hv)) (huv ▸ (he.notMem u hu).2)
      · exact absurd (he.image_outer.le (mem_image_of_mem e hu)) (huv.symm ▸ (he.notMem v hv).2)
      · exact he.injOn_outer hu hv huv
    · rw [hzl _ l hl]
      rcases hA₁ hv with hv | hv
      · exact (he.notMem v hv).1 l
      · exact fun hm => disjoint_left.1 (hxT l) hm (he.image_outer.le (mem_image_of_mem e hv))
  refine (Relation.ReflTransGen.single (.inl hfirst)).trans (.tail ?_ (.inl hfinal))
  suffices hk : ∀ k (hk : k < n),
      Relation.ReflTransGen (fun a b => a.IsIsotopyStep b ∨ IsSlideStep a b) (z 0) (z ⟨k, hk⟩)
    from hk _ hlast
  intro k
  induction k with
  | zero => exact fun _ => .refl
  | succ k ih =>
    intro hk
    refine (ih (by omega)).tail (.inr ?_)
    set j : Fin n := τ.symm ⟨k + 1, hk⟩ with hj
    have hτj : ((τ j : Fin n) : ℕ) = k + 1 := by simp [hj]
    have hqj : q j = plane (s (k + 1)) := (congrArg pos hτj).trans (if_neg (by omega))
    have hjl : j ≠ l₀ := fun he' => by simp [he', hτ] at hτj
    have hs4 : s (k + 1) / 4 = 3 * s k := by
      simp only [hs, pow_succ]
      ring
    have hA : (closedBall (0 : E2) (3 * s (k + 1)) \ ball 0 (s (k + 1) / 4)) \
        ball (plane (s (k + 1))) (s 0) ⊆ openHoledDisc q (s 0) ∪ sphere (q j) (s 0) :=
      fun v hv => by
      rw [← hqj] at hv
      rcases (not_lt.1 fun h => hv.2 (mem_ball.2 h)).lt_or_eq with h2 | h2
      swap
      · exact .inr h2.symm
      have h3 := mem_closedBall_zero_iff.1 hv.1.1
      refine .inl ⟨mem_ball_zero_iff.2 (by linarith [hs1 _ hk, hs0 (k + 1)]), fun hm => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      have h4 : s (k + 1) / 4 ≤ ‖v‖ := not_lt.1 fun h => hv.1.2 (mem_ball_zero_iff.2 h)
      have hl' := (norm_sub_norm_le v (q l)).trans (mem_closedBall_iff_norm.1 hl)
      have hl'' := (norm_sub_norm_le (q l) v).trans
        ((norm_sub_rev _ _).trans_le (mem_closedBall_iff_norm.1 hl))
      rcases lt_trichotomy ((τ l : Fin n) : ℕ) (k + 1) with hlt | heq | hgt
      · linarith [(hposn (τ l)).1, hmono (τ l) k (by omega), hmono 0 k (Nat.zero_le _), hs0 k]
      · obtain rfl : l = j := τ.injective (Fin.ext (heq.trans hτj.symm))
        exact (mem_closedBall.1 hl).not_gt h2
      · linarith [(hposn (τ l)).2 (by omega), hs12 _ _ hgt, hmono 0 (k + 1) (Nat.zero_le _),
          hs0 (k + 1)]
    refine isSlideStep_of_disc (i := i) (j := idx j) (σ := 1) (e := e) hR.1 (hs0 _)
      (by linarith [hs12 0 (k + 1) (by omega), hs0 0]) (fun he' => hjl (hl₀u j he'.symm))
      (fun v hv => ?_) (he.injOn_of_subset hA) (fun v hv l hl hlj => ?_) ?_ ?_ ?_ fun l hl => ?_
    · rcases hA hv with h1 | h1
      · exact he.isLocalDiffeomorphAt v ⟨ball_subset_closedBall h1.1, fun hm => h1.2 <| by
          obtain ⟨l, hl⟩ := mem_iUnion.1 hm
          exact mem_iUnion.2 ⟨l, ball_subset_closedBall hl⟩⟩
      · have hv' : v ∈ ball (q j) (2 * s 0) :=
          closedBall_subset_ball hR.2 (sphere_subset_closedBall h1)
        refine he.isLocalDiffeomorphAt v ⟨ball_subset_closedBall (hball τ j hv'), fun hm => ?_⟩
        obtain ⟨l, hl⟩ := mem_iUnion.1 hm
        rcases eq_or_ne l j with rfl | hne
        · exact (mem_ball.1 hl).ne h1
        · exact disjoint_left.1 (hball' τ hne) (ball_subset_ball hR.2.le hl) hv'
    · rw [hzl _ l hl]
      exact he.notMem_of_subset hA hv hlj
    · rw [hzi, hs4]
    · rw [← hqj, he.image_inner j, hzl _ _ fun he' => hjl (hl₀u j he')]
    · rw [Equiv.Perm.one_apply, hzi]
    · rw [Equiv.Perm.one_apply, hzl _ l hl, hzl _ l hl]

end HandleCalculus

end
