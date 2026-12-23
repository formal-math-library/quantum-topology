import Canon.Other.Proofs.Lemmas.Knot.Isotopy.LinkWindow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Exists
import Canon.Other.Proofs.Lemmas.Skein.Slide.HumpIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Slide.StaircaseWindows

/-!
# Turning the two caps of a band sum into the corners of a staircase

In each of its two windows the band sum follows a cap. The cap moves to the corner of the
staircase through arcs with a hump in height, clear of the rest of the band sum, of the parallel of
the second curve below the band and of the spectators.

## Main results

* `Canon.Skein.Slide.SlideData.exists_lowerCorner`,
  `Canon.Skein.Slide.SlideData.exists_upperCorner`: the moves of the two caps.
-/

noncomputable section

open Real Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Slide

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### The moving points -/

/-- A moving point stays in the cube, and in every convex set of heights over the band that holds
both of its ends. -/
lemma humpMove_mem_cube {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 2) {p q : ℝ → ℝ × ℝ} {ζ : ℝ → ℝ}
    (δ s : ℝ) {u : ℝ} (hζ : ζ u ∈ Icc (0 : ℝ) 2) {J : Set ℝ} (hJ : Convex ℝ J)
    (hJ2 : J ⊆ Icc (-2) 2) (hp : |(p u).1| ≤ 2 ∧ (p u).2 ∈ J)
    (hq : |(q u).1| ≤ 2 ∧ (q u).2 ∈ J) :
    humpMove δ η p q ζ s u ∈ bandCube ∧ humpMove δ η p q ζ s u 1 ∈ J := by
  obtain ⟨a, a'⟩ := humpStage_mem 1 s
  have h : (humpMove δ η p q ζ s u 0, humpMove δ η p q ζ s u 1) ∈ Icc (-2 : ℝ) 2 ×ˢ J := by
    rw [humpMove_plane]
    exact ((convex_Icc (-2) 2).prod hJ) ⟨abs_le.1 hp.1, hp.2⟩ ⟨abs_le.1 hq.1, hq.2⟩
      (by linarith) a (by ring)
  have hz := humpMove_height (p := p) (q := q) (δ := δ) hη.1 hη.2 s hζ
  refine ⟨fun k => ?_, h.2⟩
  fin_cases k
  · exact abs_le.2 h.1
  · exact abs_le.2 (hJ2 h.2)
  · change |humpMove δ η p q ζ s u 2| ≤ 2
    exact abs_le.2 ⟨by linarith [hz.1], hz.2⟩

namespace SlideData

variable {S : Set E} (D : SlideData S)

/-! ### What the moves have to avoid -/

/-- A thin slab of the cube of the band stays clear of a parallel of the second curve below the
band. -/
lemma exists_slab {s : ℝ} (hs : s ∈ Ioc 0 D.width) :
    ∃ m > (0 : ℝ), ∀ t, ∀ q ∈ bandCube, |q 2| ≤ m → D.φ q ≠ D.b t - s • D.vb t := by
  set Z := D.φ ⁻¹' range (fun t => D.b t - s • D.vb t) ∩ bandCube
  have hp : Periodic (fun t => D.b t - s • D.vb t) 1 := fun t => by
    simp only [D.periodic_b t, D.periodic_vb t]
  have hR : IsCompact (range fun t => D.b t - s • D.vb t) :=
    hp.compact_of_continuous one_ne_zero
      (D.smooth_b.continuous.sub (D.smooth_vb.continuous.const_smul s))
  have hZ : IsCompact Z :=
    isCompact_bandCube.inter_left (hR.isClosed.preimage D.smooth_chart.continuous)
  obtain ⟨m, hm, hmle⟩ := hZ.exists_forall_le' (f := fun q : E => |q 2|) (by fun_prop)
    (a := (0 : ℝ)) fun q ⟨⟨t, ht⟩, hq⟩ => abs_pos.2 fun h2 =>
      D.annulus_ne_band s hs t q hq h2 ht.symm
  exact ⟨m / 2, half_pos hm, fun t q hq hle e => by
    have := hmle q ⟨⟨t, e.symm⟩, hq⟩
    linarith⟩

/-- The long part of the first curve meets the cube only at its two edges. -/
lemma edge_a {q : E} (hq : q ∈ bandCube) {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) 1)
    (e : D.φ q = D.a x) : (x < 1 → q 1 = 2) ∧ (1 / 4 < x → q 1 = -2) := by
  obtain ⟨h0, h1, h2⟩ := D.cube_a x q hq e
  obtain ⟨y0, y1⟩ := abs_le.1 h1
  have hq' : q = !₂[-1, q 1, 0] := by
    ext k
    fin_cases k <;> simp [h0, h2]
  rw [hq'] at e
  have hf := D.fract_eq_of_a_side h1 e.symm
  rw [Int.fract_eq_self.2 (show (q 1 + 2) / 16 ∈ Ico (0 : ℝ) 1 from
    ⟨by linarith, by linarith⟩)] at hf
  rcases hx.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨by linarith [hx.1], h⟩] at hf
    exact ⟨fun _ => by linarith [hx.1], fun h' => by linarith⟩
  · rw [Int.fract_one] at hf
    exact ⟨fun h => absurd h (lt_irrefl 1), fun _ => by linarith⟩

/-- The long part of the second curve meets the cube only at its two edges. -/
lemma edge_b {q : E} (hq : q ∈ bandCube) {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) 1)
    (e : D.φ q = D.b x) : (x < 1 → q 1 = -2) ∧ (1 / 4 < x → q 1 = 2) := by
  obtain ⟨h0, h1, h2⟩ := D.cube_b x q hq e
  obtain ⟨y0, y1⟩ := abs_le.1 h1
  have hq' : q = !₂[1, q 1, 0] := by
    ext k
    fin_cases k <;> simp [h0, h2]
  rw [hq'] at e
  have hf := D.fract_eq_of_b_side h1 e.symm
  rw [Int.fract_eq_self.2 (show (2 - q 1) / 16 ∈ Ico (0 : ℝ) 1 from
    ⟨by linarith, by linarith⟩)] at hf
  rcases hx.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨by linarith [hx.1], h⟩] at hf
    exact ⟨fun _ => by linarith [hx.1], fun h' => by linarith⟩
  · rw [Int.fract_one] at hf
    exact ⟨fun h => absurd h (lt_irrefl 1), fun _ => by linarith⟩

/-! ### One corner -/

/-- **One corner**: a component that runs in a window in the plane of the band along `q` moves to
the arc `p` at the height `ζ`, if the arcs between stay clear of the rest of the link. -/
lemma exists_cornerMove (N : Link) (k : Fin N.numComponents) (r : ℝ) {η : ℝ} (hη : 0 < η)
    {p q : ℝ → ℝ × ℝ} {ζ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hζ : ContDiff ℝ ∞ ζ) (hp' : ∀ t, deriv p t ≠ 0) (hq' : ∀ t, deriv q t ≠ 0)
    {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    (hpq : ∀ t, t < 1 / 30 ∨ 1 - 1 / 30 < t → p t = q t)
    (hζ0 : ∀ t, t ≤ 1 / 30 ∨ 1 - 1 / 30 ≤ t → ζ t = 0)
    (hmid : ∀ t ∈ Icc (1 / 30 : ℝ) (1 - 1 / 30), p t ∈ K ∧ q t ∈ K)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, t < 1 / 30 ∨ 1 - 1 / 30 < t → p t ∉ K)
    (hcross : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b → p a = p b → ζ a < ζ b)
    (hinj : InjOn q (Icc 0 1))
    (hN : ∀ u ∈ Icc (0 : ℝ) 1, N.curve k (r + u / 10) = D.φ !₂[(q u).1, (q u).2, 0])
    (hclear : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ v ∈ Ioo (1 / 10 : ℝ) 1, D.φ (humpMove (1 / 30) η p q ζ s u) ≠ N.curve k (r + v)) ∧
      ∀ i, i ≠ k → ∀ t, D.φ (humpMove (1 / 30) η p q ζ s u) ≠ N.curve i t) :
    ∃ (N' : Link) (e : Fin N.numComponents ≃ Fin N'.numComponents) (ψ : AmbientIsotopy),
      (∀ i, i ≠ k → N'.curve (e i) = N.curve i) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, N'.curve (e k) (r + u / 10) = D.φ !₂[(p u).1, (p u).2, ζ u]) ∧
      (∀ v ∈ Ioo (1 / 10 : ℝ) 1, N'.curve (e k) (r + v) = N.curve k (r + v)) ∧
      ∀ i t, ψ.toFun 1 (N.curve i t) = N'.curve (e i) t := by
  have h30 : (0 : ℝ) < 1 / 30 := by norm_num
  have h30' : (1 / 30 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ → E, H = humpMove (1 / 30) η p q ζ := ⟨_, rfl⟩
  have hHc : ContDiff ℝ ∞ (uncurry H) := hH ▸ contDiff_humpMove hp hq hζ
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → E, G = fun s x => D.φ (H (1 - s) (10 * x)) := ⟨_, rfl⟩
  have hsub : ∀ {x}, x ∈ Icc (0 : ℝ) (1 / 10) → 10 * x ∈ Icc (0 : ℝ) 1 := fun hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hGc : ContDiff ℝ ∞ (uncurry G) := hG ▸
    D.smooth_chart.comp (hHc.comp ((contDiff_const.sub contDiff_fst).prodMk
      (contDiff_const.mul contDiff_snd)))
  have hpqI : InjOn p (Icc 0 1 ∩ {t | t < 1 / 30 ∨ 1 - 1 / 30 < t}) := fun a ha b hb e =>
    hinj ha.1 hb.1 ((hpq a ha.2).symm.trans (e.trans (hpq b hb.2)))
  have hgerm : ∀ s, ∀ x ∈ Icc (0 : ℝ) (1 / 10), x ≤ 1 / 1200 ∨ 1 / 10 - 1 / 1200 ≤ x →
      G s x = N.curve k (r + x) := fun s x hx hends => by
      have hu : 10 * x ≤ 1 / 30 / 2 ∨ 1 - 1 / 30 / 4 ≤ 10 * x :=
        hends.imp (by intro; linarith) (by intro; linarith)
      have hz := hζ0 (10 * x) (hu.imp (by intro; linarith) (by intro; linarith))
      rw [show r + x = r + 10 * x / 10 by ring, hN _ (hsub hx),
        ← hpq _ (hu.imp (by intro; linarith) (by intro; linarith))]
      simp only [hG, hH]
      exact congrArg D.φ (humpMove_of_end h30 h30' hpq _ hu hz)
  have hstart : ∀ x ∈ Icc (0 : ℝ) (1 / 10), G 0 x = N.curve k (r + x) := fun x hx => by
      rw [show r + x = r + 10 * x / 10 by ring, hN _ (hsub hx)]
      simp only [hG, hH, sub_zero, (humpMove_zero_one _).2]
  have hderiv : ∀ s, ∀ x ∈ Ioo (0 : ℝ) (1 / 10), deriv (G s) x ≠ 0 := fun s x hx h => by
      have hne := deriv_humpMove_ne_zero h30 h30' hη hpq hp hq hζ hp' hq' (1 - s) (10 * x)
      have hd : HasDerivAt (G s)
          (fderiv ℝ D.φ (H (1 - s) (10 * x)) ((10 * 1 : ℝ) • deriv (H (1 - s)) (10 * x))) x :=
        hG ▸ (D.smooth_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
          (((hHc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
            (10 * x)).hasDerivAt.scomp x ((hasDerivAt_id' x).const_mul 10))
      rw [hd.deriv] at h
      rw [← hH] at hne
      exact hne ((smul_eq_zero.1
        (D.injective_fderiv _ (h.trans (map_zero _).symm))).resolve_left (by norm_num))
  have hGinj : ∀ s, InjOn (G s) (Icc 0 (1 / 10)) := fun s x hx y hy e => by
      simp only [hG, hH] at e
      have := humpMove_injOn h30 h30' hη hK hpq hmid hend hpqI hcross hinj (1 - s) (hsub hx)
        (hsub hy) (D.injective_chart e)
      linarith
  obtain ⟨N', e, ψ, ho, hk, hψ⟩ := N.exists_ambientIsotopy_window (r := r) (w := 1 / 10)
    (δ := 1 / 1200) (G := G) k (by norm_num) (by norm_num) (by norm_num) hGc hgerm hstart hderiv
    hGinj
    (fun s x hx v hv => by
      simp only [hG, hH]
      exact (hclear (1 - s) _ (hsub hx)).1 v hv)
    (fun s x hx i hi t => by
      simp only [hG, hH]
      exact (hclear (1 - s) _ (hsub hx)).2 i hi t)
  have hfr : ∀ {v : ℝ}, v ∈ Ico (0 : ℝ) 1 → Int.fract (r + v - r) = v := fun hv => by
    rw [add_sub_cancel_left, Int.fract_eq_self.2 hv]
  refine ⟨N', e, ψ, ho, fun u hu => ?_, fun v hv => ?_, hψ⟩
  · rw [hk, windowCurve, hfr ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      if_pos (by linarith [hu.2])]
    simp only [hG, hH, sub_self, (humpMove_zero_one _).1, show 10 * (u / 10) = u by ring]
  · rw [hk, windowCurve, hfr ⟨by linarith [hv.1], hv.2⟩, if_neg (by linarith [hv.1])]

/-! ### The two corners -/

/-- The link with the first curve summed to the second along the caps and the parallel of the
second curve at the depth `s`, with its lower cap turned into the corner. -/
lemma exists_lowerCorner {c d : ℝ → E} (hc : IsBandCap c) (hd : IsBandCap d) (N : Link)
    {k k' : Fin N.numComponents} {s m σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 256)
    (hm : m ∈ Ioc (0 : ℝ) 2)
    (hk : N.curve k = D.sumCurve c d)
    (hk' : N.curve k' = fun t => D.b t - s • D.vb t)
    (hrest : ∀ i, i ≠ k → i ≠ k' → ∀ t, N.curve i t ∈ S)
    (hslab : ∀ t, ∀ q ∈ bandCube, |q 2| ≤ m → D.φ q ≠ D.b t - s • D.vb t) :
    ∃ (N' : Link) (e : Fin N.numComponents ≃ Fin N'.numComponents) (ψ : AmbientIsotopy),
      (∀ i, i ≠ k → N'.curve (e i) = N.curve i) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, N'.curve (e k) (13 / 30 + u / 10) =
        D.φ !₂[(bottomArc σ u).1, (bottomArc σ u).2, 0]) ∧
      (∀ v ∈ Ioo (1 / 10 : ℝ) 1,
        N'.curve (e k) (13 / 30 + v) = D.sumCurve c d (13 / 30 + v)) ∧
      ∀ i t, ψ.toFun 1 (N.curve i t) = N'.curve (e i) t := by
  have hy : ∀ u ∈ Icc (0 : ℝ) 1, (bottomArc σ u).2 ∈ Icc (-2 : ℝ) (-(1 / 2)) := fun u hu => by
    rcases lt_or_ge u (1 / 30) with h | h
    · rw [bottomArc_of_le hσ hσ' h.le]; constructor <;> linarith [hu.1]
    rcases le_or_gt u (29 / 30) with h' | h'
    · obtain ⟨a, b⟩ := bottomArc_middle hσ hσ' ⟨h, h'⟩
      constructor <;> linarith
    · rw [bottomArc_of_ge hσ hσ' h'.le]; constructor <;> linarith [hu.2]
  have hx : ∀ u, |(bottomArc σ u).1| ≤ 2 := fun u => by
    obtain ⟨a, b⟩ := squarePlane_fst_mem (bottomLengths σ u)
    exact abs_le.2 ⟨le_trans (by norm_num) a, le_trans b (by norm_num)⟩
  have hclear : ∀ s', ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ v ∈ Ioo (1 / 10 : ℝ) 1,
        D.φ (humpMove (1 / 30) m (bottomArc σ) (capPlane c) (fun _ => 0) s' u) ≠
          N.curve k (13 / 30 + v)) ∧
      ∀ i, i ≠ k → ∀ t,
        D.φ (humpMove (1 / 30) m (bottomArc σ) (capPlane c) (fun _ => 0) s' u) ≠
          N.curve i t := fun s' u hu => by
    obtain ⟨hP, hy'⟩ := humpMove_mem_cube (ζ := fun _ => 0) (Ioc_subset_Icc_self hm) (1 / 30) s'
      ⟨le_rfl, by norm_num⟩ (convex_Icc (-2 : ℝ) (-(1 / 2)))
      (Icc_subset_Icc le_rfl (by norm_num)) ⟨hx u, hy u hu⟩
      ⟨(capPlane_mem hc hu).1, (capPlane_mem hc hu).2.1⟩ (p := bottomArc σ) (q := capPlane c)
    have hz := humpMove_height (p := bottomArc σ) (q := capPlane c) (δ := 1 / 30) (ζ := fun _ => 0)
      hm.1.le le_rfl s' (t := u) ⟨le_rfl, hm.1.le⟩
    set P := humpMove (1 / 30) m (bottomArc σ) (capPlane c) (fun _ => 0) s' u
    refine ⟨fun v hv h => ?_, fun i hi t h => ?_⟩
    · rw [hk] at h
      rcases lt_or_ge (13 / 30 + v) (14 / 15) with h1 | h1
      · rw [D.sumCurve_right c d ⟨by linarith [hv.1], h1.le⟩] at h
        have := (D.edge_b hP ⟨by linarith [hv.1], by linarith⟩ h).2 (by linarith [hv.1])
        linarith [hy'.2]
      rcases le_or_gt (13 / 30 + v) (31 / 30) with h2 | h2
      · rw [show 13 / 30 + v = 14 / 15 + (10 * v - 5) / 10 by ring,
          D.sumCurve_top c hd ⟨by linarith, by linarith⟩] at h
        have h' := congrArg (fun x : E => x 1) (D.injective_chart h)
        obtain ⟨-, q0, -⟩ := capPlane_mem hd (show 10 * v - 5 ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith, by linarith⟩)
        simp at h'
        linarith [hy'.2, q0.2]
      · rw [show 13 / 30 + v = v - 17 / 30 + 1 by ring, D.periodic_sumCurve,
          D.sumCurve_left c d ⟨by linarith, by linarith [hv.2]⟩] at h
        have := (D.edge_a hP ⟨by linarith, by linarith [hv.2]⟩ h).1 (by linarith [hv.2])
        linarith [hy'.2]
    · by_cases hik : i = k'
      · rw [hik, hk'] at h
        exact hslab t P hP (abs_le.2 ⟨by linarith [hz.1, hm.1], hz.2⟩) h
      · exact disjoint_left.1 D.spectators_cube ⟨P, hP, rfl⟩ (h ▸ hrest i hi hik t)
  obtain ⟨N', e, ψ, ho, hw, hout, hψ⟩ := D.exists_cornerMove N k (13 / 30) hm.1
    (p := bottomArc σ) (q := capPlane c) (ζ := fun _ => 0)
    (K := {v | v.2 ∈ Icc (-(19 / 10) : ℝ) (-(1 / 2))})
    (contDiff_bottomArc σ) (contDiff_capPlane hc.contDiff) contDiff_const
    (deriv_bottomArc_ne_zero hσ hσ')
    (deriv_capPlane_ne_zero hc.contDiff hc.apply_two hc.deriv_ne_zero)
    ((convex_Icc _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
    (fun t h => by
      rcases h with h | h
      · rw [bottomArc_of_le hσ hσ' h.le, capPlane_of_le hc h.le]
      · rw [bottomArc_of_ge hσ hσ' (by linarith), capPlane_of_ge hc (by linarith)])
    (fun _ _ => rfl)
    (fun t ht => by
      have ht' : t ∈ Icc (1 / 30 : ℝ) (29 / 30) := ⟨ht.1, by linarith [ht.2]⟩
      obtain ⟨a, b⟩ := bottomArc_middle hσ hσ' ht'
      obtain ⟨-, q0, q1⟩ := capPlane_mem hc (show t ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact ⟨⟨a, by linarith⟩, ⟨q1 ht', q0.2⟩⟩)
    (fun t ht h hK => by
      rcases h with h | h
      · rw [bottomArc_of_le hσ hσ' h.le] at hK
        exact absurd hK.1 (by simp; linarith)
      · rw [bottomArc_of_ge hσ hσ' (by linarith)] at hK
        exact absurd hK.1 (by simp; linarith))
    (fun a _ b _ hab h => absurd (bottomArc_injective hσ hσ' h) hab.ne) (capPlane_injOn hc)
    (fun u hu => by rw [hk, D.sumCurve_bottom hc d hu])
    hclear
  exact ⟨N', e, ψ, ho, hw, fun v hv => (hout v hv).trans (congrFun hk _), hψ⟩

/-- A link with the lower corner, and the upper cap turned into its corner. -/
lemma exists_upperCorner {c d : ℝ → E} (hd : IsBandCap d) (N : Link)
    {k k' : Fin N.numComponents} {η s m σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 256)
    (hη : η ∈ Ioc (0 : ℝ) 2) (hm : m ∈ Ioc 0 η)
    (hbot : ∀ u ∈ Icc (0 : ℝ) 1, N.curve k (13 / 30 + u / 10) =
      D.φ !₂[(bottomArc σ u).1, (bottomArc σ u).2, 0])
    (hk : ∀ v ∈ Ioo (1 / 10 : ℝ) 1, N.curve k (13 / 30 + v) = D.sumCurve c d (13 / 30 + v))
    (hk' : N.curve k' = fun t => D.b t - s • D.vb t)
    (hrest : ∀ i, i ≠ k → i ≠ k' → ∀ t, N.curve i t ∈ S)
    (hclear : ∀ t, ∀ q ∈ bandCube, |q 1| ≤ 19 / 10 → q 2 ∈ Icc 0 η →
      D.φ q ≠ D.b t - s • D.vb t)
    (hslab : ∀ t, ∀ q ∈ bandCube, |q 2| ≤ m → D.φ q ≠ D.b t - s • D.vb t) :
    ∃ (N' : Link) (e : Fin N.numComponents ≃ Fin N'.numComponents) (ψ : AmbientIsotopy),
      (∀ i, i ≠ k → N'.curve (e i) = N.curve i) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, N'.curve (e k) (14 / 15 + u / 10) =
        D.φ !₂[(topArc σ u).1, (topArc σ u).2, topHeight η σ u]) ∧
      (∀ v ∈ Ioo (1 / 10 : ℝ) 1, N'.curve (e k) (14 / 15 + v) = N.curve k (14 / 15 + v)) ∧
      ∀ i t, ψ.toFun 1 (N.curve i t) = N'.curve (e i) t := by
  have hζ0 : ∀ u : ℝ, u ≤ 1 / 30 ∨ 1 - 1 / 30 ≤ u → topHeight η σ u = 0 := fun u hu => by
    rcases hu with hu | hu
    · have e := topTime_of_le hu
      rw [topHeight, topLengths, roundAbs_of_le hσ, abs_of_nonpos (by linarith)]
      · exact fingerHeight_of_nonpos (by simp)
      · rw [abs_of_nonpos (by linarith)]; linarith
    · have e := topTime_of_ge (show 29 / 30 ≤ u by linarith)
      rw [topHeight, topLengths, roundAbs_of_le hσ, abs_of_nonneg (by linarith), e]
      · exact fingerHeight_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)
      · rw [abs_of_nonneg (by linarith)]; linarith
  have hqmem : ∀ u ∈ Icc (0 : ℝ) 1, |-(capPlane d u).1| ≤ 2 ∧
      -(capPlane d u).2 ∈ Ioc (-1 : ℝ) 2 ∧
      (u ∈ Icc (1 / 30 : ℝ) (29 / 30) → -(capPlane d u).2 ≤ 19 / 10) := fun u hu => by
    obtain ⟨q0, ⟨q1, q2⟩, q3⟩ := capPlane_mem hd hu
    exact ⟨by rwa [abs_neg], ⟨by linarith, by linarith⟩, fun h => by linarith [q3 h]⟩
  have hy : ∀ u ∈ Icc (0 : ℝ) 1, (topArc σ u).2 ∈ Ioc (-1 : ℝ) 2 := fun u hu => by
    rcases lt_or_ge u (1 / 30) with h | h
    · rw [topArc_of_le hσ hσ' h.le]; constructor <;> linarith [hu.1]
    rcases le_or_gt u (29 / 30) with h' | h'
    · obtain ⟨a, b⟩ := topArc_middle hσ hσ' ⟨h, h'⟩
      exact ⟨a, by linarith⟩
    · rw [topArc_of_ge hσ hσ' h'.le]; constructor <;> linarith [hu.2]
  have hx : ∀ u, |(topArc σ u).1| ≤ 2 := fun u => by
    obtain ⟨a, b⟩ := squarePlane_fst_mem (topLengths σ u)
    exact abs_le.2 ⟨le_trans (by norm_num) a, le_trans b (by norm_num)⟩
  set q : ℝ → ℝ × ℝ := fun u => -capPlane d u with hqdef
  have hmid : ∀ t ∈ Icc (1 / 30 : ℝ) (1 - 1 / 30),
      topArc σ t ∈ {v : ℝ × ℝ | v.2 ∈ Ioc (-1 : ℝ) (19 / 10)} ∧
        q t ∈ {v : ℝ × ℝ | v.2 ∈ Ioc (-1 : ℝ) (19 / 10)} := fun t ht => by
    have ht' : t ∈ Icc (1 / 30 : ℝ) (29 / 30) := ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨-, q1, q2⟩ := hqmem t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨topArc_middle hσ hσ' ht', ⟨q1.1, q2 ht'⟩⟩
  have hpq : ∀ t, t < 1 / 30 ∨ 1 - 1 / 30 < t → topArc σ t = q t := fun t h => by
    rcases h with h | h
    · rw [topArc_of_le hσ hσ' h.le, hqdef]
      simp [capPlane_of_le hd h.le]
    · rw [topArc_of_ge hσ hσ' (by linarith), hqdef]
      simp [capPlane_of_ge hd (show 29 / 30 ≤ t by linarith)]
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, t < 1 / 30 ∨ 1 - 1 / 30 < t →
      topArc σ t ∉ {v : ℝ × ℝ | v.2 ∈ Ioc (-1 : ℝ) (19 / 10)} := fun t ht h hK => by
    rcases h with h | h
    · rw [topArc_of_le hσ hσ' h.le] at hK
      exact absurd hK.2 (by simp; linarith)
    · rw [topArc_of_ge hσ hσ' (by linarith)] at hK
      exact absurd hK.2 (by simp; linarith)
  have hK : Convex ℝ {v : ℝ × ℝ | v.2 ∈ Ioc (-1 : ℝ) (19 / 10)} :=
    (convex_Ioc _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  refine D.exists_cornerMove N k (14 / 15) hm.1 (p := topArc σ) (q := q) (ζ := topHeight η σ)
    (contDiff_topArc σ) (contDiff_capPlane hd.contDiff).neg (contDiff_topHeight η σ)
    (deriv_topArc_ne_zero hσ hσ')
    (fun t h => deriv_capPlane_ne_zero hd.contDiff hd.apply_two hd.deriv_ne_zero t
      (neg_eq_zero.1 ((deriv.fun_neg (f := capPlane d) (x := t)).symm.trans h)))
    hK hpq hζ0 hmid hend (fun a _ b _ hab h => topArc_cross hσ hσ' hη.1 hab h)
    (fun a ha b hb h => capPlane_injOn hd ha hb (neg_injective h))
    (fun u hu => ?_) (fun s' u hu => ?_)
  · -- the band sum still runs along the opposite cap
    have hv : ∀ v ∈ Ioo (1 / 10 : ℝ) 1, ∀ w, w = 13 / 30 + v ∨ w = 13 / 30 + v - 1 →
        N.curve k w = D.sumCurve c d w := fun v hv w hw => by
      rcases hw with rfl | rfl
      · exact hk v hv
      · rw [(N.periodic k).sub_eq, hk v hv, D.periodic_sumCurve.sub_eq]
    rw [show (q u).1 = -(capPlane d u).1 from rfl, show (q u).2 = -(capPlane d u).2 from rfl,
      ← D.sumCurve_top c hd hu]
    exact hv (1 / 2 + u / 10) ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ (.inl (by ring))
  have hη' : m ∈ Icc (0 : ℝ) 2 := ⟨hm.1.le, hm.2.trans hη.2⟩
  have hζ : topHeight η σ u ∈ Icc (0 : ℝ) η := fingerHeight_mem hη.1.le _
  obtain ⟨hP, hy'⟩ := humpMove_mem_cube hη' (1 / 30) s'
    (show topHeight η σ u ∈ Icc (0 : ℝ) 2 from ⟨hζ.1, hζ.2.trans hη.2⟩)
    (convex_Ioc (-1 : ℝ) 2) (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))
    ⟨hx u, hy u hu⟩ (show |(q u).1| ≤ 2 ∧ (q u).2 ∈ Ioc (-1 : ℝ) 2 from
      ⟨(hqmem u hu).1, (hqmem u hu).2.1⟩) (p := topArc σ)
  refine ⟨fun v hv h => ?_, fun i hi t h => ?_⟩
  · set τ := 14 / 15 + v - 1 with hτ
    rw [show 14 / 15 + v = τ + 1 by ring, N.periodic k] at h
    rcases lt_or_ge τ (13 / 30) with h1 | h1
    · rw [← N.periodic k τ, show τ + 1 = 13 / 30 + (τ + 17 / 30) by ring,
        hk _ ⟨by linarith [hv.1], by linarith⟩,
        show 13 / 30 + (τ + 17 / 30) = τ + 1 by ring, D.periodic_sumCurve,
        D.sumCurve_left c d ⟨by linarith [hv.1], h1.le⟩] at h
      have := (D.edge_a hP ⟨by linarith [hv.1], by linarith⟩ h).2 (by linarith [hv.1])
      linarith [hy'.1]
    rcases le_or_gt τ (16 / 30) with h2 | h2
    · rw [show τ = 13 / 30 + (10 * τ - 13 / 3) / 10 by ring,
        hbot _ ⟨by linarith, by linarith⟩] at h
      have h' := congrArg (fun x : E => x 1) (D.injective_chart h)
      set w := 10 * τ - 13 / 3 with hwdef
      have hw : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hwdef], by linarith [hwdef]⟩
      have hlt : (bottomArc σ w).2 < -1 := by
        rcases lt_or_ge w (1 / 30) with h | h
        · rw [bottomArc_of_le hσ hσ' h.le]; linarith
        rcases le_or_gt w (29 / 30) with h' | h'
        · exact (bottomArc_middle hσ hσ' ⟨h, h'⟩).2
        · rw [bottomArc_of_ge hσ hσ' h'.le]; linarith
      simp at h'
      linarith [hy'.1]
    · rw [show τ = 13 / 30 + (τ - 13 / 30) by ring,
        hk _ ⟨by linarith, by linarith [hv.2]⟩, show 13 / 30 + (τ - 13 / 30) = τ by ring,
        D.sumCurve_right c d ⟨h2.le, by linarith [hv.2]⟩] at h
      have := (D.edge_b hP ⟨by linarith, by linarith [hv.2]⟩ h).1 (by linarith [hv.2])
      linarith [hy'.1]
  · by_cases hik : i = k'
    · rw [hik, hk'] at h
      rcases humpMove_plane_cases (η := m) (ζ := topHeight η σ) hK hpq hmid hend s' hu with
        ⟨-, hin⟩ | ⟨hout, -, -⟩
      · exact hclear t _ hP (abs_le.2 ⟨by linarith [hin.1], hin.2⟩)
          (humpMove_height hm.1.le hm.2 s' hζ) h
      · have hz := humpMove_height (p := topArc σ) (q := q) (δ := 1 / 30) hm.1.le le_rfl s'
          (show topHeight η σ u ∈ Icc 0 m by
            rw [hζ0 u (hout.imp le_of_lt le_of_lt)]; exact ⟨le_rfl, hm.1.le⟩)
        exact hslab t _ hP (abs_le.2 ⟨by linarith [hz.1, hm.1], hz.2⟩) h
    · exact disjoint_left.1 D.spectators_cube ⟨_, hP, rfl⟩ (h ▸ hrest i hi hik t)

end SlideData

end Canon.Skein.Slide

end
