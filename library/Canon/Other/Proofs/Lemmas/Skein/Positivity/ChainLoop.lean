import Canon.Other.Proofs.Lemmas.Skein.Positivity.Patch

/-!
# The loop of an injective chain

A chain of a loop of a diagram which passes no point twice becomes a simple loop when its corner
at the crossing is rounded. The new loop lies near the old one and has the value of the chain.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_chain_loop`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface}

/-- **An injective chain of a loop is nearly a simple loop**, of the same value. -/
theorem exists_chain_loop (D : CurveDiagram S) {i : Fin D.numCurves} (hi : D.isArc i = false)
    {s t : ℝ} (hc : IsLoopCrossing (D.curve i) s t) (hinj : InjOn (D.curve i) (Ico s t))
    {U : Set S.carrier} (hU : IsOpen U) (hsub : D.component i ⊆ U) :
    ∃ G : CurveDiagram S, G.numCurves = 1 ∧ G.IsCrossingless ∧ ∀ j, G.isArc j = false ∧
      G.component j ⊆ U ∧ ∀ x₀ : S.freePoints, RunsIn x₀ (D.curve i) univ →
        RunsIn x₀ (G.curve j) univ ∧
          IsConj (segmentValue x₀ (G.curve j) 0 1) (segmentValue x₀ (D.curve i) s t) := by
  set c := D.curve i
  obtain ⟨hst, hts, hct⟩ := id hc
  have hdom : ∀ x, x ∈ innerDomain (D.isArc i) := fun x => by rw [hi]; trivial
  have hper : Periodic c 1 := D.isTransverse.periodic hi
  have hint : ∀ (x : ℝ) (n : ℤ), c (x + n) = c x := fun x n => by simpa using hper.int_mul n x
  have hcU : ∀ x, c x ∈ U := fun x => hsub ⟨x, by rw [hi]; trivial, rfl⟩
  obtain ⟨φ, m, ρ, W, hWU⟩ := D.exists_strandWindow (hdom t) (hdom (s + 1))
    (hc.swap hper).2.2 (fun h => (hc.swap hper).not_samePlace h.2) (hU.mem_nhds (hcU t))
  have hρ := W.radius_pos
  set δ := min (ρ / 8) ((t - s) / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδρ : 4 * δ < ρ := by linarith [min_le_left (ρ / 8) ((t - s) / 4)]
  have hδt : 4 * δ ≤ t - s := by linarith [min_le_right (ρ / 8) ((t - s) / 4)]
  obtain ⟨q, hq, hlo, hhi, hval⟩ := exists_short_bypass W hδ hδρ hts
  have hlen : s + 1 + δ ≤ t - δ + 1 := by linarith
  have hlh : t - δ < s + 1 + δ := by linarith
  have hlike := (D.isCurveLike_curve i).patch hq hlen (fun x _ => hdom x) hlo hhi
  set g := replacePiece (D.isArc i) (t - δ) (s + 1 + δ) c q
  have hgper : Periodic g 1 := hlike.periodic hi
  have gon : ∀ {x : ℝ} {z : ℤ}, x + z ∈ Ioo (t - δ) (s + 1 + δ) → g x = q (x + z) := fun {x z} h =>
    replacePiece_of_mem hlen (isShift_of_eq_false hi z) h
  have goff : ∀ {x : ℝ}, OffPiece (D.isArc i) (t - δ) (s + 1 + δ) x → g x = c x := fun h =>
    replacePiece_of_offPiece h
  -- the three places of a parameter
  have hoff : ∀ x, OffPiece (D.isArc i) (t - δ) (s + 1 + δ) x →
      ∃ n : ℤ, x + n ∈ Icc (s + δ) (t - δ) ∧ g x = c (x + n) := fun x hx => by
    refine ⟨⌈s + δ - x⌉, ⟨by linarith [Int.le_ceil (s + δ - x)], not_lt.1 fun h => ?_⟩,
      (goff hx).trans (hint x _).symm⟩
    exact hx _ (isShift_of_eq_false hi _) ⟨h, by linarith [Int.ceil_lt_add_one (s + δ - x)]⟩
  have harm : ∀ {r}, (r ∈ Ioo (t - δ) t ∨ r ∈ Ioo (s + 1) (s + 1 + δ)) → ∃ n : ℤ,
      r + n ∈ Ioo s t ∧ r + n ∉ Icc (s + δ) (t - δ) ∧ c (r + n) = c r := fun {r} h => by
    rcases h with h | h
    · refine ⟨0, ⟨?_, ?_⟩, fun h' => ?_, hint r 0⟩
      · push_cast; linarith [h.1]
      · push_cast; linarith [h.2]
      · have := h'.2; push_cast at this; linarith [h.1]
    · refine ⟨-1, ⟨?_, ?_⟩, fun h' => ?_, hint r (-1)⟩
      · push_cast; linarith [h.1]
      · push_cast; linarith [h.2]
      · have := h'.1; push_cast at this; linarith [h.2]
  have hon : ∀ {x}, x ∈ Ioo (t - δ) (s + 1 + δ) →
      (∃ r ∈ Ioo s t, r ∉ Icc (s + δ) (t - δ) ∧ q x = c r) ∨ (q x ∈ U ∧ q x ∉ D.image) :=
    fun {x} hx => by
    rcases hq.cases x hx with ⟨k, r, ⟨rfl, hr⟩, -, he, -⟩ | ⟨⟨w, -, hw⟩, ho⟩
    · obtain ⟨n, h1, h2, h3⟩ := harm hr
      exact .inl ⟨r + n, h1, h2, (h3.trans he).symm⟩
    · exact .inr ⟨hWU ⟨w, hw⟩, ho⟩
  -- it passes no point twice
  have hoffon : ∀ {x y : ℝ} {z : ℤ}, OffPiece (D.isArc i) (t - δ) (s + 1 + δ) x →
      y + z ∈ Ioo (t - δ) (s + 1 + δ) → g x ≠ g y := fun {x y z} hx hy he => by
    obtain ⟨n, hn, hgx⟩ := hoff x hx
    rw [hgx, gon hy] at he
    rcases hon hy with ⟨r, hr, hr', hqr⟩ | ⟨-, ho⟩
    · exact hr' ((hinj ⟨by linarith [hn.1], by linarith [hn.2]⟩ (Ioo_subset_Ico_self hr)
        (he.trans hqr)) ▸ hn)
    · exact ho (he ▸ mem_image.2 ⟨i, _, innerDomain_subset _ (hdom _), rfl⟩)
  have hsimple : ∀ x y, g x = g y → ∃ m : ℤ, y = x + m := fun x y he => by
    rcases offPiece_or_exists (D.isArc i) (t - δ) (s + 1 + δ) x with hx | ⟨z, -, hx⟩ <;>
      rcases offPiece_or_exists (D.isArc i) (t - δ) (s + 1 + δ) y with hy | ⟨z', -, hy⟩
    · obtain ⟨n, hn, hgx⟩ := hoff x hx
      obtain ⟨n', hn', hgy⟩ := hoff y hy
      have := hinj ⟨by linarith [hn.1], by linarith [hn.2]⟩
        ⟨by linarith [hn'.1], by linarith [hn'.2]⟩ (hgx.symm.trans (he.trans hgy))
      exact ⟨n - n', by push_cast; linarith⟩
    · exact absurd he (hoffon hx hy)
    · exact absurd he.symm (hoffon hy hx)
    · by_cases e : x + z = y + z'
      · exact ⟨z - z', by push_cast; linarith⟩
      rw [gon hx, gon hy] at he
      obtain ⟨k, r, l, w, ⟨rfl, hr⟩, ⟨rfl, hw⟩, ⟨-, hr', -⟩, ⟨-, hw', -⟩, hne⟩ :=
        hq.separated _ hx _ hy e he
      obtain ⟨n, h1, -, h3⟩ := harm hr
      obtain ⟨n', h1', -, h3'⟩ := harm hw
      have := hinj (Ioo_subset_Ico_self h1) (Ioo_subset_Ico_self h1')
        (h3.trans (hr'.trans (he.trans (hw'.symm.trans h3'.symm))))
      exact absurd ⟨rfl, n - n', by push_cast; linarith⟩ hne
  -- the diagram
  have hu : ∀ x, x ∈ paramDomain (D.isArc i) := fun x => innerDomain_subset _ (hdom x)
  have hgs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g := by
    have := hlike.contMDiffOn
    rw [eq_univ_of_forall hu] at this
    exact contMDiffOn_univ.1 this
  have hT : IsTransverseMulticurve S (fun _ : Fin 1 => false) (fun _ => g) :=
    ⟨fun _ _ => hgper, fun _ => hgs.contMDiffOn,
      fun _ x _ => hlike.velocity_ne_zero x (hdom x), fun _ h => by simp at h,
      fun _ x _ => hlike.mem_freePoints x (hdom x),
      fun a b x _ y _ e hne => absurd ⟨Subsingleton.elim a b, hsimple x y e⟩ hne,
      fun a b _ x _ y _ _ _ e _ => .inl ⟨Subsingleton.elim a b, hsimple x y e⟩,
      fun _ _ h => by simp at h⟩
  refine ⟨⟨1, fun _ => false, fun _ => g, hT⟩, rfl,
    fun a b x _ y _ e => ⟨Subsingleton.elim a b, hsimple x y e⟩,
    fun _ => ⟨rfl, ?_, fun x₀ hrun => ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    show g x ∈ U
    rcases offPiece_or_exists (D.isArc i) (t - δ) (s + 1 + δ) x with h | ⟨z, -, hm⟩
    · rw [goff h]; exact hcU x
    · rw [gon hm]
      rcases hon hm with ⟨r, -, -, hr⟩ | ⟨hw, -⟩
      exacts [hr ▸ hcU r, hw]
  obtain ⟨hrq, hvq⟩ := hval x₀ (by convert (hrun.2 t trivial).2 using 2; exact W.apply_zero)
  have hrg : RunsIn x₀ g univ := ⟨hgs.continuous.continuousOn, fun x _ => by
    rcases offPiece_or_exists (D.isArc i) (t - δ) (s + 1 + δ) x with h | ⟨z, -, hm⟩
    · rw [goff h]
      exact hrun.2 x trivial
    · rw [gon hm]
      exact hrq.2 _ (Ioo_subset_Icc_self hm)⟩
  refine ⟨hrg, (isConj_segmentValue_period hrg hgper (t - δ)).trans ?_⟩
  have hend : ∀ {x}, x ∈ Icc (s + 1 + δ) (t - δ + 1) → g x = c x := fun {x} hx =>
    goff fun z _ hm => by
      have h0 : (z : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith [hm.2, hx.1]
      have h1 : ((-1 : ℤ) : ℝ) < z := by push_cast; linarith [hm.1, hx.2]
      rw [Int.cast_lt] at h0 h1
      omega
  have hedge : ∀ x ∈ Icc (t - δ) (s + 1 + δ), q x = g x := fun x hx => by
    rcases hx.1.eq_or_lt with rfl | h1
    · rw [← hgper, hend (right_mem_Icc.2 hlen), hlo.eq_of_nhds]
      exact (hper _).symm
    rcases hx.2.eq_or_lt with rfl | h2
    · rw [hend (left_mem_Icc.2 hlen), hhi.eq_of_nhds]
    · rw [gon (z := 0) (by simpa using And.intro h1 h2), Int.cast_zero, add_zero]
  have hout : segmentValue x₀ g (s + 1 + δ) (t - δ + 1) =
      segmentValue x₀ c (s + 1 + δ) (t - δ + 1) :=
    segmentValue_congr (hrun.mono (subset_univ _)) fun x hx =>
      (hend (uIcc_of_le hlen ▸ hx)).symm
  have hI : uIcc (t - δ) (s + 1 + δ) = Icc (t - δ) (s + 1 + δ) := uIcc_of_le hlh.le
  have m' := segmentValue_mul' hrun
  rw [← segmentValue_mul' hrg (t - δ) (s + 1 + δ) (t - δ + 1), hout,
    segmentValue_congr (hI ▸ hrq) (hI ▸ hedge), hvq, mul_assoc, m',
    segmentValue_add_one hrun hper s (t - δ)]
  exact isConj_iff.2 ⟨segmentValue x₀ c s (t - δ), by
    rw [← mul_assoc, m' s (t - δ) t, mul_assoc, mul_inv_cancel, mul_one]⟩

end Canon.MarkedSurface.CurveDiagram
