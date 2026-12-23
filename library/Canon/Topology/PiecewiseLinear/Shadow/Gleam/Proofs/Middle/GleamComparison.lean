/-
The gleams of line fields matched by a map twisted at the centre of a disc chart.
-/
import Canon.Lemmas.HandleCalculus.LineField.LoopFamily
import Canon.Lemmas.HandleCalculus.LineField.Proofs.ChartIndex
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Existence
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.ImageField

/-!
# Gleams and the twist of a map off one normal disc

Let `G` carry a neighbourhood of a region, off the normal disc over one of its points, to a
neighbourhood of the corresponding region, and let it be, in two positive disc charts at that
point, a family `ρ` of injections of the normal discs over the punctured disc of the sheet.  It
carries pairs with that single singular point to such pairs, and the two gleams differ by the
turning of `ρ`.  In particular, if the gleams of all line fields agree, `ρ` has no turning.

## Main results

* `HandleCalculus.LineField.exists_gleam_sub_eq`: two line fields whose gleams differ by the
  turning.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex Canon

open scoped Real

namespace HandleCalculus.LineField

/-- The point of a chart with the plane coordinates of `q` and the normal coordinate `w`. -/
def movedPoint (q : Fin 4 → ℝ) (w : ℂ) : Fin 4 → ℝ :=
  ![q 0, q 1, w.re, w.im]

theorem normalCoord_movedPoint (q : Fin 4 → ℝ) (w : ℂ) : normalCoord (movedPoint q w) = w := by
  apply Complex.ext <;> simp [normalCoord, movedPoint]

theorem movedPoint_mem {q : Fin 4 → ℝ} (hq : q ∈ Icc (-1 : Fin 4 → ℝ) 1) {w : ℂ}
    (hw : |w.re| ≤ 1 ∧ |w.im| ≤ 1) : movedPoint q w ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  have h₁ := abs_le.1 hw.1
  have h₂ := abs_le.1 hw.2
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
  exacts [hq.1 0, hq.1 1, h₁.1, h₂.1, hq.2 0, hq.2 1, h₁.2, h₂.2]

/-- The planar norm is at most twice the norm of the chart. -/
theorem norm_planeCoord_le (q : Fin 4 → ℝ) : ‖planeCoord q‖ ≤ 2 * ‖q‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h₀ := norm_le_pi_norm q 0
  have h₁ := norm_le_pi_norm q 1
  simp only [planeCoord, Real.norm_eq_abs] at *
  linarith

/-- The normal norm is at most twice the norm of the chart. -/
theorem norm_normalCoord_le (q : Fin 4 → ℝ) : ‖normalCoord q‖ ≤ 2 * ‖q‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h₂ := norm_le_pi_norm q 2
  have h₃ := norm_le_pi_norm q 3
  simp only [normalCoord, Real.norm_eq_abs] at *
  linarith

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {W : SimplicialComplex ℝ E} {W' : SimplicialComplex ℝ F} {ω : W.Orientation 4}
  {ω' : W'.Orientation 4} {X D : Set E} {X' D' : Set F} {k : ℕ}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {f' : (Fin k → ℝ) → F}
  {g : (Fin 4 → ℝ) → E} {g' : (Fin 4 → ℝ) → F} {y₀ : Fin k → ℝ} {r R δ : ℝ}

/-- **Gleams and turning.**  The hypotheses on `G`: off the chosen point it keeps the
polyhedra apart near each interior point of the surface, is piecewise affine near each boundary
point, and in the two charts moves the normal coordinate by `ρ`. -/
theorem exists_gleam_sub_eq (hX : IsFlatSimpleSubpolyhedron X W.space)
    (hX' : IsFlatSimpleSubpolyhedron X' W'.space) (hXW : X ⊆ W.space) (hX'W' : X' ⊆ W'.space)
    (hC : IsCutSurface X D C f) (hD : D ⊆ discPoints X) (hC' : IsCutSurface X' D' C f')
    (hD' : D' ⊆ discPoints X')
    {P : (Fin k → ℝ) → ℝ → Sym2 E}
    (hPB : ∀ y ∈ (C.boundary 2).space,
      IsPushOffAt W.space X C.space (C.boundary 2).space f P y)
    (hP : ∀ y ∈ C.space, y ∉ (C.boundary 2).space → y ≠ y₀ → HasPairs W.space X f C.space P y)
    (h : IsDiscChart W.space X C.space (C.boundary 2).space f g y₀ r)
    (hg : ω.IsPositiveCube g)
    (h' : IsDiscChart W'.space X' C.space (C.boundary 2).space f' g' y₀ r)
    (hg' : ω'.IsPositiveCube g') {G : E → F}
    (hint : ∀ y ∈ C.space, y ∉ (C.boundary 2).space → y ≠ y₀ → ∃ O, IsOpen O ∧ f y ∈ O ∧
      ContinuousOn G (O ∩ W.space) ∧ InjOn G (O ∩ W.space) ∧
      (∀ a ∈ O ∩ (W.space \ X), G a ∈ W'.space \ X') ∧
      ∀ z ∈ C.space, f z ∈ O → G (f z) = f' z)
    (hbd : ∀ y ∈ (C.boundary 2).space, ∃ P₁ P₁', IsPiecewiseAffineBijOn G P₁ P₁' ∧
      IsCompactPolyhedron P₁ ∧ P₁ ⊆ W.space ∧ P₁' ⊆ W'.space ∧ P₁ ∈ 𝓝[W.space] f y ∧
      P₁' ∈ 𝓝[W'.space] G (f y) ∧ (∀ a ∈ P₁, G a ∈ X' ↔ a ∈ X) ∧
      ∀ z ∈ C.space, f z ∈ P₁ → G (f z) = f' z)
    {ρ : ℂ × ℂ → ℂ} (hrR : 2 * r ≤ R) (hδ : 0 < δ)
    (hρ : ContinuousOn ρ ((ball (0 : ℂ) R \ {0}) ×ˢ ball 0 δ))
    (hρi : ∀ u ∈ ball (0 : ℂ) R \ {0}, InjOn (fun z => ρ (u, z)) (ball 0 δ))
    (hρ0 : ∀ u ∈ ball (0 : ℂ) R \ {0}, ρ (u, 0) = 0)
    (hρ1 : ∀ u ∈ ball (0 : ℂ) R \ {0}, ∀ z ∈ ball (0 : ℂ) δ,
      |(ρ (u, z)).re| ≤ 1 ∧ |(ρ (u, z)).im| ≤ 1)
    (hid : ∃ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) δ,
      ρ (r * Complex.exp (2 * π * Complex.I * t), z) = z)
    (hGg : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, planeCoord q ∈ ball (0 : ℂ) R \ {0} →
      normalCoord q ∈ ball (0 : ℂ) δ →
      G (g q) = g' (movedPoint q (ρ (planeCoord q, normalCoord q)))) :
    ∃ (L : RegionLineField ω X D) (L' : RegionLineField ω' X' D'),
      ∀ γ : unitInterval → ℂ, Continuous γ → (∀ t, γ t ∈ ball 0 R \ {0}) → γ 1 = γ 0 →
        ∀ z ∈ ball (0 : ℂ) δ \ {0}, Complex.logChange (fun t => ρ (γ t, z)) =
          ((L'.gleam - L.gleam : ℝ) : ℂ) * Complex.logChange γ := by
  obtain ⟨n, htwist, hturn⟩ := Complex.exists_twist_law h.pos hrR hδ hρ hρi hρ0 hid
  set B := (C.boundary 2).space
  have hBcl : IsClosed B := ((hC.manifold.1.subset fun _ hs => hs.1).isCompact_biUnion
    fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  set P' : (Fin k → ℝ) → ℝ → Sym2 F := fun z s => (P z s).map G
  have hfD : ∀ y ∈ C.space, y ∉ B → f y ∈ discPoints X := fun y hy hyB =>
    hD (hC.interior.mapsTo ⟨hy, hyB⟩)
  have hfD' : ∀ y ∈ C.space, y ∉ B → f' y ∈ discPoints X' := fun y hy hyB =>
    hD' (hC'.interior.mapsTo ⟨hy, hyB⟩)
  have hP' : ∀ y ∈ C.space, y ∉ B → y ≠ y₀ → HasPairs W'.space X' f' C.space P' y := by
    intro y hy hyB hne
    obtain ⟨O, hO, hyO, hGc, hGi, hGX, hGf⟩ := hint y hy hyB hne
    exact hasPairs_image hO hy hyO hXW (fun z hz => (h.mapsTo hz).1) hGc hGX hGi hGf
      (hP y hy hyB hne)
  have hPB' : ∀ y ∈ B, IsPushOffAt W'.space X' C.space B f' P' y := by
    intro y hyB
    obtain ⟨P₁, P₁', hG, hc, hs, hs', hn, hn', hGX, hGf⟩ := hbd y hyB
    exact isPushOffAt_image hG hc hs hs' hn hn' hGX hGf (fun z hz => (h.mapsTo hz).1) hXW
      h.continuousOn_map (IsCutSurface.boundary_subset hyB) (hPB y hyB)
  -- the lifts along the circle and the moved lifts
  obtain ⟨y, hy, hyC, hyne, hfy, hy01⟩ := h.exists_param
  obtain ⟨Lc, hLc⟩ := h.exists_circle_lifts hP hy hyC hyne hfy hy01
  have hfy' : ∀ t, f' (y t) = g' (circlePoint r t) := fun t => by
    obtain ⟨O, -, hyO, -, -, -, hGf⟩ := hint (y t) (hyC t).1 (hyC t).2 (hyne t)
    have hn : ‖(r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)‖ = r := norm_circleParam h.pos t
    have hq : planeCoord (circlePoint r t) ∈ ball (0 : ℂ) R \ {0} := by
      rw [circlePoint, planeCoord_sheetPoint]
      refine ⟨mem_ball_zero_iff.2 (hn.trans_lt (by linarith [h.pos])), fun e => ?_⟩
      rw [mem_singleton_iff.1 e, norm_zero] at hn
      exact h.pos.ne hn
    have hqI : circlePoint r t ∈ Icc (-1 : Fin 4 → ℝ) 1 := sheetPoint_mem (hn.le.trans h.le_one)
    rw [← hGf (y t) (hyC t).1 hyO, hfy, hGg _ hqI hq
      (by rw [circlePoint, normalCoord_sheetPoint]; exact mem_ball_self hδ)]
    congr 1
    rw [circlePoint, normalCoord_sheetPoint, ← circlePoint, hρ0 _ hq]
    funext i
    fin_cases i <;> simp [movedPoint, circlePoint, sheetPoint]
  obtain ⟨ε, hε, hlift⟩ := hLc (min (r / 5) (δ / 3)) (by have := h.pos; positivity)
  set L₂ := Lc + (2 * n : ℤ) * (2 * π * Complex.I)
  have hmoved : ∀ s ∈ Ioc (0 : ℝ) ε, ∃ a b : unitInterval → Fin 4 → ℝ, Continuous a ∧ Continuous b ∧
      (∀ t : unitInterval, a t ∈ Icc (-1) 1 ∧ b t ∈ Icc (-1) 1 ∧ normalCoord (a t) ≠ 0 ∧
        normalCoord (b t) ≠ 0 ∧ P' (y t) s = s(g' (a t), g' (b t))) ∧
      Complex.logChange (fun t => normalCoord (a t) * normalCoord (b t)) = L₂ := by
    intro s hs
    obtain ⟨a, b, ha, hb, hend, hab, hlog⟩ := hlift s hs
    -- the coordinates of one lift
    have hco : ∀ (q : Fin 4 → ℝ) (t : unitInterval), ‖q - circlePoint r t‖ < min (r / 5) (δ / 3) →
        normalCoord q ≠ 0 →
        ‖planeCoord q - r * Complex.exp (2 * π * Complex.I * t)‖ < r / 2 ∧
          planeCoord q ∈ ball (0 : ℂ) R \ {0} ∧ normalCoord q ∈ ball (0 : ℂ) δ \ {0} := by
      intro q t hq hqn
      have h1 := norm_planeCoord_le (q - circlePoint r t)
      have h2 := norm_normalCoord_le (q - circlePoint r t)
      have e1 : planeCoord (q - circlePoint r t) =
          planeCoord q - r * Complex.exp (2 * π * Complex.I * t) := by
        have : planeCoord (q - circlePoint r t) =
            planeCoord q - planeCoord (circlePoint r t) := by
          apply Complex.ext <;> simp [planeCoord]
        rw [this, circlePoint, planeCoord_sheetPoint]
        push_cast
        ring_nf
      have e2 : normalCoord (q - circlePoint r t) = normalCoord q := by
        have : normalCoord (q - circlePoint r t) =
            normalCoord q - normalCoord (circlePoint r t) := by
          apply Complex.ext <;> simp [normalCoord]
        rw [this, circlePoint, normalCoord_sheetPoint, sub_zero]
      rw [e1] at h1
      rw [e2] at h2
      have h5 := min_le_left (r / 5) (δ / 3)
      have h6 := min_le_right (r / 5) (δ / 3)
      have hlt : ‖planeCoord q - r * Complex.exp (2 * π * Complex.I * t)‖ < r / 2 := by
        linarith [h.pos]
      have hn : ‖(r : ℂ) * Complex.exp (2 * π * Complex.I * t)‖ = r := by
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
        simp
      have h7 := norm_sub_norm_le (planeCoord q) ((r : ℂ) * Complex.exp (2 * π * Complex.I * t))
      refine ⟨hlt, ⟨mem_ball_zero_iff.2 (by linarith [h.pos]), fun e => ?_⟩,
        mem_ball_zero_iff.2 (by linarith), hqn⟩
      rw [mem_singleton_iff.1 e, zero_sub, norm_neg, hn] at hlt
      linarith [h.pos]
    have hA := fun t => hco (a t) t (hab t).2.2.1 (hab t).2.2.2.2.1
    have hB := fun t => hco (b t) t (hab t).2.2.2.1 (hab t).2.2.2.2.2.1
    have hmv : ∀ a : unitInterval → Fin 4 → ℝ, Continuous a →
        (∀ t, planeCoord (a t) ∈ ball (0 : ℂ) R \ {0} ∧ normalCoord (a t) ∈ ball (0 : ℂ) δ) →
        Continuous fun t => movedPoint (a t) (ρ (planeCoord (a t), normalCoord (a t))) := by
      intro a ha hm
      have hc := hρ.comp_continuous ((continuous_planeCoord.comp ha).prodMk
        (continuous_normalCoord.comp ha)) fun t => ⟨(hm t).1, (hm t).2⟩
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp only [movedPoint, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      exacts [(continuous_apply (0 : Fin 4)).comp ha, (continuous_apply (1 : Fin 4)).comp ha,
        Complex.continuous_re.comp hc, Complex.continuous_im.comp hc]
    refine ⟨_, _, hmv a ha fun t => ⟨(hA t).2.1, (hA t).2.2.1⟩,
      hmv b hb fun t => ⟨(hB t).2.1, (hB t).2.2.1⟩, fun t => ?_, ?_⟩
    · obtain ⟨ha', hb', -, -, -, -, hPt⟩ := hab t
      refine ⟨movedPoint_mem ha' (hρ1 _ (hA t).2.1 _ (hA t).2.2.1),
        movedPoint_mem hb' (hρ1 _ (hB t).2.1 _ (hB t).2.2.1), ?_, ?_, ?_⟩
      · rw [normalCoord_movedPoint]
        exact fun e => (hA t).2.2.2 (hρi _ (hA t).2.1 (hA t).2.2.1 (mem_ball_self hδ)
          (e.trans (hρ0 _ (hA t).2.1).symm))
      · rw [normalCoord_movedPoint]
        exact fun e => (hB t).2.2.2 (hρi _ (hB t).2.1 (hB t).2.2.1 (mem_ball_self hδ)
          (e.trans (hρ0 _ (hB t).2.1).symm))
      · simp only [P', hPt, Sym2.map_mk, hGg _ ha' (hA t).2.1 (hA t).2.2.1,
          hGg _ hb' (hB t).2.1 (hB t).2.2.1]
    · simp only [normalCoord_movedPoint]
      rw [htwist (fun t => planeCoord (a t)) (fun t => planeCoord (b t))
        (fun t => normalCoord (a t)) (fun t => normalCoord (b t))
        (continuous_planeCoord.comp ha) (continuous_planeCoord.comp hb)
        (continuous_normalCoord.comp ha) (continuous_normalCoord.comp hb)
        (fun t => ⟨(hA t).1, (hB t).1, (hA t).2.2, (hB t).2.2⟩), hlog]
      rcases hend with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact Or.inl (by simp [e₁, e₂])
      · exact Or.inr (by simp [e₁, e₂])
  -- the two line fields
  have hS : ∀ u ∈ closedBall (0 : ℂ) r, ∀ z ∈ C.space,
      z ∈ ({y₀} : Finset (Fin k → ℝ)) → f z = g (sheetPoint u) → z = y₀ :=
    fun _ _ _ _ hz _ => Finset.mem_singleton.1 hz
  have hidx := h.hasIndexAt ω hg (S := {y₀}) hS (P := P) hP hyC hfy (L := Lc)
    (eventually_of_mem (Ioc_mem_nhdsGT hε) fun s hs => by
      obtain ⟨a, b, ha, hb, -, hab, hlog⟩ := hlift s hs
      exact ⟨a, b, ha, hb, fun t => ⟨(hab t).1, (hab t).2.1, (hab t).2.2.2.2⟩, hlog⟩)
  have hidx' := h'.hasIndexAt ω' hg' (S := {y₀})
    (fun _ _ _ _ hz _ => Finset.mem_singleton.1 hz) (P := P') hP' hyC hfy' (L := L₂)
    (eventually_of_mem (Ioc_mem_nhdsGT hε) hmoved)
  have hsing : ↑({y₀} : Finset (Fin k → ℝ)) ⊆ C.space \ B := by simpa using h.mem
  let L : RegionLineField ω X D :=
    { ambientDim := k, surface := C, map := f, singular := {y₀}, pair := P
      index := fun _ => Lc.im / (4 * π)
      surface_manifold := hC.manifold, map_isPL := hC.isPL, map_immersive := hC.immersive
      map_interior := hC.interior, map_boundary := hC.boundary, singular_interior := hsing
      isPushOffAt := fun z hz hne => by
        by_cases hzB : z ∈ B
        · exact hPB z hzB
        · exact pushOff_of_hasPairs hX hXW hC.continuousOn (fun w hw => (h.mapsTo hw).1)
            (hC.immersive z hz) hBcl hz hzB (hfD z hz hzB)
            (hP z hz hzB fun e => hne (Finset.mem_singleton.2 e))
      hasIndexAt := fun z hz => Finset.mem_singleton.1 hz ▸ hidx }
  let L' : RegionLineField ω' X' D' :=
    { ambientDim := k, surface := C, map := f', singular := {y₀}, pair := P'
      index := fun _ => L₂.im / (4 * π)
      surface_manifold := hC'.manifold, map_isPL := hC'.isPL, map_immersive := hC'.immersive
      map_interior := hC'.interior, map_boundary := hC'.boundary, singular_interior := hsing
      isPushOffAt := fun z hz hne => by
        by_cases hzB : z ∈ B
        · exact hPB' z hzB
        · exact pushOff_of_hasPairs hX' hX'W' hC'.continuousOn (fun w hw => (h'.mapsTo hw).1)
            (hC'.immersive z hz) hBcl hz hzB (hfD' z hz hzB)
            (hP' z hz hzB fun e => hne (Finset.mem_singleton.2 e))
      hasIndexAt := fun z hz => Finset.mem_singleton.1 hz ▸ hidx' }
  refine ⟨L, L', fun γ hγ hγm hγl z hz => ?_⟩
  have heq : L'.gleam - L.gleam = n := by
    have hnim : ((2 * n : ℤ) * (2 * π * Complex.I) : ℂ).im = 4 * π * n := by
      simp
      ring
    simp only [RegionLineField.gleam, L, L', L₂, Finset.sum_singleton, Complex.add_im, hnim,
      add_div, mul_div_cancel_left₀ _ (by positivity : (4 * π : ℝ) ≠ 0), add_sub_cancel_left]
  rw [hturn γ hγ hγm hγl z hz, heq, Complex.ofReal_intCast]

end HandleCalculus.LineField

end
