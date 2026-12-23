import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Layers.SlabHomotopy

/-!
# Curves with a common arc

Two simple closed curves with a common arc, which are homotopic off a smaller arc relative to the
common one, have flat lifts differing only by the framing: they can be lifted to knots at the
same heights whose only two critical points lie on the common arc, and then the homotopy never
creates a self-crossing.
-/

noncomputable section

open Module Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

/-- A height of period one with values in the open interval, decreasing between the parameters
`α` and `1 - α` and with a non-zero slope there. -/
theorem exists_decreasing_height {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 2) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Periodic h 1 ∧ (∀ t, h t ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Ioo α (1 - α), deriv h t < 0 := by
  set k := Real.cos (2 * Real.pi * α) with hk
  have hk1 : |k| < 1 := by
    have hs : 0 < Real.sin (2 * Real.pi * α) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * α), abs_nonneg k, sq_abs k]
  have hd : ∀ x, 1 - |k| ≤ 1 - k * Real.cos x := fun x => by
    have := (abs_mul k (Real.cos x)).le.trans
      (mul_le_of_le_one_right (abs_nonneg k) (Real.abs_cos_le_one x))
    linarith [le_abs_self (k * Real.cos x)]
  have hd0 : ∀ x, 0 < 1 - k * Real.cos x := fun x => lt_of_lt_of_le (by linarith) (hd x)
  refine ⟨fun t => 1 / 2 + (1 - |k|) / 4 *
      (Real.sin (2 * Real.pi * t) / (1 - k * Real.cos (2 * Real.pi * t))), ?_, fun t => ?_,
    fun t => ?_, fun t ht => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul
      (((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).div
        (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp
          (contDiff_const.mul contDiff_id)))) fun t => (hd0 _).ne'))
  · simp only [mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · set x := 2 * Real.pi * t
    have hle : |(1 - |k|) / 4 * (Real.sin x / (1 - k * Real.cos x))| ≤ 1 / 4 := by
      rw [abs_mul, abs_div (Real.sin x), abs_of_pos (hd0 x),
        abs_of_nonneg (show 0 ≤ (1 - |k|) / 4 by linarith), div_mul_div_comm,
        div_le_iff₀ (by linarith [hd0 x])]
      nlinarith [Real.abs_sin_le_one x, abs_nonneg (Real.sin x), hd x]
    exact ⟨by linarith [neg_abs_le ((1 - |k|) / 4 * (Real.sin x / (1 - k * Real.cos x)))],
      by linarith [le_abs_self ((1 - |k|) / 4 * (Real.sin x / (1 - k * Real.cos x)))]⟩
  · set x := 2 * Real.pi * t with hx
    have hcos : Real.cos x < k := by
      rcases le_or_gt x Real.pi with hle | hgt
      · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hle
          (by rw [hx]; nlinarith [ht.1, Real.pi_pos])
      · rw [← Real.cos_two_pi_sub x, hk]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
          (by rw [hx]; nlinarith [ht.2, Real.pi_pos])
    have hdt : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hder := (((hdt.sin.div ((hdt.cos.const_mul k).const_sub 1) (hd0 x).ne').const_mul
      ((1 - |k|) / 4)).const_add (1 / 2))
    refine lt_of_eq_of_lt hder.deriv ?_
    refine mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos ?_ (pow_pos (hd0 x) 2))
    have h1 : 2 * Real.pi * (Real.cos x - k) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    calc Real.cos x * (2 * Real.pi) * (1 - k * Real.cos x) -
          Real.sin x * -(k * (-Real.sin x * (2 * Real.pi)))
        = 2 * Real.pi * (Real.cos x - k * (Real.sin x ^ 2 + Real.cos x ^ 2)) := by ring
      _ < 0 := by rw [Real.sin_sq_add_cos_sq, mul_one]; exact h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- Simple closed curves which agree on `[-a, a]` and are homotopic on `[a, 1 - a]` relative to
the ends, off the arc `γ [-α, α]` for some `α < a`, have flat lifts differing by the framing. -/
theorem isFramingMultiple_mk_flatLift_of_sharedArc (hE : finrank ℝ E = 2)
    (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) (γ δ : SimpleClosedCurve I F)
    {α a : ℝ} (hα : 0 < α) (hαa : α < a) (ha : a < 1 / 2)
    (hsame : ∀ t ∈ Icc (-a) a, δ t = γ t) (G : ℝ × ℝ → F)
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc a (1 - a)))
    (havoid : ∀ p ∈ Icc 0 1 ×ˢ Icc a (1 - a), G p ∉ γ.toFun '' Icc (-α) α)
    (hG0 : ∀ t ∈ Icc a (1 - a), G (0, t) = γ t) (hG1 : ∀ t ∈ Icc a (1 - a), G (1, t) = δ t)
    (hGa : ∀ s ∈ Icc (0 : ℝ) 1, G (s, a) = γ a)
    (hGb : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 1 - a) = γ (1 - a)) :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinModule.mk _ _ _ γ.flatLift)
      (SkeinModule.mk _ _ _ δ.flatLift) := by
  have h3 : finrank ℝ (E × ℝ) = 3 := by simp [finrank_prod, hE]
  set oT := thickeningOrientation o
  obtain ⟨h, hh, hper, hmem, hslope⟩ := exists_decreasing_height hα (hαa.trans ha)
  have hd : ∀ c : SimpleClosedCurve I F, Pairwise fun i j : Fin 1 =>
      Disjoint ((fun _ => c) i).range ((fun _ => c) j).range :=
    fun c i j hij => absurd (Subsingleton.elim i j) hij
  let knot : SimpleClosedCurve I F → FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) := fun c =>
    ⟨1, fun _ t => c.verticalBand ⟨h t, hmem t⟩ 1 t,
      isFramedLinkBand_graphLift (fun _ => c) (hd c) (h := fun _ => h) (w := fun _ _ => 1)
        (fun _ => hh) (fun _ => contDiff_const) (fun _ => hper) (fun _ _ => rfl) (fun _ => hmem)
        fun _ _ => one_pos⟩
  have hknot : ∀ c, (knot c).IsIsotopic c.flatLift := fun c =>
    FramedLink.isIsotopic_of_isVerticallyFramed_of_disjoint (L := knot c)
      (fun _ _ => ⟨1, one_pos, rfl⟩) (fun _ => c) (fun _ _ => rfl) (hd c) (Equiv.refl _)
      (h := fun _ => middleHeight) (w := fun _ => 1) (fun _ => one_pos) fun _ => rfl
  let f : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) → Set (SkeinModule oT R A) :=
    fun L => {y | IsFramingMultiple oT R A (SkeinModule.mk oT R A L) y}
  have hiso : ∀ L L', L.IsIsotopic L' → f L = f L' := fun L L' e => by
    simp only [f, SkeinModule.mk_eq_mk_of_isIsotopic e]
  have hfree : ∀ (L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
      (e : Fin L.numComponents ≃ Fin L'.numComponents),
      (∀ i t, L'.curve (e i) t = L.curve i t) → f L = f L' := fun L L' e he => Set.ext fun y =>
    ⟨(mk_isFramingMultiple_of_curve_eq oT R h3 L L' e he).symm.trans,
      (mk_isFramingMultiple_of_curve_eq oT R h3 L L' e he).trans⟩
  suffices he : f (knot γ) = f (knot δ) by
    rw [hiso _ _ (hknot γ), hiso _ _ (hknot δ)] at he
    show SkeinModule.mk oT R A δ.flatLift ∈ f γ.flatLift
    rw [he]
    exact IsFramingMultiple.of_eq rfl
  -- the height separates the moving piece from the points outside it, except those of the core
  set a' := (α + a) / 2 with ha'
  have haa : α < a' ∧ a' < a := ⟨by rw [ha']; linarith, by rw [ha']; linarith⟩
  have hanti : StrictAntiOn h (Icc α (1 - α)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hh.continuous.continuousOn fun x hx => ?_
    exact hslope x (interior_Icc (a := α) (b := 1 - α) ▸ hx)
  have hperk : ∀ (t : ℝ) (k : ℤ), h (t - k) = h t := fun t k => by
    simpa using hper.sub_int_mul_eq (x := t) k
  have hmem_core : ∀ t, γ t ∈ γ.toFun '' Icc (-α) α → ∃ k : ℤ, t - k ∈ Icc (-α) α := by
    rintro t ⟨u, hu, hut⟩
    obtain ⟨n, rfl⟩ := γ.injective_mod u t hut
    exact ⟨n, by simpa using hu⟩
  have hnc : ∀ t ∈ Icc a' (1 - a'), γ t ∉ γ.toFun '' Icc (-α) α := fun t ht hc => by
    obtain ⟨k, hk⟩ := hmem_core t hc
    have h1 : (0 : ℝ) < k := by linarith [hk.2, ht.1]
    have h2 : (k : ℝ) < 1 := by linarith [hk.1, ht.2]
    norm_cast at h1 h2
    omega
  refine invariant_eq_of_pieceHomotopy hiso hfree hE (L := knot γ) (L' := knot δ) (Equiv.refl _)
    (0 : Fin 1) (a := a) (b := 1 - a) (a' := a') (b' := 1 - a') haa.2 (by linarith)
    (by linarith [haa.2]) (by linarith [haa.1]) (fun t ht => (hslope t ⟨?_, ?_⟩).ne)
    (W := (γ.toFun '' Icc (-α) α)ᶜ) ((isCompact_Icc.image
      γ.contMDiff_toFun.continuous).isClosed.isOpen_compl)
    (fun t ht _ => hnc t ht) (fun t ht j u hu heq => not_not.2 ?_) (fun _ => rfl)
    (fun t ht => ?_) (fun j hj => absurd (Subsingleton.elim j _) hj) G hG havoid hG0 hG1 hGa hGb
  · linarith [ht.1, haa.1]
  · linarith [ht.2, haa.1]
  · -- a point of the same height as a moving one lies on the core
    have heq' : h u = h t := congrArg Subtype.val heq
    show γ u ∈ γ.toFun '' Icc (-α) α
    have hnot := hu (Subsingleton.elim (α := Fin 1) j 0)
    set k : ℤ := ⌊u - (1 - a')⌋ + 1 with hk
    have hk1 : -a' ≤ u - k := by
      have := Int.floor_le (u - (1 - a'))
      push_cast [hk]
      linarith
    have hk2 : u - k < 1 - a' := by
      have := Int.lt_floor_add_one (u - (1 - a'))
      push_cast [hk]
      linarith
    have hk3 : u - k ≤ a' := not_lt.1 fun hlt => hnot k ⟨hlt, hk2⟩
    have htI : t ∈ Icc α (1 - α) := ⟨by linarith [ht.1, haa.1], by linarith [ht.2, haa.1]⟩
    rw [← hperk u k] at heq'
    refine ⟨u - k, ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩, ?_⟩
    · have hu' : h (u - k + 1) = h t := (hper _).trans heq'
      have := hanti.injOn ⟨by linarith, by linarith⟩ htI hu'
      linarith [ht.2]
    · have := hanti.injOn ⟨hlt.le, by linarith⟩ htI heq'
      linarith [ht.1]
    · simpa using γ.periodic.sub_int_mul_eq (x := u) k
  · -- the two curves agree off the moving piece
    refine Prod.ext ?_ rfl
    show δ t = γ t
    have := hsame (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [δ.periodic.sub_eq, γ.periodic.sub_eq] at this

end Canon.Skein

end
