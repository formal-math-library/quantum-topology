import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Topology.Plane.PunctureLoops
import Canon.Other.Proofs.Lemmas.Topology.Plane.Separation

/-!
# Components of the punctured plane cut along cores of bands

The core of a band in the plane has two sides, one bounded, each connected. A component of the
punctured plane minus the cores of disjoint bands is cut out by the sides it contains, and the
ends beyond different sides of one component are different.

## Main definitions

* `Canon.AxisPunctures.sideRegion`: the part of the plane on one side of a core;
* `Canon.AxisPunctures.IsEndIn`: an end in a set;
* `Canon.AxisPunctures.farEnds`: the ends beyond a core, seen from one of its sides.

## Main results

* `Canon.AxisPunctures.exists_sideRegion_eq`: the two sides as images of the disc and its exterior;
* `Canon.AxisPunctures.connectedComponentIn_eq_iInter`: a component from its sides;
* `Canon.AxisPunctures.disjoint_farEnds`, `Canon.AxisPunctures.notMem_farEnds_of_isEndIn`:
  the ends beyond the sides of a component.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Real

namespace Canon.AxisPunctures

variable {n : ℕ} {b : ℝ × ℝ → ℂ}

/-- The core of a band in the plane is a loop. -/
theorem isLoop_core (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) : PlaneCurves.IsLoop fun t => b (t, 0) where
  contDiff := (contMDiff_iff_contDiff.1 hb.contMDiff).comp (contDiff_id.prodMk contDiff_const)
  periodic t := hb.periodic t 0
  inj s t h := by
    obtain ⟨-, m, hm⟩ := hb.injective_mod _ _ h
    exact ⟨m, hm⟩
  deriv_ne t := by
    have hd := ((contMDiff_iff_contDiff.1 hb.contMDiff).differentiable (by simp) (t, 0)).hasFDerivAt
    have h := hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
    rw [show (fun t => b (t, 0)) = b ∘ fun t : ℝ => (id t, (0 : ℝ)) from rfl, h.deriv]
    intro h0
    have hinj := (hb.bijective_mfderiv (t, 0)).1
    rw [mfderiv_eq_fderiv] at hinj
    exact one_ne_zero (congrArg Prod.fst (hinj (h0.trans (map_zero _).symm)))

/-- A motion of the plane, still far out, that carries the unit circle to a core. -/
theorem exists_motion_core (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) :
    ∃ Φ : ℝ → ℂ ≃ₜ ℂ, Continuous (fun p : ℝ × ℂ => Φ p.1 p.2) ∧ (∀ z, Φ 0 z = z) ∧
      (∃ R, ∀ τ z, R < ‖z‖ → Φ τ z = z) ∧
      Φ 1 '' sphere 0 1 = range (fun t => b (t, 0)) ∧
      ((∀ t, Φ 1 (circlePoint 0 1 t) = b (t, 0)) ∨
        ∀ t, Φ 1 (circlePoint 0 1 (-t)) = b (t, 0)) := by
  obtain ⟨T, ⟨K, hK, hfix⟩, hT⟩ := (isLoop_core hb).exists_motion_circle
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id (X := ℂ)).continuousOn
  have hc : ∀ t, circlePoint 0 1 t = circleMap 0 1 (2 * π * t) := fun t => by
    simp [circlePoint, circleMap]
  have hs : range (circlePoint 0 1) = sphere 0 1 := by
    rw [show circlePoint 0 1 = circleMap 0 1 ∘ fun t : ℝ => 2 * π * t from funext hc,
      Surjective.range_comp (fun x => ⟨x / (2 * π), by field_simp⟩), range_circleMap, abs_one]
  have hs' : range (fun t => circlePoint 0 1 (-t)) = sphere 0 1 := by
    rw [show (fun t => circlePoint 0 1 (-t)) = circlePoint 0 1 ∘ Neg.neg from rfl,
      neg_surjective.range_comp, hs]
  refine ⟨fun τ => ⟨⟨T.toFun τ, T.invFun τ, T.left_inv τ, T.right_inv τ⟩,
    (T.contMDiff_toFun_apply τ).continuous, (T.contMDiff_invFun_apply τ).continuous⟩,
    T.contMDiff_toFun.continuous, T.zero,
    ⟨R, fun τ z hz => hfix τ z fun h => hz.not_ge (hR z h)⟩, ?_, ?_⟩
  · rcases hT with hT | hT
    · rw [← hs, ← range_comp]
      exact congrArg range (funext fun t => show T.toFun 1 (circlePoint 0 1 t) = _ by rw [hc, hT])
    · rw [← hs', ← range_comp]
      exact congrArg range (funext fun t => show T.toFun 1 (circlePoint 0 1 (-t)) = _ by
        rw [hc, mul_neg, hT])
  · exact hT.imp (fun hT t => show T.toFun 1 (circlePoint 0 1 t) = _ by rw [hc, hT])
      fun hT t => show T.toFun 1 (circlePoint 0 1 (-t)) = _ by rw [hc, mul_neg, hT]

theorem isClosed_core (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) : IsClosed (range fun t => b (t, 0)) := by
  obtain ⟨Φ, -, -, -, h, -⟩ := exists_motion_core hb
  exact h ▸ ((isCompact_sphere 0 1).image (Φ 1).continuous).isClosed

/-- A point of a band off its axis is off its core. -/
theorem apply_notMem_core (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    b (t, u) ∉ range fun t => b (t, 0) :=
  fun ⟨_, h⟩ => hu (hb.injective_mod _ _ h).1.symm

/-- The part of the plane on one side of the core of a band. -/
def sideRegion (b : ℝ × ℝ → ℂ) (s : Bool) : Set ℂ :=
  connectedComponentIn (range fun t => b (t, 0))ᶜ (b (0, coreSide s))

theorem isOpen_sideRegion (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (s : Bool) : IsOpen (sideRegion b s) :=
  (isClosed_core hb).isOpen_compl.connectedComponentIn

theorem sideRegion_subset (b : ℝ × ℝ → ℂ) (s : Bool) :
    sideRegion b s ⊆ (range fun t => b (t, 0))ᶜ :=
  connectedComponentIn_subset _ _

/-- The heights on a side form an open half line. -/
theorem setOf_coreSide_mul_pos (s : Bool) :
    {u : ℝ | 0 < coreSide s * u} = bif s then Ioi 0 else Iio 0 := by
  ext u; cases s <;> simp [coreSide]

/-- A half band is connected. -/
theorem isPreconnected_halfBand (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (s : Bool) :
    IsPreconnected (b '' (univ ×ˢ {u : ℝ | 0 < coreSide s * u})) := by
  refine (isPreconnected_univ.prod ?_).image _ hb.contMDiff.continuous.continuousOn
  rw [setOf_coreSide_mul_pos]
  cases s
  exacts [isPreconnected_Iio, isPreconnected_Ioi]

/-- A half band lies on its side. -/
theorem apply_mem_sideRegion (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) {s : Bool} (t : ℝ) {u : ℝ}
    (hu : 0 < coreSide s * u) : b (t, u) ∈ sideRegion b s := by
  have hsub : b '' (univ ×ˢ {u : ℝ | 0 < coreSide s * u}) ⊆ (range fun t => b (t, 0))ᶜ := by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact apply_notMem_core hb q.1 (right_ne_zero_of_mul hq.ne')
  exact (isPreconnected_halfBand hb s).subset_connectedComponentIn
    ⟨(0, coreSide s), ⟨trivial, by simp [coreSide_mul_self]⟩, rfl⟩ hsub ⟨(t, u), ⟨trivial, hu⟩, rfl⟩

/-- The two sides of a core are the images of the open disc and of its exterior under a
homeomorphism that carries the circle onto the core. -/
theorem exists_sideRegion_eq (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) {h : ℂ ≃ₜ ℂ}
    (hh : h '' sphere 0 1 = range fun t => b (t, 0)) :
    ∃ s, sideRegion b s = h '' ball 0 1 ∧ sideRegion b (!s) = h '' (closedBall 0 1)ᶜ := by
  set C := range fun t => b (t, 0)
  set I := h '' ball 0 1
  set O := h '' (closedBall (0 : ℂ) 1)ᶜ
  have hI : IsOpen I := h.isOpenMap _ isOpen_ball
  have hO : IsOpen O := h.isOpenMap _ isClosed_closedBall.isOpen_compl
  have hIO : Disjoint I O :=
    (disjoint_compl_right.mono_left ball_subset_closedBall).image h.injective.injOn
      (subset_univ _) (subset_univ _)
  have hC : Cᶜ = I ∪ O := by
    rw [← hh, ← image_compl_eq h.bijective, ← image_union]
    congr 1
    ext z
    simpa [lt_iff_le_and_ne] using ne_iff_lt_or_gt
  have hcomp : ∀ (W : Set ℂ) (W' : Set ℂ), IsOpen W → IsOpen W' → Disjoint W W' →
      IsPreconnected W → Cᶜ = W ∪ W' → ∀ x ∈ W, connectedComponentIn Cᶜ x = W := by
    intro W W' hW hW' hd hc he x hx
    refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union hW hW' hd
      (he ▸ connectedComponentIn_subset _ _)
      ⟨x, mem_connectedComponentIn (he ▸ Or.inl hx), hx⟩).antisymm
      (hc.subset_connectedComponentIn hx (he ▸ subset_union_left))
  have hIc : IsPreconnected I :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ h.continuous.continuousOn
  have hOc : IsPreconnected O :=
    (isPreconnected_compl_closedBall 0 1).image _ h.continuous.continuousOn
  have hcI := hcomp I O hI hO hIO hIc hC
  have hcO := hcomp O I hO hI hIO.symm hOc (hC.trans (union_comm _ _))
  have hp : ∀ s, b (0, coreSide s) ∈ I ∪ O := fun s =>
    hC ▸ apply_notMem_core hb 0 (coreSide_ne_zero s)
  -- both half bands on one side would leave the core out of the closure of the other side
  have hnot : ∀ (W W' : Set ℂ), IsOpen W' → Disjoint W W' → C ⊆ closure W' →
      Cᶜ = W ∪ W' → (∀ s, sideRegion b s = W) → False := by
    intro W W' hW' hd hcl he hall
    obtain ⟨z, ⟨q, rfl⟩, hz⟩ := mem_closure_iff.1 (hcl ⟨0, rfl⟩) _
      hb.isLocalDiffeomorph.isOpen_range ⟨(0, 0), rfl⟩
    have hq : q.2 ≠ 0 := fun h0 =>
      (he.symm.subset (Or.inr hz)) ⟨q.1, congrArg b (Prod.ext rfl h0.symm)⟩
    obtain ⟨s, hs⟩ : ∃ s, 0 < coreSide s * q.2 := by
      rcases lt_or_gt_of_ne hq with h' | h'
      · exact ⟨false, by simpa [coreSide] using h'⟩
      · exact ⟨true, by simpa [coreSide] using h'⟩
    exact disjoint_left.1 hd (hall s ▸ apply_mem_sideRegion hb q.1 hs) hz
  have hCI : C ⊆ closure I := by
    rw [← hh, ← h.image_closure, closure_ball 0 one_ne_zero]
    exact image_mono sphere_subset_closedBall
  have hCO : C ⊆ closure O := by
    rw [← hh, ← h.image_closure, closure_compl, interior_closedBall 0 one_ne_zero]
    exact image_mono fun z hz => by simp_all
  rcases hp true with ht | ht <;> rcases hp false with hf | hf
  · exact (hnot I O hO hIO hCO hC (Bool.forall_bool.2 ⟨hcI _ hf, hcI _ ht⟩)).elim
  · exact ⟨true, hcI _ ht, hcO _ hf⟩
  · exact ⟨false, hcI _ hf, hcO _ ht⟩
  · exact (hnot O I hI hIO.symm hCI (hC.trans (union_comm _ _))
      (Bool.forall_bool.2 ⟨hcO _ hf, hcO _ ht⟩)).elim

/-- A point off a core is on one of its sides. -/
theorem mem_sideRegion_or (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) {z : ℂ}
    (hz : z ∉ range fun t => b (t, 0)) (s : Bool) :
    z ∈ sideRegion b s ∨ z ∈ sideRegion b (!s) := by
  obtain ⟨Φ, -, -, -, hΦ, -⟩ := exists_motion_core hb
  obtain ⟨w, rfl⟩ := (Φ 1).surjective z
  obtain ⟨s₀, hI, hO⟩ := exists_sideRegion_eq hb hΦ
  have h : Φ 1 w ∈ sideRegion b s₀ ∨ Φ 1 w ∈ sideRegion b (!s₀) := by
    rw [hI, hO, (Φ 1).injective.mem_set_image, (Φ 1).injective.mem_set_image]
    rw [← hΦ, (Φ 1).injective.mem_set_image] at hz
    rcases lt_trichotomy ‖w‖ 1 with h | h | h
    · exact Or.inl (by simpa using h)
    · exact absurd (by simpa using h) hz
    · exact Or.inr (by simpa using h)
  cases s <;> cases s₀ <;> first | exact h | exact h.symm

/-- The two sides of a core are disjoint. -/
theorem disjoint_sideRegion (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (s : Bool) :
    Disjoint (sideRegion b s) (sideRegion b (!s)) := by
  obtain ⟨Φ, -, -, -, hΦ, -⟩ := exists_motion_core hb
  obtain ⟨s₀, hI, hO⟩ := exists_sideRegion_eq hb hΦ
  have h : Disjoint (sideRegion b s₀) (sideRegion b (!s₀)) := by
    rw [hI, hO]
    exact (disjoint_compl_right.mono_left ball_subset_closedBall).image (Φ 1).injective.injOn
      (subset_univ _) (subset_univ _)
  cases s <;> cases s₀ <;> first | exact h | exact h.symm

/-- The core is in the closure of each side. -/
theorem core_subset_closure (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (s : Bool) :
    (range fun t => b (t, 0)) ⊆ closure (sideRegion b s) := by
  rintro _ ⟨t, rfl⟩
  refine closure_mono (t := sideRegion b s) ?_ (image_closure_subset_closure_image
    hb.contMDiff.continuous
    (⟨(t, 0), ?_, rfl⟩ : b (t, 0) ∈ b '' closure (univ ×ˢ {u : ℝ | 0 < coreSide s * u})))
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact apply_mem_sideRegion hb q.1 hq
  · rw [closure_prod_eq, closure_univ]
    refine ⟨trivial, ?_⟩
    rw [setOf_coreSide_mul_pos]
    cases s <;> simp

/-- A side with the core is connected. -/
theorem isPreconnected_sideRegion_union (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (s : Bool) :
    IsPreconnected (sideRegion b s ∪ range fun t => b (t, 0)) :=
  isPreconnected_connectedComponentIn.subset_closure subset_union_left
    (union_subset subset_closure (core_subset_closure hb s))

/-- One side contains all points far out. -/
theorem exists_forall_lt_norm (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) :
    ∃ R s, ∀ z : ℂ, R < ‖z‖ → z ∈ sideRegion b s := by
  obtain ⟨Φ, -, -, ⟨R, hR⟩, hΦ, -⟩ := exists_motion_core hb
  obtain ⟨s, -, hO⟩ := exists_sideRegion_eq hb hΦ
  exact ⟨max R 1, !s, fun z hz => hO.symm ▸
    ⟨z, by simpa using (le_max_right R 1).trans_lt hz, hR 1 z ((le_max_left R 1).trans_lt hz)⟩⟩

theorem complement_eq_compl_range (n : ℕ) :
    complement n = (range fun k : Fin n => ((k : ℕ) : ℂ))ᶜ := by
  ext z; simp [complement, eq_comm]

/-- A connected open set without the punctures is connected. -/
theorem isPreconnected_inter_complement {W : Set ℂ} (hW : IsOpen W) (hc : IsPreconnected W) :
    IsPreconnected (W ∩ complement n) := by
  rw [complement_eq_compl_range, ← sdiff_eq]
  exact isPreconnected_diff_finite (by rw [Complex.rank_real_complex]; exact_mod_cast one_lt_two)
    hW hc (finite_range _)

/-- The component of a side in the punctured plane minus the core. -/
theorem connectedComponentIn_side (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (hn : range b ⊆ complement n)
    (s : Bool) :
    connectedComponentIn (complement n \ range fun t => b (t, 0)) (b (0, coreSide s)) =
      sideRegion b s ∩ complement n := by
  have hp : b (0, coreSide s) ∈ complement n \ range fun t => b (t, 0) :=
    ⟨hn (mem_range_self _), apply_notMem_core hb 0 (coreSide_ne_zero s)⟩
  refine subset_antisymm (subset_inter ?_ ((connectedComponentIn_subset _ _).trans sdiff_subset))
    ((isPreconnected_inter_complement (isOpen_sideRegion hb s)
      isPreconnected_connectedComponentIn).subset_connectedComponentIn
      ⟨mem_connectedComponentIn hp.2, hp.1⟩ fun z hz => ⟨hz.2, sideRegion_subset b s hz.1⟩)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hp) ((connectedComponentIn_subset _ _).trans fun z hz => hz.2)

/-- All small circles at an end lie in the set. -/
def IsEndIn (Y : Set ℂ) (l : Option (Fin n)) : Prop :=
  ∃ r, 0 < r ∧ ∀ r' ∈ Ioc 0 r, ∀ t, endPoint l r' t ∈ Y

theorem IsEndIn.mono {Y Y' : Set ℂ} {l : Option (Fin n)} (h : IsEndIn Y l) (hY : Y ⊆ Y') :
    IsEndIn Y' l := by
  obtain ⟨r, hr, hY'⟩ := h
  exact ⟨r, hr, fun r' hr' t => hY (hY' r' hr' t)⟩

/-- An end is in at most one of two disjoint sets. -/
theorem IsEndIn.not_of_disjoint {Y Y' : Set ℂ} {l : Option (Fin n)} (h : IsEndIn Y l)
    (hd : Disjoint Y Y') : ¬IsEndIn Y' l := by
  obtain ⟨r, hr, hY⟩ := h
  rintro ⟨r', hr', hY'⟩
  exact disjoint_left.1 hd (hY _ ⟨lt_min hr hr', min_le_left _ _⟩ 0)
    (hY' _ ⟨lt_min hr hr', min_le_right _ _⟩ 0)

/-- A radius below `(n + 4)⁻¹` is small enough for all ends. -/
theorem mul_le_one_of_le_inv {r : ℝ} (h : r ≤ ((n : ℝ) + 4)⁻¹) : r * (n + 4) ≤ 1 := by
  rwa [← le_div_iff₀ (by positivity), one_div]

/-- A puncture in an open set is an end in it. -/
theorem isEndIn_some {W : Set ℂ} (hW : IsOpen W) {k : Fin n} (hk : ((k : ℕ) : ℂ) ∈ W) :
    IsEndIn (W ∩ complement n) (some k) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hk
  refine ⟨min (ε / 2) (n + 4 : ℝ)⁻¹, by positivity, fun r hr t => ⟨hball ?_,
    endPoint_mem_complement _ hr.1 (mul_le_one_of_le_inv (hr.2.trans (min_le_right _ _))) t⟩⟩
  show dist (circlePoint ((k : ℕ) : ℂ) r t) _ < ε
  rw [dist_eq_norm, norm_circlePoint_sub, abs_of_pos hr.1]
  linarith [hr.2, min_le_left (ε / 2) ((n + 4 : ℝ)⁻¹)]

/-- Infinity is an end in a set that holds all points far out. -/
theorem isEndIn_none {W : Set ℂ} {R : ℝ} (hW : ∀ z : ℂ, R < ‖z‖ → z ∈ W) :
    IsEndIn (W ∩ complement n) (none : Option (Fin n)) := by
  refine ⟨min (|R| + 1)⁻¹ (n + 4 : ℝ)⁻¹, by positivity, fun r hr t => ⟨hW _ ?_,
    endPoint_mem_complement _ hr.1 (mul_le_one_of_le_inv (hr.2.trans (min_le_right _ _))) t⟩⟩
  rw [endPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hr.1.le)]
  calc R < |R| + 1 := by linarith [le_abs_self R]
    _ ≤ r⁻¹ := (le_inv_comm₀ (by positivity) hr.1).2 (hr.2.trans (min_le_left _ _))

/-- Each end is on one of the sides of a core. -/
theorem isEndIn_or (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (hn : range b ⊆ complement n) (s : Bool)
    (l : Option (Fin n)) :
    IsEndIn (sideRegion b s ∩ complement n) l ∨ IsEndIn (sideRegion b (!s) ∩ complement n) l := by
  suffices h : ∃ s', IsEndIn (sideRegion b s' ∩ complement n) l by
    obtain ⟨s', h⟩ := h
    cases s <;> cases s' <;> first | exact Or.inl h | exact Or.inr h
  cases l with
  | some k =>
    obtain h | h := mem_sideRegion_or hb (fun ⟨t, ht⟩ => hn (mem_range_self (t, (0 : ℝ))) k ht) s
    exacts [⟨_, isEndIn_some (isOpen_sideRegion hb _) h⟩,
      ⟨_, isEndIn_some (isOpen_sideRegion hb _) h⟩]
  | none =>
    obtain ⟨R, s', hR⟩ := exists_forall_lt_norm hb
    exact ⟨s', isEndIn_none hR⟩

/-- The ends beyond the core of a band, seen from one of its sides. -/
def farEnds (n : ℕ) (b : ℝ × ℝ → ℂ) (s : Bool) : Set (Option (Fin n)) :=
  {l | IsEndIn (connectedComponentIn (complement n \ range fun t => b (t, 0))
    (b (0, coreSide (!s)))) l}

theorem mem_farEnds (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (hn : range b ⊆ complement n) {s : Bool}
    {l : Option (Fin n)} :
    l ∈ farEnds n b s ↔ IsEndIn (sideRegion b (!s) ∩ complement n) l :=
  iff_of_eq (congrArg (IsEndIn · l) (connectedComponentIn_side hb hn (!s)))

/-- The ends beyond a core are those off the component of the side. -/
theorem mem_farEnds_iff (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (hn : range b ⊆ complement n) (s : Bool)
    (l : Option (Fin n)) :
    l ∈ farEnds n b s ↔ ¬ IsEndIn (connectedComponentIn (complement n \ range fun t => b (t, 0))
      (b (0, coreSide s))) l := by
  rw [mem_farEnds hb hn, connectedComponentIn_side hb hn]
  exact ⟨fun h => h.not_of_disjoint ((disjoint_sideRegion hb s).symm.mono inter_subset_left
    inter_subset_left), (isEndIn_or hb hn s l).resolve_left⟩

/-- A puncture is an end beyond a core when it is on the far side. -/
theorem some_mem_farEnds (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (hn : range b ⊆ complement n) {s : Bool}
    {k : Fin n} : some k ∈ farEnds n b s ↔ ((k : ℕ) : ℂ) ∈ sideRegion b (!s) := by
  rw [mem_farEnds hb hn]
  refine ⟨fun h => ?_, isEndIn_some (isOpen_sideRegion hb _)⟩
  refine (mem_sideRegion_or hb (fun ⟨t, ht⟩ => hn (mem_range_self (t, (0 : ℝ))) k ht)
    s).resolve_left fun hk => h.not_of_disjoint ((disjoint_sideRegion hb s).symm.mono
      inter_subset_left inter_subset_left) (isEndIn_some (isOpen_sideRegion hb s) hk)

variable {ι : Type*} [Finite ι] {B : ι → ℝ × ℝ → ℂ}

theorem isOpen_complement_inter_coreCompl (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j)) :
    IsOpen (complement n ∩ coreCompl B) := by
  refine isOpen_complement.inter ?_
  rw [show coreCompl B = ⋂ j, (range fun t => B j (t, 0))ᶜ by ext z; simp [coreCompl]]
  exact isOpen_iInter_of_finite fun j => (isClosed_core (hB j)).isOpen_compl

omit [Finite ι] in
/-- A half band is off all cores. -/
theorem halfBand_subset (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hd : Pairwise (Disjoint on fun j => range (B j))) (hn : ∀ j, range (B j) ⊆ complement n)
    (j : ι) (s : Bool) :
    B j '' (univ ×ˢ {u : ℝ | 0 < coreSide s * u}) ⊆ complement n ∩ coreCompl B := by
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
  refine ⟨hn j (mem_range_self q), fun i x hx => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · exact apply_notMem_core (hB i) q.1 (right_ne_zero_of_mul hq.ne') ⟨x, hx⟩
  · exact disjoint_left.1 (hd hij) ⟨(x, 0), hx⟩ (mem_range_self q)

omit [Finite ι] in
/-- A component that meets a half band contains it. -/
theorem apply_mem_component_of_mem (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hd : Pairwise (Disjoint on fun j => range (B j))) (hn : ∀ j, range (B j) ⊆ complement n)
    {y : ℂ} {j : ι} {s : Bool} {t u t' u' : ℝ} (hu : 0 < coreSide s * u)
    (h : B j (t, u) ∈ connectedComponentIn (complement n ∩ coreCompl B) y)
    (hu' : 0 < coreSide s * u') :
    B j (t', u') ∈ connectedComponentIn (complement n ∩ coreCompl B) y := by
  rw [connectedComponentIn_eq h]
  exact (isPreconnected_halfBand (hB j) s).subset_connectedComponentIn
    ⟨(t, u), ⟨trivial, hu⟩, rfl⟩ (halfBand_subset hB hd hn j s) ⟨(t', u'), ⟨trivial, hu'⟩, rfl⟩

omit [Finite ι] in
/-- The half band of a side in a component lies in it. -/
theorem apply_mem_component (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hd : Pairwise (Disjoint on fun j => range (B j))) (hn : ∀ j, range (B j) ⊆ complement n)
    {y : ℂ} {j : ι} {s : Bool}
    (h : B j (0, coreSide s) ∈ connectedComponentIn (complement n ∩ coreCompl B) y) (t : ℝ) {u : ℝ}
    (hu : 0 < coreSide s * u) :
    B j (t, u) ∈ connectedComponentIn (complement n ∩ coreCompl B) y :=
  apply_mem_component_of_mem hB hd hn (by simp [coreSide_mul_self]) h hu

omit [Finite ι] in
/-- A component is on the sides that it contains. -/
theorem component_subset_sideRegion {y : ℂ} {j : ι} {s : Bool}
    (h : B j (0, coreSide s) ∈ connectedComponentIn (complement n ∩ coreCompl B) y) :
    connectedComponentIn (complement n ∩ coreCompl B) y ⊆ sideRegion (B j) s := by
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn h ?_
  rintro z hz ⟨t, ht⟩
  exact (connectedComponentIn_subset _ _ hz).2 j t ht

/-- A component is cut out by the sides it contains. -/
theorem connectedComponentIn_eq_iInter (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hd : Pairwise (Disjoint on fun j => range (B j))) (hn : ∀ j, range (B j) ⊆ complement n)
    {y : ℂ} (hy : y ∈ complement n ∩ coreCompl B) :
    connectedComponentIn (complement n ∩ coreCompl B) y =
      {z ∈ complement n | ∀ k : ι × Bool,
        B k.1 (0, coreSide k.2) ∈ connectedComponentIn (complement n ∩ coreCompl B) y →
          z ∈ sideRegion (B k.1) k.2} := by
  set U := complement n ∩ coreCompl B
  set Y := connectedComponentIn U y
  set Y' := {z ∈ complement n | ∀ k : ι × Bool,
    B k.1 (0, coreSide k.2) ∈ Y → z ∈ sideRegion (B k.1) k.2}
  have hU : IsOpen U := isOpen_complement_inter_coreCompl hB
  have hYY' : Y ⊆ Y' := fun z hz => ⟨(connectedComponentIn_subset _ _ hz).1,
    fun k hk => component_subset_sideRegion hk hz⟩
  have hY' : IsOpen Y' := by
    rw [show Y' = complement n ∩ ⋂ k : ι × Bool,
        {z | B k.1 (0, coreSide k.2) ∈ Y → z ∈ sideRegion (B k.1) k.2} by ext z; simp [Y']]
    refine isOpen_complement.inter (isOpen_iInter_of_finite fun k => ?_)
    by_cases hk : B k.1 (0, coreSide k.2) ∈ Y
    · simpa [hk] using isOpen_sideRegion (hB k.1) k.2
    · simp [hk]
  have hclY : ∀ p ∈ closure Y, p ∈ Y' → p ∈ Y := fun p hp hpY' => by
    by_cases hpc : p ∈ coreCompl B
    · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hp _ hU.connectedComponentIn
        (mem_connectedComponentIn ⟨hpY'.1, hpc⟩)
      show p ∈ connectedComponentIn U y
      rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn ⟨hpY'.1, hpc⟩
    · obtain ⟨j, t, rfl⟩ : ∃ j t, B j (t, 0) = p := by simpa [coreCompl] using hpc
      obtain ⟨w, ⟨⟨t', u⟩, rfl⟩, hw⟩ := mem_closure_iff.1 hp _
        (hB j).isLocalDiffeomorph.isOpen_range ⟨(t, 0), rfl⟩
      have hu : u ≠ 0 := fun h0 =>
        (connectedComponentIn_subset _ _ hw).2 j t' (by rw [h0])
      obtain ⟨s, hs⟩ : ∃ s, 0 < coreSide s * u := by
        rcases lt_or_gt_of_ne hu with h' | h'
        · exact ⟨false, by simpa [coreSide] using h'⟩
        · exact ⟨true, by simpa [coreSide] using h'⟩
      exact absurd ⟨t, rfl⟩ (sideRegion_subset (B j) s (hpY'.2 (j, s)
        (apply_mem_component_of_mem hB hd hn hs hw (by simp [coreSide_mul_self]))))
  -- the rest of the sides' intersection is open and closed in the punctured plane
  refine hYY'.antisymm fun z hz => ?_
  by_contra hzY
  have hQ : closure (Y' \ closure Y) ∩ complement n ⊆ Y' \ closure Y := by
    rintro p ⟨hp, hpn⟩
    by_cases hpY' : p ∈ Y'
    · refine ⟨hpY', fun hpcl => ?_⟩
      obtain ⟨w, hw, hwQ⟩ := mem_closure_iff.1 hp _ hU.connectedComponentIn (hclY p hpcl hpY')
      exact hwQ.2 (subset_closure hw)
    · obtain ⟨⟨j, s⟩, hk, hps⟩ : ∃ k : ι × Bool, B k.1 (0, coreSide k.2) ∈ Y ∧
          p ∉ sideRegion (B k.1) k.2 := by
        by_contra! h
        exact hpY' ⟨hpn, h⟩
      exfalso
      by_cases hpc : p ∈ range fun t => B j (t, 0)
      · obtain ⟨t, rfl⟩ := hpc
        obtain ⟨w, ⟨⟨t', u⟩, rfl⟩, hwY', hwY⟩ := mem_closure_iff.1 hp _
          (hB j).isLocalDiffeomorph.isOpen_range ⟨(t, 0), rfl⟩
        rcases eq_or_ne u 0 with rfl | hu
        · exact sideRegion_subset _ _ (hwY'.2 (j, s) hk) ⟨t', rfl⟩
        rcases (mul_ne_zero (coreSide_ne_zero s) hu).lt_or_gt with hu' | hu'
        · refine disjoint_left.1 (disjoint_sideRegion (hB j) s) (hwY'.2 (j, s) hk)
            (apply_mem_sideRegion (hB j) t' ?_)
          cases s <;> simp [coreSide] at hu' ⊢ <;> linarith
        · exact hwY (subset_closure (apply_mem_component hB hd hn hk t' hu'))
      · obtain ⟨w, hw, hwQ⟩ := mem_closure_iff.1 hp _ (isOpen_sideRegion (hB j) (!s))
          ((mem_sideRegion_or (hB j) hpc s).resolve_left hps)
        exact disjoint_left.1 (disjoint_sideRegion (hB j) s) (hwQ.1.2 (j, s) hk) hw
  have hpre : IsPreconnected (complement n) := by
    simpa using isPreconnected_inter_complement (n := n) isOpen_univ isPreconnected_univ
  exact (hpre.subset_of_closure_inter_subset (hY'.sdiff isClosed_closure)
    ⟨z, hz.1, hz, fun h => hzY (hclY z h hz)⟩ hQ hy.1).2
    (subset_closure (mem_connectedComponentIn hy))

omit [Finite ι] in
/-- The ends of a component are beyond none of its sides. -/
theorem notMem_farEnds_of_isEndIn (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hn : ∀ j, range (B j) ⊆ complement n) {y : ℂ} {j : ι} {s : Bool}
    (h : B j (0, coreSide s) ∈ connectedComponentIn (complement n ∩ coreCompl B) y)
    {l : Option (Fin n)} (hl : IsEndIn (connectedComponentIn (complement n ∩ coreCompl B) y) l) :
    l ∉ farEnds n (B j) s := fun hfar =>
  hl.not_of_disjoint ((disjoint_sideRegion (hB j) s).mono (component_subset_sideRegion h)
    inter_subset_left) ((mem_farEnds (hB j) (hn j)).1 hfar)

omit [Finite ι] in
/-- A component contains at most one side of each core, and the cores of its sides are on the
sides of each other that it contains. -/
theorem core_subset_sideRegion (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hd : Pairwise (Disjoint on fun j => range (B j))) (hn : ∀ j, range (B j) ⊆ complement n)
    {y : ℂ} {k k' : ι × Bool} (hne : k ≠ k')
    (h : B k.1 (0, coreSide k.2) ∈ connectedComponentIn (complement n ∩ coreCompl B) y)
    (h' : B k'.1 (0, coreSide k'.2) ∈ connectedComponentIn (complement n ∩ coreCompl B) y) :
    (range fun t => B k'.1 (t, 0)) ⊆ sideRegion (B k.1) k.2 := by
  obtain ⟨j, s⟩ := k
  obtain ⟨j', s'⟩ := k'
  have hjj : j ≠ j' := by
    rintro rfl
    have hs : s' = !s := by cases s <;> cases s' <;> simp_all
    subst hs
    exact disjoint_left.1 (disjoint_sideRegion (hB j) s) (component_subset_sideRegion h h')
      (apply_mem_sideRegion (hB j) 0 (by simp [coreSide_mul_self]))
  have hmiss : ∀ t t', B j' (t', 0) ≠ B j (t, 0) := fun t t' e =>
    disjoint_left.1 (hd hjj) (mem_range_self (t, (0 : ℝ))) ⟨(t', 0), e⟩
  have hcl : ∀ p ∈ closure (sideRegion (B j) s), p ∉ (range fun t => B j (t, 0)) →
      p ∈ sideRegion (B j) s := fun p hp hpc =>
    (mem_sideRegion_or (hB j) hpc s).resolve_right fun hp' => by
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hp _ (isOpen_sideRegion (hB j) (!s)) hp'
      exact disjoint_left.1 (disjoint_sideRegion (hB j) s) hw' hw
  rintro _ ⟨t', rfl⟩
  refine hcl _ ?_ fun ⟨t, ht⟩ => hmiss t t' ht.symm
  refine closure_mono ((image_subset_iff.2 fun q hq => ?_).trans (component_subset_sideRegion h))
    (image_closure_subset_closure_image (hB j').contMDiff.continuous
      (⟨(t', 0), ?_, rfl⟩ : B j' (t', 0) ∈
        B j' '' closure (univ ×ˢ {u : ℝ | 0 < coreSide s' * u})))
  · exact apply_mem_component hB hd hn h' q.1 hq.2
  · rw [closure_prod_eq, closure_univ, setOf_coreSide_mul_pos]
    cases s' <;> simp

omit [Finite ι] in
/-- The part of the plane beyond one side of a component is on the near side of the others. -/
theorem farSide_subset (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hd : Pairwise (Disjoint on fun j => range (B j))) (hn : ∀ j, range (B j) ⊆ complement n)
    {y : ℂ} {k k' : ι × Bool} (hne : k ≠ k')
    (h : B k.1 (0, coreSide k.2) ∈ connectedComponentIn (complement n ∩ coreCompl B) y)
    (h' : B k'.1 (0, coreSide k'.2) ∈ connectedComponentIn (complement n ∩ coreCompl B) y) :
    sideRegion (B k.1) (!k.2) ∪ (range fun t => B k.1 (t, 0)) ⊆ sideRegion (B k'.1) k'.2 := by
  have h1 := core_subset_sideRegion hB hd hn hne h h'
  have h2 := core_subset_sideRegion hB hd hn hne.symm h' h
  show _ ⊆ connectedComponentIn _ _
  rw [connectedComponentIn_eq (h2 ⟨0, rfl⟩)]
  refine (isPreconnected_sideRegion_union (hB k.1) (!k.2)).subset_connectedComponentIn
    (Or.inr ⟨0, rfl⟩) (union_subset (fun z hz hzc => ?_) (h2.trans (sideRegion_subset _ _)))
  exact disjoint_left.1 (disjoint_sideRegion (hB k.1) k.2) (h1 hzc) hz

omit [Finite ι] in
/-- The ends beyond different sides of a component are different. -/
theorem disjoint_farEnds (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hd : Pairwise (Disjoint on fun j => range (B j))) (hn : ∀ j, range (B j) ⊆ complement n)
    {y : ℂ} {k k' : ι × Bool} (hne : k ≠ k')
    (h : B k.1 (0, coreSide k.2) ∈ connectedComponentIn (complement n ∩ coreCompl B) y)
    (h' : B k'.1 (0, coreSide k'.2) ∈ connectedComponentIn (complement n ∩ coreCompl B) y) :
    Disjoint (farEnds n (B k.1) k.2) (farEnds n (B k'.1) k'.2) :=
  disjoint_left.2 fun _ hl hl' =>
    ((mem_farEnds (hB k.1) (hn k.1)).1 hl).not_of_disjoint
      ((disjoint_sideRegion (hB k'.1) k'.2).mono
        (inter_subset_left.trans (subset_union_left.trans (farSide_subset hB hd hn hne h h')))
        inter_subset_left) ((mem_farEnds (hB k'.1) (hn k'.1)).1 hl')

end Canon.AxisPunctures

end
