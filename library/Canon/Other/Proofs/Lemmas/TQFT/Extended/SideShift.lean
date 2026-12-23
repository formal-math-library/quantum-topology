import Canon.Other.Proofs.Lemmas.Analysis.PlaneShear
import Canon.Other.Proofs.TQFT.Extended.DiffeoAlong
import Mathlib.Topology.Separation.Lemmas

/-!
# Diffeomorphisms along identities are equivalences

A diffeomorphism of 2-bordisms along diffeomorphisms which keep time far out shifts each line of
the two sides in time by an amount that vanishes at large heights. Slides of the sides undo these
shifts, so it can be taken to be exact outside a box; along identities the two 2-bordisms are
therefore equivalent.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace Canon

/-- The points of an object form a finite set. -/
theorem BordismPoints.finite_carrier {ε : Type*} [InvolutiveNeg ε] (X : BordismPoints ε) :
    X.toSubmanifold.carrier.Finite := by
  refine X.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_)
  obtain ⟨c, hc⟩ := X.toSubmanifold.isSubmanifold p hp
  refine ⟨c.source, c.isOpen_source, Subset.antisymm (fun q hq => ?_) (by simp [hp, hc])⟩
  rw [mem_singleton_iff, ← c.param_coord q ⟨hq.2, hq.1⟩, ← c.param_coord p ⟨hp, hc⟩]
  exact congrArg c.param (Subsingleton.elim _ _)

/-- A slide of one side of the plane: for a smooth `c` with compact support, a diffeomorphism
keeping the first coordinate that is the identity where `r t ≤ T` and where `c` vanishes and moves
`t` by `c` where `r t` is large. -/
theorem exists_sideSlide {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c) (r T : ℝ) :
    ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      (∀ x, 0 < planeJacobianDet θ.symm x) ∧ (∀ x, (θ x).1 = x.1) ∧
      (∀ x, r * x.2 ≤ T ∨ c x.1 = 0 → θ x = x) ∧
      ∃ T', ∀ x, T' ≤ r * x.2 → θ x = (x.1, x.2 + c x.1) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc.continuous
  obtain ⟨D, hD⟩ := exists_smoothTransition_deriv_le
  have hD0 : 0 ≤ D := (hD 0).1.trans (hD 0).2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set W : ℝ := C * D * |r| + 1
  have hW : 0 < W := by positivity
  set g : ℝ × ℝ → ℝ := fun x => c x.1 * smoothTransition ((r * x.2 - T) / W)
  have hg : ContDiff ℝ ∞ g := (hc.comp contDiff_fst).mul
    (smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_snd).sub contDiff_const).div_const _))
  have hb : ∀ x, |g x| ≤ C := fun x => by
    show |c x.1 * _| ≤ C
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans (hC _)
  have hd : ∀ x, -1 < fderiv ℝ g x (0, 1) := by
    rintro ⟨s, t⟩
    have h1 : HasDerivAt (fun t => g (s, t)) (fderiv ℝ g (s, t) (0, 1)) t :=
      (hg.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have h2 : HasDerivAt (fun t => g (s, t))
        (c s * (deriv smoothTransition ((r * t - T) / W) * (r * 1 / W))) t :=
      (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
        (h := fun t => (r * t - T) / W)
        ((((hasDerivAt_id t).const_mul r).sub_const T).div_const W)).const_mul (c s)
    rw [h1.unique h2, mul_one]
    refine (abs_lt.1 ?_).1
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hW, abs_of_nonneg (hD _).1]
    calc |c s| * (deriv smoothTransition ((r * t - T) / W) * (|r| / W))
        ≤ C * (D * (|r| / W)) := mul_le_mul (hC s)
          (mul_le_mul_of_nonneg_right (hD _).2 (by positivity))
          (mul_nonneg (hD _).1 (by positivity)) hC0
      _ < 1 := by rw [← mul_assoc, ← mul_div_assoc, div_lt_one hW]; linarith
  obtain ⟨θ, hθ, hθ', hslope, hθx⟩ := exists_homeomorph_shear hg hb hd
  have hfst : ∀ x, (θ x).1 = x.1 := fun x => by rw [hθx]
  refine ⟨θ, hθ, hθ', fun x => ?_, hfst, fun x hx => ?_, T + W, fun x hx => ?_⟩
  · have hsymm : ∀ x, (θ.symm x).1 = x.1 := fun x => by
      conv_rhs => rw [← θ.apply_symm_apply x, hfst]
    have h1 := (hθ'.differentiable (by simp) x).hasFDerivAt.fst
    have h2 : HasFDerivAt (fun z => (θ.symm z).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
      simp only [hsymm]
      exact hasFDerivAt_fst
    have h10 : (fderiv ℝ θ.symm x (1, 0)).1 = 1 := DFunLike.congr_fun (h1.unique h2) (1, 0)
    have h01 : (fderiv ℝ θ.symm x (0, 1)).1 = 0 := DFunLike.congr_fun (h1.unique h2) (0, 1)
    simpa [planeJacobianDet, h10, h01] using hslope x
  · rw [hθx]
    rcases hx with hx | hx
    · simp [g, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (show r * x.2 - T ≤ 0 by linarith) hW.le)]
    · simp [g, hx]
  · rw [hθx]
    simp [g, smoothTransition.one_of_one_le ((one_le_div hW).2
      (show W ≤ r * x.2 - T by linarith))]

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

/-- Diffeomorphisms of the plane with positive Jacobian, one for each point of an object, act on
its double cylinder by a signed map. -/
theorem isSignedMap_sheetSlide (Y : BordismPoints ε)
    (θ : BordismAmbient → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (h : ∀ u, ContDiff ℝ ∞ (θ u))
    (h' : ∀ u, ContDiff ℝ ∞ (θ u).symm) (hdet : ∀ u x, 0 < planeJacobianDet (θ u).symm x) :
    SignedSubmanifold.IsSignedMap (fun q => planeProd BordismAmbient (θ q.2.2) q) Y.sheet
        Y.sheet ∧
      SignedSubmanifold.IsSignedMap (fun q => planeProd BordismAmbient (θ q.2.2).symm q) Y.sheet
        Y.sheet := by
  have hmem : ∀ (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (q : SurfaceAmbient), q ∈ Y.sheet.carrier →
      planeProd BordismAmbient e q ∈ Y.sheet.carrier := fun e q hq =>
    ⟨trivial, trivial, by simpa [planeProd_apply] using hq.2.2⟩
  have hnear : ∀ p ∈ Y.sheet.carrier, ∀ᶠ q in 𝓝 p,
      q ∈ Y.sheet.carrier → q.2.2 = p.2.2 := by
    intro p hp
    have := (Y.finite_carrier.subset (sdiff_subset (t := {p.2.2}))).isClosed.isOpen_compl.mem_nhds
      (show p.2.2 ∈ (Y.toSubmanifold.carrier \ {p.2.2})ᶜ from fun h => h.2 rfl)
    filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds this]
      with q hq hqY
    by_contra hne
    exact hq ⟨hqY.2.2, hne⟩
  have hone : ∀ u, SignedSubmanifold.IsSignedMap (planeProd BordismAmbient (θ u)) Y.sheet Y.sheet ∧
      SignedSubmanifold.IsSignedMap (planeProd BordismAmbient (θ u).symm) Y.sheet Y.sheet := by
    intro u
    have he := SignedSubmanifold.transport_planeProd_sheet Y.toSubmanifold (h u) (h' u) (hdet u)
    have h1 := SignedSubmanifold.isSignedMap_map (M := Y.sheet)
      (SignedSubmanifold.Retractable.ofHomeomorph (planeProd BordismAmbient (θ u))
        (contDiff_planeProd (h u)) (contDiff_planeProd_symm (h' u))) (subset_univ _)
    have h2 := SignedSubmanifold.isSignedMap_map_inv (M := Y.sheet)
      (SignedSubmanifold.Retractable.ofHomeomorph (planeProd BordismAmbient (θ u))
        (contDiff_planeProd (h u)) (contDiff_planeProd_symm (h' u))) (subset_univ _)
    rw [show Y.sheet.map _ (subset_univ _) = Y.sheet from he] at h1 h2
    exact ⟨h1, h2⟩
  constructor
  all_goals
    refine .of_local (fun q hq => hmem _ q hq) fun p hp => ?_
  · refine ⟨Y.sheet, Y.sheet, _, (hone p.2.2).1, (hnear p hp).mono fun q hq => ?_, fun _ _ h => h⟩
    exact ⟨Iff.rfl, fun _ _ => Iff.rfl, fun hqY => by rw [hq hqY]⟩
  · refine ⟨Y.sheet, Y.sheet, _, (hone p.2.2).2, (hnear p hp).mono fun q hq => ?_, fun _ _ h => h⟩
    exact ⟨Iff.rfl, fun _ _ => Iff.rfl, fun hqY => by rw [hq hqY]⟩

namespace TwoBordism

variable {M N : MooreBordism X Y}

/-- On a side, a map along diffeomorphisms keeping time far out is the upper one, followed on each
line by a compactly supported shift in time. -/
theorem exists_side_shift {X' Y' : BordismPoints ε} {M' N' : MooreBordism X' Y'}
    {φ : M.Diffeo M'} {ψ : N.Diffeo N'} {S : TwoBordism M N} {T : TwoBordism M' N'}
    {f : SurfaceAmbient → SurfaceAmbient}
    (hf : SignedSubmanifold.IsSignedMap f S.toSubmanifold T.toSubmanifold)
    (bf : HasBoundary f S.toSubmanifold.carrier φ.toFun ψ.toFun) {Z Z' : BordismPoints ε}
    {r R₀ : ℝ} (hr : r = 1 ∨ r = -1) (hR₀ : 0 ≤ R₀)
    (hφ : ∀ p ∈ M.toSubmanifold.carrier, R₀ < |p.1| → (φ.toFun p).1 = p.1)
    (hψ : ∀ p ∈ N.toSubmanifold.carrier, R₀ < |p.1| → (ψ.toFun p).1 = p.1)
    (hS : ∀ q : SurfaceAmbient, R₀ < r * q.2.1 →
      (q ∈ S.toSubmanifold.carrier ↔ q.2.2 ∈ Z.toSubmanifold.carrier))
    (hT : ∀ q : SurfaceAmbient, R₀ < r * q.2.1 →
      (q ∈ T.toSubmanifold.carrier ↔ q.2.2 ∈ Z'.toSubmanifold.carrier))
    (hN : ∀ p : ℝ × BordismAmbient, R₀ < r * p.1 →
      (p ∈ N.toSubmanifold.carrier ↔ p.2 ∈ Z.toSubmanifold.carrier))
    (hN' : ∀ p : ℝ × BordismAmbient, R₀ < r * p.1 →
      (p ∈ N'.toSubmanifold.carrier ↔ p.2 ∈ Z'.toSubmanifold.carrier)) :
    ∃ (c : BordismAmbient → ℝ → ℝ) (R : ℝ), (∀ v, ContDiff ℝ ∞ (c v)) ∧
      (∀ v, HasCompactSupport (c v)) ∧ (∀ v s, R < |s| → c v s = 0) ∧
      ∀ p ∈ S.toSubmanifold.carrier, R < r * p.2.1 →
        Prod.map id φ.toFun p = Prod.map id ψ.toFun p ∧
          f p = Prod.map id ψ.toFun p + (0, (c (ψ.toFun p.2).2 p.1, 0)) := by
  classical
  obtain ⟨Rh, hh⟩ := bf.height
  obtain ⟨Rs, hs⟩ := bf.shift R₀
  obtain ⟨Ra, ha⟩ := φ.shift_toFun R₀
  obtain ⟨Rb, hb⟩ := ψ.shift_toFun R₀
  obtain ⟨Rb', hb'⟩ := ψ.shift_invFun R₀
  obtain ⟨Kl, hKl⟩ := bf.bottom
  obtain ⟨Kr, hKr⟩ := bf.top
  obtain ⟨aS, haS⟩ := S.exists_below
  obtain ⟨bS, hbS⟩ := S.exists_above
  set T₀ := max (max Rh Rs) (max (max Ra Rb) (max Rb' R₀)) + 1
  have hT₀ : Rh < T₀ ∧ Rs < T₀ ∧ Ra < T₀ ∧ Rb < T₀ ∧ Rb' < T₀ ∧ R₀ < T₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine lt_add_of_le_of_pos ?_ one_pos <;> simp
  have hr2 : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
  have hrT : R₀ < r * (r * T₀) := by
    rw [← mul_assoc, hr2, one_mul]
    exact hT₀.2.2.2.2.2
  have habs : |r * T₀| = T₀ := by
    have : 0 ≤ T₀ := by linarith [hT₀.2.2.2.2.2]
    rcases hr with rfl | rfl <;> simp [abs_of_nonneg this]
  set line : BordismAmbient → ℝ → SurfaceAmbient := fun u s => (s, (r * T₀, u))
  have hline : ∀ u ∈ Z.toSubmanifold.carrier, ∀ s, line u s ∈ S.toSubmanifold.carrier :=
    fun u hu s => (hS _ hrT).2 hu
  have hsmooth : ∀ u ∈ Z.toSubmanifold.carrier, ContDiff ℝ ∞ fun s => f (line u s) := fun u hu =>
    contDiffOn_univ.1 (hf.2.1.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := univ))
      fun s _ => hline u hu s)
  have hfar : ∀ u ∈ Z.toSubmanifold.carrier, ∀ s, R₀ < r * (f (line u s)).2.1 ∧
      (f (line u s)).1 = s ∧ ∀ a, 0 ≤ a → f (line u s + (r * a) • ((0, (1, 0)) : SurfaceAmbient)) =
        f (line u s) + (r * a) • ((0, (1, 0)) : SurfaceAmbient) := by
    intro u hu s
    have hh' := hh _ (hline u hu s) (show Rh < |(line u s).2.1| by
      show Rh < |r * T₀|; rw [habs]; exact hT₀.1)
    rcases hr with rfl | rfl
    · obtain ⟨h1, h2⟩ := (hs _ (hline u hu s)).1 (show Rs < (line u s).2.1 by
        show Rs < 1 * T₀; linarith [hT₀.2.1])
      exact ⟨by simpa using h1, hh', fun a ha => h2 _ (by simpa using ha)⟩
    · obtain ⟨h1, h2⟩ := (hs _ (hline u hu s)).2 (show (line u s).2.1 < -Rs by
        show -1 * T₀ < -Rs; linarith [hT₀.2.1])
      exact ⟨by linarith, hh', fun a ha => h2 _ (by simpa using ha)⟩
  -- the two boundary maps at the base point of each line
  have htime : ∀ u ∈ Z.toSubmanifold.carrier, (ψ.toFun (r * T₀, u)).1 = r * T₀ ∧
      (ψ.toFun (r * T₀, u)).2 ∈ Z'.toSubmanifold.carrier := by
    intro u hu
    have hp := (hN (r * T₀, u) hrT).2 hu
    have h1 : (ψ.toFun (r * T₀, u)).1 = r * T₀ := hψ _ hp (by
      show R₀ < |r * T₀|; rw [habs]; exact hT₀.2.2.2.2.2)
    exact ⟨h1, (hN' _ (by rw [h1]; exact hrT)).1 (ψ.isSignedMap_toFun.1 hp)⟩
  have hpos : ∀ u ∈ Z.toSubmanifold.carrier,
      (∀ s, (f (line u s)).2.2 = (ψ.toFun (r * T₀, u)).2) ∧
        φ.toFun (r * T₀, u) = ψ.toFun (r * T₀, u) := by
    intro u hu
    have hcont : Continuous fun s => (f (line u s)).2.2 :=
      (continuous_snd.comp continuous_snd).comp (hsmooth u hu).continuous
    have hin : range (fun s => (f (line u s)).2.2) ⊆ Z'.toSubmanifold.carrier := by
      rintro _ ⟨s, rfl⟩
      exact (hT _ (hfar u hu s).1).1 (hf.1 (hline u hu s))
    have hss := Z'.finite_carrier.countable.isTotallyDisconnected _ hin
      (isPreconnected_range hcont)
    have h₀ : f (line u (Kr + 1)) = Prod.map id ψ.toFun (line u (Kr + 1)) :=
      hKr ⟨hline u hu _, lt_add_one Kr⟩
    have h₁ : f (line u (min Kl aS - 1)) = Prod.map id φ.toFun (line u (min Kl aS - 1)) :=
      hKl ⟨hline u hu _, show min Kl aS - 1 < Kl by linarith [min_le_left Kl aS]⟩
    have hconst : ∀ s, (f (line u s)).2.2 = (ψ.toFun (r * T₀, u)).2 := fun s =>
      (hss ⟨s, rfl⟩ ⟨Kr + 1, rfl⟩).trans (congrArg (fun x : SurfaceAmbient => x.2.2) h₀)
    refine ⟨hconst, Prod.ext ?_ ?_⟩
    · rw [(htime u hu).1]
      exact hφ _ ((haS _ (show (line u (min Kl aS - 1)).1 < aS from
        show min Kl aS - 1 < aS by linarith [min_le_right Kl aS])).1.1 (hline u hu _)).2
          (by show R₀ < |r * T₀|; rw [habs]; exact hT₀.2.2.2.2.2)
    · rw [← hconst (min Kl aS - 1), h₁]
      rfl
  -- the point of the source of a line of the target
  have hback : ∀ v ∈ Z'.toSubmanifold.carrier,
      (ψ.invFun (r * T₀, v)).2 ∈ Z.toSubmanifold.carrier := by
    intro v hv
    have hq := (hN' (r * T₀, v) hrT).2 hv
    have hp := ψ.isSignedMap_invFun.1 hq
    refine (hN _ ?_).1 hp
    rcases hr with rfl | rfl
    · simpa using ((hb' _ hq).1 (show Rb' < 1 * T₀ by linarith [hT₀.2.2.2.2.1])).1
    · linarith [((hb' _ hq).2 (show -1 * T₀ < -Rb' by linarith [hT₀.2.2.2.2.1])).1]
  set c : BordismAmbient → ℝ → ℝ := fun v s =>
    if v ∈ Z'.toSubmanifold.carrier then
      (f (line (ψ.invFun (r * T₀, v)).2 s)).2.1 - r * T₀ else 0
  have hzero : ∀ v s, max (max |Kl| |Kr|) |aS| < |s| → c v s = 0 := by
    intro v s hs'
    have h1 : |Kl| < |s| ∧ |Kr| < |s| ∧ |aS| < |s| :=
      ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hs',
        ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hs', (le_max_right _ _).trans_lt hs'⟩
    simp only [c]
    split_ifs with hv
    · have hu := hback v hv
      set u := (ψ.invFun (r * T₀, v)).2
      rcases lt_abs.1 hs' with h | h
      · rw [hKr ⟨hline u hu s, show Kr < s by
          linarith [le_abs_self Kr, le_max_right |Kl| |Kr|, le_max_left (max |Kl| |Kr|) |aS|]⟩]
        simp only [line, Prod.map, (htime u hu).1, sub_self]
      · rw [hKl ⟨hline u hu s, show s < Kl by
          linarith [neg_abs_le Kl, le_max_left |Kl| |Kr|, le_max_left (max |Kl| |Kr|) |aS|]⟩]
        simp only [line, Prod.map, (hpos u hu).2, (htime u hu).1, sub_self]
    · rfl
  refine ⟨c, max T₀ (max (max |Kl| |Kr|) |aS|), fun v => ?_, fun v => ?_,
    fun v s hs' => hzero v s ((le_max_right _ _).trans_lt hs'), fun p hp hpR => ?_⟩
  · simp only [c]
    split_ifs with hv
    · exact (hsmooth _ (hback v hv)).snd.fst.sub contDiff_const
    · exact contDiff_const
  · refine HasCompactSupport.intro (K := Icc (-max (max |Kl| |Kr|) |aS|) (max (max |Kl| |Kr|) |aS|))
      isCompact_Icc fun s hs' => hzero v s ?_
    by_contra h
    exact hs' (abs_le.1 (not_lt.1 h))
  · have hT' := le_max_left T₀ (max (max |Kl| |Kr|) |aS|)
    have hu : p.2.2 ∈ Z.toSubmanifold.carrier := (hS p (by linarith [hT₀.2.2.2.2.2])).1 hp
    have hpT : 0 ≤ r * p.2.1 - T₀ := by linarith
    set a := r * p.2.1 - T₀
    have he₀ : ((r * T₀, p.2.2) : ℝ × BordismAmbient) + (r * a) • (1, 0) = p.2 := by
      refine Prod.ext ?_ (by simp)
      show r * T₀ + r * a * 1 = p.2.1
      rw [mul_one, mul_sub, ← mul_assoc, hr2]
      ring
    have hmem := (hN (r * T₀, p.2.2) hrT).2 hu
    have hψp : ψ.toFun p.2 = ψ.toFun (r * T₀, p.2.2) + (r * a) • (1, 0) := by
      conv_lhs => rw [← he₀]
      rcases hr with rfl | rfl
      · exact ((hb _ hmem).1 (show Rb < 1 * T₀ by linarith [hT₀.2.2.2.1])).2 _ (by linarith)
      · exact ((hb _ hmem).2 (show -1 * T₀ < -Rb by linarith [hT₀.2.2.2.1])).2 _ (by linarith)
    have hφp : φ.toFun p.2 = φ.toFun (r * T₀, p.2.2) + (r * a) • (1, 0) := by
      have hmem' : ((r * T₀, p.2.2) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
        ((haS (line p.2.2 (aS - 1)) (show aS - 1 < aS by linarith)).1.1 (hline _ hu _)).2
      conv_lhs => rw [← he₀]
      rcases hr with rfl | rfl
      · exact ((ha _ hmem').1 (show Ra < 1 * T₀ by linarith [hT₀.2.2.1])).2 _ (by linarith)
      · exact ((ha _ hmem').2 (show -1 * T₀ < -Ra by linarith [hT₀.2.2.1])).2 _ (by linarith)
    have hsplit : line p.2.2 p.1 + (r * a) • ((0, (1, 0)) : SurfaceAmbient) = p :=
      Prod.ext (by simp [line]) (by simpa [line] using he₀)
    obtain ⟨-, h1, h2⟩ := hfar _ hu p.1
    refine ⟨Prod.ext rfl (by simp [hψp, hφp, (hpos _ hu).2]), ?_⟩
    conv_lhs => rw [← hsplit]
    rw [h2 _ hpT]
    have hv : (ψ.toFun p.2).2 = (ψ.toFun (r * T₀, p.2.2)).2 := by simp [hψp]
    have hbase : ψ.invFun (r * T₀, (ψ.toFun (r * T₀, p.2.2)).2) = (r * T₀, p.2.2) := by
      conv_lhs => rw [show ((r * T₀, (ψ.toFun (r * T₀, p.2.2)).2) : ℝ × BordismAmbient) =
        ψ.toFun (r * T₀, p.2.2) from Prod.ext (htime _ hu).1.symm rfl]
      exact ψ.left_inv hmem
    simp only [c, hv, if_pos (htime _ hu).2, hbase]
    refine Prod.ext (by simp [h1]) (Prod.ext ?_ (by simp [hψp, (hpos _ hu).1 p.1]))
    simp [hψp, (htime _ hu).1]
    ring

/-- Sliding one side of a 2-bordism gives mutually inverse signed self-maps of it. -/
theorem exists_side_map {T : TwoBordism M N} {Z : BordismPoints ε} {r R₀ R : ℝ}
    (hT : SignedSubmanifold.AgreeOn {q | R₀ < r * q.2.1} T.toSubmanifold Z.sheet)
    {c : BordismAmbient → ℝ → ℝ} (hc : ∀ u, ContDiff ℝ ∞ (c u))
    (hcs : ∀ u, HasCompactSupport (c u))
    (hzero : ∀ q ∈ T.toSubmanifold.carrier, R < |q.1| → c q.2.2 q.1 = 0) :
    ∃ (Ξ Ξ' : SurfaceAmbient → SurfaceAmbient) (R' : ℝ),
      SignedSubmanifold.IsSignedMap Ξ T.toSubmanifold T.toSubmanifold ∧
      SignedSubmanifold.IsSignedMap Ξ' T.toSubmanifold T.toSubmanifold ∧
      LeftInvOn Ξ' Ξ T.toSubmanifold.carrier ∧ LeftInvOn Ξ Ξ' T.toSubmanifold.carrier ∧
      (∀ q ∈ T.toSubmanifold.carrier,
        R < |q.1| ∨ r * q.2.1 ≤ R₀ + 1 → Ξ q = q) ∧
      ∀ q ∈ T.toSubmanifold.carrier, R' < r * q.2.1 → Ξ q = q + (0, (c q.2.2 q.1, 0)) := by
  classical
  choose θ hθ hθ' hdet hfst hfix T' hT' using fun u => exists_sideSlide (hc u) (hcs u) r (R₀ + 1)
  obtain ⟨R', hR'⟩ := (Z.finite_carrier.image T').bddAbove
  set U : Set SurfaceAmbient := {q | R₀ < r * q.2.1}
  set W : Set SurfaceAmbient := {q | r * q.2.1 < R₀ + 1}
  have hπ : Continuous fun q : SurfaceAmbient => r * q.2.1 :=
    continuous_const.mul (continuous_fst.comp continuous_snd)
  have hU : IsOpen U := isOpen_lt continuous_const hπ
  have hW : IsOpen W := isOpen_lt hπ continuous_const
  obtain ⟨hF, hF'⟩ := isSignedMap_sheetSlide Z θ hθ hθ' hdet
  set F : SurfaceAmbient → SurfaceAmbient := fun q => planeProd BordismAmbient (θ q.2.2) q
  set F' : SurfaceAmbient → SurfaceAmbient := fun q => planeProd BordismAmbient (θ q.2.2).symm q
  have hlow : ∀ q : SurfaceAmbient, r * q.2.1 ≤ R₀ + 1 → F q = q ∧ F' q = q := by
    intro q hq
    have e := hfix q.2.2 (q.1, q.2.1) (Or.inl hq)
    exact ⟨by simp [F, planeProd_apply, e],
      by simp [F', planeProd_apply, (θ q.2.2).symm_apply_eq.2 e.symm]⟩
  have hkeep : ∀ q : SurfaceAmbient, q ∈ U → F q ∈ U ∧ F' q ∈ U := by
    intro q (hq : R₀ < r * q.2.1)
    constructor
    · by_contra h
      have h' : r * (F q).2.1 ≤ R₀ := not_lt.1 h
      have e := (hlow (F q) (by linarith)).2
      have : F' (F q) = q := by simp [F, F', planeProd_apply]
      rw [this] at e
      rw [← e] at h'
      linarith
    · by_contra h
      have h' : r * (F' q).2.1 ≤ R₀ := not_lt.1 h
      have e := (hlow (F' q) (by linarith)).1
      have : F (F' q) = q := by simp [F, F', planeProd_apply]
      rw [this] at e
      rw [← e] at h'
      linarith
  refine ⟨fun q => if q ∈ U then F q else id q, fun q => if q ∈ U then F' q else id q,
    max R' R₀, ?_, ?_, fun q hq => ?_, fun q hq => ?_, fun q hq h => ?_, fun q hq h => ?_⟩
  · exact SignedSubmanifold.IsSignedMap.piecewise hU hW
      (fun q _ => (lt_or_ge R₀ (r * q.2.1)).imp id fun h => show r * q.2.1 < R₀ + 1 by linarith)
      hT (.refl _ _) hT (.refl W _) hF (SignedSubmanifold.isSignedMap_id _)
      (fun q hq => (hkeep q hq.2).1) (fun q hq => hq.2)
      fun q hq => (hlow q (le_of_lt hq.2.2)).1
  · exact SignedSubmanifold.IsSignedMap.piecewise hU hW
      (fun q _ => (lt_or_ge R₀ (r * q.2.1)).imp id fun h => show r * q.2.1 < R₀ + 1 by linarith)
      hT (.refl _ _) hT (.refl W _) hF' (SignedSubmanifold.isSignedMap_id _)
      (fun q hq => (hkeep q hq.2).2) (fun q hq => hq.2)
      fun q hq => (hlow q (le_of_lt hq.2.2)).2
  · by_cases h : q ∈ U
    · simp only [h, (hkeep q h).1, if_true]
      simp [F, F', planeProd_apply]
    · simp [h]
  · by_cases h : q ∈ U
    · simp only [h, (hkeep q h).2, if_true]
      simp [F, F', planeProd_apply]
    · simp [h]
  · show (if q ∈ U then F q else id q) = q
    split_ifs with hqU
    · rcases h with h | h
      · simp [F, planeProd_apply, hfix q.2.2 (q.1, q.2.1) (Or.inr (hzero q hq h))]
      · exact (hlow q h).1
    · rfl
  · have hR₀' : R₀ < r * q.2.1 := by linarith [(le_max_right R' R₀).trans_lt h]
    have hu : q.2.2 ∈ Z.toSubmanifold.carrier := ((hT q hR₀').1.1 hq).2.2
    simp only [show q ∈ U from hR₀', if_true, F, planeProd_apply,
      hT' q.2.2 (q.1, q.2.1) (by linarith [hR' ⟨_, hu, rfl⟩, (le_max_left R' R₀).trans_lt h])]
    simp [Prod.ext_iff]

/-- Along diffeomorphisms which keep time far out, a diffeomorphism can be taken equal to them
outside a box of the plane. -/
theorem IsDiffeomorphicAlong.exists_exact {X' Y' : BordismPoints ε} {M' N' : MooreBordism X' Y'}
    {φ : M.Diffeo M'} {ψ : N.Diffeo N'} {S : TwoBordism M N} {T : TwoBordism M' N'}
    (h : IsDiffeomorphicAlong φ ψ S T) {R₁ : ℝ}
    (hφ : ∀ p ∈ M.toSubmanifold.carrier, R₁ < |p.1| → (φ.toFun p).1 = p.1)
    (hψ : ∀ p ∈ N.toSubmanifold.carrier, R₁ < |p.1| → (ψ.toFun p).1 = p.1) :
    ∃ R f g, SignedSubmanifold.IsSignedMap f S.toSubmanifold T.toSubmanifold ∧
      SignedSubmanifold.IsSignedMap g T.toSubmanifold S.toSubmanifold ∧
      LeftInvOn g f S.toSubmanifold.carrier ∧ LeftInvOn f g T.toSubmanifold.carrier ∧
      EqOn f (Prod.map id φ.toFun)
        (S.toSubmanifold.carrier ∩ {q | q.1 < -R ∨ R < |q.2.1|}) ∧
      EqOn f (Prod.map id ψ.toFun)
        (S.toSubmanifold.carrier ∩ {q | R < q.1 ∨ R < |q.2.1|}) := by
  obtain ⟨f, g, hf, hg, hgf, hfg, bf, -⟩ := h
  obtain ⟨δ, hδ, hSl⟩ := S.exists_left
  obtain ⟨δ', hδ', hTl⟩ := T.exists_left
  obtain ⟨RS, hSr⟩ := S.exists_right
  obtain ⟨RT, hTr⟩ := T.exists_right
  set R₀ := max (max (max RS RT) (max N.length N'.length)) (max R₁ 0)
  have hR₀ : RS ≤ R₀ ∧ RT ≤ R₀ ∧ N.length ≤ R₀ ∧ N'.length ≤ R₀ ∧ R₁ ≤ R₀ ∧ 0 ≤ R₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [R₀]
  have hYS : SignedSubmanifold.AgreeOn {q | R₀ < 1 * q.2.1} S.toSubmanifold Y.sheet :=
    hSr.mono fun q (hq : R₀ < 1 * q.2.1) => ⟨trivial, show RS < q.2.1 by linarith, trivial⟩
  have hYT : SignedSubmanifold.AgreeOn {q | R₀ < 1 * q.2.1} T.toSubmanifold Y'.sheet :=
    hTr.mono fun q (hq : R₀ < 1 * q.2.1) => ⟨trivial, show RT < q.2.1 by linarith, trivial⟩
  have hXS : SignedSubmanifold.AgreeOn {q | R₀ < -1 * q.2.1} S.toSubmanifold X.sheet :=
    hSl.mono fun q (hq : R₀ < -1 * q.2.1) => ⟨trivial, show q.2.1 < δ by linarith, trivial⟩
  have hXT : SignedSubmanifold.AgreeOn {q | R₀ < -1 * q.2.1} T.toSubmanifold X'.sheet :=
    hTl.mono fun q (hq : R₀ < -1 * q.2.1) => ⟨trivial, show q.2.1 < δ' by linarith, trivial⟩
  have hmem : ∀ {Z : BordismPoints ε} {r : ℝ} {A : SignedSubmanifold ε 2 SurfaceAmbient},
      SignedSubmanifold.AgreeOn {q | R₀ < r * q.2.1} A Z.sheet →
      ∀ q : SurfaceAmbient, R₀ < r * q.2.1 →
        (q ∈ A.carrier ↔ q.2.2 ∈ Z.toSubmanifold.carrier) := fun h q hq =>
    (h q hq).1.trans ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩
  have hright : ∀ {U V : BordismPoints ε} (A : MooreBordism U V), A.length ≤ R₀ →
      ∀ p : ℝ × BordismAmbient, R₀ < 1 * p.1 →
        (p ∈ A.toSubmanifold.carrier ↔ p.2 ∈ V.toSubmanifold.carrier) := fun A hA p hp =>
    (A.mem_iff_of_length_le (show A.length ≤ p.1 by linarith)).1.trans
      ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have hleft : ∀ {U V : BordismPoints ε} (A : MooreBordism U V) (p : ℝ × BordismAmbient),
      R₀ < -1 * p.1 → (p ∈ A.toSubmanifold.carrier ↔ p.2 ∈ U.toSubmanifold.carrier) :=
    fun A p hp => (A.mem_iff_of_neg (show p.1 ≤ 0 by linarith)).1.trans
      ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have hφ' := fun p hp h => hφ p hp (hR₀.2.2.2.2.1.trans_lt h)
  have hψ' := fun p hp h => hψ p hp (hR₀.2.2.2.2.1.trans_lt h)
  obtain ⟨c, K, hc, hcs, hcK, hcf⟩ :=
    exists_side_shift hf bf (Or.inl rfl) hR₀.2.2.2.2.2 hφ' hψ' (hmem hYS) (hmem hYT)
      (hright N hR₀.2.2.1) (hright N' hR₀.2.2.2.1)
  obtain ⟨c', K', hc', hcs', hcK', hcf'⟩ :=
    exists_side_shift hf bf (Or.inr rfl) hR₀.2.2.2.2.2 hφ' hψ' (hmem hXS) (hmem hXT)
      (hleft N) (hleft N')
  set K₀ := max K K'
  have hK₀ : K ≤ K₀ ∧ K' ≤ K₀ := ⟨le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Ξ, Ξ', P, hΞ, hΞ', hl, hl', hfix, hmove⟩ := exists_side_map hYT
    (c := fun v s => -c v s) (fun v => (hc v).neg) (fun v => (hcs v).neg) (R := K₀)
    fun q _ h => by simp [hcK q.2.2 q.1 (by linarith)]
  obtain ⟨Ω, Ω', P', hΩ, hΩ', hm, hm', hfix', hmove'⟩ := exists_side_map hXT
    (c := fun v s => -c' v s) (fun v => (hc' v).neg) (fun v => (hcs' v).neg) (R := K₀)
    fun q _ h => by simp [hcK' q.2.2 q.1 (by linarith)]
  obtain ⟨Kl, hKl⟩ := bf.bottom
  obtain ⟨Kr, hKr⟩ := bf.top
  obtain ⟨Rs, hs⟩ := bf.shift (max P P' + R₀ + 1 + |max P P'|)
  set R := max (max K₀ Rs) (max (max |Kl| |Kr|) (R₀ + 1))
  have hR : K₀ ≤ R ∧ Rs ≤ R ∧ |Kl| ≤ R ∧ |Kr| ≤ R ∧ R₀ + 1 ≤ R := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [R]
  refine ⟨R, Ω ∘ Ξ ∘ f, g ∘ Ξ' ∘ Ω', hΩ.comp (hΞ.comp hf), hg.comp (hΞ'.comp hΩ'),
    fun p hp => by simp [hm (hΞ.1 (hf.1 hp)), hl (hf.1 hp), hgf hp],
    fun q hq => by simp [hfg (hΞ'.1 (hΩ'.1 hq)), hl' (hΩ'.1 hq), hm' hq], ?_, ?_⟩
  -- at large heights the slides are trivial, far out in time they undo the shifts
  all_goals
    rintro p ⟨hp, hpR⟩
    have hfT := hf.1 hp
    simp only [Function.comp_apply]
    rcases hpR with hpR | hpR
  · have hfp := hKl ⟨hp, show p.1 < Kl by linarith [neg_abs_le Kl]⟩
    have h1 : K₀ < |(f p).1| := by rw [hfp]; exact lt_abs.2 (Or.inr (show K₀ < -p.1 by linarith))
    rw [hfix _ hfT (Or.inl h1), hfix' _ hfT (Or.inl h1), hfp]
  on_goal 2 =>
    have hfp := hKr ⟨hp, show Kr < p.1 by linarith [le_abs_self Kr]⟩
    have h1 : K₀ < |(f p).1| := by rw [hfp]; exact lt_abs.2 (Or.inl (show K₀ < p.1 by linarith))
    rw [hfix _ hfT (Or.inl h1), hfix' _ hfT (Or.inl h1), hfp]
  all_goals
    rcases lt_abs.1 hpR with h | h
    · obtain ⟨heq, hfp⟩ := hcf p hp (by linarith)
      have h1 : max P P' + R₀ + 1 + |max P P'| < (f p).2.1 := ((hs p hp).1 (by linarith)).1
      have hP : P < 1 * (f p).2.1 := by linarith [le_max_left P P', abs_nonneg (max P P')]
      have e : Ξ (f p) = Prod.map id ψ.toFun p := by
        rw [hmove _ hfT hP, hfp]
        simp [Prod.ext_iff]
      have htime : (ψ.toFun p.2).1 = p.2.1 := by
        refine hψ' _ ?_ (lt_abs.2 (Or.inl (by linarith)))
        exact (hright N hR₀.2.2.1 p.2 (by linarith)).2 ((hmem hYS p (by linarith)).1 hp)
      rw [hfix' _ (hΞ.1 hfT) (Or.inr (by
        rw [e]
        show -1 * (ψ.toFun p.2).1 ≤ R₀ + 1
        linarith [hR₀.2.2.2.2.2])), e]
      all_goals exact heq.symm
    · obtain ⟨heq, hfp⟩ := hcf' p hp (by linarith)
      have h1 : (f p).2.1 < -(max P P' + R₀ + 1 + |max P P'|) := ((hs p hp).2 (by linarith)).1
      have hP : P' < -1 * (f p).2.1 := by linarith [le_max_right P P', abs_nonneg (max P P')]
      have e : Ξ (f p) = f p := hfix _ hfT
          (Or.inr (by linarith [neg_abs_le (max P P'), hR₀.2.2.2.2.2]))
      rw [e, hmove' _ hfT hP, hfp]
      first
        | (simp [Prod.ext_iff]; done)
        | (refine Eq.trans ?_ heq.symm; simp [Prod.ext_iff])

/-- Diffeomorphic along identities means equivalent. -/
theorem IsDiffeomorphicAlong.isEquivalent {φ : M.Diffeo M} {ψ : N.Diffeo N} {S T : TwoBordism M N}
    (h : IsDiffeomorphicAlong φ ψ S T) (hφ : EqOn φ.toFun id M.toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun id N.toSubmanifold.carrier) : IsEquivalent S T := by
  obtain ⟨R, f, g, hf, hg, hgf, hfg, e₁, e₂⟩ :=
    (h.congr (φ₁ := MooreBordism.Diffeo.refl M) (ψ₁ := MooreBordism.Diffeo.refl N) hφ
        hψ).exists_exact
      (R₁ := 0) (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨δ, hδ, hSl⟩ := S.exists_left
  obtain ⟨δ', hδ', hTl⟩ := T.exists_left
  obtain ⟨RS, hSr⟩ := S.exists_right
  obtain ⟨RT, hTr⟩ := T.exists_right
  obtain ⟨aS, haS⟩ := S.exists_below
  obtain ⟨aT, haT⟩ := T.exists_below
  obtain ⟨bS, hbS⟩ := S.exists_above
  obtain ⟨bT, hbT⟩ := T.exists_above
  set R' := max (max R 0) (max (max (max RS RT) (max bS bT)) (max (-aS) (-aT)))
  have hR' : R ≤ R' ∧ 0 ≤ R' ∧ RS ≤ R' ∧ RT ≤ R' ∧ bS ≤ R' ∧ bT ≤ R' ∧ -aS ≤ R' ∧ -aT ≤ R' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [R']
  have hfix : EqOn f id (S.toSubmanifold.carrier ∩ exterior R') := by
    rintro p ⟨hp, hpR | hpR⟩
    · rcases lt_abs.1 hpR with h | h
      · exact e₂ ⟨hp, Or.inl (show R < p.1 by linarith)⟩
      · exact e₁ ⟨hp, Or.inl (show p.1 < -R by linarith)⟩
    · exact e₁ ⟨hp, Or.inr (hR'.1.trans_lt hpR)⟩
  refine ⟨R', f, g, hf, hg, hgf, hfg, hfix, fun q hq => ?_⟩
  have hqS : q ∈ S.toSubmanifold.carrier := by
    rcases hq.2 with h | h <;> rcases lt_abs.1 h with h | h
    · exact (hbS q (show bS < q.1 by linarith)).1.2
        ((hbT q (show bT < q.1 by linarith)).1.1 hq.1)
    · exact (haS q (show q.1 < aS by linarith)).1.2
        ((haT q (show q.1 < aT by linarith)).1.1 hq.1)
    · exact (hSr q ⟨trivial, show RS < q.2.1 by linarith, trivial⟩).1.2
        ((hTr q ⟨trivial, show RT < q.2.1 by linarith, trivial⟩).1.1 hq.1)
    · exact (hSl q ⟨trivial, show q.2.1 < δ by linarith, trivial⟩).1.2
        ((hTl q ⟨trivial, show q.2.1 < δ' by linarith, trivial⟩).1.1 hq.1)
  have e := hfix ⟨hqS, hq.2⟩
  calc g q = g (f q) := by rw [e]; rfl
    _ = q := hgf hqS

end TwoBordism

end Canon
