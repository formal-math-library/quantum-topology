import Canon.TangleGeneral.Higher.Proofs.Birth.MovedScaled
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltFamily

/-!
# Members of the tilted family

At a parameter where a member has a birth chart with data in the class of births, the member of
the tilted family has the moved chart, whose height is the old one flattened and turned about the
inflection, and its data stay in the class with no margin.  Its fold is the span of the axis where
the tilted profile lies in the last times, with this profile as value, so it is a star, and at time
one it has no critical point.

## Main definitions

* `TangleGeneral.Higher.tiltInstant w`: the instant of the tilt at a parameter.
* `TangleGeneral.Higher.tiltHeight`: the height of the moved chart.

## Main results

* `TangleGeneral.Higher.exists_memberChart_tiltedFamily`: the chart, with the data.
* `TangleGeneral.Higher.isStarAt_tiltedFamily`: the member is a star.
* `TangleGeneral.Higher.deriv_foldValue_tiltedFamily_pos`: where the profile only rises.
* `TangleGeneral.Higher.deriv_foldValue_tiltedFamily_pos_of_one`: at time one it rises.
-/

open Set Filter Function Canon.Bordism HigherBord
open CobordismGeneral (IsAxisFunction axisRestriction)
open CobordismGeneral.Generation (Coord)
open CobordismLow.Sites (spanFold)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous (Plane markProj simplexMembers)
open TangleGeneral.Generation (AmbientMove positionCoords)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open scoped ContDiff Matrix Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Height

variable {N : ℕ} {p : Fin N}

/-- A height flattened across the axis and turned about a point of it. -/
def tiltHeight (f : (Fin N → ℝ) → ℝ) (p : Fin N) (a b c : ℝ) (x : Fin N → ℝ) : ℝ :=
  flatten f p a x + b * (x p - c)

variable {f : (Fin N → ℝ) → ℝ} {a b c : ℝ}

/-- On the axis a linear function is added. -/
theorem axisRestriction_tiltHeight :
    axisRestriction (tiltHeight f p a b c) p =
      fun X ↦ axisRestriction f p X + b * (X - c) := by
  funext X
  show flatten f p a (Pi.single p X) + b * ((Pi.single p X : Fin N → ℝ) p - c) = _
  rw [Pi.single_eq_same, ← axisRestriction_flatten (f := f) (p := p) (Λ := a)]
  rfl

variable (hf : ContDiff ℝ ∞ f)
include hf

/-- The slope along the axis. -/
theorem deriv_axisRestriction_tiltHeight :
    deriv (axisRestriction (tiltHeight f p a b c) p) =
      fun X ↦ deriv (axisRestriction f p) X + b := by
  funext X
  rw [axisRestriction_tiltHeight]
  have hg : ContDiff ℝ ∞ (axisRestriction f p) := CobordismGeneral.contDiff_axisRestriction hf
  refine (((hg.differentiable (by simp) X).hasDerivAt).fun_add
    (((hasDerivAt_id X).sub_const c).const_mul b)).deriv.trans ?_
  simp

/-- The higher derivatives along the axis stay. -/
theorem iteratedDeriv_axisRestriction_tiltHeight (j : ℕ) (X : ℝ) :
    iteratedDeriv (j + 2) (axisRestriction (tiltHeight f p a b c) p) X =
      iteratedDeriv (j + 2) (axisRestriction f p) X := by
  rw [iteratedDeriv_succ', deriv_axisRestriction_tiltHeight hf, iteratedDeriv_succ',
    deriv_add_const', ← iteratedDeriv_succ', ← iteratedDeriv_succ']

/-- The derivative. -/
theorem fderiv_tiltHeight (x : Fin N → ℝ) :
    fderiv ℝ (tiltHeight f p a b c) x = fderiv ℝ (flatten f p a) x +
      b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p := by
  have hF : ContDiff ℝ ∞ (flatten f p a) :=
    (contDiff_flatten (F := fun q : (Fin N → ℝ) × ℝ ↦ f q.1) (hf.comp contDiff_fst)
      (contDiff_const (c := a))).comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  exact ((hF.differentiable (by simp) x).hasFDerivAt.add
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p).hasFDerivAt).sub_const
      c).const_mul b)).fderiv

/-- The second derivative is that of the flattening. -/
theorem hessian_tiltHeight (x : Fin N → ℝ) :
    fderiv ℝ (fderiv ℝ (tiltHeight f p a b c)) x = fderiv ℝ (fderiv ℝ (flatten f p a)) x := by
  rw [funext (fderiv_tiltHeight hf), fderiv_add_const]

/-- **The fold is kept.** -/
theorem isAxisFunction_tiltHeight (h : IsAxisFunction f p) (ha : 0 ≤ a) :
    IsAxisFunction (tiltHeight f p a b c) p where
  neg x v hv hvi := by
    rw [hessian_tiltHeight hf]
    exact (isAxisFunction_flatten h (hf.of_le (WithTop.coe_le_coe.2 le_top)) ha).neg x v hv hvi
  pos x v hv hvi := by
    rw [hessian_tiltHeight hf]
    exact (isAxisFunction_flatten h (hf.of_le (WithTop.coe_le_coe.2 le_top)) ha).pos x v hv hvi
  axis X v hv := by
    rw [fderiv_tiltHeight hf]
    simp [(isAxisFunction_flatten h (hf.of_le (WithTop.coe_le_coe.2 le_top)) ha).axis X v hv, hv]
  third X := by
    rw [iteratedDeriv_axisRestriction_tiltHeight hf 1]
    exact h.third X

end Height

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {I₀ : ∀ i, IntSimplex (K i) l}

/-- The instant of the tilt at a parameter. -/
def tiltInstant (w : Fin (l + 1) → ℝ) (y : Fin (l + 1) → ℝ) : ℝ :=
  tiltStage (tiltTimes w) (y, 1)

/-- It is smooth. -/
theorem contDiff_tiltInstant (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (tiltInstant w) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_tiltTimes w))

/-- It is not negative. -/
theorem tiltInstant_nonneg (w : Fin (l + 1) → ℝ) (y : Fin (l + 1) → ℝ) : 0 ≤ tiltInstant w y :=
  Real.smoothTransition.nonneg _

/-- At the values one it is one. -/
theorem tiltInstant_one (s : ExtSimplex l) : tiltInstant (fun _ ↦ 1) s.1 = 1 := by
  simp [tiltInstant, tiltStage, tiltTimes_val, ExtSimplex.affine_one, Real.smoothTransition.one]

/-- **The tilt forwards**: the last coordinate flattened about the profile and turned. -/
theorem invTimesAt_starTilt (C : CobordismGeneral.Generation.StarProfile (lastTwoIntervals I₀))
    (hC : IsSmoothProfile C.profile) (hn : 0 < n) (w : Fin (l + 1) → ℝ) (s : ExtSimplex l)
    (y : Fin (k + (n + 1)) → ℝ) :
    (∀ i, i ≠ Fin.last (k + n) →
        (starTilt C hC hn (contDiff_tiltTimes w)).invTimesAt s y i = y i) ∧
      (starTilt C hC hn (contDiff_tiltTimes w)).invTimesAt s y (Fin.last (k + n)) =
        y (Fin.last (k + n)) + tiltFactor (profileFunction C) (pointValue C.straightStart)
          (pointValue C.straightEnd) (pointValue C.spanStart) (pointValue C.spanEnd)
          (pointValue ((lastTwoIntervals I₀).lo 1 0))
          (pointValue ((lastTwoIntervals I₀).hi 1 (Fin.last _))) (tiltTimes w) (s.1, 1) *
          (y (Fin.last (k + n)) - C.profile (y (axisDir k n), s)) +
        tiltInstant w s.1 * spanTiltRate (profileFunction C) (pointValue C.straightStart)
          (pointValue C.straightEnd) s.1 *
          (y (axisDir k n) - spanInflection (profileFunction C) s.1) := by
  have e : (starTilt C hC hn (contDiff_tiltTimes w)).invTimesAt s y =
      tiltCoords (axisDir k n) (Fin.last (k + n)) (profileFunction C)
        (pointValue C.straightStart) (pointValue C.straightEnd) (pointValue C.spanStart)
        (pointValue C.spanEnd) (pointValue ((lastTwoIntervals I₀).lo 1 0))
        (pointValue ((lastTwoIntervals I₀).hi 1 (Fin.last _))) (tiltTimes w) (y, (s.1, 1)) := by
    simp [AmbientMove.invTimesAt, starTilt, IsTiltRoom.tiltAmbient, AmbientMove.ofCoordinates]
  rw [e]
  refine ⟨fun i hi ↦ by simp [tiltCoords, flattenMove, hi], ?_⟩
  simp [tiltCoords, flattenMove, tiltRise, tiltInstant, profileFunction, simplexPoint_val]
  ring

section Member

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {p : Fin (n + 1)}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {C : FoldStar σ.toPBordSimplex} (hn : 0 < n)
  (hs : HasFoldSlopes σ.toPBordSimplex C.toProfile) (w : Fin (l + 1) → ℝ) {s : ExtSimplex l}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (h : IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh)

include hn h in
/-- **On the fold of the profile a chart has the profile as height.** -/
theorem mem_dom_and_height_eq {Y : ℝ} (hY : Y ∈ C.toProfile.foldSet s) :
    (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom ∧
      F (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) = C.toProfile.profile (Y, s) := by
  obtain ⟨⟨x₀, y, t⟩, hx, rfl, rfl, hf⟩ := C.onFold s Y hY
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  obtain ⟨hdom, e⟩ :=
    (mem_foldPoints_iff (σ := σ.toPBordSimplex) hn h).1 ⟨hx, hf, rfl⟩
  refine ⟨hdom, (h.last_eq _ hdom).symm.trans ?_⟩
  rw [e]
  exact (C.isFold _ hx hf).2

include h in
/-- The axis over the span where the tilted profile is inside the last times comes into the
boxes. -/
theorem mem_movedDomain_starTilt {Y : ℝ}
    (hY : Y ∈ spanFold C.toProfile.squeezedGrid (tiltedProfile C.toProfile (tiltInstant w)) s) :
    (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈
      movedDomain (starTilt C.toProfile C.isSmooth hn (contDiff_tiltTimes w))
        (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1) s
        {q | (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom}
        fun q ↦ φ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1) := by
  let o : ExtSimplex 0 := ExtSimplex.vertex 0
  let P := C.toProfile
  let Φ := starTilt P C.isSmooth hn (contDiff_tiltTimes w)
  let J := foldIntervals P C.isSmooth fun _ ↦ 1
  obtain ⟨hJ₀, hJ₁⟩ : (J (axisDir k n)).a 0 s = P.spanStart s ∧
      (J (axisDir k n)).b (Fin.last _) s = P.spanEnd s :=
    foldIntervals_one_span P C.isSmooth hn s
  have hne : ∀ y i, i ≠ Fin.last (k + n) → Φ.invTimesAt s y i = y i := fun y ↦
    (invTimesAt_starTilt P C.isSmooth hn w s y).1
  have hY₀ : Y ∈ Ioo (P.spanStart s) (P.spanEnd s) :=
    ⟨(if_pos (P.first_zero_last s).1).ge.trans_lt (hY 0).1,
      (hY 0).2.trans_le (if_neg (P.first_zero_last s).2).le⟩
  obtain ⟨hdom, hF⟩ := mem_dom_and_height_eq hn h (profile_span P (Ioo_subset_Icc_self hY₀)).1
  refine ⟨hdom, fun i ↦ ?_⟩
  have hax : φ (Pi.single p Y, o.1) (axisDir k n) = Y := by
    rw [h.part_axisDir hn hdom]
    exact Pi.single_eq_same (M := fun _ : Fin (n + 1) ↦ ℝ) p Y
  dsimp only
  by_cases e₁ : i = Fin.last (k + n)
  · subst e₁
    have hlast : Φ.invTimesAt s (φ (Pi.single p Y, o.1)) (Fin.last (k + n)) =
        tiltedProfile P (tiltInstant w) (Y, s) := by
      refine (invTimesAt_starTilt P C.isSmooth hn w s _).2.trans ?_
      simp only [hax, show φ (Pi.single p Y, o.1) (Fin.last (k + n)) = P.profile (Y, s) from
        (h.last_eq _ hdom).trans hF, sub_self, mul_zero, add_zero, tiltedProfile, spanTilted,
        profileFunction, simplexPoint_val]
    rw [hlast]
    exact ⟨(foldIntervals_one P C.isSmooth hn 1 0 s).1.trans_lt (hY 1).1,
      (hY 1).2.trans_eq (foldIntervals_one P C.isSmooth hn 1 (Fin.last _) s).2.symm⟩
  rw [hne _ i e₁]
  by_cases e₀ : i = axisDir k n
  · subst e₀
    rw [hax, hJ₀, hJ₁]
    exact hY₀
  rw [foldIntervals_of_ne P C.isSmooth _ e₀ e₁]
  exact σ.subset_box _ ((h.mem_iff _ o).2 ⟨_, hdom, rfl⟩) i

include h in
/-- **The chart of the member of the tilted family, with the data**: the height restricts on the
fold of the profile to the tilted profile, and the axis over the span where this is inside the last
times is in the domain. -/
theorem exists_memberChart_tiltedFamily {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {j : ℕ} (hdata : HasMemberAxisData p (IsPairClass g j) (simplexMembers σ s) dom φ F) :
    ∃ dom' φ' F' sh',
      IsBirthChart (l := 0) p
          (memberOverPoint (tiltedFamily σ C hn hs (markTwistAction k n) w).M s)
          dom' φ' F' sh' ∧
        HasMemberAxisData p (IsPairClass g j)
          (simplexMembers (tiltedFamily σ C hn hs (markTwistAction k n) w) s) dom' φ' F' ∧
        (∀ Y ∈ C.toProfile.foldSet s,
          F' (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) =
            tiltedProfile C.toProfile (tiltInstant w) (Y, s)) ∧
        ∀ Y ∈ spanFold C.toProfile.squeezedGrid (tiltedProfile C.toProfile (tiltInstant w)) s,
          (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom' := by
  let o : ExtSimplex 0 := ExtSimplex.vertex 0
  let P := C.toProfile
  let Φ := starTilt P C.isSmooth hn (contDiff_tiltTimes w)
  let J := foldIntervals P C.isSmooth fun _ ↦ 1
  let a := tiltFactor (profileFunction P) (pointValue P.straightStart) (pointValue P.straightEnd)
    (pointValue P.spanStart) (pointValue P.spanEnd)
    (pointValue ((lastTwoIntervals σ.I).lo 1 0))
    (pointValue ((lastTwoIntervals σ.I).hi 1 (Fin.last _))) (tiltTimes w) (s.1, 1)
  let b := tiltInstant w s.1 * spanTiltRate (profileFunction P) (pointValue P.straightStart)
    (pointValue P.straightEnd) s.1
  let c := spanInflection (profileFunction P) s.1
  have hroom := isTiltRoom_starProfile P C.isSmooth (σ.I (Fin.last (k + n))).smooth_a
    (σ.I (Fin.last (k + n))).smooth_b
  have ha₀ : 0 ≤ a := hroom.tiltFactor_nonneg _ _
  have hne : ∀ y i, i ≠ Fin.last (k + n) → Φ.invTimesAt s y i = y i := fun y ↦
    (invTimesAt_starTilt P C.isSmooth hn w s y).1
  have hfwd : ∀ y, Φ.invTimesAt s y (Fin.last (k + n)) = y (Fin.last (k + n)) +
      a * (y (Fin.last (k + n)) - P.profile (y (axisDir k n), s)) + b * (y (axisDir k n) - c) :=
    fun y ↦ (invTimesAt_starTilt P C.isSmooth hn w s y).2
  obtain ⟨hJ₀, hJ₁⟩ : (J (axisDir k n)).a 0 s = P.spanStart s ∧
      (J (axisDir k n)).b (Fin.last _) s = P.spanEnd s :=
    foldIntervals_one_span P C.isSmooth hn s
  -- the chart at the parameter alone
  have h₀ : IsBirthChart (l := 0) p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ univ})
      {q | (q.1, o.1) ∈ dom} (fun q ↦ φ (q.1, o.1)) (fun q ↦ F (q.1, o.1))
      (fun z ↦ sh (z.1, o.1)) := by
    have := h.member o
    rwa [show memberOverPoint (memberOverPoint σ.M s) o =
      memberOverPoint σ.M s ∩ {y | y.2.1 ∈ univ} from Set.ext fun y ↦ by
        simp [memberOverPoint]] at this
  have hf : ContDiff ℝ ∞ fun x : Fin (n + 1) → ℝ ↦ F (x, o.1) :=
    h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
  let F' : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ := fun q ↦
    tiltHeight (fun x ↦ F (x, o.1)) p a b c q.1
  have hF' : ContDiff ℝ ∞ F' :=
    ((contDiff_flatten (F := fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ F (q.1, o.1))
      (h.contDiff_height.comp (contDiff_fst.prodMk contDiff_const))
      (contDiff_const (c := a))).add (contDiff_const.mul
        (((contDiff_apply ℝ ℝ p).comp contDiff_fst).sub contDiff_const)))
  have haxis : ∀ u, IsAxisFunction (fun x ↦ F' (x, u)) p := fun _ ↦
    isAxisFunction_tiltHeight hf (h.isAxisFunction o.1) ha₀
  -- points which come into the boxes are on the span
  have hspan : ∀ q ∈ movedDomain Φ J s {q | (q.1, o.1) ∈ dom} (fun q ↦ φ (q.1, o.1)),
      q.1 p ∈ P.foldSet s ∧ φ (q.1, o.1) (axisDir k n) = q.1 p := fun q hq ↦ by
    have hax := h.part_axisDir hn hq.1
    have hb := hq.2 (axisDir k n)
    simp only [] at hb hax
    rw [hne _ (axisDir k n) (axisDir_ne_last hn), hax, hJ₀, hJ₁] at hb
    exact ⟨(profile_span P (Ioo_subset_Icc_self hb)).1, hax⟩
  have hlast : ∀ q ∈ movedDomain Φ J s {q | (q.1, o.1) ∈ dom} (fun q ↦ φ (q.1, o.1)),
      Φ.invTimesAt s (φ (q.1, o.1)) (Fin.last (k + n)) = F' q := fun q hq ↦ by
    obtain ⟨hX, hax⟩ := hspan q hq
    rw [hfwd, hax, h.last_eq _ hq.1]
    show _ = flatten (fun x ↦ F (x, o.1)) p a q.1 + b * (q.1 p - c)
    rw [flatten, axisRestriction, (mem_dom_and_height_eq hn h hX).2]
  have hrow : ∀ q ∈ movedDomain Φ J s {q | (q.1, o.1) ∈ dom} (fun q ↦ φ (q.1, o.1)),
      ∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i),
        Φ.invTimesAt s (φ (q.1, o.1)) ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ =
          q.1 i + sh (q.1 p, o.1) i := fun q hq i hi hi' ↦ by
    rw [hne _ _ fun e ↦ ?_]
    · exact h.row_eq _ hq.1 i hi hi'
    have := congrArg Fin.val e
    have : (i : ℕ) ≤ p := hi
    simp only [Fin.val_last] at *
    omega
  refine ⟨_, _, F', _, isBirthChart_moveLabelled Φ σ J
    (pullback_starTilt_mem P C.isSmooth hn (contDiff_tiltTimes w))
    (isCutInto_starTilt hn (contDiff_tiltTimes w) σ.toPBordSimplex P C.isFold hs C.isSmooth)
    h₀ (fun _ _ _ ↦ mem_univ _) hF' haxis h₀.contDiff_shift h₀.shift_axis hlast hrow, ?_,
    fun Y hY ↦ ?_, fun Y hY ↦ ?_⟩
  · refine hasMemberAxisData_moveLabelled_scaled Φ σ J
      (pullback_starTilt_mem P C.isSmooth hn (contDiff_tiltTimes w))
      (isCutInto_starTilt hn (contDiff_tiltTimes w) σ.toPBordSimplex P C.isFold hs C.isSmooth)
      h hdata hne ha₀ (fun Y u v ↦ ?_) (fun Y ↦ ?_)
      fun Y ↦ iteratedDeriv_axisRestriction_tiltHeight hf 1 Y
    · show fderiv ℝ (fderiv ℝ (tiltHeight (fun x ↦ F (x, o.1)) p a b c)) _ u v = _
      rw [hessian_tiltHeight hf, hessian_flatten (hf.of_le (WithTop.coe_le_coe.2 le_top)),
        Pi.single_eq_same]
    · have := iteratedDeriv_axisRestriction_tiltHeight (p := p) (a := a) (b := b) (c := c) hf 0 Y
      simpa only [zero_add, iteratedDeriv_succ, iteratedDeriv_zero] using this
  · show axisRestriction (tiltHeight (fun x ↦ F (x, o.1)) p a b c) p Y = _
    rw [axisRestriction_tiltHeight]
    simp only [axisRestriction]
    rw [show F (Pi.single p Y, o.1) = P.profile (Y, s) from
      (mem_dom_and_height_eq hn h hY).2]
    simp [tiltedProfile, spanTilted, b, c, P, profileFunction, simplexPoint_val]
  · exact mem_movedDomain_starTilt hn w h hY

end Member

section Fold

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {p : Fin (n + 1)}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {C : FoldStar σ.toPBordSimplex} (hn : 0 < n)
  (hs : HasFoldSlopes σ.toPBordSimplex C.toProfile) (w : Fin (l + 1) → ℝ) {s : ExtSimplex l}
  {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ}
  (hform : ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
    HasMemberAxisData p (IsPairClass g j) (simplexMembers σ s) dom φ F)

include hform

/-- **The fold of the member of the tilted family**: the span of the axis where the tilted profile
is inside the last times, with this profile as value near each of its points. -/
theorem foldSet_tiltedFamily {Y : ℝ} :
    (Y ∈ foldSet (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex s ↔
        Y ∈ spanFold C.toProfile.squeezedGrid (tiltedProfile C.toProfile (tiltInstant w)) s) ∧
      (Y ∈ foldSet (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex s →
        (fun Z ↦ foldValue (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex
            (Z, s)) =ᶠ[𝓝 Y]
          fun Z ↦ tiltedProfile C.toProfile (tiltInstant w) (Z, s)) := by
  obtain ⟨dom, φ, F, sh, h, hdata⟩ := hform
  obtain ⟨dom', φ', F', sh', h', -, hF', hdom'⟩ :=
    exists_memberChart_tiltedFamily hn hs w h hdata
  set τ := (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex
  set P := C.toProfile
  have haxspan : ∀ {Z}, Z ∈ foldSet τ s → Z ∈ Ioo (P.spanStart s) (P.spanEnd s) ∧
      Z ∈ P.foldSet s := fun {Z} hZ ↦ by
    obtain ⟨hb, -⟩ := notMem_interval_of_mem_foldSet hn (z := (Z, s)) hZ 0
    change Z ∈ Ioo ((foldIntervals P C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
      ((foldIntervals P C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s) at hb
    rw [(foldIntervals_one_span P C.isSmooth hn s).1,
      (foldIntervals_one_span P C.isSmooth hn s).2] at hb
    exact ⟨hb, (profile_span P (Ioo_subset_Icc_self hb)).1⟩
  have hval : ∀ {Z}, Z ∈ foldSet τ s →
      foldValue τ (Z, s) = tiltedProfile P (tiltInstant w) (Z, s) := fun {Z} hZ ↦
    (foldValue_eq hn h' hZ).trans (hF' Z (haxspan hZ).2)
  have hopen : ∀ {Z}, Z ∈ foldSet τ s → ∀ᶠ Z' in 𝓝 Z, Z' ∈ foldSet τ s := fun {Z} hZ ↦ by
    filter_upwards [(((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).prodMk
      (continuous_const (y := (ExtSimplex.vertex 0 : ExtSimplex 0).1))).tendsto Z).eventually
        (h'.isOpen.mem_nhds ((mem_foldSet_iff hn h').1 hZ))] with Z' hZ'
    exact (mem_foldSet_iff hn h').2 hZ'
  refine ⟨⟨fun hY ↦ ?_, fun hY ↦ ?_⟩, fun hY ↦ (hopen hY).mono fun Z hZ ↦ hval hZ⟩
  · obtain ⟨hb, -⟩ := haxspan hY
    have hv := foldValue_mem_Ioo (σ := τ) (z := (Y, s)) hY
    rw [hval hY] at hv
    intro r
    fin_cases r
    · exact ⟨(if_pos (P.first_zero_last s).1).trans_lt hb.1,
        hb.2.trans_eq (if_neg (P.first_zero_last s).2).symm⟩
    · exact ⟨(foldIntervals_one P C.isSmooth hn 1 0 s).1.ge.trans_lt hv.1,
        hv.2.trans_le (foldIntervals_one P C.isSmooth hn 1 (Fin.last _) s).2.le⟩
  · exact (mem_foldSet_iff hn h').2 (hdom' Y hY)

/-- **The member is a star.** -/
theorem isStarAt_tiltedFamily :
    IsStarAt (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex s := by
  set τ := (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex
  set P := C.toProfile
  have hst := (isStraightFold_tiltedProfile P C.isSmooth (σ.I (Fin.last (k + n))).smooth_a
    (σ.I (Fin.last (k + n))).smooth_b (contDiff_tiltInstant w) (tiltInstant_nonneg w)).isStarFold
  have hiff : ∀ Y, Y ∈ foldSet τ s ↔ _ := fun Y ↦ (foldSet_tiltedFamily hn hs w hform (Y := Y)).1
  have hev := fun Y ↦ (foldSet_tiltedFamily hn hs w hform (Y := Y)).2
  intro i v hv
  have hv' : v ∈ Ioo (P.squeezedGrid.lo 1 i s) (P.squeezedGrid.hi 1 i s) :=
    ⟨(foldIntervals_one P C.isSmooth hn 1 i s).1.ge.trans_lt hv.1,
      hv.2.trans_le (foldIntervals_one P C.isSmooth hn 1 i s).2.le⟩
  obtain ⟨Y, hY, eY⟩ := hst.exists_level s i v hv'
  refine ⟨⟨Y, ⟨(hiff Y).2 hY, ((hev Y ((hiff Y).2 hY)).self_of_nhds).trans eY⟩,
    fun Z ⟨hZ, eZ⟩ ↦ hst.unique s i v hv' Z ((hiff Z).1 hZ) Y hY
      ((hev Z hZ).self_of_nhds.symm.trans eZ) eY⟩, fun Z hZ eZ ↦ ?_⟩
  rw [(hev Z hZ).deriv_eq]
  exact hst.rise s i v hv' Z ((hiff Z).1 hZ) ((hev Z hZ).self_of_nhds.symm.trans eZ)

/-- **Where the profile only rises on the span, so does the fold of the tilted member.** -/
theorem deriv_foldValue_tiltedFamily_pos
    (hpos : ∀ Y ∈ Ioo (C.toProfile.spanStart s) (C.toProfile.spanEnd s),
      0 < deriv (fun Z ↦ C.toProfile.profile (Z, s)) Y) {Y : ℝ}
    (hY : Y ∈ foldSet (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex s) :
    0 < deriv (fun Z ↦
      foldValue (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex (Z, s)) Y := by
  set P := C.toProfile
  obtain ⟨hiff, hev⟩ := foldSet_tiltedFamily hn hs w hform (Y := Y)
  rw [(hev hY).deriv_eq]
  have hroom := isTiltRoom_starProfile P C.isSmooth (σ.I (Fin.last (k + n))).smooth_a
    (σ.I (Fin.last (k + n))).smooth_b
  simp only [tiltedProfile]
  refine hroom.deriv_spanTilted_pos_of_pos (tiltInstant_nonneg w _) ?_
  simp only [profileFunction, simplexPoint_val]
  have h0 := hiff.1 hY 0
  exact hpos Y ⟨(if_pos (P.first_zero_last s).1).ge.trans_lt h0.1,
    h0.2.trans_le (if_neg (P.first_zero_last s).2).le⟩

/-- **At time one the fold of the tilted member rises.** -/
theorem deriv_foldValue_tiltedFamily_pos_of_one (hw : tiltInstant w s.1 = 1) {Y : ℝ}
    (hY : Y ∈ foldSet (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex s) :
    0 < deriv (fun Z ↦
      foldValue (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex (Z, s)) Y := by
  set P := C.toProfile
  obtain ⟨hiff, hev⟩ := foldSet_tiltedFamily hn hs w hform (Y := Y)
  rw [(hev hY).deriv_eq]
  have h0 := hiff.1 hY 0
  exact deriv_tiltedProfile_pos P C.isSmooth (σ.I (Fin.last (k + n))).smooth_a
    (σ.I (Fin.last (k + n))).smooth_b hw
    ⟨(if_pos (P.first_zero_last s).1).ge.trans_lt h0.1,
      h0.2.trans_le (if_neg (P.first_zero_last s).2).le⟩

end Fold

end TangleGeneral.Higher
