/-
Tests for the faces of the compactified configuration space of points on a knot and in space.
-/
import Canon.Jacobi.KnotCompactification
import Canon.Published3.Jacobi.KnotFace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Tests for `Canon.Published3.Jacobi.KnotFace`

* a single vertex has no face; a free vertex and a vertex on the knot have one, anchored at the
  vertex on the knot; two vertices on the knot have one, with either as anchor;
* a point of the face is a limit of configurations of distinct points, whose relative positions
  tend to the screen and whose points tend to the collapsed points;
* the screen on the curve `(u, u², u³)`: the tangent is that at the anchor;
* the open face of two points on the knot, with a free point besides;
* points of the face with the third point at the place of the collision, or with two points
  together in the screen, are excluded;
* dilations of the screen keep the open face.
-/

noncomputable section

namespace Published3.KnotFaceSanity

open Filter Topology Jacobi.Diagram

variable {t s : ℕ}

/-- The space of the free points. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The configuration seen with the magnification `1 / ε`: the colliding vertices other than the
anchor are moved away from the point of the anchor by `ε` times their coordinates. -/
def expand (F : KnotFace t s) (γ : ℝ → Space) (c : (Fin s → ℝ) × (Fin t → Space)) (ε : ℝ) :
    (Fin s → ℝ) × (Fin t → Space) :=
  (fun l => if Sum.inr l ∈ F.colliding ∧ Sum.inr l ≠ F.anchor then
      F.anchorParameter c + ε * c.1 l else c.1 l,
    fun v => if Sum.inl v ∈ F.colliding ∧ Sum.inl v ≠ F.anchor then
      knotPosition γ c F.anchor + ε • c.2 v else c.2 v)

variable {F : KnotFace t s} {γ : ℝ → Space} {c : (Fin s → ℝ) × (Fin t → Space)}

theorem knotPosition_expand_of_eq {v : Fin t ⊕ Fin s} (hv : ¬ (v ∈ F.colliding ∧ v ≠ F.anchor))
    (ε : ℝ) : knotPosition γ (expand F γ c ε) v = knotPosition γ c v := by
  rcases v with v | l
  · exact if_neg hv
  · exact congrArg γ (if_neg hv)

theorem screen_of_eq {v : Fin t ⊕ Fin s} (hv : ¬ (v ∈ F.colliding ∧ v ≠ F.anchor)) :
    F.screen γ c v = 0 :=
  Set.indicator_of_notMem (fun h => hv ⟨Finset.mem_coe.1 h.1, h.2⟩) _

theorem screen_of_ne {v : Fin t ⊕ Fin s} (hv : v ∈ F.colliding ∧ v ≠ F.anchor) :
    F.screen γ c v = Sum.elim c.2 (fun l => c.1 l • deriv γ (F.anchorParameter c)) v :=
  Set.indicator_of_mem (show v ∈ (F.colliding : Set (Fin t ⊕ Fin s)) \ {F.anchor} from
    ⟨Finset.mem_coe.2 hv.1, hv.2⟩) _

theorem knotPosition_anchor {l : Fin s} (hl : Sum.inr l ∈ F.colliding) :
    knotPosition γ c F.anchor = γ (F.anchorParameter c) := by
  obtain ⟨m, hm⟩ := Sum.isRight_iff.1 (F.isRight_anchor l hl)
  rw [KnotFace.anchorParameter, hm]
  rfl

/-- Property: the screen is the limit of the relative positions of the colliding vertices, magnified
by `1 / ε`. -/
theorem tendsto_screen (hγ : DifferentiableAt ℝ γ (F.anchorParameter c)) {v : Fin t ⊕ Fin s}
    (hv : v ∈ F.colliding) :
    Tendsto (fun ε : ℝ => ε⁻¹ •
        (knotPosition γ (expand F γ c ε) v - knotPosition γ c F.anchor)) (𝓝[>] 0)
      (𝓝 (F.screen γ c v)) := by
  by_cases ha : v = F.anchor
  · subst ha
    rw [screen_of_eq (fun h => h.2 rfl)]
    refine tendsto_const_nhds.congr fun ε => ?_
    rw [knotPosition_expand_of_eq (fun h => h.2 rfl), sub_self, smul_zero]
  rw [screen_of_ne ⟨hv, ha⟩]
  rcases v with v | l
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h : knotPosition γ (expand F γ c ε) (Sum.inl v) =
        knotPosition γ c F.anchor + ε • c.2 v := if_pos ⟨hv, ha⟩
    rw [h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    rfl
  · rw [knotPosition_anchor hv]
    have h1 : HasDerivAt (fun ε : ℝ => F.anchorParameter c + ε * c.1 l) (c.1 l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c.1 l)).const_add (F.anchorParameter c)
    have h2 : HasDerivAt (fun ε : ℝ => γ (F.anchorParameter c + ε * c.1 l))
        (c.1 l • deriv γ (F.anchorParameter c)) 0 := by
      refine HasDerivAt.scomp (h := fun ε : ℝ => F.anchorParameter c + ε * c.1 l) 0 ?_ h1
      simpa using hγ.hasDerivAt
    have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).mono_left
      (nhdsWithin_mono 0 fun ε (hε : 0 < ε) => hε.ne')
    refine h3.congr fun ε => ?_
    have h : knotPosition γ (expand F γ c ε) (Sum.inr l) =
        γ (F.anchorParameter c + ε * c.1 l) := congrArg γ (if_pos ⟨hv, ha⟩)
    rw [h, slope_def_module, sub_zero, zero_mul, add_zero]

/-- Property: the points of the vertices tend to the collapsed points. -/
theorem tendsto_collapsed (hγ : DifferentiableAt ℝ γ (F.anchorParameter c)) (v : Fin t ⊕ Fin s) :
    Tendsto (fun ε : ℝ => knotPosition γ (expand F γ c ε) v) (𝓝[>] 0) (𝓝 (F.collapsed γ c v)) := by
  by_cases hv : v ∈ F.colliding
  · rw [KnotFace.collapsed, if_pos hv]
    have h := ((tendsto_id.mono_left nhdsWithin_le_nhds).smul (tendsto_screen hγ hv)).const_add
      (knotPosition γ c F.anchor)
    rw [zero_smul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [id, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
  · rw [KnotFace.collapsed, if_neg hv]
    exact tendsto_const_nhds.congr fun ε => (knotPosition_expand_of_eq (fun h => hv h.1) ε).symm

/-- Property: a point of the open face is a limit of configurations of distinct points. -/
theorem eventually_injective (hγ : DifferentiableAt ℝ γ (F.anchorParameter c))
    (hc : c ∈ F.domain γ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Function.Injective (knotPosition γ (expand F γ c ε)) := by
  have h : ∀ v w : Fin t ⊕ Fin s, v ≠ w → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      knotPosition γ (expand F γ c ε) v ≠ knotPosition γ (expand F γ c ε) w := by
    intro v w hvw
    by_cases h : v ∈ F.colliding ∧ w ∈ F.colliding
    · have h1 := (tendsto_screen hγ h.1).sub (tendsto_screen hγ h.2)
      refine (h1.eventually_ne (sub_ne_zero.2 fun h2 => hvw (hc.2 h.1 h.2 h2))).mono
        fun ε hε he => hε ?_
      rw [he, sub_self]
    · have h1 := (tendsto_collapsed hγ v).sub (tendsto_collapsed hγ w)
      exact (h1.eventually_ne (sub_ne_zero.2 fun h2 => (hc.1 v w h2).elim hvw h)).mono
        fun ε hε he => hε (sub_eq_zero.2 he)
  have h' := eventually_all.2 fun v => eventually_all.2 fun w => eventually_imp_distrib_left.2 (h v w)
  exact h'.mono fun ε hε v w hvw => by_contra fun hne => hε v w hne hvw

/-- Example: two points on the knot run together, a free point stays elsewhere. -/
def chordFace : KnotFace 1 2 where
  colliding := {Sum.inr 0, Sum.inr 1}
  nontrivial := ⟨Sum.inr 0, by simp, Sum.inr 1, by simp, by simp⟩
  anchor := Sum.inr 0
  anchor_mem := by simp
  isRight_anchor := fun _ _ => rfl

/-- Non-example: a single vertex has no face. -/
theorem isEmpty_single : IsEmpty (KnotFace 1 0) ∧ IsEmpty (KnotFace 0 1) := by
  have h0 : ∀ a b : Fin 1 ⊕ Fin 0, a = b := by decide
  have h1 : ∀ a b : Fin 0 ⊕ Fin 1, a = b := by decide
  refine ⟨⟨fun F => ?_⟩, ⟨fun F => ?_⟩⟩ <;> obtain ⟨a, _, b, _, hab⟩ := F.nontrivial
  · exact hab (h0 a b)
  · exact hab (h1 a b)

/-- Value: a free vertex and a vertex on the knot can only both collide, and the anchor is the
vertex on the knot. -/
theorem eq_of_mixed (F : KnotFace 1 1) : F.colliding = Finset.univ ∧ F.anchor = Sum.inr 0 := by
  have h : F.colliding = Finset.univ := Finset.eq_univ_of_card _ <| le_antisymm
    (Finset.card_le_univ _) (Finset.one_lt_card_iff_nontrivial.2 F.nontrivial)
  obtain ⟨m, hm⟩ := Sum.isRight_iff.1 (F.isRight_anchor 0 (h ▸ Finset.mem_univ _))
  exact ⟨h, by rw [hm, Subsingleton.elim m 0]⟩

/-- Example: free points run together when no point on the knot does, and one of them is the
anchor. -/
theorem exists_free_anchor : ∃ F : KnotFace 2 1, F.colliding = {Sum.inl 0, Sum.inl 1} ∧
    F.anchor = Sum.inl 1 :=
  ⟨⟨{Sum.inl 0, Sum.inl 1}, ⟨Sum.inl 0, by simp, Sum.inl 1, by simp, by simp⟩, Sum.inl 1, by simp,
    fun l hl => absurd hl (by simp)⟩, rfl, rfl⟩

/-- Non-example: a vertex that stays away from the collision is not the anchor. -/
theorem anchor_ne (F : KnotFace 3 0) (h : F.colliding = {Sum.inl 0, Sum.inl 1}) :
    F.anchor ≠ Sum.inl 2 := fun ha => by
  have := F.anchor_mem
  rw [h, ha] at this
  revert this
  decide

/-- The curve `(u, u², u³)`. -/
def twisted (u : ℝ) : Space := !₂[u, u ^ 2, u ^ 3]

theorem deriv_twisted (u : ℝ) : deriv twisted u = !₂[1, 2 * u, 3 * u ^ 2] := by
  refine HasDerivAt.deriv ?_
  have h : HasDerivAt (fun u : ℝ => ![u, u ^ 2, u ^ 3]) ![1, 2 * u, 3 * u ^ 2] u := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_id u
    · simpa using hasDerivAt_pow 2 u
    · simpa using hasDerivAt_pow 3 u
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt u h

/-- Value: on `(u, u², u³)`, with the anchor at the parameter `1` and the second point at the
coordinate `2`, the vectors of the screen are `0` and `2 (1, 2, 3)`. -/
theorem screen_chordFace (x : Space) : chordFace.screen twisted (![1, 2], ![x]) =
    Sum.elim (fun _ => (0 : Space)) ![0, !₂[2, 4, 6]] := by
  funext v
  have h0 : (Sum.inl 0 : Fin 1 ⊕ Fin 2) ∉ chordFace.colliding := by decide
  rcases v with v | l
  · rw [Subsingleton.elim v 0]
    exact screen_of_eq (fun h => h0 h.1)
  · fin_cases l
    · exact screen_of_eq (fun h => h.2 rfl)
    · refine (screen_of_ne ⟨by decide, by decide⟩).trans ?_
      change (2 : ℝ) • deriv twisted 1 = !₂[2, 4, 6]
      rw [deriv_twisted]
      ext i
      fin_cases i <;> norm_num

/-- Value: the open face of two colliding points on a knot, with a free point: the free point is
not at the place of the collision, and the second point on the knot is not at the origin of the
screen. -/
theorem mem_domain_chordFace {c : (Fin 2 → ℝ) × (Fin 1 → Space)} :
    c ∈ chordFace.domain γ ↔ c.2 0 ≠ γ (c.1 0) ∧ c.1 1 • deriv γ (c.1 0) ≠ 0 := by
  have h0 : (Sum.inl 0 : Fin 1 ⊕ Fin 2) ∉ chordFace.colliding := by decide
  have h1 : (Sum.inr 0 : Fin 1 ⊕ Fin 2) ∈ chordFace.colliding := by decide
  have h2 : (Sum.inr 1 : Fin 1 ⊕ Fin 2) ∈ chordFace.colliding := by decide
  have s1 : chordFace.screen γ c (Sum.inr 0) = 0 := screen_of_eq (fun h => h.2 rfl)
  have s2 : chordFace.screen γ c (Sum.inr 1) = c.1 1 • deriv γ (c.1 0) :=
    screen_of_ne ⟨h2, by decide⟩
  have p0 : chordFace.collapsed γ c (Sum.inl 0) = c.2 0 := by
    rw [KnotFace.collapsed, if_neg h0]
    rfl
  have p1 : ∀ l, chordFace.collapsed γ c (Sum.inr l) = γ (c.1 0) := fun l => by
    rw [KnotFace.collapsed, if_pos (by fin_cases l <;> assumption)]
    rfl
  constructor
  · intro h
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rcases h.1 (Sum.inl 0) (Sum.inr 0) (by rw [p0, p1, h']) with h | h
      · cases h
      · exact h0 h.1
    · have := h.2 h1 h2 (by rw [s1, s2, h'])
      simp at this
  · intro ⟨h, h'⟩
    refine ⟨?_, ?_⟩
    · rintro (v | l) (w | m) hvw
      · exact Or.inl (by rw [Subsingleton.elim v w])
      · rw [Subsingleton.elim v 0, p0, p1] at hvw
        exact absurd hvw h
      · rw [Subsingleton.elim w 0, p0, p1] at hvw
        exact absurd hvw.symm h
      · exact Or.inr ⟨by fin_cases l <;> assumption, by fin_cases m <;> assumption⟩
    · rintro (v | l) hv (w | m) hw hvw
      · rw [Subsingleton.elim v w]
      · exact absurd (Subsingleton.elim v 0 ▸ hv) h0
      · exact absurd (Subsingleton.elim w 0 ▸ hw) h0
      · fin_cases l <;> fin_cases m
        · rfl
        · exact absurd ((s1.symm.trans hvw).trans s2).symm h'
        · exact absurd ((s1.symm.trans hvw.symm).trans s2).symm h'
        · rfl

/-- Example: a point of the open face. -/
theorem mem_domain_twisted : (![1, 2], ![0]) ∈ chordFace.domain twisted := by
  rw [mem_domain_chordFace]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [twisted] using congrFun (congrArg WithLp.ofLp h) 0
  · have h' : (2 : ℝ) • deriv twisted 1 = 0 := h
    rw [deriv_twisted] at h'
    simpa using congrFun (congrArg WithLp.ofLp h') 0

/-- Non-example: both points on the knot are at the origin of the screen. -/
theorem notMem_domain_together : (![1, 0], ![0]) ∉ chordFace.domain twisted := fun h =>
  (mem_domain_chordFace.1 h).2 (zero_smul ℝ _)

/-- Non-example: the free point is at the place of the collision. -/
theorem notMem_domain_place : (![1, 2], ![twisted 1]) ∉ chordFace.domain twisted := fun h =>
  (mem_domain_chordFace.1 h).1 rfl

/-- The coordinates with the screen dilated by `r`. -/
def dilate (F : KnotFace t s) (r : ℝ) (c : (Fin s → ℝ) × (Fin t → Space)) :
    (Fin s → ℝ) × (Fin t → Space) :=
  (fun l => if Sum.inr l ∈ F.colliding ∧ Sum.inr l ≠ F.anchor then r * c.1 l else c.1 l,
    fun v => if Sum.inl v ∈ F.colliding ∧ Sum.inl v ≠ F.anchor then r • c.2 v else c.2 v)

theorem anchorParameter_dilate (r : ℝ) :
    F.anchorParameter (dilate F r c) = F.anchorParameter c := by
  rcases h : F.anchor with v | m <;> simp [KnotFace.anchorParameter, dilate, h]

/-- Property: dilating the coordinates dilates the screen. -/
theorem screen_dilate (r : ℝ) (v : Fin t ⊕ Fin s) :
    F.screen γ (dilate F r c) v = r • F.screen γ c v := by
  by_cases hv : v ∈ F.colliding ∧ v ≠ F.anchor
  · rw [screen_of_ne hv, screen_of_ne hv, anchorParameter_dilate]
    rcases v with v | l
    · exact if_pos hv
    · exact (congrArg (· • _) (if_pos hv)).trans (mul_smul r _ _)
  · rw [screen_of_eq hv, screen_of_eq hv, smul_zero]

/-- Property: dilating the screen keeps the open face. -/
theorem dilate_mem_domain {r : ℝ} (hr : 0 < r) (hc : c ∈ F.domain γ) :
    dilate F r c ∈ F.domain γ := by
  have h : ∀ v, F.collapsed γ (dilate F r c) v = F.collapsed γ c v := fun v => by
    have h' : ¬ ((if v ∈ F.colliding then F.anchor else v) ∈ F.colliding ∧
        (if v ∈ F.colliding then F.anchor else v) ≠ F.anchor) := by
      split_ifs with hv
      · exact fun h => h.2 rfl
      · exact fun h => hv h.1
    rw [KnotFace.collapsed, KnotFace.collapsed]
    generalize (if v ∈ F.colliding then F.anchor else v) = w at h'
    rcases w with w | l
    · exact if_neg h'
    · exact congrArg γ (if_neg h')
  refine ⟨fun v w hvw => hc.1 v w (by rwa [h, h] at hvw), fun v hv w hw hvw => hc.2 hv hw ?_⟩
  rw [screen_dilate, screen_dilate] at hvw
  exact smul_right_injective _ hr.ne' hvw

end Published3.KnotFaceSanity

end
