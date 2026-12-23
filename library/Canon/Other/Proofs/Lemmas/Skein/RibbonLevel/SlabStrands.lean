import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SpanArrangement
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnArc

/-!
# Strands across a slab

In a slab a wall moves from one place on the lower face to one on the upper face in the middle half
of the slab, and a strand across the slab runs along a wall, possibly bulging out of the plane in
the middle. Step strands and flat squares make up arrangements.

## Main definitions

* `Canon.Skein.RibbonLevel.wall`, `Canon.Skein.RibbonLevel.slabStrand`,
  `Canon.Skein.RibbonLevel.stepArrangement`.

## Main results

* `Canon.Skein.RibbonLevel.isSpan_stepArrangement`.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLevel

open RibbonExamples (Space framedPoint)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A wall across the slab `a ≤ y ≤ b` from `α` below to `β` above, vertical in the lowest and in
the highest quarter. -/
def wall (a b α β y : ℝ) : ℝ := α + (β - α) * turnStep ((y - a) / (b - a))

/-- A bulge in the middle half of the slab, of depth one in the middle. -/
def slabBump (a b y : ℝ) : ℝ :=
  smoothTransition (4 * ((y - a) / (b - a)) - 1) * smoothTransition (3 - 4 * ((y - a) / (b - a)))

variable {a b α α' β β' y : ℝ}

/-- A wall is smooth. -/
lemma contDiff_wall (a b α β : ℝ) : ContDiff ℝ ∞ (wall a b α β) := by
  have := contDiff_turnStep
  unfold wall
  fun_prop

/-- The bulge is smooth. -/
lemma contDiff_slabBump (a b : ℝ) : ContDiff ℝ ∞ (slabBump a b) :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

/-- In the lowest quarter a wall is at its lower place. -/
lemma wall_of_le (hab : a < b) (hy : y ≤ a + (b - a) / 4) : wall a b α β y = α := by
  have h : (y - a) / (b - a) ≤ 1 / 4 := by rw [div_le_iff₀ (sub_pos.2 hab)]; linarith
  simp [wall, turnStep_of_le h]

/-- In the highest quarter a wall is at its upper place. -/
lemma wall_of_ge (hab : a < b) (hy : a + 3 * (b - a) / 4 ≤ y) : wall a b α β y = β := by
  have h : 3 / 4 ≤ (y - a) / (b - a) := by rw [le_div_iff₀ (sub_pos.2 hab)]; linarith
  simp [wall, turnStep_of_ge h]

/-- In the lowest quarter there is no bulge. -/
lemma slabBump_of_le (hab : a < b) (hy : y ≤ a + (b - a) / 4) : slabBump a b y = 0 := by
  have h : (y - a) / (b - a) ≤ 1 / 4 := by rw [div_le_iff₀ (sub_pos.2 hab)]; linarith
  simp [slabBump, smoothTransition.zero_of_nonpos
    (show 4 * ((y - a) / (b - a)) - 1 ≤ 0 by linarith)]

/-- In the highest quarter there is no bulge. -/
lemma slabBump_of_ge (hab : a < b) (hy : a + 3 * (b - a) / 4 ≤ y) : slabBump a b y = 0 := by
  have h : 3 / 4 ≤ (y - a) / (b - a) := by rw [le_div_iff₀ (sub_pos.2 hab)]; linarith
  simp [slabBump, smoothTransition.zero_of_nonpos
    (show 3 - 4 * ((y - a) / (b - a)) ≤ 0 by linarith)]

/-- The bulge lies between nought and one. -/
lemma slabBump_mem (a b y : ℝ) : slabBump a b y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

/-- The step of a wall lies between nought and one. -/
lemma turnStep_mem (u : ℝ) : turnStep u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- Walls keep the order of their places. -/
lemma wall_lt (hα : α < α') (hβ : β < β') : wall a b α β y < wall a b α' β' y := by
  obtain ⟨h0, h1⟩ := turnStep_mem ((y - a) / (b - a))
  simp only [wall]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hβ.le), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hα.le)]

/-- A wall between places in the interval stays there. -/
lemma abs_wall_lt (hα : |α| < 1) (hβ : |β| < 1) : |wall a b α β y| < 1 := by
  have hc : ∀ c : ℝ, wall a b c c y = c := fun c => by simp [wall]
  rw [abs_lt] at hα hβ ⊢
  exact ⟨(hc (-1)).symm.trans_lt (wall_lt hα.1 hβ.1), (wall_lt hα.2 hβ.2).trans_eq (hc 1)⟩

/-- The strand across the slab over the wall from `x₀` to `x₁` with a bulge of depth `δ`, from the
lower face to the height `hi` in the highest quarter. -/
def slabStrand (e : TangleEnd κ) {a b hi : ℝ} (hab : a < b) (hhi : a + 3 * (b - a) / 4 < hi)
    (x₀ x₁ δ : ℝ) : StepStrand κ where
  colour := e.1
  up := e.2
  lo := a
  hi := hi
  width := 1
  x := wall a b x₀ x₁
  w y := δ * slabBump a b y
  lo_lt_hi := by linarith
  width_pos := one_pos
  smooth_x := contDiff_wall a b x₀ x₁
  smooth_w := contDiff_const.mul (contDiff_slabBump a b)
  flat_lo := by
    have h := eventually_le_nhds (show a < a + (b - a) / 4 by linarith)
    constructor
    · rw [EventuallyEq.deriv_eq (f := fun _ => x₀) (h.mono fun y hy => wall_of_le hab hy)]
      simp
    · rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
        (h.mono fun y hy => by simp [slabBump_of_le hab hy])]
      simp
  flat_hi := by
    have h := eventually_ge_nhds hhi
    constructor
    · rw [EventuallyEq.deriv_eq (f := fun _ => x₁) (h.mono fun y hy => wall_of_ge hab hy)]
      simp
    · rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
        (h.mono fun y hy => by simp [slabBump_of_ge hab hy])]
      simp

variable {e : TangleEnd κ} {hi x₀ x₁ δ : ℝ} {hab : a < b} {hhi : a + 3 * (b - a) / 4 < hi}

/-- At its foot a strand across a slab is a line end. -/
lemma isLineEnd_slabStrand_bottom :
    IsLineEnd (slabStrand e hab hhi x₀ x₁ δ).band (slabStrand e hab hhi x₀ x₁ δ).colour e x₀ a
      (bottomEnd e) := by
  refine ⟨rfl, hi - a, by linarith, ?_⟩
  set S := slabStrand e hab hhi x₀ x₁ δ with hS
  have hh : ∀ u, S.height u = a + (bif e.2 then hi - a else -(hi - a)) *
      (u - ((bottomEnd e : Fin 2) : ℕ)) := fun u => by
    cases he : e.2 <;> simp [StepStrand.height, hS, slabStrand, bottomEnd, he] <;> ring
  have hev : ∀ᶠ u in 𝓝 (((bottomEnd e : Fin 2) : ℕ) : ℝ), S.height u ≤ a + (b - a) / 4 := by
    have hc : Continuous S.height := by simp only [funext hh]; fun_prop
    exact (hc.tendsto' _ a (by rw [hh]; simp)).eventually
      (eventually_le_nhds (by linarith))
  filter_upwards [nhdsWithin_le_nhds hev] with u hu
  refine congrArg₂ framedPoint ?_ ?_
  · rw [← hh]
    show (!₂[wall a b x₀ x₁ (S.height u), S.height u, δ * slabBump a b (S.height u)] : Space) = _
    rw [wall_of_le hab hu, slabBump_of_le hab hu, mul_zero]
  · cases he : e.2 <;> simp [StepStrand.framing, lineFraming, hS, slabStrand, he]

/-- At its head a strand across a slab is a line end. -/
lemma isLineEnd_slabStrand_top :
    IsLineEnd (slabStrand e hab hhi x₀ x₁ δ).band (slabStrand e hab hhi x₀ x₁ δ).colour e x₁ hi
      (topEnd e) := by
  refine ⟨rfl, hi - a, by linarith, ?_⟩
  set S := slabStrand e hab hhi x₀ x₁ δ with hS
  have hh : ∀ u, S.height u = hi + (bif e.2 then hi - a else -(hi - a)) *
      (u - ((topEnd e : Fin 2) : ℕ)) := fun u => by
    cases he : e.2 <;> simp [StepStrand.height, hS, slabStrand, topEnd, he] <;> ring
  have hev : ∀ᶠ u in 𝓝 (((topEnd e : Fin 2) : ℕ) : ℝ), a + 3 * (b - a) / 4 ≤ S.height u := by
    have hc : Continuous S.height := by simp only [funext hh]; fun_prop
    exact (hc.tendsto' _ hi (by rw [hh]; simp)).eventually (eventually_ge_nhds hhi)
  filter_upwards [nhdsWithin_le_nhds hev] with u hu
  refine congrArg₂ framedPoint ?_ ?_
  · rw [← hh]
    show (!₂[wall a b x₀ x₁ (S.height u), S.height u, δ * slabBump a b (S.height u)] : Space) = _
    rw [wall_of_ge hab hu, slabBump_of_ge hab hu, mul_zero]
  · cases he : e.2 <;> simp [StepStrand.framing, lineFraming, hS, slabStrand, he]

variable {n k : ℕ} (S : Fin n → StepStrand κ) (Q : Fin k → FlatSquare κ Coupon)

/-- The arrangement of step strands and flat squares. -/
def stepArrangement : RibbonArrangement κ Coupon (𝓡 3) Space where
  Loop := Empty
  Arc := Fin n
  Square := Fin k
  finite_loop := inferInstance
  finite_arc := inferInstance
  finite_square := inferInstance
  loop := Empty.elim
  arc i := (S i).band
  square j := (Q j).map
  loopColour := Empty.elim
  arcColour i := (S i).colour
  label j := (Q j).label

/-- Its picture is the picture of the strands and squares. -/
lemma picture_stepArrangement : (stepArrangement S Q).picture = stepPicture S Q := by
  refine Prod.ext ?_ rfl
  refine (congrArg (· ∪ _) ?_).trans (empty_union _)
  exact iUnion_eq_empty.2 fun i => Empty.elim i

variable {S Q}

/-- The band of a step strand is regular. -/
lemma isRegularBand_stepStrand (T : StepStrand κ) : IsRegularBand T.band (Icc 0 1) where
  smooth := T.contMDiff_band.contMDiffOn
  independent _ ht := T.independent_band ht

/-- Strands that are apart, with at most one square that they only meet at its places, are
joinable. -/
theorem isJoinable_stepArrangement
    (hne : ∀ i j, i ≠ j → ∀ y ∈ Icc (S i).lo (S i).hi, y ∈ Icc (S j).lo (S j).hi →
      (S i).point y ≠ (S j).point y)
    (hone : ∀ j j' : Fin k, j = j')
    (hin : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ j, ((S i).band u).proj ∉ (Q j).map '' Icc (0 : ℝ × ℝ) 1)
    (hout : ∀ q, ¬(stepArrangement S Q).IsAttached q → ∀ j,
      (stepArrangement S Q).endPoint q ∉ (Q j).map '' Icc (0 : ℝ × ℝ) 1)
    (hport : ∀ x, ∃ q, (stepArrangement S Q).endPoint q = (stepArrangement S Q).portAt x)
    (hatt : ∀ i b c (p : ((Q c).label).Port), (stepArrangement S Q).endPoint (i, b) =
      (stepArrangement S Q).portAt ⟨c, p⟩ →
        AttachesAt (S i).band (S i).colour b (Q c).map (Q c).label p) :
    (stepArrangement S Q).IsJoinable where
  loop_regular i := i.elim
  loop_periodic i := i.elim
  loop_injective i := i.elim
  arc_regular i := isRegularBand_stepStrand (S i)
  arc_meet i j u hu v hv he := by
    have e : (S i).height u = (S j).height v := congrArg (fun z : Space => z 1) he
    by_cases h : i = j
    · subst h
      exact .inl ⟨rfl, (S i).bijOn_height.injOn hu hv e⟩
    · refine absurd ?_ (hne i j h _ ((S i).bijOn_height.mapsTo hu)
        (e ▸ (S j).bijOn_height.mapsTo hv))
      exact he.trans (congrArg (S j).point e.symm)
  loop_ne_arc i := i.elim
  smooth_square j := (RibbonExamples.contDiff_flatCoupon _ _ _).contMDiff
  immersed_square j p _ := RibbonExamples.injective_differential_flatCoupon _
    (Q j).width_pos.ne' (Q j).height_pos.ne' p
  injOn_square c d p _ q _ he := by
    obtain rfl := hone c d
    exact ⟨rfl, RibbonExamples.flatCoupon_injective _ (Q c).width_pos.ne' (Q c).height_pos.ne' he⟩
  loop_notMem_square i := i.elim
  arc_notMem_square := hin
  end_notMem_square := hout
  port_used := hport
  attached := hatt

/-- An arrangement of step strands spans a slab when those that reach a face are listed there as
line ends, and it has no other free ends inside. -/
theorem isSpan_stepArrangement {s t : List (TangleEnd κ)} {P : Fin s.length → ℝ}
    {R : Fin t.length → ℝ} (hJ : (stepArrangement S Q).IsJoinable)
    (hbox : ∀ i, a ≤ (S i).lo ∧ (S i).hi ≤ b ∧
      ∀ y ∈ Icc (S i).lo (S i).hi, |(S i).x y| < 1 ∧ |(S i).w y| < 1)
    (hsq : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      |(Q c).map q 0| < 1 ∧ (Q c).map q 1 ∈ Ioo a b ∧ |(Q c).map q 2| < 1)
    (kb : Fin s.length → Fin n) (hkb : ∀ j, IsLineEnd (S (kb j)).band (S (kb j)).colour (s.get j)
      (P j) a (bottomEnd (s.get j)))
    (hkb' : ∀ i, (S i).lo = a → ∃ j, kb j = i)
    (kt : Fin t.length → Fin n) (hkt : ∀ j, IsLineEnd (S (kt j)).band (S (kt j)).colour (t.get j)
      (R j) b (topEnd (t.get j)))
    (hkt' : ∀ i, (S i).hi = b → ∃ j, kt j = i)
    (hfree : (stepArrangement S Q).IsPairedIn {z | z 1 ∈ Ioo a b}) :
    IsSpan (stepArrangement S Q) s t P R a b where
  no_loop := inferInstanceAs (IsEmpty Empty)
  joinable := hJ
  arc_mem i u hu := by
    obtain ⟨h1, h2, h3⟩ := hbox i
    have hy := (S i).bijOn_height.mapsTo hu
    exact ⟨(h3 _ hy).1, ⟨h1.trans hy.1, hy.2.trans h2⟩, (h3 _ hy).2⟩
  square_mem := hsq
  bottom i u hu he := by
    have hy := (S i).bijOn_height.mapsTo hu
    have e : (S i).height u = a := he
    obtain ⟨j, rfl⟩ := hkb' i (le_antisymm (e ▸ hy.1) (hbox i).1)
    refine ⟨j, (S (kb j)).bijOn_height.injOn hu (arcEnd_mem_Icc _) (e.trans ?_), hkb j⟩
    simpa [StepStrand.band] using (congrArg (fun z : Space => z 1) (hkb j).proj_eq).symm
  exists_bottom j := ⟨kb j, hkb j⟩
  top i u hu he := by
    have hy := (S i).bijOn_height.mapsTo hu
    have e : (S i).height u = b := he
    obtain ⟨j, rfl⟩ := hkt' i (le_antisymm (hbox i).2.1 (e ▸ hy.2))
    refine ⟨j, (S (kt j)).bijOn_height.injOn hu (arcEnd_mem_Icc _) (e.trans ?_), hkt j⟩
    simpa [StepStrand.band] using (congrArg (fun z : Space => z 1) (hkt j).proj_eq).symm
  exists_top j := ⟨kt j, hkt j⟩
  paired := hfree

end Canon.Skein.RibbonLevel
