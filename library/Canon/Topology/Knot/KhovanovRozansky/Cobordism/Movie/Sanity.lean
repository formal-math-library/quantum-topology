import Canon.Topology.Knot.KhovanovRozansky.Cobordism.Movie
import Canon.Topology.Knot.KhovanovRozansky.Cobordism.Sanity
import Canon.Lemmas.KhovanovRozansky.BirthDisc
import Canon.Lemmas.KhovanovRozansky.ClaspModel
import Canon.Lemmas.KhovanovRozansky.ClosedSurfaces
import Canon.Lemmas.KhovanovRozansky.CurlModel
import Canon.Lemmas.KhovanovRozansky.MovieModels
import Canon.Lemmas.KhovanovRozansky.SaddleModel
import Canon.Lemmas.KhovanovRozansky.TriangleModel
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tests of movies of tangle cobordisms

* generic projections: the flat tangles (the diameter, the two chords, the round circle, the
  empty tangle) have generic projections without double point;
* Reidemeister moves: twisting a chord inside a cylinder puts a curl into it, a move of the first
  kind; pushing a bent chord over a straight one by such a twist is a move of the second kind, and a
  clasp of the two is none; between two diagrams without double points there is no curl and no
  tangency move;
* planar isotopies: every tangle has the identity as one, whose trace is the cylinder over it;
* Morse moves: the creation of a small round circle from the empty diagram, its annihilation, and
  the saddle between two arcs above and below the centre and two arcs left and right of it; a Morse
  move run backwards is one, a saddle remaining a saddle; from the empty diagram there is neither a
  saddle nor an annihilation, and no Morse move to itself;
* the triangle move: three strands on either side of the centre are related by one if both
  pictures have the same layers, and by no Reidemeister move if two strands exchange theirs;
* isotopies that fix the boundary of `B³ × [a, b]` change neither the first nor the last level;
* movies: the flat strip and the empty surface have the movie that stands still, the disc bounded
  by a small circle has the movie of one creation and no movie of two frames that are both empty
  or both the circle, the torus has no movie of one step, no movie has no step, and the movies of
  a cobordism are those of every isotopic one; the first diagram of a movie draws the source, the
  last one the target.
-/

namespace KhovanovRozansky.MovieSanity

open Set Filter Topology OneCobordism CobordismObjects CobordismSanity FlatStrip MovieModels

variable {I : Type} [Fintype I] {p : I ↪ ℝ × ℝ} {s : I → ℤˣ} {hs : IsBalanced s}

/-! ### Generic projections -/

/-- A tangle in the plane of the great circle projects injectively. -/
theorem injective_fst_of_flat (L : BallTangle p s hs) (h : ∀ y, (L.emb y).2 = 0) :
    Function.Injective fun y => (L.emb y).1 := fun y y' hy =>
  L.isEmbedding.injective (Prod.ext hy ((h y).trans (h y').symm))

/-- Example. A tangle in the plane of the great circle has a generic projection without double
point. -/
theorem hasGenericProjection_of_flat (L : BallTangle p s hs) (h : ∀ y, (L.emb y).2 = 0) :
    L.HasGenericProjection ∧ L.doublePoints = ∅ := by
  have hinj := injective_fst_of_flat L h
  have hdp : L.doublePoints = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨y, y', hne, rfl, hy⟩
    exact hne (hinj hy.symm)
  refine ⟨⟨fun y w hw hne h1 => hne (Prod.ext h1 ?_), fun y y' y'' h1 _ => Or.inl (hinj h1),
    fun y y' hne h1 => absurd (hinj h1) hne, by rw [hdp]; exact finite_empty⟩, hdp⟩
  exact apply_eq_zero_of_mem_tangentConeAt (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
    (by rintro _ ⟨z, rfl⟩; exact (h z).trans (h y).symm) hw

theorem flat_axisTangle (y : axisTangle.N.space) : (axisTangle.emb y).2 = 0 := by
  have h : axisTangle.emb y ∈ range axisTangle.emb := mem_range_self y
  rw [range_axisTangle_emb] at h
  exact h.2.1

theorem flat_circleTangle (y : circleTangle.N.space) : (circleTangle.emb y).2 = 0 := by
  have h : circleTangle.emb y ∈ range circleTangle.emb := mem_range_self y
  rw [range_circleTangle_emb] at h
  exact h.2

/-- Example. The diameter, the round circle and the empty tangle have diagrams. -/
theorem hasGenericProjection_examples :
    axisTangle.HasGenericProjection ∧ circleTangle.HasGenericProjection ∧
      noTangle.HasGenericProjection :=
  ⟨(hasGenericProjection_of_flat _ flat_axisTangle).1,
    (hasGenericProjection_of_flat _ flat_circleTangle).1,
    (hasGenericProjection_of_flat _ fun y => isEmptyElim (α := noObj.space) y).1⟩

/-! ### Steps -/

/-- The identity carries a tangle onto itself. -/
theorem carriesOnto_id (L : BallTangle p s hs) : BallTangle.CarriesOnto id L L :=
  ⟨image_id _, fun y y' h => by
    obtain rfl : y = y' := L.isEmbedding.injective h
    exact Eventually.of_forall fun v => by rw [image_id]⟩

/-- The isotopy that does not move. -/
theorem isTangleIsotopy_refl (L : BallTangle p s hs) :
    BallTangle.IsTangleIsotopy L L fun _ => Homeomorph.refl _ := by
  refine ⟨⟨contDiff_snd, contDiff_snd⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ y hy => ?_,
    carriesOnto_id L⟩
  rw [show _root_.interior unitBall =
    {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} from interior_ball]
  exact L.interior y hy

/-- Example. Every tangle has the identity as a planar isotopy to itself. -/
def idStep (L : BallTangle p s hs) : ElementaryMove L L :=
  .planarIsotopy (fun _ => Homeomorph.refl _) (isTangleIsotopy_refl L)
    fun _ _ _ => ⟨Iff.rfl, fun _ h => h⟩

/-- The trace of the identity is the cylinder over the tangle. -/
theorem trace_idStep (L : BallTangle p s hs) (a b : ℝ) :
    (idStep L).trace a b = range L.emb ×ˢ Icc a b := by
  ext q
  show q.2 ∈ Icc a b ∧ q.1 ∈ id '' range L.emb ↔ q.1 ∈ range L.emb ∧ q.2 ∈ Icc a b
  rw [image_id]
  exact and_comm

/-- Example. The empty diagram has a step to itself: the planar isotopy that does not move. -/
theorem nonempty_step_noTangle :
    Nonempty (ElementaryMove MovieModels.noTangle MovieModels.noTangle) :=
  ⟨idStep _⟩

/-- Non-example. Between diagrams without double points there is neither a curl move nor a
tangency move in any disc. -/
theorem not_curl_tangency_of_flat (K : Set (ℝ × ℝ)) (L L' : BallTangle p s hs)
    (h' : ∀ y, (L'.emb y).2 = 0) :
    ¬ BallTangle.IsCurlMove K L L' ∧ ¬ BallTangle.IsTangencyMove K L L' := by
  have hdp := (hasGenericProjection_of_flat L' h').2
  constructor
  · rintro ⟨-, -, -, x, hx⟩
    rw [hdp, empty_inter] at hx
    exact (singleton_ne_empty x) hx.symm
  · rintro ⟨-, hc, -⟩
    rw [hdp, empty_inter, ncard_empty] at hc
    exact absurd hc (by norm_num)

/-- Non-example. No Reidemeister move relates the diameter to itself: its diagram has no double
point. -/
theorem not_isReidemeisterMove_axisTangle (K : Set (ℝ × ℝ)) :
    ¬ BallTangle.IsReidemeisterMove K axisTangle axisTangle := by
  have h := not_curl_tangency_of_flat K axisTangle axisTangle flat_axisTangle
  rintro ⟨-, hm | hm | hm | hm | ⟨γ, γ', hT, -⟩⟩
  · exact h.1 hm
  · exact h.1 hm
  · exact h.2 hm
  · exact h.2 hm
  · have hc := hT.2.2.2.1
    rw [(hasGenericProjection_of_flat _ flat_axisTangle).2, empty_inter, ncard_empty] at hc
    exact absurd hc (by norm_num)

/-- A creation ends and an annihilation starts with a nonempty tangle; a saddle does both. -/
theorem nonempty_of_morse {L L' : BallTangle p s hs} {h : Fin 3} {K : Set (ℝ × ℝ)}
    {Θ : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ} (m : BallTangle.IsMorseMove h K Θ L L') :
    (h ≠ 0 → (range L.emb).Nonempty) ∧ (h ≠ 2 → (range L'.emb).Nonempty) := by
  refine ⟨fun h0 => ?_, fun h2 => ?_⟩
  · rw [← m.2.2.1.2.2.1]
    fin_cases h
    · exact absurd rfl h0
    · exact ⟨_, Or.inr ⟨(((0, 1), 0), 0), by simp [Khovanov.standardHandle],
        Prod.ext rfl (by simp)⟩⟩
    · exact ⟨_, Or.inr ⟨(((1, 0), 0), 0), by simp [Khovanov.standardHandle],
        Prod.ext rfl (by simp)⟩⟩
  · rw [← m.2.2.1.2.2.2]
    fin_cases h
    · exact ⟨_, Or.inr ⟨(((1, 0), 0), 1), by norm_num [Khovanov.standardHandle],
        Prod.ext rfl (by simp)⟩⟩
    · exact ⟨_, Or.inr ⟨(((1, 0), 0), 1), by norm_num [Khovanov.standardHandle],
        Prod.ext rfl (by simp)⟩⟩
    · exact absurd rfl h2

/-- Every step from the empty diagram to itself sweeps out the empty set. -/
theorem trace_eq_empty (μ : ElementaryMove noTangle noTangle) (a b : ℝ) :
    μ.trace a b = ∅ := by
  have h : range noTangle.emb = ∅ := range_eq_empty_iff.2 (inferInstanceAs (IsEmpty noObj.space))
  rcases μ with ⟨K, H, _, _, _⟩ | ⟨H, _, _⟩ | ⟨k, K, Θ, m⟩
  · simp [ElementaryMove.trace, BallTangle.isotopyTrace, h]
  · simp [ElementaryMove.trace, BallTangle.isotopyTrace, h]
  · exfalso
    obtain ⟨h1, h2⟩ := nonempty_of_morse m
    rw [h] at h1 h2
    by_cases hk : k = 0
    · exact not_nonempty_empty (h2 (by rw [hk]; decide))
    · exact not_nonempty_empty (h1 hk)

/-! ### Further circles and the creation of a circle -/

/-- Non-example. A circle in a vertical plane has no diagram: every point of the open segment
below it is a double point of its projection. -/
theorem not_hasGenericProjection_uprightCircle : ¬ uprightCircle.HasGenericProjection := by
  intro h
  have hs : (fun x => (x, (0 : ℝ))) '' Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ uprightCircle.doublePoints := by
    rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have hpos : 0 < 1 / 4 - x ^ 2 := by nlinarith
    have hsq := Real.sq_sqrt hpos.le
    have hmem : ∀ y : ℝ, y ^ 2 = 1 / 4 - x ^ 2 →
        (((x, 0), y) : (ℝ × ℝ) × ℝ) ∈ range uprightCircle.emb := by
      intro y hy
      exact (range_circleImage _ _).ge
        ⟨((x, y), 0), ⟨by show x ^ 2 + y ^ 2 = 1 / 4; linarith, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := hmem _ hsq
    obtain ⟨b, hb⟩ := hmem (-Real.sqrt (1 / 4 - x ^ 2)) (by rw [neg_pow_two, hsq])
    refine ⟨a, b, fun hab => ?_, by rw [ha], by rw [hb]⟩
    rw [hab, hb] at ha
    have := congrArg Prod.snd ha
    have := Real.sqrt_pos.2 hpos
    linarith
  exact ((Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).image
    fun a _ b _ hab => congrArg Prod.fst hab) (h.2.2.2.subset hs)

/-- Non-example. Orientations count: the identity carries the round circle onto itself as a set,
but not onto the circle run through the other way. -/
theorem not_carriesOnto_reversedCircle :
    ¬ BallTangle.CarriesOnto id roundCircle reversedCircle := by
  rintro ⟨-, h⟩
  have hP : CircleCorner.circlePath 0 = ((1 / 2, 0), 0) := by
    simp [CircleCorner.circlePath]
  have hflip : ∀ v : (ℝ × ℝ) × ℝ, flipMap v = ((v.1.1, -v.1.2), v.2) := fun _ => rfl
  have hy : reversedCircle.emb (.inr ⟨(0 : Fin 1), ((0 : ℝ) : AddCircle (1 : ℝ))⟩) =
      ((1 / 2, 0), 0) := by
    show flipMap (CircleCorner.circlePoint _) = _
    rw [CircleCorner.circlePoint_coe, hP, hflip, neg_zero]
  have hy' : roundCircle.emb (.inr ⟨(0 : Fin 1), ((0 : ℝ) : AddCircle (1 : ℝ))⟩) =
      ((1 / 2, 0), 0) := (CircleCorner.circlePoint_coe 0).trans hP
  have hev := h _ _ (hy'.trans hy.symm)
  rw [BallTangle.AgreeAt, hy] at hev
  have htend : Tendsto CircleCorner.circlePath (𝓝[>] 0) (𝓝 ((1 / 2, 0), 0)) := by
    rw [← hP]
    exact (CircleCorner.contDiff_circlePath.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨u, hu, hu0, hu1⟩ := ((htend.eventually hev).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨_, ⟨r, hr, rfl⟩, hv⟩ := hu.1 (by
    rw [image_id]
    refine ⟨.inr ⟨(0 : Fin 1), ((0 : ℝ) : AddCircle (1 : ℝ)) + (u : AddCircle (1 : ℝ))⟩,
      ⟨u, ⟨hu0.le, by linarith⟩, rfl⟩, ?_⟩
    show CircleCorner.circlePoint _ = _
    rw [← AddCircle.coe_add, zero_add, CircleCorner.circlePoint_coe])
  have hv' : flipMap (CircleCorner.circlePoint
      (((0 : ℝ) : AddCircle (1 : ℝ)) + (r : AddCircle (1 : ℝ)))) = CircleCorner.circlePath u := hv
  rw [← AddCircle.coe_add, zero_add, CircleCorner.circlePoint_coe, hflip] at hv'
  have h2 := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) hv'
  simp only [CircleCorner.circlePath] at h2
  have hpi := Real.pi_pos
  have hs1 : 0 < Real.sin (2 * Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hs2 : 0 ≤ Real.sin (2 * Real.pi * r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hr.1]) (by nlinarith [hr.2])
  linarith

/-- Non-example. No isotopy of tangles leads from the empty tangle to a circle. -/
theorem not_isTangleIsotopy_empty_circle (H : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) :
    ¬ BallTangle.IsTangleIsotopy noTangle smallCircle H := by
  intro hH
  have hmem : (((1 / 4, 0), 0) : (ℝ × ℝ) × ℝ) ∈ range smallCircle.emb := by
    rw [range_smallCircle]
    norm_num
  rw [← hH.2.2.2.2.1] at hmem
  obtain ⟨_, ⟨y, -⟩, -⟩ := hmem
  exact isEmptyElim (α := noObj.space) y

/-- What the creation of the small circle sweeps out: a paraboloid. -/
theorem morseTrace_birth :
    BallTangle.morseTrace 0 halfDisc quarter noTangle 0 1 =
      {q | q.1.2 = 0 ∧ q.2 ∈ Icc 0 1 ∧ q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = (2 * q.2 - 1) / 16} := by
  ext q
  constructor
  · rintro (⟨-, ⟨y, -⟩, -⟩ | ⟨w, ⟨hz, -, ⟨h0, h1⟩, he⟩, rfl⟩)
    · exact isEmptyElim (α := noObj.space) y
    · have e : (0 : ℝ) + (1 - 0) * w.2 = w.2 := by ring
      norm_num at he h0 h1
      refine ⟨hz, by show 0 + (1 - 0) * w.2 ∈ _; rw [e]; exact ⟨h0, h1⟩, ?_⟩
      show (1 / 4 * w.1.1.1) ^ 2 + (1 / 4 * w.1.1.2) ^ 2 = (2 * (0 + (1 - 0) * w.2) - 1) / 16
      rw [e]
      nlinarith
  · rintro ⟨hz, ⟨h0, h1⟩, he⟩
    refine Or.inr ⟨(((4 * q.1.1.1, 4 * q.1.1.2), 0), q.2), ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · show (4 * q.1.1.1) ^ 2 + (4 * q.1.1.2) ^ 2 < 4
      nlinarith
    · exact ⟨by show 1 / 2 - 1 / 2 ≤ q.2; linarith, by show q.2 ≤ 1 / 2 + 1 / 2; linarith⟩
    · show (4 * q.1.1.1) ^ 2 + _ * (4 * q.1.1.2) ^ 2 = _ * ((q.2 - 1 / 2) / (1 / 2))
      norm_num
      nlinarith
    · refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) hz.symm) ?_
      · show 1 / 4 * (4 * q.1.1.1) = q.1.1.1
        ring
      · show 1 / 4 * (4 * q.1.1.2) = q.1.1.2
        ring
      · show 0 + (1 - 0) * q.2 = q.2
        ring

/-- Example. The creation of the circle of radius `1 / 4` from the empty diagram is a Morse
move of index `0` in the disc of radius `1 / 2`. -/
theorem isMorseMove_birth :
    BallTangle.IsMorseMove 0 halfDisc quarter noTangle smallCircle := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun z => planeHomeomorph.symm z,
      planeHomeomorph.symm.isEmbedding.comp IsEmbedding.subtypeVal, by
        rw [halfDisc_eq_preimage, ← planeHomeomorph.image_symm]
        ext x
        simp⟩
  · exact eq_empty_iff_forall_notMem.2 fun x ⟨⟨y, _⟩, _⟩ =>
      isEmptyElim (α := noObj.space) y
  · rw [(hasGenericProjection_of_flat smallCircle fun y => ?_).2, empty_inter]
    have h : smallCircle.emb y ∈ range smallCircle.emb := mem_range_self y
    rw [range_smallCircle] at h
    exact h.2
  · show ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) =>
      (((1 / 4 : ℝ) * q.2.1.1, (1 / 4 : ℝ) * q.2.1.2), q.2.2)
    fun_prop
  · show ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) =>
      (((1 / 4 : ℝ)⁻¹ * q.2.1.1, (1 / 4 : ℝ)⁻¹ * q.2.1.2), q.2.2)
    fun_prop
  · intro t v
    rw [interior_halfDisc]
    show (1 / 4 * v.1.1) ^ 2 + (1 / 4 * v.1.2) ^ 2 < 1 / 4 ↔ _
    constructor <;> intro h <;> nlinarith
  · rw [morseTrace_birth]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_Icc.preimage continuous_snd).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  · rw [morseTrace_birth]
    rintro q ⟨hz, ⟨h0, h1⟩, he⟩
    refine ⟨?_, h0, h1⟩
    show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 ≤ 1
    rw [hz]
    nlinarith
  · rw [morseTrace_birth]
    refine (eq_empty_iff_forall_notMem.2 fun v hv => ?_).trans
      (range_eq_empty_iff.2 (inferInstanceAs (IsEmpty noObj.space))).symm
    obtain ⟨-, -, he⟩ := hv
    nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2]
  · rw [morseTrace_birth, range_smallCircle]
    ext v
    show v.2 = 0 ∧ (1 : ℝ) ∈ Icc 0 1 ∧ v.1.1 ^ 2 + v.1.2 ^ 2 = (2 * 1 - 1) / 16 ↔
      v.1.1 ^ 2 + v.1.2 ^ 2 = 1 / 16 ∧ v.2 = 0
    norm_num
    exact and_comm
  · intro y
    exact isEmptyElim (α := noObj.space) y

/-- Example. The creation of a circle is a step of a movie. -/
noncomputable def birthStep : ElementaryMove noTangle smallCircle :=
  .morse 0 halfDisc quarter isMorseMove_birth

/-- Non-example. The empty diagram admits neither a saddle nor an annihilation. -/
theorem not_isMorseMove_of_empty {h : Fin 3} (hh : h ≠ 0) (K : Set (ℝ × ℝ))
    (Θ : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) (L₀ L : BallTangle p s hs) (he : IsEmpty L₀.N.space) :
    ¬ BallTangle.IsMorseMove h K Θ L₀ L := by
  intro m
  obtain ⟨_, y, -⟩ := (nonempty_of_morse m).1 hh
  exact he.elim y

/-- Non-example. Every step from the empty diagram to a circle is a creation. -/
theorem index_eq_zero_of_step (μ : ElementaryMove noTangle smallCircle) :
    ∃ K Θ m, μ = .morse 0 K Θ m := by
  rcases μ with ⟨K, H, hH, _, _⟩ | ⟨H, hH, _⟩ | ⟨k, K, Θ, m⟩
  · exact absurd hH (not_isTangleIsotopy_empty_circle H)
  · exact absurd hH (not_isTangleIsotopy_empty_circle H)
  · by_cases hk : k = 0
    · subst hk
      exact ⟨K, Θ, m, rfl⟩
    · exact absurd m
        (not_isMorseMove_of_empty hk K Θ _ _ (inferInstanceAs (IsEmpty noObj.space)))

/-! ### Saddles and annihilations -/

/-- The exchange of the two coordinates of the plane. -/
def swap : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ := (Homeomorph.prodComm ℝ ℝ).prodCongr (Homeomorph.refl ℝ)

/-- Property. A Morse move run backwards is a Morse move: creations and annihilations change places,
and a saddle remains a saddle. -/
theorem isMorseMove_rev {L L' : BallTangle p s hs} {h : Fin 3} {K : Set (ℝ × ℝ)}
    {Θ : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ} (m : BallTangle.IsMorseMove h K Θ L L') :
    BallTangle.IsMorseMove h.rev K (fun t => swap.trans (Θ (1 - t))) L' L := by
  obtain ⟨⟨hK, hL, hL'⟩, ⟨hΘ, hΘ', hint⟩, ⟨hcl, hsub, h0, h1⟩, hor⟩ := m
  have hswap : ContDiff ℝ 1 swap := by
    show ContDiff ℝ 1 fun v : (ℝ × ℝ) × ℝ => ((v.1.2, v.1.1), v.2)
    fun_prop
  have hout : ∀ v : (ℝ × ℝ) × ℝ, v.1 ∉ _root_.interior K →
      (v ∈ range L'.emb ↔ v ∈ range L.emb) := by
    intro v hv
    rw [← h1]
    refine ⟨?_, fun hv' => Or.inl ⟨by norm_num, hv', hv⟩⟩
    rintro (⟨-, hv', -⟩ | ⟨w, hw, e⟩)
    · exact hv'
    · have e1 : Θ w.2 w.1 = v := congrArg Prod.fst e
      exact absurd ((hint w.2 w.1).2 hw.2.1) (e1 ▸ hv)
  have hhandle : ∀ v : (ℝ × ℝ) × ℝ, ∀ t : ℝ,
      (v, t) ∈ Khovanov.standardHandle h.rev (1 / 2) (1 / 2) ↔
        (swap v, 1 - t) ∈ Khovanov.standardHandle h (1 / 2) (1 / 2) := by
    intro v t
    show (v.2 = 0 ∧ v.1.1 ^ 2 + v.1.2 ^ 2 < 4 ∧ t ∈ Icc _ _ ∧ _ = _) ↔
      (v.2 = 0 ∧ v.1.2 ^ 2 + v.1.1 ^ 2 < 4 ∧ 1 - t ∈ Icc _ _ ∧
        v.1.2 ^ 2 + _ * v.1.1 ^ 2 = _ * ((1 - t - 1 / 2) / (1 / 2)))
    rw [add_comm (v.1.2 ^ 2) (v.1.1 ^ 2)]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
    · norm_num
      exact and_comm
    · fin_cases h <;> norm_num <;> constructor <;> intro e <;> linarith
  have key : BallTangle.morseTrace h.rev K (fun t => swap.trans (Θ (1 - t))) L' 0 1 =
      (fun q => (q.1, 1 - q.2)) ⁻¹' BallTangle.morseTrace h K Θ L 0 1 := by
    ext ⟨v, t⟩
    refine or_congr ?_ ⟨?_, ?_⟩
    · show (t ∈ Icc (0 : ℝ) 1 ∧ v ∈ range L'.emb ∧ v.1 ∉ _root_.interior K) ↔
        (1 - t ∈ Icc (0 : ℝ) 1 ∧ v ∈ range L.emb ∧ v.1 ∉ _root_.interior K)
      refine and_congr ⟨fun ht => ?_, fun ht => ?_⟩ (and_congr_left (hout v)) <;>
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rintro ⟨w, hw, e⟩
      have e1 : Θ (1 - w.2) (swap w.1) = v := congrArg Prod.fst e
      have e2 : 0 + (1 - 0) * w.2 = t := congrArg Prod.snd e
      exact ⟨(swap w.1, 1 - w.2), (hhandle _ _).1 hw, Prod.ext e1 (by simp only; linarith)⟩
    · rintro ⟨w, hw, e⟩
      have e1 : Θ w.2 w.1 = v := congrArg Prod.fst e
      have e2 : 0 + (1 - 0) * w.2 = 1 - t := congrArg Prod.snd e
      refine ⟨(swap.symm w.1, 1 - w.2), (hhandle _ _).2 ?_, Prod.ext ?_ (by simp only; linarith)⟩
      · rwa [swap.apply_symm_apply, sub_sub_cancel]
      · show Θ (1 - (1 - w.2)) (swap (swap.symm w.1)) = v
        rwa [swap.apply_symm_apply, sub_sub_cancel]
  have hrev : ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) => 1 - q.1 := by fun_prop
  refine ⟨⟨hK, hL', hL⟩, ⟨hΘ.comp (hrev.prodMk (hswap.comp contDiff_snd)),
    hswap.comp (hΘ'.comp (hrev.prodMk contDiff_snd)), fun t v => (hint _ _).trans ?_⟩, ?_, ?_⟩
  · show v.1.2 ^ 2 + v.1.1 ^ 2 < 4 ↔ _
    rw [add_comm]
  · rw [key]
    refine ⟨hcl.preimage (by fun_prop), fun q hq => ?_, ?_, ?_⟩
    · obtain ⟨hb, ht⟩ := hsub hq
      exact ⟨hb, by linarith [ht.2], by linarith [ht.1]⟩
    · refine (Set.ext fun v => ?_).trans h1
      exact iff_of_eq (congrArg (fun t : ℝ => (v, t) ∈ BallTangle.morseTrace h K Θ L 0 1)
        (sub_zero 1))
    · refine (Set.ext fun v => ?_).trans h0
      exact iff_of_eq (congrArg (fun t : ℝ => (v, t) ∈ BallTangle.morseTrace h K Θ L 0 1)
        (sub_self 1))
  · intro y y' e hy
    have := hor y' y e.symm (by rwa [← e])
    simp only [BallTangle.AgreeAt, image_id] at this ⊢
    rw [e] at this
    exact this.mono fun v => Iff.symm

/-- Example. The annihilation of the small circle is a Morse move of index `2`. -/
theorem exists_isMorseMove_death : ∃ Θ, BallTangle.IsMorseMove 2 halfDisc Θ smallCircle noTangle :=
  ⟨_, isMorseMove_rev isMorseMove_birth⟩

/-- The unit disc is a closed disc. -/
theorem isClosedDisc_unitDisc : CurveDiagram.IsClosedDisc (ℝ × ℝ) TriangleModel.unitDisc :=
  ⟨fun z => Complex.equivRealProdCLM.toHomeomorph z,
    Complex.equivRealProdCLM.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal, by
      rw [TriangleModel.unitDisc, Homeomorph.preimage_symm]
      ext x
      simp⟩

open SaddleModel in
/-- Example. Two arcs above and below the centre become the two arcs left and right of it by a
saddle, a Morse move of index `1` in the unit disc. -/
theorem isMorseMove_saddle :
    BallTangle.IsMorseMove 1 TriangleModel.unitDisc move (pair false) (pair true) := by
  obtain ⟨hsub, h0, h1⟩ := surface_spec
  have htr : BallTangle.morseTrace 1 TriangleModel.unitDisc move (pair false) 0 1 = surface :=
    trace_eq
  have hdp : ∀ b, (pair b).doublePoints = ∅ := fun b =>
    (hasGenericProjection_of_flat (pair b) fun y => by
      obtain ⟨v, ⟨hz, -⟩, hv⟩ := (range_pair b).le (mem_range_self y)
      rw [← hv]
      exact hz).2
  refine ⟨⟨isClosedDisc_unitDisc, by rw [hdp, empty_inter], by rw [hdp, empty_inter]⟩,
    ⟨contDiff_move, contDiff_move_symm, fun t v => ?_⟩,
    htr ▸ ⟨isClosed_surface, hsub, h0, h1⟩, fun y _ _ hy => absurd ?_ hy⟩
  · rw [interior_unitDisc]
    have := rho_move t v
    show rho (move t v) < 1 ↔ rho v < 4
    rw [this]
    constructor <;> intro h <;> linarith
  · obtain ⟨hb, -⟩ := hsub (h0.ge (mem_range_self y) : ((pair false).emb y, 0) ∈ surface)
    have hb : ((pair false).emb y).1.1 ^ 2 + ((pair false).emb y).1.2 ^ 2 +
      ((pair false).emb y).2 ^ 2 ≤ 1 := hb
    exact (TriangleModel.mem_unitDisc _).1.2 (by nlinarith)

/-! ### A tangency move -/

/-- Example. A twist of space inside a cylinder is an isotopy of tangles from every tangle to the
one it is carried to. -/
theorem isTangleIsotopy_twist (L : BallTangle p s hs) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {r : ℝ}
    (hr : r ≤ 1) : BallTangle.IsTangleIsotopy L (Twist.twisted hf L hr) (Twist.twist hf r) := by
  refine ⟨Twist.contDiff_twist hf r, fun v => ?_, fun t i => ?_, fun t _ y hy => ?_, ?_,
    fun y y' h => ?_⟩
  · show Twist.rot (Twist.halfTan f r 0 v) v = v
    rw [show Twist.halfTan f r 0 v = 0 by simp [Twist.halfTan], Twist.rot_zero]
  · exact Twist.twist_of_le hf r t (hr.trans (L.onCircle i).ge)
  · rw [show _root_.interior unitBall =
      {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} from interior_ball]
    show (Twist.rot _ _).1.1 ^ 2 + (Twist.rot _ _).1.2 ^ 2 + (Twist.rot _ (L.emb y)).2 ^ 2 < 1
    rw [Twist.sq_rot]
    exact L.interior y hy
  · exact (range_comp _ _).symm
  · obtain rfl : y = y' := L.isEmbedding.injective ((Twist.twist hf r 1).injective h)
    exact Eventually.of_forall fun v => by rw [← image_comp]; rfl

open TangencyModel in
/-- Example. Pushing the bent chord over the straight one is a tangency move in the disc. -/
theorem isTangencyMove_pushed : BallTangle.IsTangencyMove disc chords pushed := by
  refine ⟨?_, ncard_doublePoints, middle, middle, hasArcs_middle chords.emb fun _ => rfl,
    hasArcs_middle pushed.emb fun _ => Twist.sq_rot _ _,
    fun k => ⟨(emb_middle_end k (Or.inl rfl)).1.symm, (emb_middle_end k (Or.inr rfl)).1.symm⟩,
    fun k u v e => ?_, fun u v _ => ?_⟩
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨⟨y, y', hne, hy, hy'⟩, -⟩
    exact hne (injective_fst_chords (hy.trans hy'.symm))
  · have h := injective_fst_twist _ e
    simp only [abscissa] at h
    exact Subtype.ext (by linarith)
  · show (0 : ℝ) < ((399 / 401) ^ 2 - abscissa _ ^ 2) / 2
    simp only [abscissa]
    nlinarith [u.2.1, u.2.2]

open TangencyModel in
/-- Non-example. A clasp is no tangency move: neither of the chords is over the other one at both
crossings. -/
theorem not_isTangencyMove_clasped : ¬ BallTangle.IsTangencyMove disc chords clasped := by
  rintro ⟨-, -, γ, γ', -, ⟨hemb, -, hU, -⟩, -, -, hov⟩
  obtain ⟨y, z, y', z', hy, hz, hy', hz', e, hd, hlt, e', hd', hlt'⟩ := exists_clasp
  have hconst : ∀ k u, rowOf (γ' k u) = rowOf (γ' k 0) := fun k u =>
    isPreconnected_univ.constant (continuous_rowOf.comp (hemb k).continuous).continuousOn
      (mem_univ u) (mem_univ 0)
  have hmem : ∀ w : rowsObj.space, (clasped.emb w).1 ∈ disc → ∃ k u, γ' k u = w := fun w hw =>
    mem_iUnion.1 (hU.ge hw)
  obtain ⟨k, u, rfl⟩ := hmem y hd
  obtain ⟨l, v, rfl⟩ := hmem z (e ▸ hd)
  obtain ⟨k', u', rfl⟩ := hmem y' hd'
  obtain ⟨l', v', rfl⟩ := hmem z' (e' ▸ hd')
  rw [hconst] at hy hz hy' hz'
  have hne : ∀ a b, rowOf (γ' a 0) = true → rowOf (γ' b 0) = false → a ≠ b := by
    rintro a _ ha hb rfl
    exact Bool.false_ne_true (hb.symm.trans ha)
  have h1 := hne k l hy hz
  have h2 := hne k' l' hy' hz'
  have h3 := hne k l' hy hz'
  clear hconst hmem hy hz hy' hz' hne hd hd'
  fin_cases k <;> fin_cases l <;> fin_cases k' <;> fin_cases l' <;>
    first
    | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
    | exact lt_asymm (hov u v e) hlt | exact lt_asymm (hov v' u' e'.symm) hlt'

open TangencyModel in
/-- Example. The twist makes the pushing a Reidemeister step. -/
theorem exists_reidemeisterStep :
    ∃ K H hI hS hM, (ElementaryMove.reidemeister K H hI hS hM : ElementaryMove chords pushed).trace
      = BallTangle.isotopyTrace chords twist := by
  refine ⟨disc, twist, isTangleIsotopy_twist chords _ _, fun t v hv => ?_, ⟨?_,
    Or.inr (Or.inr (Or.inl isTangencyMove_pushed))⟩, rfl⟩
  · rw [interior_disc] at hv
    exact Twist.twist_of_le _ _ t (le_of_not_gt hv)
  · exact ⟨fun z => discHomeomorph.symm z,
      discHomeomorph.symm.isEmbedding.comp IsEmbedding.subtypeVal, by
        rw [disc_eq_preimage, ← discHomeomorph.image_symm]
        ext x
        simp⟩

/-! ### A curl move -/

open CurlModel in
/-- Example. Twisting a chord whose halves lie above and below the plane puts a curl into it: the
result is a Reidemeister step of the first kind, and so is the way back. -/
theorem isCurlMove_curled : BallTangle.IsCurlMove TriangleModel.unitDisc chord curled ∧
    ¬ BallTangle.IsCurlMove TriangleModel.unitDisc curled chord ∧
    ∃ K H hI hS hM, (ElementaryMove.reidemeister K H hI hS hM : ElementaryMove chord curled).trace
      = BallTangle.isotopyTrace chord twist := by
  have hdp : chord.doublePoints ∩ TriangleModel.unitDisc = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨⟨y, y', hne, hy, hy'⟩, -⟩
    obtain ⟨u, rfl⟩ := exists_arcPoint_eq y
    obtain ⟨v, rfl⟩ := exists_arcPoint_eq y'
    have e : abscissa u = abscissa v := congrArg Prod.fst (hy.trans hy'.symm)
    simp only [abscissa] at e
    exact hne (congrArg arcPoint (Subtype.ext (by linarith)))
  have hm : BallTangle.IsCurlMove TriangleModel.unitDisc chord curled :=
    ⟨⟨fun _ => arcPoint, hasArcs chord.emb fun _ => rfl⟩,
      ⟨fun _ => arcPoint, hasArcs curled.emb fun u => sq_chordPoint (abscissa u)⟩, hdp,
      exists_doublePoint⟩
  refine ⟨hm, fun h => ?_, TriangleModel.unitDisc, twist, isTangleIsotopy_twist chord _ _,
    fun t v hv => ?_, ⟨isClosedDisc_unitDisc, Or.inl hm⟩, rfl⟩
  · obtain ⟨x, hx⟩ := h.2.2.2
    exact (singleton_ne_empty x) (hx.symm.trans hdp)
  · rw [SaddleModel.interior_unitDisc] at hv
    exact Twist.twist_of_le _ _ t (le_of_not_gt hv)

/-! ### The triangle move -/

open TriangleModel in
/-- Over the unit disc the three strands, taken from top to bottom, are a layered triangle. -/
theorem isTriangleOver_strands (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h)
    {σ : Equiv.Perm (Fin 3)} (hσ : ∀ k l, k < l → h (σ l) < h (σ k)) :
    (strands b h hh).IsTriangleOver unitDisc fun k => arcPoint (σ k) :=
  have harcs := hasArcs_strands b hh
  ⟨⟨fun k => harcs.1 (σ k), fun _ _ hkl => harcs.2.1 (σ.injective.ne hkl),
      (σ.surjective.iUnion_comp fun k => range (arcPoint k)).trans harcs.2.2.1,
      fun k => harcs.2.2.2 (σ k)⟩,
    fun k => injective_fst_strands b hh (σ k),
    fun _ _ hkl => existsUnique_crossing b hh (σ.injective.ne hkl),
    ncard_doublePoints_strands b hh,
    fun k l hkl _ _ e => (snd_strands_lt_iff b hh (σ.injective.ne hkl.ne) e).2 (hσ k l hkl)⟩

open TriangleModel in
/-- Example. Bending one of the three strands across the crossing of the other two is a triangle
move in the unit disc if both pictures have the same layers. -/
theorem isReidemeisterMove_strands {h h' : Fin 3 → ℝ} (hh : IsHeights h) (hh' : IsHeights h')
    (hlt : ∀ k l, h k < h l → h' k < h' l) :
    BallTangle.IsReidemeisterMove unitDisc (strands false h hh) (strands true h' hh') := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), ∀ k l, k < l → h (σ l) < h (σ k) :=
    ⟨Tuple.sort fun k => -h k, fun k l hkl => lt_of_le_of_ne
      (neg_le_neg_iff.1 (Tuple.monotone_sort (fun k => -h k) hkl.le))
      fun e => hkl.ne' ((Tuple.sort _).injective (hh.1 e))⟩
  exact ⟨isClosedDisc_unitDisc,
    Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, isTriangleOver_strands false hh hσ,
      isTriangleOver_strands true hh' fun k l hkl => hlt _ _ (hσ k l hkl),
      fun k => ⟨emb_strands_end hh hh' _ (Or.inl rfl), emb_strands_end hh hh' _ (Or.inr rfl)⟩,
      fun k l m hkl hkm hlm u v u' v' =>
        order_strands hh hh' (σ.injective.ne hkl) (σ.injective.ne hkm) (σ.injective.ne hlm)⟩)))⟩

open TriangleModel in
/-- Non-example. If two strands exchange their layers, the crossing between them is changed, and
no Reidemeister move relates the two pictures. -/
theorem not_isReidemeisterMove_strands {h h' : Fin 3 → ℝ} (hh : IsHeights h) (hh' : IsHeights h')
    {a c : Fin 3} (hlt : h a < h c) (hlt' : h' c < h' a) :
    ¬ BallTangle.IsReidemeisterMove unitDisc (strands false h hh) (strands true h' hh') := by
  have hcard : ∀ (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h),
      ((strands b h hh).doublePoints ∩ unitDisc).ncard = 3 := fun b _ hh =>
    ncard_doublePoints_strands b hh
  have hne : ∀ (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h),
      (strands b h hh).doublePoints ∩ unitDisc ≠ ∅ := fun b _ hh e => by
    have := hcard b hh
    rw [e, ncard_empty] at this
    exact absurd this (by norm_num)
  rintro ⟨-, hm | hm | hm | hm | ⟨γ, γ', ⟨⟨hemb, hdisj, -, hrim⟩, -, -, -, hov⟩,
    ⟨⟨hemb', hdisj', -, hrim'⟩, -, -, -, hov'⟩, hends, -⟩⟩
  · exact hne false hh hm.2.2.1
  · exact hne true hh' hm.2.2.1
  · exact hne false hh hm.1
  · exact hne true hh' hm.1
  obtain ⟨σ, g, g', hg, hg'⟩ := exists_labelling_pair hh hh' hemb hdisj hrim hemb' hdisj' hrim'
    fun k => (hends k).1
  have key : ∀ k l, k < l → h (σ l) < h (σ k) ∧ h' (σ l) < h' (σ k) := fun k l hkl =>
    ⟨lt_of_over false hh hg hkl.ne (hov k l hkl), lt_of_over true hh' hg' hkl.ne (hov' k l hkl)⟩
  rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply c] at hlt hlt'
  rcases lt_trichotomy (σ.symm a) (σ.symm c) with hs | hs | hs
  · exact lt_asymm hlt (key _ _ hs).1
  · rw [hs] at hlt
    exact lt_irrefl _ hlt
  · exact lt_asymm hlt' (key _ _ hs).2

/-! ### Movies -/

/-- Property. An isotopy that fixes the boundary of `B³ × [a, b]` changes neither the first nor the
last level of a set. -/
theorem levelSet_eq_of_isIsotopicRelBoundary {T P : Set (((ℝ × ℝ) × ℝ) × ℝ)} {a b : ℝ}
    (h : IsIsotopicRelBoundary T P a b) :
    Khovanov.levelSet T a = Khovanov.levelSet P a ∧
      Khovanov.levelSet T b = Khovanov.levelSet P b := by
  obtain ⟨H, -, -, -, hfix, rfl⟩ := h
  have key : ∀ t, t ∉ Ioo a b → Khovanov.levelSet T t = Khovanov.levelSet (H 1 '' T) t := by
    intro t ht
    ext v
    have hv : H 1 (v, t) = (v, t) := hfix 1 _ fun h => ht h.2
    refine ⟨fun h => ⟨(v, t), h, hv⟩, ?_⟩
    rintro ⟨q, hq, e⟩
    rwa [(H 1).injective (e.trans hv.symm)] at hq
  exact ⟨key a fun h => h.1.false, key b fun h => h.2.false⟩

/-- A cobordism starts at the time `0` with its source and ends at the time `1` with its
target, both with their orientations. -/
theorem isSlice_ends {L₀ L₁ : BallTangle p s hs} (S : TangleCobordism L₀ L₁) :
    S.IsSlice L₀ 0 ∧ S.IsSlice L₁ 1 := by
  obtain ⟨ε, hε, hc⟩ := S.collar
  have key : ∀ (L : BallTangle p s hs) (t : ℝ), (L = L₀ ∧ t = 0 ∨ L = L₁ ∧ t = 1) →
      ∀ (q : S.carrier) (x : L.N.space), q.1 = (L.emb x, t) →
      ∀ w ∈ posTangentConeAt (L.emb '' L.N.forwardArc x) (L.emb x), w ≠ 0 →
        ∃ v : Fin 4 → ℝ, 0 < v 3 ∧ S.orientation.toFun q = fun i j =>
          ![w.1.1, w.1.2, w.2, 0] i * v j - ![w.1.1, w.1.2, w.2, 0] j * v i := by
    intro L t hL q x hq w hw hne
    have ht : q.1.2 = t := congrArg Prod.snd hq
    obtain ⟨c, hc0, he⟩ := S.orientation_boundary q L x
      (hL.imp (fun h => ⟨h.1, ht.trans h.2⟩) (fun h => ⟨h.1, ht.trans h.2⟩))
      (congrArg Prod.fst hq) w hw hne
    refine ⟨fun j => if j = 3 then c else 0, by simp [hc0], ?_⟩
    rw [he]
    funext i j
    by_cases hi : i = 3 <;> by_cases hj : j = 3 <;> simp [hi, hj] <;> ring
  refine ⟨⟨?_, key L₀ 0 (Or.inl ⟨rfl, rfl⟩)⟩, ⟨?_, key L₁ 1 (Or.inr ⟨rfl, rfl⟩)⟩⟩
  · ext v
    exact (hc (v, 0)).1 ⟨le_refl 0, hε.le⟩
  · ext v
    exact (hc (v, 1)).2 ⟨show 1 - ε ≤ (1 : ℝ) by linarith, le_refl 1⟩

/-- A cobordism that is the cylinder over a diagram has the movie that stands still. -/
theorem isLinkMoviePresentation_cylinder {L : BallTangle p s hs} (hL : L.HasGenericProjection)
    (S : TangleCobordism L L) (hS : S.carrier = range L.emb ×ˢ Icc (0 : ℝ) 1) :
    IsLinkMoviePresentation S (fun _ : Fin 2 => L) := by
  refine ⟨S, CobordismSanity.TangleCobordism.isIsotopic_refl S, ![0, 1], ?_, rfl, rfl, ?_, ?_⟩
  · exact Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp
  · intro i
    refine ⟨hL, ?_⟩
    fin_cases i
    · exact (isSlice_ends S).1
    · exact (isSlice_ends S).2
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨idStep L, fun _ => Homeomorph.refl _, contDiff_snd.contDiffOn, contDiff_snd.contDiffOn,
      fun _ => rfl, fun _ _ _ => rfl, ?_⟩
    show id '' (idStep L).trace 0 1 = S.carrier ∩ {q | q.2 ∈ Icc 0 1}
    rw [image_id, trace_idStep, hS]
    exact (inter_eq_left.2 fun q hq => hq.2).symm

/-- Property. The slice of every cobordism at the time `0` is its source, with the direction of
the source followed by the time as the orientation. -/
theorem isSlice_bottom : ∀ (J : Type) [Fintype J] (q : J ↪ ℝ × ℝ) (σ : J → ℤˣ) (hσ : IsBalanced σ)
    (L₀ L₁ : BallTangle q σ hσ) (S : TangleCobordism L₀ L₁), S.IsSlice L₀ 0 :=
  fun _ _ _ _ _ _ _ S => (isSlice_ends S).1

/-- Example. The flat strip over the diameter has the movie of two equal diagrams. -/
theorem isLinkMoviePresentation_axisStrip :
    IsLinkMoviePresentation axisStrip (fun _ : Fin 2 => axisTangle) :=
  isLinkMoviePresentation_cylinder hasGenericProjection_examples.1 axisStrip axisStrip_carrier

/-- Example. The empty cobordism between empty tangles has a movie. -/
theorem isLinkMoviePresentation_noSurface :
    IsLinkMoviePresentation noSurface (fun _ : Fin 2 => noTangle) :=
  isLinkMoviePresentation_cylinder hasGenericProjection_examples.2.2 noSurface
    (eq_empty_iff_forall_notMem.2 fun q hq => by
      obtain ⟨y, -⟩ := hq.1
      exact isEmptyElim (α := noObj.space) y).symm

/-- Non-example. The torus has no movie of one step: one step between empty diagrams sweeps out
nothing. -/
theorem not_isLinkMoviePresentation_torus :
    ¬ IsLinkMoviePresentation torus (fun _ : Fin 2 => noTangle) := by
  rintro ⟨S', hiso, time, -, h0, h1, -, hstep⟩
  obtain ⟨μ, H, -, -, -, -, hH⟩ := hstep 0
  rw [trace_eq_empty, image_empty] at hH
  have hne : S'.carrier.Nonempty := by
    obtain ⟨e⟩ := CobordismSanity.TangleCobordism.IsIsotopic.nonempty_homeomorph hiso
    exact nonempty_coe_sort.1 (Nonempty.map e.symm (nonempty_coe_sort.2 torus_nonempty))
  obtain ⟨q, hq⟩ := hne
  have hq' : q ∈ S'.carrier ∩
      {q | q.2 ∈ Icc (time (Fin.castSucc (0 : Fin 1))) (time (Fin.succ (0 : Fin 1)))} := by
    refine ⟨hq, ?_⟩
    show q.2 ∈ Icc (time 0) (time (Fin.last 1))
    rw [h0, h1]
    exact (S'.subset hq).2
  rw [← hH] at hq'
  exact hq'

/-- Non-example. A movie has at least one step. -/
theorem not_isLinkMoviePresentation_zero {L₀ L₁ : BallTangle p s hs} (S : TangleCobordism L₀ L₁)
    (z : Fin 1 → BallTangle p s hs) : ¬ IsLinkMoviePresentation S z := by
  rintro ⟨S', -, time, -, h0, h1, -, -⟩
  rw [show Fin.last 0 = 0 from rfl, h0] at h1
  exact zero_ne_one h1

/-- Property. Isotopic cobordisms have the same movies. -/
theorem isLinkMoviePresentation_congr {L₀ L₁ : BallTangle p s hs}
    {S T : TangleCobordism L₀ L₁} (h : S.IsIsotopic T) {m : ℕ}
    {z : Fin (m + 1) → BallTangle p s hs} :
    IsLinkMoviePresentation S z ↔ IsLinkMoviePresentation T z := by
  constructor <;> rintro ⟨S', hiso, rest⟩
  · exact ⟨S', CobordismSanity.TangleCobordism.IsIsotopic.trans hiso h, rest⟩
  · exact ⟨S', CobordismSanity.TangleCobordism.IsIsotopic.trans hiso
      (CobordismSanity.TangleCobordism.IsIsotopic.symm h), rest⟩

/-- Property. The first diagram of a movie draws the source and the last one the target. -/
theorem range_frame_ends {L₀ L₁ : BallTangle p s hs} {S : TangleCobordism L₀ L₁} {m : ℕ}
    {z : Fin (m + 1) → BallTangle p s hs} (h : IsLinkMoviePresentation S z) :
    range (z 0).emb = range L₀.emb ∧ range (z (Fin.last m)).emb = range L₁.emb := by
  obtain ⟨S', -, time, -, h0, h1, hz, -⟩ := h
  have e0 := (hz 0).2.1
  have e1 := (hz (Fin.last m)).2.1
  rw [h0] at e0
  rw [h1] at e1
  exact ⟨e0.symm.trans (isSlice_ends S').1.1, e1.symm.trans (isSlice_ends S').2.1⟩

/-- Example. The disc that a small circle bounds, as a cobordism from the empty tangle, has the
movie of one creation: the empty diagram, then the circle. -/
theorem isLinkMoviePresentation_birth :
    IsLinkMoviePresentation BirthDisc.cobordism ![noTangle, smallCircle] := by
  refine ⟨BirthDisc.cobordism, CobordismSanity.TangleCobordism.isIsotopic_refl _, ![0, 1], ?_,
    rfl, rfl, ?_, ?_⟩
  · exact Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp
  · intro i
    fin_cases i
    · exact ⟨(hasGenericProjection_of_flat noTangle fun y => isEmptyElim (α := noObj.space) y).1,
        (isSlice_ends BirthDisc.cobordism).1⟩
    · exact ⟨(hasGenericProjection_of_flat smallCircle fun y =>
        (range_smallCircle.le (mem_range_self y)).2).1, (isSlice_ends BirthDisc.cobordism).2⟩
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨.morse 0 halfDisc BirthDisc.shrink BirthDisc.isMorseMove, fun _ => Homeomorph.refl _,
      contDiff_snd.contDiffOn, contDiff_snd.contDiffOn, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
    show id '' BallTangle.morseTrace 0 halfDisc BirthDisc.shrink noTangle 0 1 =
      BirthDisc.disc ∩ {q | q.2 ∈ Icc 0 1}
    rw [image_id, BirthDisc.morseTrace_eq]
    exact (inter_eq_left.2 fun q hq => hq.2.1).symm

/-- Non-example. The diagrams of a movie of the disc are not constant: neither two empty frames
nor two circles are one. -/
theorem not_isLinkMoviePresentation_birth_constant :
    ¬ IsLinkMoviePresentation BirthDisc.cobordism (fun _ : Fin 2 => noTangle) ∧
      ¬ IsLinkMoviePresentation BirthDisc.cobordism (fun _ : Fin 2 => smallCircle) := by
  have hne : (range smallCircle.emb).Nonempty :=
    ⟨smallCircle.emb (.inr ⟨(0 : Fin 1), 0⟩), mem_range_self _⟩
  have he : range noTangle.emb = ∅ :=
    range_eq_empty_iff.2 (inferInstanceAs (IsEmpty noObj.space))
  constructor <;> intro h
  · rw [← (range_frame_ends h).2, he] at hne
    exact not_nonempty_empty hne
  · rw [(range_frame_ends h).1, he] at hne
    exact not_nonempty_empty hne

end KhovanovRozansky.MovieSanity
