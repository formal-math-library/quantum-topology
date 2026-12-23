/-
Tests of smooth plane drawings.
-/
import Canon.Published3.CombinatorialMap.PlaneDrawing
import Canon.Lemmas.Checks.PlaneMap.Planar
import Canon.Lemmas.Links3.CombinatorialMap.PlaneArcs
import Mathlib.Tactic

namespace Published3.PlaneDrawingSanity

open CombinatorialMap PlaneArcs
open scoped unitInterval

/-! ### General properties -/

section General

variable {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F} (P : PlaneDrawing M)

include P

/-- No edge runs through a vertex. -/
theorem arc_ne_point (d : D) {s : I} (h0 : s ≠ 0) (h1 : s ≠ 1) (v : V) : P.arc d s ≠ P.point v := by
  obtain ⟨e, rfl⟩ := M.vert_surjective v
  intro h
  rw [← (P.arc e).source] at h
  rcases P.eq_or_eq_flip d e s 0 h0 h1 h with ⟨-, h⟩ | ⟨-, h⟩
  · exact h0 h.symm
  · exact h1 (by rw [← unitInterval.symm_symm s, ← h, unitInterval.symm_zero])

/-- The edge between two different vertices is a simple arc. -/
theorem arc_injective (d : D) (h : M.vert (M.flip d) ≠ M.vert d) :
    Function.Injective (P.arc d) := by
  have key : ∀ s t : I, s ≠ 0 → s ≠ 1 → P.arc d s = P.arc d t → t = s := fun s t h0 h1 e =>
    ((P.eq_or_eq_flip d d s t h0 h1 e).resolve_right fun h => M.flip_ne d h.1.symm).2
  intro s t e
  by_cases h0 : s ≠ 0 ∧ s ≠ 1
  · exact (key s t h0.1 h0.2 e).symm
  by_cases h1 : t ≠ 0 ∧ t ≠ 1
  · exact key t s h1.1 h1.2 e.symm
  have hne : P.arc d 0 ≠ P.arc d 1 := by
    rw [Path.source, Path.target]
    exact fun e => h (P.point_injective e).symm
  rw [not_and_or, not_not, not_not] at h0 h1
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
  · rfl
  · exact (hne e).elim
  · exact (hne e.symm).elim
  · rfl

/-- Different edges meet only in their ends. -/
theorem arc_ne_arc {d d' : D} (h : M.edge d' ≠ M.edge d) {s : I} (h0 : s ≠ 0) (h1 : s ≠ 1) (t : I) :
    P.arc d s ≠ P.arc d' t := fun e =>
  h (((M.edge_eq_iff d d').2 ((P.eq_or_eq_flip d d' s t h0 h1 e).imp And.left And.left)).symm)

omit P in
/-- The multigraph of a combinatorial map. -/
def graph (M : CombinatorialMapB D V E F) : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := ∃ d, M.edge d = e ∧ M.vert d = x ∧ M.vert (M.flip d) = y
  isLink_symm := by
    rintro e -
    refine ⟨?_⟩
    rintro x y ⟨d, rfl, rfl, rfl⟩
    exact ⟨M.flip d, (M.edge_eq_iff _ _).2 (Or.inr (M.flip_flip d).symm), rfl, by rw [M.flip_flip]⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨d, rfl, rfl, rfl⟩ ⟨d', h, rfl, rfl⟩
    rcases (M.edge_eq_iff d d').1 h.symm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [M.flip_flip])
  edge_mem_iff_exists_isLink e := by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact ⟨fun _ => ⟨_, _, d, rfl, rfl, rfl⟩, fun _ => trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Only a planar graph has a plane drawing. -/
theorem isPlanar_graph : (graph M).IsPlanar := by
  have hI : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ s : I, s ≠ 0 ∧ s ≠ 1 ∧ (s : ℝ) = t := fun t ht =>
    ⟨⟨t, ht.1.le, ht.2.le⟩, fun h => ht.1.ne' (congrArg Subtype.val h),
      fun h => ht.2.ne (congrArg Subtype.val h), rfl⟩
  choose dart hdart using M.edge_surjective
  have h : Checks.PlaneMap.IsDrawing (graph M) P.point fun e => (P.arc (dart e)).extend := by
    refine ⟨P.point_injective.injOn, fun e _ => (P.arc (dart e)).continuous_extend.continuousOn,
      fun e _ => ⟨_, _, ⟨dart e, hdart e, rfl, rfl⟩, by simp, by simp⟩, fun e _ t ht v _ => ?_,
      fun e _ f _ s hs t ht h => ?_⟩
    · obtain ⟨t, h0, h1, rfl⟩ := hI t ht
      rw [Path.extend_extends']
      exact arc_ne_point P _ h0 h1 v
    · obtain ⟨s, h0, h1, rfl⟩ := hI s hs
      obtain ⟨t, -, -, rfl⟩ := hI t ht
      rw [Path.extend_extends', Path.extend_extends'] at h
      have hef : e = f := by
        by_contra hne
        exact arc_ne_arc P (by rw [hdart, hdart]; exact fun h => hne h.symm) h0 h1 t h
      subst hef
      refine ⟨rfl, ?_⟩
      rcases P.eq_or_eq_flip _ _ s t h0 h1 h with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]
      · exact (M.flip_ne _ h.symm).elim
  have := Finite.of_surjective _ M.vert_surjective
  have := Finite.of_surjective _ M.edge_surjective
  exact h.isPlanar (Set.toFinite _) (Set.toFinite _)

/-- A generic immersion passes every vertex exactly twice: the vertex has four darts. -/
theorem rot_rot_rot_rot (h : P.IsGenericImmersion) (d : D) :
    M.rot (M.rot d) ≠ d ∧ M.rot (M.rot (M.rot (M.rot d))) = d := by
  have hv : ∀ d, M.vert (M.rot d) = M.vert d := fun d =>
    ((M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))).symm
  constructor
  · intro e
    have h1 := h d
    rw [e, left_eq_add] at h1
    exact Real.Angle.pi_ne_zero h1
  · refine P.eq_of_initialDirection_eq _ _ (by simp only [hv]) ?_
    rw [h, h, add_assoc, ← two_nsmul, Real.Angle.two_nsmul_coe_pi, add_zero]

end General

/-! ### The figure eight -/

/-- The map of a figure eight: one vertex with four darts `0`, `1`, `2`, `3` in their cyclic order
and two loops, which join `0` to `3` and `1` to `2`. -/
def figureEight : CombinatorialMapB (Fin 4) Unit (Fin 2) (Fin 3) where
  rot := finRotate 4
  flip := Fin.revPerm
  vert _ := ()
  edge := ![0, 1, 1, 0]
  face := ![0, 1, 0, 2]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- The figure eight is a plane drawing of its map. -/
noncomputable def figureEightDrawing : PlaneDrawing figureEight where
  point _ := 0
  arc d := lobePath d
  point_injective := Function.injective_of_subsingleton _
  arc_flip d t := by
    have h : ∀ d : Fin 4, reSign d.rev = reSign d ∧ imSign d.rev = -imSign d := by
      intro d; fin_cases d <;> simp [reSign, imSign]
    change lobe d.rev t = lobe d (1 - t)
    rw [lobe, lobe, (h d).1, (h d).2]
    push_cast
    ring
  eq_or_eq_flip d d' s t h0 h1 h := by
    have := lobe_eq_lobe ⟨lt_of_le_of_ne s.2.1 fun e => h0 (Subtype.ext e.symm),
      lt_of_le_of_ne s.2.2 fun e => h1 (Subtype.ext e)⟩ t.2 h
    exact this.imp (.imp_right Subtype.ext) (.imp_right Subtype.ext)
  contDiffOn d := by
    have h : ContDiff ℝ 1 fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
    refine ContDiffOn.congr (ContDiff.contDiffOn ?_) (extend_lobePath d)
    exact ((contDiff_const.mul h).mul (contDiff_const.sub h)).mul
      (contDiff_const.add (((contDiff_const.sub (contDiff_const.mul h)).mul contDiff_const).mul
        contDiff_const))
  derivWithin_ne_zero d t ht h := by
    rw [derivWithin_lobePath d ht] at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    fin_cases d <;> simp [reSign, imSign, pow_two] at hr hi <;> nlinarith
  eq_of_initialDirection_eq d d' _ h := arg_lobePath_injective h
  sbtw_rot _ _ _ h0 h1 := sbtw_arg_lobePath h0 h1

/-- There is a drawing of the figure eight by the two lobes, and it is the generic immersion of one
circle with one double point. -/
theorem exists_figureEightDrawing : ∃ P : PlaneDrawing figureEight,
    (∀ d t, P.arc d t = lobe d t) ∧ P.IsGenericImmersion := by
  refine ⟨figureEightDrawing, fun _ _ => rfl, fun d => ?_⟩
  refine (arg_lobePath_rotate (finRotate 4 d)).trans ?_
  rw [arg_lobePath_rotate d, add_assoc, ← Real.Angle.coe_add, add_halves]
  rfl

/-- The map of the figure eight seen from behind: its vertex turns the other way. -/
def figureEightMirror : CombinatorialMapB (Fin 4) Unit (Fin 2) (Fin 3) where
  rot := (finRotate 4)⁻¹
  flip := Fin.revPerm
  vert _ := ()
  edge := ![0, 1, 1, 0]
  face := ![0, 1, 2, 1]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- The direction in which an arc starts depends on its points only. -/
theorem initialDirection_congr {x y x' y' : ℂ} {γ : Path x y} {γ' : Path x' y'}
    (h : ∀ t, γ t = γ' t) : initialDirection γ = initialDirection γ' := by
  have h1 : Set.EqOn γ.extend γ'.extend I := fun t ht => by
    rw [Path.extend_apply _ ht, Path.extend_apply _ ht, h]
  rw [initialDirection, initialDirection, derivWithin_congr h1 (h1 (by simp))]

/-- The rotation counts: the same two lobes are not a drawing of the mirror image. -/
theorem not_exists_mirrorDrawing :
    ¬ ∃ P : PlaneDrawing figureEightMirror, ∀ d t, P.arc d t = lobe d t := by
  rintro ⟨P, hP⟩
  have e : ∀ d, initialDirection (P.arc d) = initialDirection (lobePath d) := fun d =>
    initialDirection_congr (hP d)
  have h1 := P.sbtw_rot 0 1 rfl (by decide) (by decide)
  have h2 := figureEightDrawing.sbtw_rot 0 3 rfl (by decide) (by decide)
  rw [e, e, e] at h1
  exact h1.not_sbtw h2.cyclic_left

/-! ### Straight edges -/

/-- The map of a single edge with two ends. -/
def oneEdge : CombinatorialMapB (Fin 2) (Fin 2) Unit Unit where
  rot := 1
  flip := Fin.revPerm
  vert := id
  edge _ := ()
  face _ := ()
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- The map of two separate edges, which join `0` to `3` and `1` to `2`. -/
def twoEdges : CombinatorialMapB (Fin 4) (Fin 4) (Fin 2) (Fin 2) where
  rot := 1
  flip := Fin.revPerm
  vert := id
  edge := ![0, 1, 1, 0]
  face := ![0, 1, 1, 0]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- A segment is a plane drawing of a single edge, but no generic immersion of circles: its ends are
corners. -/
theorem exists_segmentDrawing : ∃ P : PlaneDrawing oneEdge, P.point = ![1, -1] ∧
    (∀ t : I, P.arc 0 t = 1 - 2 * (t : ℝ)) ∧ ¬ P.IsGenericImmersion := by
  have hp : ∀ d : Fin 2, (![1, -1] : Fin 2 → ℂ) d.rev = -(![1, -1] : Fin 2 → ℂ) d := by
    intro d; fin_cases d <;> simp
  have h0 : ∀ d : Fin 2, (![1, -1] : Fin 2 → ℂ) d ≠ 0 := by
    intro d; fin_cases d <;> simp
  have key : ∀ d d' : Fin 2, d' = d ∨ d' = d.rev := by decide
  refine ⟨⟨![1, -1], diameter hp, ?_, fun d t => ?_, fun d d' s t _ _ h => ?_, fun d => ?_,
    fun d t ht => ?_, fun _ _ h _ => h, fun _ _ h h' => (h' h).elim⟩, rfl, fun t => ?_, fun h => ?_⟩
  · intro d d'
    fin_cases d <;> fin_cases d' <;> norm_num
  · change (1 - 2 * (t : ℝ)) * (![1, -1] : Fin 2 → ℂ) d.rev =
      (1 - 2 * ((1 - t : ℝ) : ℂ)) * (![1, -1] : Fin 2 → ℂ) d
    rw [hp]
    push_cast
    ring
  · change (1 - 2 * (s : ℝ)) * (![1, -1] : Fin 2 → ℂ) d = (1 - 2 * (t : ℝ)) * (![1, -1] : Fin 2 → ℂ) d'
      at h
    rcases key d d' with rfl | rfl
    · refine Or.inl ⟨rfl, Subtype.ext ?_⟩
      have h1 := mul_right_cancel₀ (h0 d') h
      have h2 : (1 - 2 * (s : ℝ)) = 1 - 2 * (t : ℝ) := by exact_mod_cast h1
      linarith
    · refine Or.inr ⟨rfl, Subtype.ext ?_⟩
      rw [hp, mul_neg, ← neg_mul] at h
      have h1 := mul_right_cancel₀ (h0 d) h
      have h2 : (1 - 2 * (s : ℝ)) = -(1 - 2 * (t : ℝ)) := by exact_mod_cast h1
      rw [unitInterval.coe_symm_eq]
      linarith
  · exact contDiffOn_diameter hp d
  · exact fun h => mul_ne_zero (by norm_num) (h0 d) ((derivWithin_diameter hp d ht).symm.trans h)
  · change (1 - 2 * (t : ℝ)) * (1 : ℂ) = 1 - 2 * (t : ℝ)
    rw [mul_one]
  · exact Real.Angle.pi_ne_zero (left_eq_add.1 (h 0))

/-- Edges must not cross: the two diagonals of a square are not a plane drawing of two edges. -/
theorem not_exists_crossingDrawing :
    ¬ ∃ P : PlaneDrawing twoEdges, ∀ d (t : I),
      P.arc d t = (1 - 2 * (t : ℝ)) * (![1, Complex.I, -Complex.I, -1] : Fin 4 → ℂ) d := by
  rintro ⟨P, hP⟩
  have h0 : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 0 := fun h => by
    simpa using congrArg Subtype.val h
  have h1 : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 1 := fun h => by
    simpa using congrArg Subtype.val h
  have := P.eq_or_eq_flip 0 1 ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ h0 h1
    (by rw [hP, hP]; simp)
  revert this
  simp [twoEdges]

end Published3.PlaneDrawingSanity
