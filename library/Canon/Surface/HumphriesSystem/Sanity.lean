/-
Tests for non-separating curves and Humphries systems.
-/
import Canon.Surface.HumphriesSystem
import Canon.Lemmas.Surface.GenusTwoHumphries
import Canon.Lemmas.Topology.Separating
import Canon.Topology.MappingClassGroup.Humphries
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Surface.Curve

/-!
# Tests for `Surface.IsNonseparatingCurve` and `Surface.IsHumphriesSystem`

Examples: the horizontal and vertical circles of the torus, a Humphries system of genus one; on
the standard surface of genus two, five curves that form a Humphries system, a curve around each
hole and the three circles cut out by the plane `y = 0`.

Non-examples: the unit circle of the plane and the section `x = 0` of the surface of genus two
separate, as does every curve of the plane, and the core circle of the punctured plane, which
bounds no disc; two parallel or equal circles are no system of genus one; a family with two labels
exchanged is no system of genus two.

Values: the labels in genus at most two and their number; the pairs that cross, and the link with
`MappingClassGroup.humphriesCrossing`, the table for labelled surfaces.
-/

namespace Surface

open Topology Set

/-! ### Labels and pattern -/

/-- In genus zero there are no labels, in genus one `1, 2`, in genus two `0, …, 4`. -/
theorem humphriesIndices_small :
    humphriesIndices 0 = ∅ ∧ humphriesIndices 1 = {1, 2} ∧
      humphriesIndices 2 = {0, 1, 2, 3, 4} := by decide

/-- For `g ≥ 2` there are `2 g + 1` labels. -/
theorem card_humphriesIndices {g : ℕ} (hg : 2 ≤ g) : (humphriesIndices g).card = 2 * g + 1 := by
  rw [humphriesIndices, if_pos hg, Finset.card_range]

/-- The labels are at most `2 g`, and `0` is one exactly from genus two on. -/
theorem mem_humphriesIndices_iff {g i : ℕ} :
    i ∈ humphriesIndices g ↔ i ≤ 2 * g ∧ (i = 0 → 2 ≤ g) := by
  rw [humphriesIndices]
  split <;> simp only [Finset.mem_range, Finset.mem_Icc] <;> omega

/-- In genus three the chain is `1, …, 6` and the further label is `0`. -/
theorem humphriesIndices_three : humphriesIndices 3 = {0, 1, 2, 3, 4, 5, 6} := by decide

/-- The pattern is symmetric and crosses no label with itself. -/
theorem humphriesMeets_comm (i j : ℕ) :
    (humphriesMeets i j ↔ humphriesMeets j i) ∧ ¬ humphriesMeets i i := by
  unfold humphriesMeets
  omega

/-- `0` crosses `4` alone; `1` crosses `2` alone. -/
theorem humphriesMeets_values (j : ℕ) :
    (humphriesMeets 0 j ↔ j = 4) ∧ (humphriesMeets 1 j ↔ j = 2) ∧
      (humphriesMeets 4 j ↔ j = 0 ∨ j = 3 ∨ j = 5) := by
  unfold humphriesMeets
  omega

/-- The pattern is the symmetrised table of crossings used for labelled surfaces. -/
theorem humphriesMeets_iff_humphriesCrossing (i j : ℕ) :
    humphriesMeets i j ↔ MappingClassGroup.humphriesCrossing i j = true ∨
      MappingClassGroup.humphriesCrossing j i = true := by
  simp [humphriesMeets, MappingClassGroup.humphriesCrossing]
  omega

/-- The pattern in the middle of the chain, at its first label and on the diagonal. -/
theorem humphriesMeets_concrete :
    humphriesMeets 2 3 ∧ humphriesMeets 3 2 ∧ ¬ humphriesMeets 0 1 ∧ ¬ humphriesMeets 3 3 := by
  unfold humphriesMeets
  omega

/-! ### Properties -/

section Properties

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A non-separating curve is carried to a non-separating curve by a homeomorphism. -/
theorem isNonseparatingCurve_image (e : X ≃ₜ Y) {C : Set X} (h : IsNonseparatingCurve C) :
    IsNonseparatingCurve (e '' C) := by
  obtain ⟨⟨γ, hγ, rfl⟩, hc⟩ := h
  refine ⟨⟨e ∘ γ, e.isEmbedding.comp hγ, range_comp e γ⟩, ?_⟩
  have heq : (e '' range γ)ᶜ = e '' (range γ)ᶜ := (image_compl_eq e.bijective).symm
  rw [heq]
  exact hc.image e e.continuous.continuousOn

/-- A Humphries system is carried to a Humphries system by a homeomorphism. -/
theorem isHumphriesSystem_image (e : X ≃ₜ Y) {g : ℕ} {c : ℕ → Set X}
    (h : IsHumphriesSystem g c) : IsHumphriesSystem g fun i => e '' c i where
  isNonseparatingCurve i hi := isNonseparatingCurve_image e (h.isNonseparatingCurve i hi)
  crossOnce i hi j hj hij := (crossOnce_image_homeomorph e).2 (h.crossOnce i hi j hj hij)
  disjoint i hi j hj hij hm :=
    (disjoint_image_iff e.injective).2 (h.disjoint i hi j hj hij hm)

/-- In genus one a system is a pair of non-separating curves that cross once. -/
theorem isHumphriesSystem_one_iff {c : ℕ → Set X} :
    IsHumphriesSystem 1 c ↔
      IsNonseparatingCurve (c 1) ∧ IsNonseparatingCurve (c 2) ∧ CrossOnce (c 1) (c 2) := by
  have hi : ∀ i, i ∈ humphriesIndices 1 ↔ i = 1 ∨ i = 2 := fun i => by
    rw [mem_humphriesIndices_iff]
    omega
  constructor
  · intro h
    exact ⟨h.isNonseparatingCurve 1 ((hi 1).2 (Or.inl rfl)),
      h.isNonseparatingCurve 2 ((hi 2).2 (Or.inr rfl)),
      h.crossOnce 1 ((hi 1).2 (Or.inl rfl)) 2 ((hi 2).2 (Or.inr rfl))
        (Or.inl ⟨le_rfl, rfl⟩)⟩
  · rintro ⟨h1, h2, h12⟩
    refine ⟨fun i hi' => ?_, fun i hi' j hj' hm => ?_, fun i hi' j hj' hne hm => ?_⟩
    · rcases (hi i).1 hi' with rfl | rfl
      exacts [h1, h2]
    · rcases (hi i).1 hi' with rfl | rfl <;> rcases (hi j).1 hj' with rfl | rfl
      · exact absurd hm (humphriesMeets_comm 1 1).2
      · exact h12
      · exact h12.symm
      · exact absurd hm (humphriesMeets_comm 2 2).2
    · rcases (hi i).1 hi' with rfl | rfl <;> rcases (hi j).1 hj' with rfl | rfl
      · exact absurd rfl hne
      · exact absurd (Or.inl ⟨le_rfl, rfl⟩) hm
      · exact absurd ((humphriesMeets_comm 1 2).1.1 (Or.inl ⟨le_rfl, rfl⟩)) hm
      · exact absurd rfl hne

/-- The empty family is vacuously a system of genus zero. -/
theorem isHumphriesSystem_zero (c : ℕ → Set X) : IsHumphriesSystem 0 c := by
  have hi : ∀ i, i ∉ humphriesIndices 0 := fun i => by simp [humphriesIndices]
  exact ⟨fun i h => (hi i h).elim, fun i h => (hi i h).elim, fun i h => (hi i h).elim⟩

/-- In a system of genus `g ≥ 2` the further curve crosses the fourth of the chain once and
misses the first three. -/
theorem isHumphriesSystem_further_curve {g : ℕ} (hg : 2 ≤ g) {c : ℕ → Set X}
    (h : IsHumphriesSystem g c) :
    CrossOnce (c 0) (c 4) ∧ ∀ j ∈ ({1, 2, 3} : Finset ℕ), Disjoint (c 0) (c j) := by
  have h0 : 0 ∈ humphriesIndices g := mem_humphriesIndices_iff.2 ⟨by omega, fun _ => hg⟩
  refine ⟨h.crossOnce 0 h0 4 (mem_humphriesIndices_iff.2 ⟨by omega, by omega⟩)
    ((humphriesMeets_values 4).1.2 rfl), fun j hj => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  exact h.disjoint 0 h0 j (mem_humphriesIndices_iff.2 ⟨by omega, by omega⟩) (by omega)
    fun hm => by have := (humphriesMeets_values j).1.1 hm; omega

end Properties

/-! ### The torus -/

/-- Example: the horizontal and the vertical circle of the torus are non-separating curves. -/
theorem isNonseparatingCurve_torus :
    IsNonseparatingCurve {x : Circle × Circle | x.2 = 1} ∧
      IsNonseparatingCurve {x : Circle × Circle | x.1 = 1} := by
  refine ⟨⟨⟨fun z => (z, 1), isEmbedding_prodMkLeft 1, ?_⟩, ?_⟩,
    ⟨⟨fun z => (1, z), isEmbedding_prodMkRight 1, ?_⟩, ?_⟩⟩
  · ext ⟨z, w⟩
    simp [eq_comm]
  · convert Circle.isConnected_compl_univ_prod_singleton Circle 1 using 1
    ext ⟨z, w⟩
    simp
  · ext ⟨z, w⟩
    simp [eq_comm]
  · convert Circle.isConnected_compl_singleton_prod_univ Circle 1 using 1
    ext ⟨z, w⟩
    simp

/-- Example: the horizontal and the vertical circle form a Humphries system of genus one. -/
theorem isHumphriesSystem_torus :
    IsHumphriesSystem 1 fun i =>
      if i = 1 then {x : Circle × Circle | x.2 = 1} else {x : Circle × Circle | x.1 = 1} := by
  rw [isHumphriesSystem_one_iff]
  refine ⟨isNonseparatingCurve_torus.1, isNonseparatingCurve_torus.2,
    Prod.map circleArc circleArc, isOpenEmbedding_circleArc.prodMap isOpenEmbedding_circleArc,
    ?_, ?_, ?_⟩
  · ext x
    simp [Prod.ext_iff, circleArc_zero, and_comm]
  · ext p
    simp [circleArc_eq_one]
  · ext p
    simp [circleArc_eq_one]

/-- Non-example: the axes of the plane cross once but are no closed curves, so they are no system
of genus one. -/
theorem not_isHumphriesSystem_plane_axes :
    ¬ IsHumphriesSystem 1 fun i =>
      if i = 1 then {p : ℝ × ℝ | p.2 = 0} else {p : ℝ × ℝ | p.1 = 0} := by
  intro h
  obtain ⟨⟨γ, hγ, hr⟩, -⟩ := (isHumphriesSystem_one_iff.1 h).1
  rw [if_pos rfl] at hr
  have hc := (hr ▸ isCompact_range hγ.continuous : IsCompact {p : ℝ × ℝ | p.2 = 0}).image
    continuous_fst
  have hu : Prod.fst '' {p : ℝ × ℝ | p.2 = 0} = (univ : Set ℝ) :=
    eq_univ_of_forall fun x => ⟨(x, 0), rfl, rfl⟩
  exact noncompact_univ ℝ (hu ▸ hc)

/-- Non-example: a single circle repeated is no system of genus one. -/
theorem not_isHumphriesSystem_torus_repeated :
    ¬ IsHumphriesSystem 1 fun _ => {x : Circle × Circle | x.2 = 1} := fun h =>
  not_crossOnce_self _ (isHumphriesSystem_one_iff.1 h).2.2

/-- Non-example: two parallel circles are no system of genus one. -/
theorem not_isHumphriesSystem_torus_parallel {c : Circle} (hc : c ≠ 1) :
    ¬ IsHumphriesSystem 1 fun i =>
      if i = 1 then {x : Circle × Circle | x.2 = 1} else {x : Circle × Circle | x.2 = c} := by
  intro h
  refine not_crossOnce_of_disjoint ?_ (isHumphriesSystem_one_iff.1 h).2.2
  rw [if_pos rfl, if_neg (by omega), Set.disjoint_left]
  intro x hx hx'
  exact hc (hx'.symm.trans hx)

/-- Non-example: the two circles of the torus, alternated along the five labels of genus two,
have the required crossings but put equal curves at labels that should be disjoint. -/
theorem not_isHumphriesSystem_torus_alternating :
    ¬ IsHumphriesSystem 2 fun i =>
      if i = 2 ∨ i = 4 then {x : Circle × Circle | x.1 = 1}
        else {x : Circle × Circle | x.2 = 1} := by
  intro h
  have h01 : Disjoint {x : Circle × Circle | x.2 = 1} {x : Circle × Circle | x.2 = 1} :=
    h.disjoint 0 (by decide) 1 (by decide) (by decide) (by unfold humphriesMeets; omega)
  have hm : ((1, 1) : Circle × Circle) ∈ {x : Circle × Circle | x.2 = 1} := rfl
  exact Set.disjoint_left.1 h01 hm hm

/-- Non-example: the unit circle of the plane separates. -/
theorem not_isNonseparatingCurve_unitCircle :
    ¬ IsNonseparatingCurve (Metric.sphere (0 : ℂ) 1) := fun h =>
  Metric.not_isPreconnected_compl_sphere one_pos h.2.isPreconnected

/-- The unit circle of the plane is a simple closed curve, so only separation rules it out. -/
theorem isSimpleClosedCurve_unitCircle : IsSimpleClosedCurve (Metric.sphere (0 : ℂ) 1) :=
  ⟨((↑) : Circle → ℂ), IsEmbedding.subtypeVal, Subtype.range_coe⟩

/-- By the Jordan curve theorem the plane, of genus zero, has no non-separating curve. -/
theorem not_isNonseparatingCurve_plane (C : Set ℂ) : ¬ IsNonseparatingCurve C := by
  rintro ⟨⟨γ, hγ, rfl⟩, hc⟩
  exact Jordan.not_isPreconnected_compl_range hγ.continuous hγ.injective hc.isPreconnected

/-- Non-example: the unit circle of the punctured plane bounds no disc and yet separates, so
being essential is weaker than being non-separating. -/
theorem not_isNonseparatingCurve_punctured_plane_unit_circle :
    IsSimpleClosedCurve {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} ∧
      ¬ BoundsDisk {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} ∧
      ¬ IsNonseparatingCurve {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} := by
  refine ⟨isSimpleClosedCurve_punctured_plane_unit_circle,
    not_boundsDisk_punctured_plane_unit_circle, fun h => ?_⟩
  have hs : {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} =
      {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ - 1 = 0} := by
    ext z
    simp [sub_eq_zero]
  rw [hs] at h
  exact not_isPreconnected_compl_setOf_eq_zero
    (f := fun z : {z : ℂ // z ≠ 0} => ‖(z : ℂ)‖ - 1) (by fun_prop)
    (a := ⟨1 / 2, by norm_num⟩) (b := ⟨2, by norm_num⟩) (by norm_num) (by norm_num)
    h.2.isPreconnected

/-- Non-example: a point does not separate the torus and is no curve. -/
theorem not_isNonseparatingCurve_singleton (x : Circle × Circle) :
    ¬ IsNonseparatingCurve ({x} : Set (Circle × Circle)) := by
  rintro ⟨⟨γ, hγ, h⟩, -⟩
  have h1 : γ 1 = γ (-1) := by
    have a : γ 1 ∈ range γ := mem_range_self _
    have b : γ (-1) ∈ range γ := mem_range_self _
    rw [h, mem_singleton_iff] at a b
    rw [a, b]
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) (hγ.injective h1)
  norm_num at h2

/-! ### The surface of genus two -/

section GenusTwo

open GenusTwo

/-- Five curves on the standard surface of genus two: `0`, `1`, `3` are the right, left and middle
sections by the plane `y = 0`; `2` and `4` go around the left and right hole. -/
noncomputable def genusTwoFamily (i : ℕ) : Set (standard 2) :=
  match i with
  | 0 => axisSection (2 / 3) 1
  | 1 => axisSection (-1) (-2 / 3)
  | 2 => range (holeLoop 2 0)
  | 3 => axisSection (-1 / 3) (1 / 3)
  | _ => range (holeLoop 2 1)

/-- The three sections are non-separating curves. -/
theorem isNonseparatingCurve_axisSections :
    IsNonseparatingCurve (axisSection (2 / 3) 1) ∧
      IsNonseparatingCurve (axisSection (-1) (-2 / 3)) ∧
      IsNonseparatingCurve (axisSection (-1 / 3) (1 / 3)) := by
  have hmid : (!₂[(0 : ℝ), 0, 2 / 9] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
    rw [mem_iff]
    show (2 / 9 : ℝ) ^ 2 = (1 - 0 ^ 2 - 0 ^ 2) *
      (((0 + 1 / 2) ^ 2 + 0 ^ 2 - 1 / 36) * ((0 - 1 / 2) ^ 2 + 0 ^ 2 - 1 / 36))
    norm_num
  have key : ∀ a b : ℝ, ∀ q : standard 2, (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 →
      q ∉ axisSection a b → IsConnected (axisSection a b)ᶜ := fun a b q hy hq =>
    isConnected_compl_of_subset_axis_or_holes (isClosed_axisSection a b)
      (fun p hp hy' => absurd hp.1 hy') hy hq
  refine ⟨⟨?_, key _ _ ⟨_, hmid⟩ rfl ?_⟩, ⟨?_, key _ _ ⟨_, hmid⟩ rfl ?_⟩,
    ⟨?_, key _ _ (seamPt 0) ?_ ?_⟩⟩
  · have h := isSimpleClosedCurve_axisSection (m := 5 / 6) (h := 1 / 6) (by norm_num)
      (R := fun x => (1 + x) * (x + 2 / 3) * (x + 1 / 3) * (x - 1 / 3)) (by fun_prop)
      (fun x h1 h2 => by
        have : 0 < 1 + x := by linarith
        have : 0 < x + 2 / 3 := by linarith
        have : 0 < x + 1 / 3 := by linarith
        have : 0 < x - 1 / 3 := by linarith
        positivity)
      (fun x => by simp only [prof]; ring)
    norm_num at h ⊢
    exact h
  · rintro ⟨-, h, -⟩
    norm_num at h
  · have h := isSimpleClosedCurve_axisSection (m := -5 / 6) (h := 1 / 6) (by norm_num)
      (R := fun x => (1 - x) * (2 / 3 - x) * (1 / 3 - x) * (-(x + 1 / 3))) (by fun_prop)
      (fun x h1 h2 => by
        have : 0 < 1 - x := by linarith
        have : 0 < 2 / 3 - x := by linarith
        have : 0 < 1 / 3 - x := by linarith
        have : 0 < -(x + 1 / 3) := by linarith
        positivity)
      (fun x => by simp only [prof]; ring)
    norm_num at h ⊢
    exact h
  · rintro ⟨-, -, h⟩
    norm_num at h
  · have h := isSimpleClosedCurve_axisSection (m := 0) (h := 1 / 3) (by norm_num)
      (R := fun x => (1 - x ^ 2) * (4 / 9 - x ^ 2)) (by fun_prop)
      (fun x h1 h2 => mul_pos (by nlinarith) (by nlinarith))
      (fun x => by simp only [prof]; ring)
    norm_num at h ⊢
    exact h
  · rw [(seamPt_apply 0).2.1, Real.sin_zero]
  · rintro ⟨-, -, h⟩
    rw [(seamPt_apply 0).1, Real.cos_zero] at h
    norm_num at h

/-- The boundary circles of the holes are non-separating curves. -/
theorem isNonseparatingCurve_range_holeLoop (i : Fin 2) :
    IsNonseparatingCurve (range (holeLoop 2 i)) := by
  refine ⟨isSimpleClosedCurve_range_holeLoop i,
    isConnected_compl_of_subset_axis_or_holes (isCompact_range (holeLoop 2 i).continuous).isClosed
      (fun p hp _ => ?_) (q₀ := seamPt 0) ?_ ?_⟩
  · have h := ((mem_range_holeLoop_iff i p).1 hp).2
    fin_cases i
    · left
      rw [← h, show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, holeCentre_zero]
      ring
    · right
      rw [← h, show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, holeCentre_one]
  · rw [(seamPt_apply 0).2.1, Real.sin_zero]
  · intro h
    exact Set.disjoint_left.1 (disjoint_range_outerLoop_holeLoop i) ⟨_, rfl⟩ h

/-- Non-example: the section `x = 0` of the surface of genus two separates. -/
theorem not_isNonseparatingCurve_range_sepLoop : ¬ IsNonseparatingCurve (range sepLoop) :=
  fun h => not_isPreconnected_compl_range_sepLoop h.2.isPreconnected

/-- The left hole is crossed once by the left and middle sections, the right hole by the middle
and right sections. -/
theorem crossOnce_genusTwoFamily :
    CrossOnce (genusTwoFamily 1) (genusTwoFamily 2) ∧
      CrossOnce (genusTwoFamily 2) (genusTwoFamily 3) ∧
      CrossOnce (genusTwoFamily 3) (genusTwoFamily 4) ∧
      CrossOnce (genusTwoFamily 0) (genusTwoFamily 4) := by
  have hl : CrossOnce (range (holeLoop 2 0)) (axisSection (-1) (-2 / 3)) :=
    crossOnce_hole_axisSection (σ := -1) (by norm_num)
      (fun r h1 h2 => ⟨by linarith, by linarith⟩) (by norm_num)
  have hm : CrossOnce (range (holeLoop 2 0)) (axisSection (-1 / 3) (1 / 3)) :=
    crossOnce_hole_axisSection (σ := 1) (by norm_num)
      (fun r h1 h2 => ⟨by linarith, by linarith⟩) (by norm_num)
  have hl' := (crossOnce_image_homeomorph reflect).2 hl
  have hm' := (crossOnce_image_homeomorph reflect).2 hm
  rw [reflect_image_range_holeLoop, reflect_image_axisSection] at hl' hm'
  norm_num at hl' hm'
  refine ⟨hl.symm, hm, ?_, ?_⟩
  · show CrossOnce (axisSection (-1 / 3) (1 / 3)) (range (holeLoop 2 1))
    norm_num
    exact hm'.symm
  · exact hl'.symm

/-- The other pairs of the five curves are disjoint. -/
theorem disjoint_genusTwoFamily :
    Disjoint (genusTwoFamily 0) (genusTwoFamily 1) ∧
      Disjoint (genusTwoFamily 0) (genusTwoFamily 2) ∧
      Disjoint (genusTwoFamily 0) (genusTwoFamily 3) ∧
      Disjoint (genusTwoFamily 1) (genusTwoFamily 3) ∧
      Disjoint (genusTwoFamily 1) (genusTwoFamily 4) ∧
      Disjoint (genusTwoFamily 2) (genusTwoFamily 4) := by
  refine ⟨(disjoint_axisSection (by norm_num)).symm, ?_, (disjoint_axisSection (by norm_num)).symm,
    disjoint_axisSection (by norm_num), ?_, disjoint_range_holeLoop (by decide)⟩
  · refine (disjoint_holeLoop_axisSection 0 (Or.inr ?_)).symm
    rw [holeCentre_zero]
    norm_num
  · refine (disjoint_holeLoop_axisSection 1 (Or.inl ?_)).symm
    rw [holeCentre_one]
    norm_num

/-- Example: the five curves form a Humphries system on the surface of genus two. -/
theorem isHumphriesSystem_standard_two : IsHumphriesSystem 2 genusTwoFamily := by
  have hi : ∀ i, i ∈ humphriesIndices 2 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := fun i h => by
    rw [mem_humphriesIndices_iff] at h
    omega
  obtain ⟨hr, hl, hm⟩ := isNonseparatingCurve_axisSections
  obtain ⟨c12, c23, c34, c04⟩ := crossOnce_genusTwoFamily
  obtain ⟨d01, d02, d03, d13, d14, d24⟩ := disjoint_genusTwoFamily
  refine ⟨fun i h => ?_, fun i h j h' hij => ?_, fun i h j h' hne hij => ?_⟩
  · rcases hi i h with rfl | rfl | rfl | rfl | rfl
    exacts [hr, hl, isNonseparatingCurve_range_holeLoop 0, hm,
      isNonseparatingCurve_range_holeLoop 1]
  · rcases hi i h with rfl | rfl | rfl | rfl | rfl <;>
      rcases hi j h' with rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact c12 | exact c23 | exact c34 | exact c04
        | exact c12.symm | exact c23.symm | exact c34.symm | exact c04.symm
        | exact absurd hij (by unfold humphriesMeets; omega)
  · rcases hi i h with rfl | rfl | rfl | rfl | rfl <;>
      rcases hi j h' with rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | exact d01 | exact d02 | exact d03 | exact d13 | exact d14 | exact d24
        | exact d01.symm | exact d02.symm | exact d03.symm | exact d13.symm | exact d14.symm
        | exact d24.symm
        | exact absurd (by unfold humphriesMeets; omega) hij

/-- Non-example: exchanging the labels `0` and `2` makes disjoint curves neighbours in the chain,
so it gives no system. -/
theorem not_isHumphriesSystem_swapped :
    ¬ IsHumphriesSystem 2 (genusTwoFamily ∘ Equiv.swap 0 2) := by
  intro h
  have h12 := h.crossOnce 1 (by decide) 2 (by decide) (Or.inl ⟨le_rfl, rfl⟩)
  have e1 : Equiv.swap 0 2 1 = 1 := by decide
  have e2 : Equiv.swap 0 2 2 = 0 := by decide
  simp only [Function.comp_apply, e1, e2] at h12
  exact not_crossOnce_of_disjoint disjoint_genusTwoFamily.1.symm h12

end GenusTwo

end Surface
