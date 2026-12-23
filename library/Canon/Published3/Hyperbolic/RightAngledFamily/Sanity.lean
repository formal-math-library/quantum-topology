import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.Reflection.Group
import Canon.Lemmas.Links3.Hyperbolic.VerticalPlane
import Canon.Published3.Hyperbolic.OrientedPlane.Sanity
import Canon.Published3.Hyperbolic.RightAngledFamily

/-!
# Tests for right-angled polyhedra and their reflection groups

The regular ideal octahedron is right-angled.  Families with another angle, with a plane that does
not matter, or without a common point of the positive sides are not.  The closed chamber of a
right-angled family is a fundamental polyhedron of its reflection group.
-/

namespace Published3.Hyperbolic.OrientedPlane.RightAngledFamilySanity

open Complex ComplexConjugate
open _root_.Hyperbolic (RightAngledWalls Wall)

variable {ι : Type*} {u : ι → OrientedPlane}

/-- A right-angled family is a family of planes as in Poincaré's polyhedron theorem. -/
theorem exists_walls (h : IsRightAngled u) : ∃ P : RightAngledWalls ι,
    P.group = reflectionGroup u ∧ P.openChamber = openChamber u ∧
      P.closedChamber = closedChamber u := by
  obtain ⟨o, ho⟩ := h.nonempty
  refine ⟨{  wall := fun i => ⟨(u i).a, (u i).b, (u i).d, (u i).normSq_sub_mul⟩
             inner_eq_zero_or_le := fun i j hij => h.pairwise hij
             base := o
             value_base_pos := fun i => ?_ }, rfl, ?_, ?_⟩
  · have := ho i
    rw [side_eq] at this
    linarith
  · refine Set.ext fun p => forall_congr' fun i => ?_
    rw [side_eq, div_pos_iff_of_pos_right two_pos]
  · refine Set.ext fun p => forall_congr' fun i => ?_
    rw [side_eq, le_div_iff₀ two_pos, zero_mul]

open Filter Topology _root_.Hyperbolic.UpperHalfSpace in
/-- The open chamber of a finite family is the interior of the closed chamber. -/
theorem interior_closedChamber [Finite ι] : interior (closedChamber u) = openChamber u := by
  refine Set.Subset.antisymm (fun p hp i => ?_) (interior_maximal (fun p hp i => (hp i).le) ?_)
  · refine (interior_subset hp i).lt_of_ne' fun h0 => ?_
    obtain ⟨v, hv⟩ : ∃ v, v = u i := ⟨_, rfl⟩
    rw [← hv, side, div_eq_zero_iff, or_iff_left (mul_pos two_pos p.t_pos).ne'] at h0
    have hf : Continuous fun s : ℝ => (p.z + s * (v.a * p.z + v.b), p.t + s * (v.a * p.t)) := by
      fun_prop
    have h1 := (hf.tendsto 0).eventually_mem ((isOpenEmbedding_coords.isOpenMap _
      isOpen_interior).mem_nhds ⟨p, hp, by simp [coords]⟩)
    have h2 : ∀ᶠ s : ℝ in 𝓝 0, -2 < v.a * s :=
      ((continuous_const.mul continuous_id).tendsto 0).eventually_const_lt (by simp)
    obtain ⟨s, ⟨⟨q, hq, hqs⟩, h3⟩, h4⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Iio 0))).exists
    have h5 := (le_div_iff₀ (mul_pos two_pos q.t_pos)).1 (interior_subset hq i)
    rw [← hv, zero_mul] at h5
    have hz : q.z = _ := congrArg Prod.fst hqs
    have ht : q.t = _ := congrArg Prod.snd hqs
    have hn := v.normSq_sub_mul
    rw [hz, ht] at h5
    simp only [normSq_apply, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, conj_re,
      conj_im] at h0 h5 hn
    have h6 : s * (2 + v.a * s) < 0 := mul_neg_of_neg_of_pos h4 (by linarith)
    refine h5.not_gt (lt_of_eq_of_lt ?_ h6)
    linear_combination (1 + s * (2 + v.a * s) * v.a) * h0 + s * (2 + v.a * s) * hn
  · have h : openChamber u = ⋂ i, {p | 0 < (u i).side p} := Set.ofPred_forall _
    rw [h]
    refine isOpen_iInter_of_finite fun i => ?_
    simp only [side_eq]
    exact isOpen_lt continuous_const ((Wall.continuous_value _).div_const 2)

/-- For a finite right-angled family every orbit of the reflection group has exactly one point in
the closed chamber. -/
theorem existsUnique_mem_closedChamber [Finite ι] (h : IsRightAngled u)
    (p : Hyperbolic.UpperHalfSpace) :
    ∃! q, q ∈ closedChamber u ∧ ∃ g ∈ reflectionGroup u, g p = q := by
  obtain ⟨P, h1, -, h3⟩ := exists_walls h
  rw [← h1, ← h3]
  obtain ⟨g, hg, hp⟩ := P.exists_apply_mem_closedChamber p
  refine ⟨g p, ⟨hp, g, hg, rfl⟩, ?_⟩
  rintro _ ⟨hq, k, hk, rfl⟩
  have := (P.apply_eq_and_mem_closure (mul_mem hk (inv_mem hg)) hp (by
    rwa [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self])).1
  rwa [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] at this

/-- Every element but the identity moves the open chamber off the closed chamber. -/
theorem eq_one_of_apply_mem (h : IsRightAngled u)
    {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hg : g ∈ reflectionGroup u)
    {p : Hyperbolic.UpperHalfSpace} (hp : p ∈ openChamber u) (hgp : g p ∈ closedChamber u) :
    g = 1 := by
  obtain ⟨P, h1, h2, h3⟩ := exists_walls h
  rw [← h1] at hg
  rw [← h2] at hp
  rw [← h3] at hgp
  exact P.eq_one_of_apply_mem hg hp hgp

/-- The faces of the regular ideal octahedron with the vertices `0`, `∞` and `±1 ± i`: four vertical
planes, and four hemispheres of radius one with centres `±1` and `±i`. -/
noncomputable def octahedron : Fin 4 ⊕ Fin 4 → OrientedPlane :=
  Sum.elim
    ![⟨0, -1, 2, by simp⟩, ⟨0, -I, 2, by simp⟩, ⟨0, 1, 2, by simp⟩, ⟨0, I, 2, by simp⟩]
    ![⟨1, -1, 0, by simp⟩, ⟨1, -I, 0, by simp⟩, ⟨1, 1, 0, by simp⟩, ⟨1, I, 0, by simp⟩]

/-- The regular ideal octahedron is right-angled. -/
theorem isRightAngled_octahedron : IsRightAngled octahedron where
  nonempty := ⟨.mk 0 1 one_pos, by
    rintro (i | i) <;> fin_cases i <;> simp [octahedron, side]⟩
  pairwise := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [octahedron, lorentzProduct]

/-- The closed octahedron is the part over the square with the corners `±1 ± i` that lies outside
the four hemispheres. -/
theorem mem_closedChamber_octahedron (p : Hyperbolic.UpperHalfSpace) :
    p ∈ closedChamber octahedron ↔ |p.z.re| ≤ 1 ∧ |p.z.im| ≤ 1 ∧
      ∀ c ∈ ({1, -1, I, -I} : Set ℂ), 1 ≤ normSq (p.z - c) + p.t ^ 2 := by
  have h (v : OrientedPlane) : 0 ≤ v.side p ↔
      0 ≤ v.a * (normSq p.z + p.t ^ 2) + 2 * (conj v.b * p.z).re + v.d := by
    rw [side, le_div_iff₀ (mul_pos two_pos p.t_pos), zero_mul]
  simp only [closedChamber, Set.mem_ofPred_eq, h, Sum.forall, octahedron, Sum.elim_inl,
    Sum.elim_inr, Fin.forall_fin_succ, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq,
    abs_le, normSq_apply]
  simp
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7, h8⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Planes that meet at another angle are not right-angled. -/
theorem not_isRightAngled_angle : ¬ IsRightAngled
    ![⟨0, 1, 0, by simp⟩, ⟨0, ⟨-3 / 5, 4 / 5⟩, 0, by norm_num [normSq_apply]⟩] := fun h => by
  have := h.pairwise (zero_ne_one (α := Fin 2))
  norm_num [lorentzProduct] at this

/-- Two parallel planes are not right-angled when one positive side lies in the other. -/
theorem not_isRightAngled_nested :
    ¬ IsRightAngled ![⟨0, 1, 0, by simp⟩, ⟨0, 1, -2, by simp⟩] := fun h => by
  have := h.pairwise (zero_ne_one (α := Fin 2))
  norm_num [lorentzProduct] at this

/-- Two parallel planes are not right-angled when the positive sides have no common point. -/
theorem not_isRightAngled_disjoint :
    ¬ IsRightAngled ![⟨0, 1, -2, by simp⟩, ⟨0, -1, 0, by simp⟩] := fun h => by
  obtain ⟨p, hp⟩ := h.nonempty
  have h0 := (div_pos_iff_of_pos_right (mul_pos two_pos p.t_pos)).1 (hp 0)
  have h1 := (div_pos_iff_of_pos_right (mul_pos two_pos p.t_pos)).1 (hp 1)
  simp at h0 h1
  linarith

/-- The reflection group of one plane has two elements. -/
theorem mem_reflectionGroup_one (v : OrientedPlane)
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    g ∈ reflectionGroup (fun _ : Unit => v) ↔ g = 1 ∨ g = v.reflection := by
  have h2 : v.reflection * v.reflection = 1 := IsometryEquiv.ext v.reflection_reflection
  rw [reflectionGroup, Set.range_const, Subgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · exact Or.inl (by rw [zpow_mul, zpow_two, h2, one_zpow])
    · exact Or.inr (by rw [zpow_add, zpow_mul, zpow_two, h2, one_zpow, one_mul, zpow_one])
  · rintro (rfl | rfl)
    exacts [⟨0, zpow_zero _⟩, ⟨1, zpow_one _⟩]

/-- The reflections in two parallel vertical planes generate a translation, by twice the distance
of the lines under the planes. -/
theorem exists_translation_mem {v w : OrientedPlane} (hv : v.a = 0) (hw : w.a = 0)
    (hb : v.b = w.b) : ∃ g ∈ reflectionGroup ![v, w],
      ∀ p, (g p).z = p.z + v.b * (v.d - w.d) ∧ (g p).t = p.t := by
  refine ⟨w.reflection * v.reflection,
    mul_mem (Subgroup.subset_closure ⟨1, rfl⟩) (Subgroup.subset_closure ⟨0, rfl⟩), fun p => ?_⟩
  have hn := v.normSq_sub_mul
  rw [hv, zero_mul, sub_zero] at hn
  have h1 : v.b * conj v.b = 1 := by rw [mul_conj, hn, ofReal_one]
  rw [IsometryEquiv.mul_apply, (reflection_vertical hw _).1, (reflection_vertical hw _).2,
    (reflection_vertical hv p).1, (reflection_vertical hv p).2, ← hb]
  refine ⟨?_, rfl⟩
  simp only [map_sub, map_mul, map_neg, map_pow, conj_conj, conj_ofReal]
  linear_combination (p.z * (v.b * conj v.b + 1) + v.b * v.d) * h1

end Published3.Hyperbolic.OrientedPlane.RightAngledFamilySanity
