import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.CrossingFlags
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Loops
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Regions
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.WireCycle

/-!
# The circles of triangles and edges as smooth curves

The circle of a triangle passes its three crossings in the order of the sides opposite the
vertices `0, 2, 1`, the circle of an edge the crossings of its wire in their order. Both are loops
along sides of quarters, so smooth simple closed curves on the middle level.

## Main definitions

* `lowerLoop s`, `upperLoop e`: the loops;
* `crossingPoint p`: the point of a crossing.

## Main results

* `range_curve_lowerLoop`, `range_curve_upperLoop`: their points are the two kinds of circle.
-/

noncomputable section

open Set Function Metric

namespace Canon.Kuperberg.TriangulationDiagram

open OrderedSimplicialComplex

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- Equal points have the same vertices in a place of simple nonzero weight. -/
theorem vertexAt_eq_of_surfacePoint_eq {F F' : Flag T} {q : box}
    (h : surfacePoint F q = surfacePoint F' q) {k : Fin 4} (hk : weights (3 / 4) q.1 k ≠ 0)
    (hu : ∀ l, weights (3 / 4) q.1 l = weights (3 / 4) q.1 k → l = k) :
    vertexAt F' k = vertexAt F k := by
  have hw : place F (weights (3 / 4) q.1) (vertexAt F k) =
      place F' (weights (3 / 4) q.1) (vertexAt F k) := congrFun (congrArg Subtype.val h) _
  rw [place_vertexAt] at hw
  rcases place_apply_cases F' (weights (3 / 4) q.1) (vertexAt F k) with ⟨l, hl, e⟩ | ⟨-, e⟩ <;>
    rw [e] at hw
  · exact (congrArg _ (hu l hw.symm).symm).trans hl
  · exact absurd hw hk

/-- The point of a crossing. -/
def crossingPoint (p : T.Simplex 2 × Fin 3) : Surface T :=
  cornerPointOf (crossingFlag p 1) .crossing

theorem surfacePoint_flipFlag (F : Flag T) {q : box} (h : q.1.1 = 0) :
    surfacePoint (flipFlag F) q = surfacePoint F q :=
  surfacePoint_permute_swap F (by simp [weights_zero, weights_one, h])

theorem surfacePoint_crossingFlag (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) {q : box} (h : q.1.2 = 0) :
    surfacePoint (crossingFlag p ε) q = surfacePoint (crossingFlag p 1) q := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · rw [← across_crossingFlag, surfacePoint_across _ h]

theorem surfacePoint_flipFlag_crossingFlag (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) {q : box}
    (h : q.1.2 = 0) :
    surfacePoint (flipFlag (crossingFlag p ε)) q =
      surfacePoint (flipFlag (crossingFlag p 1)) q := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · refine Subtype.ext ?_
    show place _ _ = place _ _
    rw [flipFlag, flipFlag, place_permute, place_permute, ← across_crossingFlag,
      place_across_of_eq_zero]
    rw [comp_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      weights_three, h]
    norm_num

theorem cornerPointOf_crossingFlag (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    cornerPointOf (crossingFlag p ε) .crossing = crossingPoint p :=
  surfacePoint_crossingFlag p ε rfl

theorem cornerPointOf_flipFlag_crossingFlag (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    cornerPointOf (flipFlag (crossingFlag p ε)) .crossing = crossingPoint p :=
  (surfacePoint_flipFlag _ rfl).trans (cornerPointOf_crossingFlag p ε)

/-- The crossing of a point on two circles. -/
theorem exists_crossing_of_mem {x : Surface T} {s : T.Simplex 2} {e : T.Simplex 1}
    (hs : x ∈ lowerCircle s) (he : x ∈ upperCircle e) :
    ∃ p : T.Simplex 2 × Fin 3, p.1 = s ∧ triangleSide p = e ∧ x = crossingPoint p := by
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  obtain ⟨hη, hface⟩ := (surfacePoint_mem_lowerCircle_iff F q s).1 hs
  obtain ⟨hξ, hpair⟩ := (surfacePoint_mem_upperCircle_iff F q e).1 he
  obtain rfl : q = ⟨Corner.crossing.point, Corner.crossing.point_mem⟩ :=
    Subtype.ext (Prod.ext hξ hη)
  obtain ⟨p, ε, rfl | rfl⟩ := exists_crossingFlag F
  · exact ⟨p, (face_crossingFlag p ε).symm.trans hface,
      Simplex.eq_of_vertices_eq ((vertices_triangleSide p ε).trans hpair.symm),
      cornerPointOf_crossingFlag p ε⟩
  · refine ⟨p, (face_crossingFlag p ε).symm.trans (Eq.trans ?_ hface),
      Simplex.eq_of_vertices_eq ((vertices_triangleSide p ε).trans (Eq.trans ?_ hpair.symm)),
      cornerPointOf_flipFlag_crossingFlag p ε⟩
    · simp [flipFlag, permute, Equiv.swap_apply_of_ne_of_ne]
    · simp [flipFlag, vertexAt_permute, Finset.pair_comm]

/-- The side passed by the circle of a triangle at its crossing of index `z`. -/
def lowerPlace (z : ℤ) : Fin 3 := (-(z : ZMod 3) : ZMod 3)

theorem lowerPlace_add_one (z : ℤ) : lowerPlace (z + 1) = lowerPlace z + 2 := by
  show (-((z + 1 : ℤ) : ZMod 3) : ZMod 3) = (-(z : ZMod 3) : ZMod 3) + 2
  push_cast
  rw [show (2 : ZMod 3) = -1 from rfl]
  ring

theorem periodic_lowerPlace : Periodic lowerPlace 3 := fun z => by
  show (-((z + 3 : ℤ) : ZMod 3) : ZMod 3) = (-(z : ZMod 3) : ZMod 3)
  push_cast
  rw [show (3 : ZMod 3) = 0 from rfl, add_zero]

theorem lowerPlace_eq_iff {z z' : ℤ} : lowerPlace z = lowerPlace z' ↔ 3 ∣ z' - z := by
  show (-(z : ZMod 3) : ZMod 3) = (-(z' : ZMod 3) : ZMod 3) ↔ _
  rw [neg_inj, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rfl

theorem exists_lowerPlace_eq (m : Fin 3) : ∃ z : ℤ, lowerPlace z = m := by
  fin_cases m
  exacts [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]

theorem flipFlag_crossingFlag_eq (s : T.Simplex 2) (m : Fin 3) (ε : ℤˣ) :
    flipFlag (crossingFlag (s, m + 2) ε) = permute (crossingFlag (s, m) ε) (Equiv.swap 1 2) := by
  refine Prod.ext rfl ?_
  show renumber 3 _ * turnPlaces (m + 2) * Equiv.swap 0 1 =
    renumber 3 _ * turnPlaces m * Equiv.swap 1 2
  rw [mul_assoc, mul_assoc, show turnPlaces (m + 2) * Equiv.swap 0 1 =
    turnPlaces m * Equiv.swap 1 2 by revert m; decide]

theorem axisPoint_lowerSide {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (axisPoint .lowerSide t).1 = (t, 0) := by
  simp [axisPoint_val _ ht, Corner.point]

theorem axisPoint_upperSide {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (axisPoint .upperSide t).1 = (0, t) := by
  simp [axisPoint_val _ ht, Corner.point]

theorem axisPoint_lowerSide_snd (t : ℝ) : (axisPoint .lowerSide t).1.2 = 0 := by
  simp [axisPoint, Corner.point]

theorem axisPoint_upperSide_fst (t : ℝ) : (axisPoint .upperSide t).1.1 = 0 := by
  simp [axisPoint, Corner.point]

/-- The loop round a triangle. -/
def lowerLoop (s : T.Simplex 2) : Loop T .lowerSide where
  length := 3
  fore z := crossingFlag (s, lowerPlace z) 1
  back z := flipFlag (crossingFlag (s, lowerPlace z) 1)
  length_pos := by norm_num
  isSide := .inl rfl
  periodic_fore := periodic_lowerPlace.comp fun m => crossingFlag (s, m) 1
  periodic_back := periodic_lowerPlace.comp fun m => flipFlag (crossingFlag (s, m) 1)
  meet_crossing z := (surfacePoint_flipFlag _ rfl).symm
  meet_side z := by
    rw [lowerPlace_add_one, flipFlag_crossingFlag_eq]
    exact (surfacePoint_permute_swap _ (by
      rw [weights_one, weights_two]
      norm_num [halfWidth, Corner.point])).symm
  injective z z' b b' h := by
    have h2 : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hv : ∀ k ∈ ({0, 1} : Finset (Fin 4)),
        weights (3 / 4) (axisPoint .lowerSide 2⁻¹).1 k ≠ 0 ∧
        ∀ l, weights (3 / 4) (axisPoint .lowerSide 2⁻¹).1 l =
          weights (3 / 4) (axisPoint .lowerSide 2⁻¹).1 k → l = k := by
      intro k hk
      rw [axisPoint_lowerSide h2]
      fin_cases hk <;> refine ⟨?_, fun l hl => ?_⟩
      all_goals first
        | (fin_cases l <;> first | rfl | (norm_num [weights, halfWidth] at hl))
        | norm_num [weights, halfWidth]
    have h0 := vertexAt_eq_of_surfacePoint_eq h (hv 0 (by simp)).1 (hv 0 (by simp)).2
    have h1 := vertexAt_eq_of_surfacePoint_eq h (hv 1 (by simp)).1 (hv 1 (by simp)).2
    have key : ∀ m m' : Fin 3, (m + 1 = m' + 1 → m = m') ∧
        (m + 1 = m' + 2 → m + 2 = m' + 1 → False) := by decide
    cases b <;> cases b' <;>
      simp only [cond_true, cond_false, flipFlag, vertexAt_permute, Equiv.swap_apply_left,
        Equiv.swap_apply_right, vertexAt_crossingFlag_zero, vertexAt_crossingFlag_one] at h0 h1
    · exact ⟨rfl, lowerPlace_eq_iff.1 ((key _ _).1 (s.injective h1.symm))⟩
    · exact ((key _ _).2 (s.injective h1.symm) (s.injective h0.symm)).elim
    · exact ((key _ _).2 (s.injective h0.symm) (s.injective h1.symm)).elim
    · exact ⟨rfl, lowerPlace_eq_iff.1 ((key _ _).1 (s.injective h0.symm))⟩

theorem range_curve_lowerLoop (s : T.Simplex 2) :
    (lowerLoop s).curve.range = lowerCircle s := by
  rw [Loop.range_curve]
  refine Subset.antisymm ?_ fun x hx => ?_
  · simp only [iUnion_subset_iff, image_subset_iff, range_subset_iff, mem_preimage]
    intro z b t
    refine (surfacePoint_mem_lowerCircle_iff _ _ _).2 ⟨axisPoint_lowerSide_snd t, ?_⟩
    cases b
    · exact Eq.trans (by simp [lowerLoop, Loop.arm, flipFlag, permute,
        Equiv.swap_apply_of_ne_of_ne]) (face_crossingFlag (s, lowerPlace z) 1)
    · exact face_crossingFlag (s, lowerPlace z) 1
  · obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
    obtain ⟨hη, hface⟩ := (surfacePoint_mem_lowerCircle_iff F q s).1 hx
    obtain ⟨⟨s', m⟩, ε, hF⟩ := exists_crossingFlag F
    obtain rfl : s' = s := by
      rw [← hface]
      rcases hF with rfl | rfl
      · exact (face_crossingFlag (s', m) ε).symm
      · refine (face_crossingFlag (s', m) ε).symm.trans ?_
        simp [flipFlag, permute, Equiv.swap_apply_of_ne_of_ne]
    obtain ⟨z, rfl⟩ := exists_lowerPlace_eq m
    have hq : axisPoint .lowerSide q.1.1 = q :=
      Subtype.ext ((axisPoint_lowerSide (mem_prod.1 q.2).1).trans (Prod.ext rfl hη.symm))
    refine mem_iUnion₂.2 ⟨z, ?_⟩
    rcases hF with rfl | rfl
    · exact ⟨true, q, ⟨_, hq⟩, (surfacePoint_crossingFlag _ ε hη).symm⟩
    · exact ⟨false, q, ⟨_, hq⟩, (surfacePoint_flipFlag_crossingFlag _ ε hη).symm⟩

/-- Flags of one tetrahedron with the same two first vertices meet at the middle of a side. -/
theorem cornerPointOf_upperSide_congr {F F' : Flag T} (h : F.1 = F'.1)
    (hp : ({vertexAt F 0, vertexAt F 1} : Finset V) = {vertexAt F' 0, vertexAt F' 1}) :
    cornerPointOf F .upperSide = cornerPointOf F' .upperSide := by
  have key : ∀ p : Equiv.Perm (Fin 4), (p 0 = 0 ∨ p 0 = 1) → (p 1 = 0 ∨ p 1 = 1) →
      Corner.upperSide.classes ∘ p = Corner.upperSide.classes := by decide
  have hF' : F' = permute F (F.2⁻¹ * F'.2) := Prod.ext h.symm (mul_inv_cancel_left _ _).symm
  have hmem : ∀ k, k = 0 ∨ k = 1 → (F.2⁻¹ * F'.2) k = 0 ∨ (F.2⁻¹ * F'.2) k = 1 := fun k hk => by
    have : vertexAt F' k ∈ ({vertexAt F 0, vertexAt F 1} : Finset V) := by
      rw [hp]; rcases hk with rfl | rfl <;> simp
    rw [hF', vertexAt_permute, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.imp (vertexAt_injective F ·) (vertexAt_injective F ·)
  have hb := (Corner.base_comp_eq_iff _ _).2 (key _ (hmem 0 (.inl rfl)) (hmem 1 (.inr rfl)))
  refine Subtype.ext ?_
  show place F (weights (3 / 4) Corner.upperSide.point) = place F' _
  rw [hF', place_permute, Corner.weights_point]
  congr 1
  funext k
  rw [comp_apply, ← congrFun hb ((F.2⁻¹ * F'.2).symm k), comp_apply, Equiv.apply_symm_apply]

/-- The loop round an edge. -/
def upperLoop (e : T.Simplex 1) : Loop T .upperSide where
  length := wireLength T e
  fore z := crossingFlag (wireCrossing T e z) (-tailSign (wireCrossing T e z).2)
  back z := crossingFlag (wireCrossing T e z) (tailSign (wireCrossing T e z).2)
  length_pos := wireLength_pos T e
  isSide := .inr rfl
  periodic_fore := (periodic_wireCrossing T e).comp fun p => crossingFlag p (-tailSign p.2)
  periodic_back := (periodic_wireCrossing T e).comp fun p => crossingFlag p (tailSign p.2)
  meet_crossing z := (cornerPointOf_crossingFlag _ _).trans (cornerPointOf_crossingFlag _ _).symm
  meet_side z := by
    rw [wireCrossing_succ]
    refine cornerPointOf_upperSide_congr
      (congrArg Prod.fst (wireTail_wireStep T (wireCrossing T e z))).symm ?_
    rw [← vertices_triangleSide, ← vertices_triangleSide, triangleSide_wireStep]
  injective z z' b b' h := by
    have h2 : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hv : ∀ k, weights (3 / 4) (axisPoint .upperSide 2⁻¹).1 k ≠ 0 ∧ (k = 2 ∨ k = 3 →
        ∀ l, weights (3 / 4) (axisPoint .upperSide 2⁻¹).1 l =
          weights (3 / 4) (axisPoint .upperSide 2⁻¹).1 k → l = k) := by
      intro k
      rw [axisPoint_upperSide h2]
      fin_cases k <;> refine ⟨?_, fun hk l hl => ?_⟩
      all_goals first
        | exact absurd hk (by decide)
        | (fin_cases l <;> first | rfl | (norm_num [weights, halfWidth] at hl))
        | norm_num [weights, halfWidth]
    set p := wireCrossing T e z with hp
    set p' := wireCrossing T e z' with hp'
    set ε : ℤˣ := bif b then -tailSign p.2 else tailSign p.2 with hε
    set ε' : ℤˣ := bif b' then -tailSign p'.2 else tailSign p'.2 with hε'
    have hh : surfacePoint (crossingFlag p ε) (axisPoint .upperSide 2⁻¹) =
        surfacePoint (crossingFlag p' ε') (axisPoint .upperSide 2⁻¹) := by
      cases b <;> cases b' <;> exact h
    have hτ : (crossingFlag p ε).1 = (crossingFlag p' ε').1 := by
      refine Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le (fun w hw => ?_)
        (by rw [Simplex.card_vertices, Simplex.card_vertices]))
      obtain ⟨k, rfl⟩ := exists_vertexAt_eq hw
      have hw' := congrFun (congrArg Subtype.val hh) (vertexAt (crossingFlag p ε) k)
      rw [show (surfacePoint (crossingFlag p ε) (axisPoint .upperSide 2⁻¹)).1 _ =
        weights (3 / 4) (axisPoint .upperSide 2⁻¹).1 k from place_vertexAt _ _ k] at hw'
      rcases place_apply_cases (crossingFlag p' ε') (weights (3 / 4) (axisPoint .upperSide 2⁻¹).1)
        (vertexAt (crossingFlag p ε) k) with ⟨l, hl, -⟩ | ⟨-, e'⟩
      · exact hl ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · exact absurd (hw'.trans e') (hv k).1
    obtain ⟨hpp, hεε⟩ := eq_of_crossingFlag hτ
      (vertexAt_eq_of_surfacePoint_eq hh (hv 2).1 ((hv 2).2 (.inl rfl))).symm
      (vertexAt_eq_of_surfacePoint_eq hh (hv 3).1 ((hv 3).2 (.inr rfl))).symm
    refine ⟨?_, dvd_of_wireCrossing_eq T (e := e) (z := z) (z' := z') (by rw [← hp, ← hp', hpp])⟩
    rw [hε, hε', ← hpp] at hεε
    cases b <;> cases b' <;> simp only [cond_true, cond_false] at hεε ⊢
    · exact absurd hεε
          (by rcases Int.units_eq_one_or (tailSign p.2) with e | e <;> rw [e] <;> decide)
    · exact absurd hεε
          (by rcases Int.units_eq_one_or (tailSign p.2) with e | e <;> rw [e] <;> decide)

theorem range_curve_upperLoop (e : T.Simplex 1) :
    (upperLoop e).curve.range = upperCircle e := by
  rw [Loop.range_curve]
  refine Subset.antisymm ?_ fun x hx => ?_
  · simp only [iUnion_subset_iff, image_subset_iff, range_subset_iff, mem_preimage]
    intro z b t
    refine (surfacePoint_mem_upperCircle_iff _ _ _).2 ⟨axisPoint_upperSide_fst t, ?_⟩
    have he := congrArg Simplex.vertices ((exists_wireCrossing_eq T e _).2 ⟨z, rfl⟩).symm
    cases b <;> exact he.trans (vertices_triangleSide _ _)
  · obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
    obtain ⟨hξ, hpair⟩ := (surfacePoint_mem_upperCircle_iff F q e).1 hx
    obtain ⟨p, ε, hF⟩ := exists_crossingFlag F
    have hx' : surfacePoint (crossingFlag p ε) q = surfacePoint F q := by
      rcases hF with rfl | rfl
      exacts [rfl, (surfacePoint_flipFlag _ hξ).symm]
    have hside : triangleSide p = e := by
      refine Simplex.eq_of_vertices_eq ((vertices_triangleSide p ε).trans (Eq.trans ?_ hpair.symm))
      rcases hF with rfl | rfl
      · rfl
      · simp [flipFlag, vertexAt_permute, Finset.pair_comm]
    obtain ⟨z, rfl⟩ := (exists_wireCrossing_eq T e p).1 hside
    have hq : axisPoint .upperSide q.1.2 = q :=
      Subtype.ext ((axisPoint_upperSide (mem_prod.1 q.2).2).trans (Prod.ext hξ.symm rfl))
    refine mem_iUnion₂.2 ⟨z, ?_⟩
    rcases eq_or_ne ε (tailSign (wireCrossing T e z).2) with rfl | hε
    · exact ⟨false, q, ⟨_, hq⟩, hx'⟩
    · refine ⟨true, q, ⟨_, hq⟩, ?_⟩
      rw [← hx', Int.units_ne_iff_eq_neg.1 hε]
      rfl

/-- The circle of an edge is a circle. -/
theorem nonempty_homeomorph_upperCircle (e : T.Simplex 1) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ upperCircle e) := by
  set γ := (upperLoop e).curve
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hc : Continuous (γ.periodic.lift : AddCircle (1 : ℝ) → Surface T) :=
    continuous_quot_lift _ γ.contMDiff_toFun.continuous
  have hi : Injective (γ.periodic.lift : AddCircle (1 : ℝ) → Surface T) := by
    intro x y h
    induction x using QuotientAddGroup.induction_on with | H a => ?_
    induction y using QuotientAddGroup.induction_on with | H b => ?_
    obtain ⟨n, rfl⟩ := γ.injective_mod a b h
    exact QuotientAddGroup.eq.2 ⟨n, by simp⟩
  have hr : range (γ.periodic.lift : AddCircle (1 : ℝ) → Surface T) = upperCircle e := by
    rw [← range_curve_upperLoop e]
    exact (QuotientAddGroup.mk_surjective.range_comp _).symm.trans rfl
  let plane : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    toPlane.toHomeomorph.subtype fun z : ℂ => by simp [toPlane]
  exact ⟨(plane.symm.trans (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm).trans
    ((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))⟩

end Canon.Kuperberg.TriangulationDiagram

end
