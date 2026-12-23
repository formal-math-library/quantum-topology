/-
Tests of oriented normal multicurves.
-/
import Canon.ThreeDIndex.NormalMulticurve
import Canon.Lemmas.ThreeDIndex.Curves
import Canon.Lemmas.ThreeDIndex.ConedFigureEight

/-!
# Tests: normal multicurves

* Meridians, a longitude, a parallel pair, vertex circles and unions exist on the figure-eight
  cusp; single arcs, wrong directions and wrongly ordered arcs are refused, and a gluing that
  reverses orientations has no multicurves.
* On the coned gluing, which has no boundary, the only multicurve is the empty one.
* The turning numbers of the meridian are minus the corner counts of the loop of two steps, which
  are taken in the opposite orientation; those of a vertex circle are the incidence numbers of its edge, and reversing negates them.
* The classes: they are those of the signed crossings with the sides, parallel curves add, meridian
  and longitude are independent, a vertex circle is zero.
* A null-homologous component makes a multicurve inessential, even when the class of the whole is
  not zero; two opposite parallel meridians are essential with class zero.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra.NormalMulticurveSanity

open IdealExamples IndexExamples FigureEightCusp

/-! ### Multicurves -/

/-- A single arc, arcs in the wrong direction and arcs in the wrong order do not form
multicurves. -/
theorem not_multicurve :
    (∀ γ : figureEight.NormalMulticurve,
      γ.arcs ≠ fun t a c => if (t, a, c) = (false, 0, 1) then [true] else []) ∧
    (∀ γ : figureEight.NormalMulticurve,
      γ.arcs ≠ fun t a c =>
        if (t, a, c) = (false, 0, 1) ∨ (t, a, c) = (true, 2, 0) then [true] else []) ∧
    (∀ γ : figureEight.NormalMulticurve,
      γ.arcs ≠ fun t a c => if (t, a, c) = (false, 0, 1) then [true, false]
        else if (t, a, c) = (true, 2, 0) then [false, true] else []) := by
  refine ⟨fun γ h => ?_, fun γ h => ?_, fun γ h => ?_⟩ <;>
  · have := γ.glue
    rw [h] at this
    revert this
    unfold sideCrossings
    decide +kernel

/-- Two opposite circles whose arcs meet in the wrong order along a side are no multicurve,
though their numbers and directions agree. -/
theorem not_multicurve_misordered :
    ∀ γ : figureEight.NormalMulticurve,
      γ.arcs ≠ fun t a c => if (t, a, c) = (false, 0, 1) then [true, false]
        else if (t, a, c) = (true, 2, 0) then [false, true] else [] :=
  not_multicurve.2.2

/-- A multicurve is seen in its crossings: one that crosses no side is empty. -/
theorem arcs_eq_nil_of_no_crossing (γ : figureEight.NormalMulticurve)
    (h : ∀ t π, Perm.sign π = 1 → sideCrossings γ.arcs t π = []) (t : Bool) (a c : Fin 4) :
    γ.arcs t a c = [] := by
  by_cases hac : a = c
  · exact hac ▸ γ.arcs_self t a
  · obtain ⟨π, hπ, rfl, rfl⟩ : ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 0 = a ∧ π 2 = c := by
      revert hac a c
      decide +kernel
    exact (List.append_eq_nil_iff.1 (h t π hπ)).1

/-- No arcs cut off what is not a corner. -/
theorem arcs_diag (γ : figureEight.NormalMulticurve) (t : Bool) (a : Fin 4) :
    γ.arcs t a a = [] :=
  γ.arcs_self t a

/-- The arcs at a side are as many as the crossings there. -/
theorem length_crossingArcs {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M)
    (γ : T.NormalMulticurve) (t : T.Tet) (π : Perm (Fin 4)) :
    (γ.crossingArcs t π).length = (sideCrossings γ.arcs t π).length := by
  simp [NormalMulticurve.crossingArcs, sideCrossings]

/-- Glued sides are crossed equally often. -/
theorem length_crossingArcs_glue {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}
    (γ : T.NormalMulticurve) (f : T.Face) (π : Perm (Fin 4)) (hπ : Perm.sign π = 1)
    (hb : π 1 = (T.side (f, false)).2) :
    (γ.crossingArcs (T.side (f, true)).1 (T.perm f * π * Equiv.swap 2 3)).length =
      (γ.crossingArcs (T.side (f, false)).1 π).length := by
  rw [length_crossingArcs, length_crossingArcs, γ.glue f π hπ hb, List.length_map,
    List.length_reverse]

/-- The curves are embedded: across a side no two of them go from either end of it to the other,
that is, `s̄ = 0` or `t̄ = 0`. -/
theorem straight_or_straight {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}
    (γ : T.NormalMulticurve) (f : T.Face) (π : Perm (Fin 4)) (hπ : Perm.sign π = 1)
    (hb : π 1 = (T.side (f, false)).2) (i j i' j' : ℕ)
    (h : ((π 2, i), (T.perm f (π 3), j)) ∈ List.zip (γ.crossingArcs (T.side (f, false)).1 π)
      (γ.crossingArcs (T.side (f, true)).1 (T.perm f * π * Equiv.swap 2 3)).reverse) :
    ((π 3, i'), (T.perm f (π 2), j')) ∉ List.zip (γ.crossingArcs (T.side (f, false)).1 π)
      (γ.crossingArcs (T.side (f, true)).1 (T.perm f * π * Equiv.swap 2 3)).reverse := by
  intro h'
  have e0 : (T.perm f * π * Equiv.swap 2 3 : Perm (Fin 4)) 2 = T.perm f (π 3) := by
    simp [Perm.mul_apply]
  have e1 : (T.perm f * π * Equiv.swap 2 3 : Perm (Fin 4)) 3 = T.perm f (π 2) := by
    simp [Perm.mul_apply]
  simp only [NormalMulticurve.crossingArcs, e0, e1, List.reverse_append,
    List.reverse_reverse] at h h'
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem h
  obtain ⟨m, hm, hf⟩ := List.getElem_of_mem h'
  simp only [List.getElem_zip, Prod.mk.injEq, List.getElem_append, List.length_map,
    List.length_range, List.length_reverse] at he hf
  have h23 : π 2 ≠ π 3 := π.injective.ne (by decide)
  have g23 : T.perm f (π 2) ≠ T.perm f (π 3) := (T.perm f).injective.ne h23
  split_ifs at he hf <;>
    simp_all [List.getElem_reverse, Prod.ext_iff, eq_comm] <;> omega

/-- The gluings of the doubled tetrahedron reverse the orientations. -/
theorem isEmpty_multicurve_doubled : IsEmpty doubled.NormalMulticurve :=
  ⟨fun γ => absurd (γ.sign_perm (0 : Fin 4)) (by decide)⟩

/-- The arcs of the meridian are the steps of the loop of two steps, turning to the side given by
the signs of the steps. -/
theorem meridian_shortLoop : ∀ i : Fin 2,
    meridian.arcs (shortLoop.step i).1 ((shortLoop.step i).2 0) ((shortLoop.step i).2 1) =
      [decide (Equiv.Perm.sign (shortLoop.step i).2 = 1)] := by
  decide +kernel

/-- An anticlockwise arc at the corner `π 1`, for an even ordering `π`, crosses out of the
triangle on the side opposite to `π 3`, into it on the side opposite to `π 2`. -/
theorem sideCrossings_single :
    let arcs : Bool → Fin 4 → Fin 4 → List Bool :=
      fun t a c => if (t, a, c) = (false, 0, 1) then [true] else []
    sideCrossings (T := figureEight) arcs false (ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)) = [true] ∧
      sideCrossings (T := figureEight) arcs false (ofValues ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)) =
        [false] := by
  unfold sideCrossings
  decide +kernel

/-! ### Turning numbers -/

/-- The simplicial orientation of a numbered tetrahedron is opposite to that in which the shape
`z` of `(∞, 0, 1, z)` has positive imaginary part, used for the loops: so are the signs. -/
theorem turningNumber_meridian (t : Bool) (j : Fin 3) :
    meridian.turningNumber t j = -shortLoop.cornerCount t j := by
  rw [cornerCount_shortLoop]
  revert t j
  unfold NormalMulticurve.turningNumber NormalMulticurve.cornerTurning signedCount
  decide +kernel

theorem turningNumber_values :
    (∀ t j, meridianReverse.turningNumber t j = -meridian.turningNumber t j) ∧
      (∀ t j, oppositePair.turningNumber t j = 0) ∧
      (∀ t j, longitude.turningNumber t j = if t then ![2, 0, 2] j else ![-2, -2, 0] j) ∧
      (∀ t j, circleAndMeridian.turningNumber t j =
        (vertexCircle 1).turningNumber t j + meridian.turningNumber t j) := by
  unfold NormalMulticurve.turningNumber NormalMulticurve.cornerTurning signedCount
  decide +kernel

/-- The turning numbers of the circle at an end of an edge are its incidence numbers. -/
theorem turningNumber_vertexCircle (t : Bool) (j : Fin 3) :
    (vertexCircle 0).turningNumber t j =
        (figureEight.edgeCount (figureEight.edge false ⟨{0, 1}, rfl⟩) t j : ℤ) ∧
      (vertexCircle 1).turningNumber t j =
        (figureEight.edgeCount (figureEight.edge false ⟨{0, 2}, rfl⟩) t j : ℤ) := by
  rw [(edgeCount_figureEight t j).1, (edgeCount_figureEight t j).2]
  revert t j
  unfold NormalMulticurve.turningNumber NormalMulticurve.cornerTurning signedCount
  decide +kernel

/-- A circle at an end of an edge, with the vertex to its left, turns by the incidence number two
at the first quad of the first tetrahedron, and not by minus two. -/
theorem exists_turningNumber_circle : ∃ γ : figureEight.NormalMulticurve,
    γ.arcs = (fun t a c => if a ≠ c ∧ vertexNumber (t, a, c) = 0 then [true] else []) ∧
      γ.turningNumber false 0 = 2 := by
  refine ⟨vertexCircle 0, rfl, ?_⟩
  unfold NormalMulticurve.turningNumber NormalMulticurve.cornerTurning signedCount
  decide +kernel

/-! ### Classes -/

theorem periods_homology :
    periods (figureEight.sideFlux meridian.cornerTurning) = (1, 0) ∧
      periods (figureEight.sideFlux longitude.cornerTurning) = (0, 1) ∧
      periods (figureEight.sideFlux meridianReverse.cornerTurning) = (-1, 0) ∧
      periods (figureEight.sideFlux (vertexCircle 1).cornerTurning) = 0 ∧
      periods (figureEight.sideFlux oppositePair.cornerTurning) = 0 ∧
      periods (figureEight.sideFlux circleAndMeridian.cornerTurning) = (1, 0) := by
  unfold periods sideFlux NormalMulticurve.cornerTurning signedCount
  decide +kernel

theorem homologyClass_values :
    meridian.homologyClass ≠ 0 ∧ (vertexCircle 1).homologyClass = 0 ∧
      oppositePair.homologyClass = 0 ∧ emptyCurve.homologyClass = 0 ∧
      meridianReverse.homologyClass = -meridian.homologyClass ∧
      circleAndMeridian.homologyClass = meridian.homologyClass ∧
      ∀ n : ℤ, longitude.homologyClass ≠ n • meridian.homologyClass := by
  have zero : ∀ γ : figureEight.NormalMulticurve,
      periods (figureEight.sideFlux γ.cornerTurning) = 0 → γ.homologyClass = 0 := fun γ h =>
    (QuotientAddGroup.eq_zero_iff _).2
      ((mem_peripheralBoundaries_iff _ γ.sideFlux_mem_peripheralCycles).2 h)
  have same : ∀ (γ δ : figureEight.NormalMulticurve) (n : ℤ),
      γ.homologyClass = n • δ.homologyClass →
        periods (figureEight.sideFlux γ.cornerTurning) =
          n • periods (figureEight.sideFlux δ.cornerTurning) := by
    intro γ δ n h
    rw [NormalMulticurve.homologyClass, NormalMulticurve.homologyClass, ← QuotientAddGroup.mk_zsmul,
      QuotientAddGroup.eq] at h
    have h' := periods_eq_zero_of_mem _ h
    simp [periods, Prod.ext_iff] at h' ⊢
    constructor <;> linarith [h'.1, h'.2]
  have eqv : ∀ (γ δ : figureEight.NormalMulticurve) (n : ℤ),
      periods (figureEight.sideFlux γ.cornerTurning) =
          n • periods (figureEight.sideFlux δ.cornerTurning) →
        γ.homologyClass = n • δ.homologyClass := by
    intro γ δ n h
    rw [NormalMulticurve.homologyClass, NormalMulticurve.homologyClass, ← QuotientAddGroup.mk_zsmul,
      QuotientAddGroup.eq]
    refine (mem_peripheralBoundaries_iff _ (AddSubgroup.add_mem _ (AddSubgroup.neg_mem _
      γ.sideFlux_mem_peripheralCycles) (AddSubgroup.zsmul_mem _
        δ.sideFlux_mem_peripheralCycles n))).2 ?_
    simp [periods, Prod.ext_iff] at h ⊢
    constructor <;> linarith [h.1, h.2]
  obtain ⟨m, l, r, v, o, cm⟩ := periods_homology
  refine ⟨fun h => ?_, zero _ v, zero _ o, zero _ ?_, ?_, ?_, fun n h => ?_⟩
  · have := same meridian (vertexCircle 1) 0 (by rw [h, zero_zsmul])
    rw [m, zero_zsmul] at this
    exact absurd this (by decide)
  · unfold periods sideFlux NormalMulticurve.cornerTurning signedCount
    decide +kernel
  · rw [eqv meridianReverse meridian (-1) (by rw [r, m]; decide), neg_one_zsmul]
  · rw [eqv circleAndMeridian meridian 1 (by rw [cm, m]; decide), one_zsmul]
  · have := same _ _ _ h
    rw [l, m] at this
    simp [Prod.ext_iff] at this

/-- The sign of the class: every cycle in the class of the meridian has periods `(1, 0)`, in that
of the reversed meridian `(-1, 0)` and in that of the longitude `(0, 1)`. -/
theorem periods_of_mk_eq_homologyClass (φ : figureEight.peripheralCycles) :
    ((φ : figureEight.PeripheralHomology) = meridian.homologyClass → periods φ.1 = (1, 0)) ∧
      ((φ : figureEight.PeripheralHomology) = meridianReverse.homologyClass →
        periods φ.1 = (-1, 0)) ∧
      ((φ : figureEight.PeripheralHomology) = longitude.homologyClass → periods φ.1 = (0, 1)) := by
  have key : ∀ γ : figureEight.NormalMulticurve,
      (φ : figureEight.PeripheralHomology) = γ.homologyClass →
        periods φ.1 = periods (figureEight.sideFlux γ.cornerTurning) := fun γ h => by
    rw [NormalMulticurve.homologyClass, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
    have h' := periods_eq_zero_of_mem _ h
    simp [periods, Prod.ext_iff] at h' ⊢
    constructor <;> linarith [h'.1, h'.2]
  obtain ⟨m, l, r, -⟩ := periods_homology
  exact ⟨fun h => (key _ h).trans m, fun h => (key _ h).trans r, fun h => (key _ h).trans l⟩

/-- For any curve with the arcs of the meridian the periods of its class are `(1, 0)`, not
`(-1, 0)`. -/
theorem periods_class_meridian (γ : figureEight.NormalMulticurve)
    (hγ : γ.arcs = fun t a c => if (t, a, c) = (false, 0, 1) then [true]
      else if (t, a, c) = (true, 2, 0) then [false] else [])
    (φ : figureEight.peripheralCycles)
    (h : (φ : figureEight.PeripheralHomology) = γ.homologyClass) : periods φ.1 = (1, 0) := by
  obtain rfl : γ = meridian := by cases γ; cases hγ; rfl
  exact (periods_of_mk_eq_homologyClass φ).1 h

/-- The class is represented by the crossings: at each side those out of the triangle, less those
into it, counted in the list of crossings with that side. -/
theorem homologyClass_eq_crossings {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}
    (γ : T.NormalMulticurve) (φ : T.peripheralCycles)
    (hφ : ∀ t π, Perm.sign π = 1 →
      φ.1 t (π 0) (π 1) = signedCount (sideCrossings γ.arcs t π)) :
    γ.homologyClass = (φ : T.PeripheralHomology) := by
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun t => funext fun a => funext fun b =>
    ?_))
  show T.sideFlux γ.cornerTurning t a b = φ.1 t a b
  rcases eq_or_ne a b with rfl | hab
  · exact (γ.sideFlux_mem_peripheralCycles.1 t a).trans (φ.2.1 t a).symm
  · obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
    rw [hφ t π hπ, sideFlux_eq _ _ _ hπ, sideCrossings, signedCount_append,
      signedCount_reverse_not]
    exact sub_eq_add_neg _ _

/-- Parallel curves add: for any two parallel meridians in one direction the periods of the class
are `(2, 0)`. -/
theorem periods_class_doubleMeridian (γ : figureEight.NormalMulticurve)
    (hγ : γ.arcs = fun t a c => if (t, a, c) = (false, 0, 1) then [true, true]
      else if (t, a, c) = (true, 2, 0) then [false, false] else [])
    (φ : figureEight.peripheralCycles)
    (h : (φ : figureEight.PeripheralHomology) = γ.homologyClass) : periods φ.1 = (2, 0) := by
  obtain rfl : γ = doubleMeridian := by cases γ; cases hγ; rfl
  rw [NormalMulticurve.homologyClass, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  have h' := periods_eq_zero_of_mem _ h
  have d : periods (figureEight.sideFlux doubleMeridian.cornerTurning) = (2, 0) := by
    unfold periods sideFlux NormalMulticurve.cornerTurning signedCount
    decide +kernel
  simp [periods, Prod.ext_iff] at h' d ⊢
  constructor <;> linarith [h'.1, h'.2, d.1, d.2]

/-- For any curve with the arcs of the longitude the periods of its class are `(0, 1)`. -/
theorem periods_class_longitude (γ : figureEight.NormalMulticurve)
    (hγ : γ.arcs = fun t a c =>
      if c = (if t then ![1, 0, 1, 0] a else ![2, 0, 0, 2] a) then [t] else [])
    (φ : figureEight.peripheralCycles)
    (h : (φ : figureEight.PeripheralHomology) = γ.homologyClass) : periods φ.1 = (0, 1) := by
  obtain rfl : γ = longitude := by cases γ; cases hγ; rfl
  exact (periods_of_mk_eq_homologyClass φ).2.2 h

/-- Where a meridian crosses: out of the first triangle through one side and back into it through
the other, and through no further side there. -/
theorem signedCount_sideCrossings_meridian :
    (signedCount (sideCrossings (T := figureEight) meridian.arcs false
        (ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide))),
      signedCount (sideCrossings (T := figureEight) meridian.arcs false
        (ofValues ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide))),
      signedCount (sideCrossings (T := figureEight) meridian.arcs false
        (ofValues ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)))) = ((1 : ℤ), -1, 0) := by
  unfold sideCrossings signedCount
  decide +kernel

/-! ### Components and essentiality -/

/-- The components of the pair are the two parallel meridians. -/
theorem sameComponent_oppositePair :
    oppositePair.SameComponent (false, 0, 1, 0) (true, 2, 0, 1) ∧
      ¬oppositePair.SameComponent (false, 0, 1, 0) (true, 2, 0, 0) := by
  have h := fun {t a c i} (hi : i < (oppositePair.arcs t a c).length) {t' a' c' i'}
      (hi' : i' < (oppositePair.arcs t' a' c').length) =>
    oppositePair.sameComponent_iff_label (fun x => if x.1 then decide (x.2.2.2 = 0)
      else decide (x.2.2.2 = 1)) (by unfold NormalMulticurve.crossingArcs; decide +kernel)
      (fun b => (false, 0, 1, if b then 1 else 0)) (fun x => if x.1 then 1 else 0)
      (by unfold NormalMulticurve.ArcLink NormalMulticurve.crossingArcs; decide +kernel) hi hi'
  exact ⟨(h (by decide) (by decide)).2 rfl,
    fun e => absurd ((h (by decide) (by decide)).1 e) (by decide)⟩

theorem isEssential_meridian : meridian.IsEssential := by
  intro t a c i hi hm
  rw [meridian.componentTurning_eq (fun _ => (0 : Fin 1))
    (fun {_ _ _ _} hi {_ _ _ _} hi' => meridian.sameComponent_iff_label (fun _ => (0 : Fin 1))
      (by unfold NormalMulticurve.crossingArcs; decide +kernel) (fun _ => (false, 0, 1, 0))
      (fun x => if x.1 then 1 else 0)
      (by unfold NormalMulticurve.ArcLink NormalMulticurve.crossingArcs; decide +kernel) hi hi')
    hi] at hm
  have key : ∀ k, periods (figureEight.sideFlux (meridian.labelWeight (fun _ => (0 : Fin 1)) k)) ≠ 0 := by
    unfold periods sideFlux
    decide +kernel
  exact key _ (periods_eq_zero_of_mem _ hm)

theorem isEssential_longitude : longitude.IsEssential := by
  intro t a c i hi hm
  rw [longitude.componentTurning_eq (fun _ => (0 : Fin 1))
    (fun {_ _ _ _} hi {_ _ _ _} hi' => longitude.sameComponent_iff_label (fun _ => (0 : Fin 1))
      (by unfold NormalMulticurve.crossingArcs; decide +kernel) (fun _ => (false, 0, 2, 0))
      (fun x => if x.1 then ![3, 1, 1, 3] x.2.1 else ![0, 2, 4, 2] x.2.1)
      (by unfold NormalMulticurve.ArcLink NormalMulticurve.crossingArcs; decide +kernel) hi hi')
    hi] at hm
  have key : ∀ k, periods (figureEight.sideFlux (longitude.labelWeight (fun _ => (0 : Fin 1)) k)) ≠ 0 := by
    unfold periods sideFlux
    decide +kernel
  exact key _ (periods_eq_zero_of_mem _ hm)

/-- Class zero does not make a multicurve inessential. -/
theorem isEssential_oppositePair : oppositePair.IsEssential := by
  intro t a c i hi hm
  rw [oppositePair.componentTurning_eq (fun x => if x.1 then decide (x.2.2.2 = 0)
      else decide (x.2.2.2 = 1))
    (fun {_ _ _ _} hi {_ _ _ _} hi' => oppositePair.sameComponent_iff_label (fun x => if x.1 then
        decide (x.2.2.2 = 0) else decide (x.2.2.2 = 1))
      (by unfold NormalMulticurve.crossingArcs; decide +kernel)
      (fun b => (false, 0, 1, if b then 1 else 0)) (fun x => if x.1 then 1 else 0)
      (by unfold NormalMulticurve.ArcLink NormalMulticurve.crossingArcs; decide +kernel) hi hi')
    hi] at hm
  have key : ∀ k, periods (figureEight.sideFlux (oppositePair.labelWeight (fun x =>
      if x.1 then decide (x.2.2.2 = 0) else decide (x.2.2.2 = 1)) k)) ≠ 0 := by
    unfold periods sideFlux
    decide +kernel
  exact key _ (periods_eq_zero_of_mem _ hm)

/-- A multicurve without arcs is essential. -/
theorem isEssential_of_forall_nil {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M)
    (γ : T.NormalMulticurve) (h : ∀ t a c, γ.arcs t a c = []) : γ.IsEssential :=
  fun t a c i hi => absurd hi (by simp [h])

theorem isEssential_emptyCurve : emptyCurve.IsEssential :=
  isEssential_of_forall_nil _ _ fun _ _ _ => rfl

/-- The class of a multicurve is that of its flux, outwards positive. -/
theorem exists_homologyClass_meridian : ∃ γ : figureEight.NormalMulticurve,
    (∀ t a c, signedCount (γ.arcs t a c) = meridianWeight t a c) ∧
      γ.homologyClass = QuotientAddGroup.mk ⟨_, meridianFlux_mem.1⟩ := by
  have hw : ∀ t a c, signedCount (meridian.arcs t a c) = meridianWeight t a c := by
    unfold signedCount
    decide +kernel
  refine ⟨meridian, hw, congrArg QuotientAddGroup.mk (Subtype.ext ?_)⟩
  exact congrArg figureEight.sideFlux
    (funext fun t => funext fun a => funext fun c => hw t a c)

/-- An essential multicurve that is not empty can have class zero. -/
theorem exists_isEssential_class_zero : ∃ γ : figureEight.NormalMulticurve,
    γ.IsEssential ∧ γ.homologyClass = 0 ∧ ∃ t a c, γ.arcs t a c ≠ [] :=
  ⟨oppositePair, isEssential_oppositePair, homologyClass_values.2.2.1, false, 0, 1, by decide⟩

theorem not_isEssential_vertexCircle : ¬(vertexCircle 0).IsEssential := fun h => by
  have hm := h false 0 1 0 (by decide)
  rw [(vertexCircle 0).componentTurning_eq (fun _ => (0 : Fin 1))
    (fun {_ _ _ _} hi {_ _ _ _} hi' => (vertexCircle 0).sameComponent_iff_label (fun _ => (0 : Fin 1))
      (by unfold NormalMulticurve.crossingArcs; decide +kernel) (fun _ => (false, 0, 1, 0))
      (fun x => if x.1 then (if x.2.1 = 0 then 3 else 1) else if x.2.1 = 0 then 0 else 2)
      (by unfold NormalMulticurve.ArcLink NormalMulticurve.crossingArcs; decide +kernel) hi hi')
    (by decide)] at hm
  refine hm ⟨fun v => if figureEightVertexEquiv v = 0 then 1 else 0, ?_⟩
  funext t a b
  show figureEight.sideFlux _ t a b = _
  rw [sideFlux_vertexWeight (fun k => if k = 0 then 1 else 0) t a b]
  revert t a b
  unfold sideFlux
  decide +kernel

/-- The class is not zero, the circle is. -/
theorem not_isEssential_circleAndMeridian : ¬circleAndMeridian.IsEssential := fun h => by
  have hm := h false 0 2 0 (by decide)
  rw [circleAndMeridian.componentTurning_eq (fun x => decide ((x.1, x.2.1, x.2.2.1) = (false, 0, 1) ∨
      ((x.1, x.2.1, x.2.2.1) = (true, 2, 0) ∧ x.2.2.2 = 1)))
    (fun {_ _ _ _} hi {_ _ _ _} hi' => circleAndMeridian.sameComponent_iff_label (fun x =>
        decide ((x.1, x.2.1, x.2.2.1) = (false, 0, 1) ∨
          ((x.1, x.2.1, x.2.2.1) = (true, 2, 0) ∧ x.2.2.2 = 1)))
      (by unfold NormalMulticurve.crossingArcs; decide +kernel)
      (fun b => (false, 0, if b then 1 else 2, 0))
      (fun x => if x.1 then (if x.2.1 = 2 then 1 else if x.2.2.1 = 3 then 1 else 3)
        else if x.2.2.1 = 1 ∨ (x.2.1 = 0 ∧ x.2.2.1 = 2) then 0 else 2)
      (by unfold NormalMulticurve.ArcLink NormalMulticurve.crossingArcs; decide +kernel) hi hi')
    (by decide)] at hm
  refine hm ⟨fun v => if figureEightVertexEquiv v = 1 then 1 else 0, ?_⟩
  funext t a b
  show figureEight.sideFlux _ t a b = _
  rw [sideFlux_vertexWeight (fun k => if k = 1 then 1 else 0) t a b]
  revert t a b
  unfold sideFlux
  decide +kernel

/-! ### The cusp of a multicurve -/

theorem liesOn_doubleCircle :
    doubleCircle.LiesOn (orientedDouble.cuspAt false 0) ∧
      ¬doubleCircle.LiesOn (orientedDouble.cuspAt false 1) := by
  refine ⟨fun t a c h => doubleCuspEquiv.injective ?_, fun h => ?_⟩
  · show doubleCusp (t, a) = 0
    revert t a c
    decide +kernel
  · have := congrArg doubleCuspEquiv (h false 0 1 (by decide))
    revert this
    decide +kernel

/-- The coned gluing has no boundary, so it has only the empty multicurve. -/
theorem subsingleton_multicurve_conedFigureEight : Subsingleton conedFigureEight.NormalMulticurve :=
  ⟨fun γ δ => by
    have h : γ.arcs = δ.arcs := funext fun t => funext fun a => funext fun c => by
      rw [γ.arcs_ideal t a c fun h => h, δ.arcs_ideal t a c fun h => h]
    cases γ; cases δ; cases h; rfl⟩

/-- The coned gluing has no boundary, so nothing runs on the link of its vertex. -/
theorem arcs_conedFigureEight (γ : conedFigureEight.NormalMulticurve) (t : Bool) (a c : Fin 4) :
    γ.arcs t a c = [] :=
  γ.arcs_ideal t a c fun h => h

end TuraevViro.GluedTetrahedra.NormalMulticurveSanity

end
