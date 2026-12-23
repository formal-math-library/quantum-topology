import Canon.Lemmas.Export.Surgery.HoleCircles
import Canon.Lemmas.FurtherTheory.CutSystem.PlanarComplement
import Canon.Lemmas.FurtherTheory.GenusThreeSquare
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.FurtherNotions.CutSystemExamples
import Canon.Lemmas.Surface.EvenParity
import Canon.Lemmas.Surface.GenusTwoFifthCurve
import Canon.Lemmas.Surface.GenusThreeSeams
import Canon.Lemmas.Surface.GenusTwoHolePush
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.TorusDisjointCurves
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Surface.PlanarPieces
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Topology.CircleMissesPoint
import Canon.Lemmas.Topology.Separating
import Canon.Surface.CutSystem
import Canon.Surface.CutSystem.MinimalGraph
import Canon.Surface.CutSystem.MinimalGraph.Sanity
import Canon.Surface.ESurfaceCutSystem.Sanity

/-!
# Tests for cut systems

* On the torus the circles of slopes `0`, `1`, `∞` are cut systems and form a triangle; the slopes
  `0` and `2` differ by no simple move.
* On the standard surface of genus two the left and right handles give a square, and the chain
  left section, left hole, middle section, right hole closes with a fifth curve to a pentagon.
* The number of curves is the genus: the torus has cut systems of one curve and of no other
  number, and their curves are essential, with complement a sphere with two holes.
* Two sections of genus two that cross once are not in one cut system, nor is a small circle of
  the torus, which bounds a disc; the plane has no cut systems, whatever the number of curves;
  the sphere has exactly one, without curves.
* The three sections of genus two cut it into two pieces; this is no cut system, and each of the
  three may be left out, the remaining pair being one in each case.
* In genus three two handles give a square, all four systems sharing the curve of the other.
* Two circles of genus three that separate together, though neither does alone, are not in one
  cut system.
* Systems that differ in two disjoint curves, as meridian systems of a handlebody do, differ by no
  simple move and begin no triangle.
* Against all cut systems of an e-surface: no curve of a cut system can be left out, so one that
  cuts into genus zero is a minimal one; every cut system of the torus is one, and so, in every
  genus, is the system of the circles round the holes of the standard surface.
* On closed surfaces of every genus the cut systems are the minimal ones of an e-surface, whose
  cut systems in general are the finite families of disjoint curves that contain one.
* Three systems that differ by simple moves form a triangle; triangles, squares and pentagons may be
  turned, and homeomorphisms keep simple moves.
-/

namespace Surface.CutSystemSanity

open Topology Set Function

noncomputable section

/-! ### General facts -/

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : ℕ}

/-- Degenerate case. A sphere has exactly one cut system, without curves, and it is isolated. -/
theorem unique_zero (hX : IsOfType X 0 0 0) :
    (∃! _s : CutSystem X 0, True) ∧
      ∀ s t : CutSystem X 0, ¬ s.IsSimpleMove t := by
  have := hX.connectedSpace
  refine ⟨⟨⟨∅, hX, ncard_empty _, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    by simpa using isConnected_univ, by simp [range_eq_empty]⟩, trivial, fun s _ => ?_⟩, ?_⟩
  · exact CutSystem.ext ((ncard_eq_zero s.finite_curves).1 s.ncard_curves)
  · rintro s t ⟨A, a, b, -, -, -, hs, -⟩
    have := (ncard_eq_zero s.finite_curves).1 s.ncard_curves
    rw [hs] at this
    exact (insert_nonempty a A).ne_empty this

/-- Property. Two different classes of one cut system have intersection number zero. -/
theorem intersection_eq_zero (s : CutSystem X g) {a b : CurveClass X} (ha : a ∈ s.curves)
    (hb : b ∈ s.curves) (hab : a ≠ b) : a.intersection b = 0 := by
  obtain ⟨c, hc, hd, -, hs⟩ := s.exists_curves
  rw [hs] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact geometricIntersection_eq_zero_of_disjoint_self (hd fun h => hab (by subst h; rfl))

/-- Property. Some representative of each class of a cut system of one curve has connected
complement. -/
theorem exists_isConnected_compl (s : CutSystem X 1) {a : CurveClass X} (ha : a ∈ s.curves) :
    ∃ C hC, CurveClass.mk C hC = a ∧ IsConnected Cᶜ := by
  obtain ⟨c, hc, -, hconn, hs⟩ := s.exists_curves
  rw [hs] at ha
  obtain ⟨i, rfl⟩ := ha
  refine ⟨c i, hc i, rfl, ?_⟩
  rwa [show (⋃ j, c j) = c i by
    ext x
    simp [Fin.exists_fin_one, Subsingleton.elim i 0]] at hconn

/-- Non-example. The plane is no closed surface, so it has no cut systems, not even one without
curves, although its complement of the empty family is connected. -/
theorem isEmpty_complex (g : ℕ) : IsEmpty (CutSystem ℂ g) := ⟨fun s =>
  have := s.isOfType.compactSpace
  not_compactSpace_iff.2 inferInstance this⟩

/-- Property. A homeomorphism carries simple moves to simple moves. -/
theorem isSimpleMove_map (h : X ≃ₜ Y) {s t : CutSystem X g} (hm : s.IsSimpleMove t) :
    (s.map h).IsSimpleMove (t.map h) := by
  obtain ⟨A, a, b, ha, hb, hab, hs, ht, h1⟩ := hm
  have hi := CurveClass.map_injective h
  refine ⟨CurveClass.map h '' A, CurveClass.map h a, CurveClass.map h b,
    fun hx => ha (hi.mem_set_image.1 hx), fun hx => hb (hi.mem_set_image.1 hx), hi.ne hab,
    ?_, ?_, ?_⟩
  · simp [CutSystem.map, hs, image_insert_eq]
  · simp [CutSystem.map, ht, image_insert_eq]
  · obtain ⟨C, hC, rfl⟩ := a.exists_mk
    obtain ⟨D, hD, rfl⟩ := b.exists_mk
    simpa [geometricIntersection_image] using h1

/-- Property. No cut system is properly contained in another: no curve can be removed. -/
theorem eq_of_curves_subset {s t : CutSystem X g} (h : s.curves ⊆ t.curves) : s = t :=
  CutSystem.ext
    (eq_of_subset_of_ncard_le h (by rw [s.ncard_curves, t.ncard_curves]) t.finite_curves)

/-- Property. The new curve of a simple move crosses the old one once and misses the common
curves. -/
theorem isSimpleMove_intersection {s t : CutSystem X g} (h : s.IsSimpleMove t) :
    ∃ a ∈ s.curves, ∃ b ∈ t.curves, a.intersection b = 1 ∧
      ∀ c ∈ s.curves, c ≠ a → c.intersection b = 0 := by
  obtain ⟨A, a, b, -, hb, -, hs, ht, h1⟩ := h
  refine ⟨a, hs ▸ mem_insert a A, b, ht ▸ mem_insert b A, h1, fun c hc hca => ?_⟩
  have hcA : c ∈ A := ((hs ▸ hc : c ∈ insert a A)).resolve_left hca
  exact intersection_eq_zero t (ht ▸ mem_insert_of_mem b hcA) (ht ▸ mem_insert b A)
    fun e => hb (e ▸ hcA)

/-- Property. Turning a pentagon by one step gives a pentagon. -/
theorem isPentagon_rotate {s : Fin 5 → CutSystem X g} (h : CutSystem.IsPentagon s) :
    CutSystem.IsPentagon fun i => s (i + 1) := by
  obtain ⟨A, x, hA, h0, h1, h2, h3, h4, hadj, hskip⟩ := h
  refine ⟨A, fun j => x (j + 3), hA, ?_, ?_, ?_, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · exact h1.trans (insert_comm _ _ _)
  · exact h2.trans (insert_comm _ _ _)
  · exact h3.trans (insert_comm _ _ _)
  · exact h4.trans (insert_comm _ _ _)
  · exact h0
  · simpa only [add_right_comm] using hadj (j + 3)
  · simpa only [add_right_comm] using hskip (j + 3)

/-- The intersection number of two classes does not depend on their order. -/
theorem intersection_comm (a b : CurveClass X) : a.intersection b = b.intersection a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  obtain ⟨D, hD, rfl⟩ := b.exists_mk
  simp [geometricIntersection_comm]

/-- Two different systems `⟨A, a⟩`, `⟨A, b⟩` of `g` curves with `i(a, b) = 1` are adjacent. -/
theorem adj_of_insert {s t : CutSystem X g} {A : Set (CurveClass X)} {a b : CurveClass X}
    (hA : A.ncard < g) (hs : s.curves = insert a A) (ht : t.curves = insert b A)
    (h1 : a.intersection b = 1) (hne : s ≠ t) : s.IsSimpleMove t := by
  have notMem : ∀ (u : CutSystem X g) (c : CurveClass X), u.curves = insert c A → c ∉ A :=
    fun u c hu hc => by
      have h := u.ncard_curves
      rw [hu, insert_eq_of_mem hc] at h
      omega
  exact ⟨A, a, b, notMem s a hs, notMem t b ht,
    fun e => hne (CutSystem.ext (by rw [hs, ht, e])), hs, ht, h1⟩

theorem ncard_insert_lt {s : CutSystem X g} {A : Set (CurveClass X)} {a c : CurveClass X}
    (hA : A.ncard + 2 = g) (hs : s.curves = insert a (insert c A)) : (insert c A).ncard < g := by
  have hf : A.Finite := s.finite_curves.subset fun x hx => hs ▸ Or.inr (Or.inr hx)
  have h := ncard_insert_le c A
  omega

/-- Property. A triangle may be turned and reversed. -/
theorem isTriangle_symm {s t u : CutSystem X g} (h : CutSystem.IsTriangle s t u) :
    CutSystem.IsTriangle t u s ∧ CutSystem.IsTriangle u t s := by
  obtain ⟨A, x, y, z, hA, hs, ht, hu, hxy, hyz, hzx⟩ := h
  exact ⟨⟨A, y, z, x, hA, ht, hu, hs, hyz, hzx, hxy⟩, A, z, y, x, hA, hu, ht, hs,
    (intersection_comm z y).trans hyz, (intersection_comm y x).trans hxy,
    (intersection_comm x z).trans hzx⟩

/-- Property. The sides of a triangle that join different systems are edges. -/
theorem isTriangle_adj {s t u : CutSystem X g} (h : CutSystem.IsTriangle s t u) (hne : s ≠ t) :
    s.IsSimpleMove t := by
  obtain ⟨A, x, y, z, hA, hs, ht, -, hxy, -⟩ := h
  exact adj_of_insert (by omega) hs ht hxy hne

/-- Property. A square may be turned, and its sides that join different systems are edges. -/
theorem isSquare_adj {s t u v : CutSystem X g} (h : CutSystem.IsSquare s t u v) :
    CutSystem.IsSquare t u v s ∧ (s ≠ t → s.IsSimpleMove t) := by
  obtain ⟨A, x, x', y, y', hA, hs, ht, hu, hv, hx, hy, hxy, hxy', hx'y, hx'y'⟩ := h
  refine ⟨⟨A, y, y', x', x, hA, ht.trans (insert_comm _ _ _), hu.trans (insert_comm _ _ _),
    hv.trans (insert_comm _ _ _), hs.trans (insert_comm _ _ _), hy,
    (intersection_comm x' x).trans hx, (intersection_comm y x').trans hx'y,
    (intersection_comm y x).trans hxy, (intersection_comm y' x').trans hx'y',
    (intersection_comm y' x).trans hxy'⟩, fun hne => ?_⟩
  exact adj_of_insert (ncard_insert_lt hA hs) hs ht hx hne

/-- Property. Consecutive vertices of a pentagon, where different, are adjacent. -/
theorem isPentagon_adj {s : Fin 5 → CutSystem X g} (h : CutSystem.IsPentagon s) (i : Fin 5)
    (hne : s i ≠ s (i + 1)) : (s i).IsSimpleMove (s (i + 1)) := by
  obtain ⟨A, x, hA, h0, h1, h2, h3, h4, hadj, -⟩ := h
  fin_cases i
  · exact adj_of_insert (ncard_insert_lt hA (h0.trans (insert_comm _ _ _)))
      (h0.trans (insert_comm _ _ _)) (h1.trans (insert_comm _ _ _)) (hadj 2) hne
  · exact adj_of_insert (ncard_insert_lt hA h1) h1 h2 (hadj 0) hne
  · exact adj_of_insert (ncard_insert_lt hA (h2.trans (insert_comm _ _ _)))
      (h2.trans (insert_comm _ _ _)) (h3.trans (insert_comm _ _ _)) (hadj 3) hne
  · exact adj_of_insert (ncard_insert_lt hA h3) h3 h4 (hadj 1) hne
  · exact adj_of_insert (ncard_insert_lt hA (h4.trans (insert_comm _ _ _)))
      (h4.trans (insert_comm _ _ _)) h0 (hadj 4) hne

end General

/-! ### The torus -/

section Torus

/-- The class of the longitude. -/
def longClass : CurveClass (Circle × Circle) := CurveClass.mk _ isSimpleClosedCurve_longitude

theorem intersection_slope_long (n : ℤ) : (slopeClass n).intersection longClass = 1 := by
  rw [slopeClass, longClass, CurveClass.intersection_mk, slopeCircle, longitude,
    geometricIntersection_torus_slope isCoprime_one_left isCoprime_one_right]
  simp

theorem intersection_long_slope (n : ℤ) : longClass.intersection (slopeClass n) = 1 := by
  rw [slopeClass, longClass, CurveClass.intersection_mk, geometricIntersection_comm]
  exact intersection_slope_long n

theorem longClass_ne_slopeClass (n : ℤ) : slopeClass n ≠ longClass := by
  intro h
  have h1 := intersection_slope_long n
  rw [← h, intersection_slope_slope] at h1
  simp at h1

/-- Example. The circles of slope `0` and of infinite slope are cut systems that differ by a
simple move. -/
theorem torus_isSimpleMove : (slopeSystem 0).IsSimpleMove longSystem :=
  ⟨∅, slopeClass 0, longClass, notMem_empty _, notMem_empty _, longClass_ne_slopeClass 0,
    (LawfulSingleton.insert_empty_eq _).symm, (LawfulSingleton.insert_empty_eq _).symm,
    intersection_slope_long 0⟩

/-- Non-example. The slopes `0` and `2` cross twice and differ by no simple move. -/
theorem torus_not_isSimpleMove :
    slopeSystem 0 ≠ slopeSystem 2 ∧ ¬ (slopeSystem 0).IsSimpleMove (slopeSystem 2) := by
  constructor
  · intro h
    have he : slopeClass 0 = slopeClass 2 := singleton_eq_singleton_iff.1 (congrArg
      CutSystem.curves h)
    have h2 := intersection_slope_slope 0 2
    rw [← he, intersection_slope_slope] at h2
    simp at h2
  · rintro ⟨A, a, b, -, -, -, hs, ht, h1⟩
    obtain rfl : a = slopeClass 0 := (hs ▸ mem_insert a A : a ∈ (slopeSystem 0).curves)
    obtain rfl : b = slopeClass 2 := (ht ▸ mem_insert b A : b ∈ (slopeSystem 2).curves)
    rw [intersection_slope_slope] at h1
    simp at h1

/-- Example. The slopes `0`, `∞` and `1` form a triangle, with no common curve. -/
theorem torus_isTriangle :
    CutSystem.IsTriangle (slopeSystem 0) longSystem (slopeSystem 1) :=
  ⟨∅, slopeClass 0, longClass, slopeClass 1, by simp,
    (LawfulSingleton.insert_empty_eq _).symm, (LawfulSingleton.insert_empty_eq _).symm,
    (LawfulSingleton.insert_empty_eq _).symm, intersection_slope_long 0,
    intersection_long_slope 1, by rw [intersection_slope_slope]; rfl⟩

/-- Property, the source's law on the torus. The curves of a cut system of the torus are
essential, and the complement of each is a sphere with two holes, without boundary. -/
theorem torus_curve_spec {g : ℕ} (s : CutSystem (Circle × Circle) g)
    {a : CurveClass (Circle × Circle)} (ha : a ∈ s.curves) :
    ∃ C hC, CurveClass.mk C hC = a ∧ ¬ IsContractibleCurve C ∧ IsOfType ↥Cᶜ 0 0 2 := by
  obtain ⟨c, hc, -, hconn, hs⟩ := s.exists_curves
  rw [hs] at ha
  obtain ⟨i, rfl⟩ := ha
  have h := not_boundsDisk_torus_of_isConnected_compl_iUnion hc hconn i
  exact ⟨c i, hc i, rfl, fun h' => h (boundsDisk_torus_iff.2 h'), (hc i).isOfType_compl_torus h⟩

/-- Characterisation on the torus. A curve gives a cut system exactly when cutting along it
leaves a sphere with two holes, the torus itself being of genus one. -/
theorem torus_exists_iff {C : Set (Circle × Circle)} (hC : IsSimpleClosedCurve C) :
    (∃ s : CutSystem (Circle × Circle) 1, s.curves = {CurveClass.mk C hC}) ↔
      IsOfType ↥Cᶜ 0 0 2 := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨D, hD, hDC, hconn⟩ := exists_isConnected_compl s (a := CurveClass.mk C hC) (by simp [hs])
    obtain ⟨k, -, -, -, hk⟩ := CurveClass.mk_eq_mk_iff.1 hDC
    refine hC.isOfType_compl_torus (not_boundsDisk_torus_of_isConnected_compl_iUnion
      (c := fun _ : Unit => C) (fun _ => hC) ?_ ())
    rw [iUnion_const, ← hk, ← (k 1).image_compl]
    exact hconn.image _ (k 1).continuous.continuousOn
  · intro h
    have : ConnectedSpace ↥Cᶜ := h.connectedSpace
    exact ⟨single isOfType_torus C hC (isConnected_iff_connectedSpace.2 this), rfl⟩

/-- Property. The number of curves is the genus: the torus has cut systems of one curve and of no
other number. -/
theorem torus_nonempty_iff {g : ℕ} : Nonempty (CutSystem (Circle × Circle) g) ↔ g = 1 :=
  ⟨fun ⟨s⟩ => s.isOfType.genus_unique isOfType_torus, fun h => h ▸ ⟨slopeSystem 0⟩⟩

/-- Non-example. The slopes `0`, `∞`, `2` form no triangle. -/
theorem torus_not_isTriangle :
    ¬ CutSystem.IsTriangle (slopeSystem 0) longSystem (slopeSystem 2) := by
  rintro ⟨A, x, y, z, -, hs, -, hu, -, -, hzx⟩
  obtain rfl : x = slopeClass 0 := (hs ▸ mem_insert x A : x ∈ (slopeSystem 0).curves)
  obtain rfl : z = slopeClass 2 := (hu ▸ mem_insert z A : z ∈ (slopeSystem 2).curves)
  rw [intersection_slope_slope] at hzx
  simp at hzx

/-- Non-example. A small circle, which bounds a disc, is in no cut system of the torus. -/
theorem smallCircle_not_mem (s : CutSystem (Circle × Circle) 1) :
    CurveClass.mk _ EssentialCurve.isSimpleClosedCurve_smallCircle ∉ s.curves := by
  intro h
  obtain ⟨C, hC, hCa, hconn⟩ := exists_isConnected_compl s h
  obtain ⟨k, -, -, -, hk⟩ := CurveClass.mk_eq_mk_iff.1 hCa
  refine EssentialCurve.isSimpleClosedCurve_smallCircle.boundsDisk_torus_iff_not_isConnected_compl.1
    (boundsDisk_torus_iff.2 EssentialCurve.isContractibleCurve_smallCircle) ?_
  rw [← hk, ← (k 1).image_compl]
  exact hconn.image _ (k 1).continuous.continuousOn

end Torus

/-! ### The surface of genus two -/

section GenusTwo

open GenusTwo

/-- Example. In genus two the moves in the two handles commute and form a square. -/
theorem genusTwo_isSquare : CutSystem.IsSquare sysLR sysHR sysHH sysLH :=
  ⟨∅, leftClass, holeClass 0, rightClass, holeClass 1, by simp, insert_insert_empty _ _,
    insert_insert_empty _ _, insert_insert_empty _ _, insert_insert_empty _ _, left_hole,
    right_hole, left_right_zero, left_hole_zero, hole_right_zero, hole_hole_zero⟩

theorem hole_left : (holeClass 0).intersection leftClass = 1 := by
  rw [leftClass, holeClass, CurveClass.intersection_mk]
  exact geometricIntersection_holeLoop_axisSection

theorem hole_right' : (holeClass 1).intersection rightClass = 1 := by
  rw [rightClass, holeClass, CurveClass.intersection_mk]
  exact geometricIntersection_hole_right

/-- Non-example. The four systems in another order form no square. -/
theorem genusTwo_not_isSquare : ¬ CutSystem.IsSquare sysLR sysHH sysHR sysLH := by
  rintro ⟨A, x, x', y, y', -, hs, ht, -⟩
  have h1 : y ∈ sysLR.curves := hs ▸ mem_insert_of_mem _ (mem_insert _ _)
  have h2 : y ∈ sysHH.curves := ht ▸ mem_insert_of_mem _ (mem_insert _ _)
  rcases h1 with h | h <;> rcases h2 with h' | h'
  · exact section_ne_hole.1 (h.symm.trans h')
  · exact left_ne_hole (h.symm.trans h')
  · exact hole_ne_right (h'.symm.trans h)
  · exact section_ne_hole.2 (h.symm.trans h')

/-- The five curves of the pentagon. -/
def pentagonClass : Fin 5 → CurveClass (standard 2) :=
  ![leftClass, holeClass 0, middleClass, holeClass 1, fifthClass]

theorem hole_fifth : (holeClass 1).intersection fifthClass = 1 := by
  rw [fifthClass, holeClass, CurveClass.intersection_mk, geometricIntersection_comm]
  exact geometricIntersection_fifthLoop_rightHole

theorem fifth_left : fifthClass.intersection leftClass = 1 :=
  geometricIntersection_fifthLoop_leftSection

theorem middle_fifth_zero : middleClass.intersection fifthClass = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self disjoint_fifthLoop_middleSection.symm

theorem hole_zero_left : (holeClass 1).intersection leftClass = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self disjoint_left_hole.symm

theorem fifth_hole_zero : fifthClass.intersection (holeClass 0) = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self disjoint_fifthLoop_leftHole

/-- Example. In genus two five curves in a cycle, each crossing the next once, give a pentagon. -/
theorem genusTwo_isPentagon : CutSystem.IsPentagon ![sysLM, sysLH, sysHH, sysHX, sysMX] := by
  refine ⟨∅, pentagonClass, by simp, insert_insert_empty _ _, insert_insert_empty _ _,
    insert_insert_empty _ _, insert_insert_empty _ _, insert_insert_empty _ _, fun j => ?_,
    fun j => ?_⟩
  · fin_cases j
    exacts [left_hole, hole_middle, middle_hole, hole_fifth, fifth_left]
  · fin_cases j
    exacts [left_middle_zero, hole_hole_zero, middle_fifth_zero, hole_zero_left, fifth_hole_zero]

/-- Non-example. Read in the order of the curves the same five systems form no pentagon: the
first two have no curve in common. -/
theorem genusTwo_not_isPentagon :
    ¬ CutSystem.IsPentagon ![sysLM, sysHH, sysLH, sysHX, sysMX] := by
  rintro ⟨A, x, -, h0, h1, -⟩
  have a0 : x 0 ∈ sysLM.curves :=
    (h0 ▸ mem_insert _ _ : x 0 ∈ (![sysLM, sysHH, sysLH, sysHX, sysMX] 0).curves)
  have a1 : x 0 ∈ sysHH.curves :=
    (h1 ▸ mem_insert _ _ : x 0 ∈ (![sysLM, sysHH, sysLH, sysHX, sysMX] 1).curves)
  rcases a0 with h | h <;> rcases a1 with h' | h'
  · exact section_ne_hole.1 (h.symm.trans h')
  · exact left_ne_hole (h.symm.trans h')
  · exact middle_ne_hole.1 (h.symm.trans h')
  · exact middle_ne_hole.2 (h.symm.trans h')

theorem right_hole_ne_fifth : holeClass 1 ≠ fifthClass := fun h => by
  have h2 := middle_hole
  rw [h, middle_fifth_zero] at h2
  exact zero_ne_one h2

theorem left_ne_fifth : leftClass ≠ fifthClass := fun h => by
  have h1 := left_hole
  rw [h, fifth_hole_zero] at h1
  exact zero_ne_one h1

theorem mem_pair {s : CutSystem (standard 2) 2} {a b c : CurveClass (standard 2)}
    (hs : s.curves = {a, b}) (hc : c ∈ s.curves) : c = a ∨ c = b := by
  rwa [hs] at hc

theorem hole_self_zero : (holeClass 1).intersection (holeClass 1) = 0 :=
  HoleTwist.geometricIntersection_holeLoop_self

/-- Non-example. The two sides in the left handle with the right hole kept twice over form no
square: all that is asked holds but `i(x, x') = 1`. -/
theorem genusTwo_not_isSquare_double : ¬ CutSystem.IsSquare sysLH sysLH sysHH sysHH := by
  rintro ⟨A, x, x', y, y', hA, hs, ht, hu, -, hx, -⟩
  obtain rfl : A = ∅ :=
    (ncard_eq_zero (sysLH.finite_curves.subset fun a ha => hs ▸ Or.inr (Or.inr ha))).1 (by omega)
  have hxy : x ≠ y := fun e => by
    have := sysLH.ncard_curves
    rw [hs, e, insert_eq_of_mem (mem_insert _ _), insert_empty_eq, ncard_singleton] at this
    omega
  have hxx : x' = x := by
    have : x ∈ insert x' (insert y (∅ : Set (CurveClass (standard 2)))) :=
      ht ▸ hs.symm ▸ mem_insert _ _
    simp only [mem_insert_iff, mem_empty_iff_false, or_false] at this
    exact (this.resolve_right hxy).symm
  subst hxx
  rcases mem_pair rfl (hs ▸ mem_insert x' _ : x' ∈ sysLH.curves) with rfl | rfl
  · rcases mem_pair rfl (hu ▸ mem_insert leftClass _ : leftClass ∈ sysHH.curves) with h | h
    exacts [section_ne_hole.1 h, left_ne_hole h]
  · exact zero_ne_one (hole_self_zero.symm.trans hx)

/-- Middle and right section. -/
def sysMR : CutSystem (standard 2) 2 := sysLM.map reflect

theorem sysMR_curves : sysMR.curves = {middleClass, rightClass} := by
  have hl : CurveClass.map reflect leftClass = rightClass := by
    rw [leftClass, rightClass, CurveClass.map_mk, CurveClass.mk_eq_mk_iff, leftSection,
      reflect_image_axisSection, rightSection]
    norm_num
    exact .refl _
  have hm : CurveClass.map reflect middleClass = middleClass := by
    rw [middleClass, CurveClass.map_mk, CurveClass.mk_eq_mk_iff, reflect_image_middle]
    exact .refl _
  show CurveClass.map reflect '' {leftClass, middleClass} = _
  rw [image_pair, hl, hm, pair_comm]

theorem middle_right_zero : middleClass.intersection rightClass = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self (disjoint_axisSection (by norm_num))

theorem middle_ne_right : middleClass ≠ rightClass := fun h => by
  have h1 := hole_middle
  rw [h, hole_right_zero] at h1
  exact zero_ne_one h1

/-- Non-example. Three disjoint sections, repeated round a cycle of five, form no pentagon: all
that is asked holds but the intersection numbers of consecutive curves. -/
theorem genusTwo_not_isPentagon_disjoint :
    ¬ CutSystem.IsPentagon ![sysLM, sysLM, sysLM, sysLR, sysMR] := by
  rintro ⟨A, x, hA, h0, h1, h2, h3, h4, hadj, hskip⟩
  obtain rfl : A = ∅ :=
    (ncard_eq_zero (sysLM.finite_curves.subset fun a ha =>
      (show sysLM.curves = _ from h0) ▸ Or.inr (Or.inr ha))).1 (by omega)
  change sysLM.curves = _ at h0
  change sysLM.curves = _ at h1
  change sysLM.curves = _ at h2
  change sysLR.curves = _ at h3
  change sysMR.curves = _ at h4
  have a0 := mem_pair rfl (h0 ▸ mem_insert (x 0) _ : x 0 ∈ sysLM.curves)
  have a1 := mem_pair rfl (h2 ▸ mem_insert (x 1) _ : x 1 ∈ sysLM.curves)
  have a2 := mem_pair rfl (h0 ▸ mem_insert_of_mem _ (mem_insert (x 2) _) : x 2 ∈ sysLM.curves)
  have b1 := mem_pair rfl (h3 ▸ mem_insert (x 1) _ : x 1 ∈ sysLR.curves)
  have b2 := mem_pair sysMR_curves (h4 ▸ mem_insert (x 2) _ : x 2 ∈ sysMR.curves)
  have e1 : x 1 = leftClass := a1.elim id fun h => b1.elim id fun h' =>
    absurd (h.symm.trans h') middle_ne_right
  have e2 : x 2 = middleClass := a2.elim (fun h => b2.elim id fun h' =>
    absurd (h.symm.trans h') left_ne_right) id
  have e := hadj 1
  rw [show ((1 : Fin 5) + 1) = 2 from rfl, e1, e2, left_middle_zero] at e
  exact zero_ne_one e

/-- Non-example. The left section and the left hole, which cross once, are not in one cut
system, although their complement is connected. -/
theorem crossing_pair_not_mem (s : CutSystem (standard 2) 2) :
    ¬ (leftClass ∈ s.curves ∧ holeClass 0 ∈ s.curves) := by
  rintro ⟨hl, hh⟩
  have h := intersection_eq_zero s hl hh section_ne_hole.1
  rw [left_hole] at h
  exact one_ne_zero h

/-- Non-example. Systems that differ in both curves differ by no simple move, although a curve
of the one crosses a curve of the other once. -/
theorem genusTwo_not_isSimpleMove : ¬ sysLR.IsSimpleMove sysHH := by
  rintro ⟨A, a, b, -, -, -, hs, ht, -⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have h1 : leftClass ∈ sysLR.curves := Or.inl rfl
    have h2 : rightClass ∈ sysLR.curves := Or.inr rfl
    rw [hs] at h1 h2
    simp only [insert_empty_eq, mem_singleton_iff] at h1 h2
    exact left_ne_right (h1.trans h2.symm)
  · have h1 : x ∈ sysLR.curves := hs ▸ mem_insert_of_mem _ hx
    have h2 : x ∈ sysHH.curves := ht ▸ mem_insert_of_mem _ hx
    rcases h1 with h | h <;> rcases h2 with h' | h'
    · exact section_ne_hole.1 (h.symm.trans h')
    · exact left_ne_hole (h.symm.trans h')
    · exact hole_ne_right (h'.symm.trans h)
    · exact section_ne_hole.2 (h.symm.trans h')

/-- Non-example. Systems that differ in two disjoint curves differ by no simple move. -/
theorem genusTwo_not_isSimpleMove_disjoint : ¬ sysLM.IsSimpleMove sysMR := by
  rintro ⟨A, a, b, ha, hb, -, hs, ht, h1⟩
  have h4 : leftClass ∈ insert a A := hs ▸ Or.inl rfl
  have h5 : rightClass ∈ insert b A := ht ▸ sysMR_curves.symm ▸ Or.inr rfl
  rcases h4 with h4 | h4
  · rcases h5 with h5 | h5
    · rw [← h4, ← h5, left_right_zero] at h1
      exact zero_ne_one h1
    · rcases mem_pair rfl (hs ▸ mem_insert_of_mem a h5 : rightClass ∈ sysLM.curves) with h | h
      exacts [left_ne_right h.symm, middle_ne_right h.symm]
  · rcases mem_pair sysMR_curves (ht ▸ mem_insert_of_mem b h4 : leftClass ∈ sysMR.curves)
      with h | h
    exacts [left_ne_middle h, left_ne_right h]

/-- The left, middle and right sections cut the surface into the halves `y > 0` and `y < 0`. -/
theorem not_isPreconnected_compl_sections :
    ¬ IsPreconnected (leftSection ∪ axisSection (-1 / 3) (1 / 3) ∪ rightSection)ᶜ := by
  intro h
  have hy : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  have hmem : ∀ e : ℝ, e * e = 1 → (!₂[(0 : ℝ), e, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 :=
    fun e he => by
      rw [mem_iff]
      show (0 : ℝ) ^ 2 = (1 - 0 ^ 2 - e ^ 2) * _
      rw [sq e, he]; ring
  have hpole : ∀ (e : ℝ) (he : e * e = 1), (⟨_, hmem e he⟩ : standard 2) ∈
      (leftSection ∪ axisSection (-1 / 3) (1 / 3) ∪ rightSection)ᶜ := fun e he => by
    rintro ((h | h) | h) <;>
      · have h0 : e = 0 := by simpa using h.1
        simp [h0] at he
  obtain ⟨q, -, hq, hq'⟩ := h {q | (0 : ℝ) < (q : EuclideanSpace ℝ (Fin 3)) 1}
    {q | (q : EuclideanSpace ℝ (Fin 3)) 1 < 0}
    (isOpen_lt continuous_const hy) (isOpen_lt hy continuous_const)
    (fun q hq => by
      rcases lt_trichotomy ((q : EuclideanSpace ℝ (Fin 3)) 1) 0 with h0 | h0 | h0
      · exact Or.inr h0
      · refine absurd ?_ hq
        have he := (mem_iff _).1 q.2
        rw [h0] at he
        set x := (q : EuclideanSpace ℝ (Fin 3)) 0
        have hp : 0 ≤ (1 - x ^ 2) * (((x + 1 / 2) ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 - 1 / 36)) := by
          nlinarith [sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 2)]
        by_contra hn
        simp only [mem_union, leftSection, rightSection, axisSection, mem_ofPred_eq, h0,
          true_and, not_or, not_and, not_le] at hn
        obtain ⟨⟨hl, hm⟩, hr⟩ := hn
        have : (1 - x ^ 2) * (((x + 1 / 2) ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 - 1 / 36)) < 0 := by
          rcases lt_or_ge x (-1) with h1 | h1
          · exact mul_neg_of_neg_of_pos (by nlinarith)
              (mul_pos (by nlinarith) (by nlinarith))
          rcases lt_or_ge x (-1 / 3) with h2 | h2
          · have := hl h1
            exact mul_neg_of_pos_of_neg (by nlinarith)
              (mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith))
          rcases lt_or_ge x (2 / 3) with h3 | h3
          · have := hm h2
            exact mul_neg_of_pos_of_neg (by nlinarith)
              (mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith))
          · have := hr h3
            exact mul_neg_of_neg_of_pos (by nlinarith) (mul_pos (by nlinarith) (by nlinarith))
        linarith
      · exact Or.inl h0)
    ⟨_, hpole 1 (one_mul 1), by simp⟩ ⟨_, hpole (-1) (by norm_num), by simp⟩
  exact lt_asymm (show (0 : ℝ) < _ from hq) hq'

/-- Non-example. The three sections leave two pairs of pants, but they are not a cut system;
leaving out any one of them gives one. -/
theorem genusTwo_three_sections :
    (∀ s : CutSystem (standard 2) 2, s.curves ≠ {leftClass, middleClass, rightClass}) ∧
      ∀ a ∈ ({leftClass, middleClass, rightClass} : Set (CurveClass (standard 2))),
        ∃ s : CutSystem (standard 2) 2,
          s.curves = ({leftClass, middleClass, rightClass} : Set _) \ {a} := by
  refine ⟨fun s hs => ?_, ?_⟩
  · have h := s.ncard_curves
    rw [hs, ncard_eq_three.2 ⟨_, _, _, left_ne_middle, left_ne_right, middle_ne_right, rfl⟩] at h
    omega
  · have h1 := left_ne_middle
    have h2 := left_ne_right
    have h3 := middle_ne_right
    rintro a (rfl | rfl | rfl)
    · exact ⟨sysMR, by rw [sysMR_curves]; ext b; simp; grind⟩
    · exact ⟨sysLR, by rw [show sysLR.curves = {leftClass, rightClass} from rfl]; ext b; simp; grind⟩
    · exact ⟨sysLM, by rw [show sysLM.curves = {leftClass, middleClass} from rfl]; ext b; simp; grind⟩

end GenusTwo

/-! ### Genus three -/

section GenusThree

open GenusThreePair

theorem isSimpleClosedCurve_seam (s : ℝ) (hs : s * s = 1) : IsSimpleClosedCurve (seam s) :=
  ⟨seamMap s hs, isEmbedding_seamMap s hs, range_seamMap s hs⟩

theorem seams_ne :
    CurveClass.mk _ (isSimpleClosedCurve_seam 1 (one_mul 1)) ≠
      CurveClass.mk _ (isSimpleClosedCurve_seam (-1) (by norm_num)) := by
  intro e
  obtain ⟨k, hk, hk0, -, hk1⟩ := CurveClass.mk_eq_mk_iff.1 e
  refine not_homotopic_seamMap (δ := ⟨fun z => k 1 (seamMap 1 (one_mul 1) z),
    (k 1).continuous.comp (seamMap 1 _).continuous⟩) ?_ ⟨{
      toFun := fun p => k p.1 (seamMap 1 (one_mul 1) p.2)
      continuous_toFun := hk.comp
        (continuous_fst.prodMk ((seamMap 1 _).continuous.comp continuous_snd))
      map_zero_left := fun z => by simp [hk0]
      map_one_left := fun z => rfl }⟩
  rintro _ ⟨z, rfl⟩
  exact hk1 ▸ mem_image_of_mem _ (range_seamMap 1 (one_mul 1) ▸ mem_range_self z)

/-- Non-example. Two circles of genus three, neither of which separates though the two together
do, are not in one cut system, whatever third curve is taken. -/
theorem genusThree_seams_not_mem (s : CutSystem ↥carrier 3) :
    ¬ (CurveClass.mk _ (isSimpleClosedCurve_seam 1 (one_mul 1)) ∈ s.curves ∧
      CurveClass.mk _ (isSimpleClosedCurve_seam (-1) (by norm_num)) ∈ s.curves) := by
  rintro ⟨hp, hm⟩
  obtain ⟨c, hc, hd, hconn, hs⟩ := s.exists_curves
  rw [hs] at hp hm
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hm
  have hij : i ≠ j := by
    rintro rfl
    exact seams_ne (hi.symm.trans hj)
  have hcl : ∀ k, IsClosed (c k) := fun k => by
    obtain ⟨η, hη, hr⟩ := hc k
    exact hr ▸ (isCompact_range hη.continuous).isClosed
  refine not_isPreconnected_compl_of_isotopic (K := ⋃ k ∈ ({i, j}ᶜ : Set (Fin 3)), c k)
    (CurveClass.mk_eq_mk_iff.1 hi) (CurveClass.mk_eq_mk_iff.1 hj) (hcl j)
    ((Set.toFinite _).isClosed_biUnion fun k _ => hcl k)
    (disjoint_union_right.2
      ⟨hd hij, disjoint_iUnion₂_right.2 fun k hk => hd fun e => hk (Or.inl e.symm)⟩)
    ?_
  convert hconn.isPreconnected using 2
  ext x
  simp only [mem_union, mem_iUnion, mem_compl_iff, mem_insert_iff, mem_singleton_iff, exists_prop]
  refine ⟨?_, fun ⟨k, hk⟩ => ?_⟩
  · rintro (h | h | ⟨k, -, h⟩)
    exacts [⟨i, h⟩, ⟨j, h⟩, ⟨k, h⟩]
  · rcases eq_or_ne k i with rfl | h1
    · exact Or.inl hk
    rcases eq_or_ne k j with rfl | h2
    · exact Or.inr (Or.inl hk)
    exact Or.inr (Or.inr ⟨k, by simp [h1, h2], hk⟩)

end GenusThree

section GenusThreeSquare

open GenusThree FurtherTheory.GenusThreeSquare

/-- Example. In genus three, with the small circle of the second hole in all four systems, the
first and third handles give a square, so squares may share curves. -/
theorem genusThree_isSquare : ∃ s t u v : CutSystem (standard 3) 3,
    CutSystem.IsSquare s t u v ∧
      CurveClass.mk (small 1) (isSimpleClosedCurve_small 1) ∈ s.curves ∩ u.curves := by
  have h0 := isSimpleClosedCurve_small 0
  have h2 := isSimpleClosedCurve_small 2
  have hl := isSimpleClosedCurve_leftEnd
  have hm := GenusThree.isSimpleClosedCurve_middle 2
  have d10 : Disjoint (small 1) (small 0) := disjoint_small_small (by decide)
  have d12 : Disjoint (small 1) (small 2) := disjoint_small_small (by decide)
  have d02 : Disjoint (small 0) (small 2) := disjoint_small_small (by decide)
  have d1l : Disjoint (small 1) leftEnd := disjoint_small_leftEnd (by decide)
  have d2l : Disjoint (small 2) leftEnd := disjoint_small_leftEnd (by decide)
  have d1m : Disjoint (small 1) (middle 2) := disjoint_small_middle (by decide)
  have d0m : Disjoint (small 0) (middle 2) := disjoint_small_middle (by decide)
  have i0 := first_leftEnd
  have i2 := third_middle
  have i0' : geometricIntersection leftEnd (small 0) = 1 := by rw [geometricIntersection_comm, i0]
  have i2' : geometricIntersection (middle 2) (small 2) = 1 := by
    rw [geometricIntersection_comm, i2]
  obtain ⟨s, hs⟩ := exists_system h0 hl h2 hm d10 d1l d12 d1m d02 d0m d2l.symm i0 i2
    crossOnce_first crossOnce_third (by intro q hq; simp at hq ⊢; tauto)
  obtain ⟨t, ht⟩ := exists_system hl h0 h2 hm d1l d10 d12 d1m d2l.symm disjoint_sections d02 i0' i2
    crossOnce_first.symm crossOnce_third (by intro q hq; simp at hq ⊢; tauto)
  obtain ⟨u, hu⟩ := exists_system hl h0 hm h2 d1l d10 d1m d12 disjoint_sections d2l.symm d0m i0' i2'
    crossOnce_first.symm crossOnce_third.symm (by intro q hq; simp at hq ⊢; tauto)
  obtain ⟨v, hv⟩ := exists_system h0 hl hm h2 d10 d1l d1m d12 d0m d02 disjoint_sections i0 i2'
    crossOnce_first crossOnce_third.symm (by intro q hq; simp at hq ⊢; tauto)
  exact ⟨s, t, u, v, ⟨{CurveClass.mk (small 1) (isSimpleClosedCurve_small 1)}, _, _, _, _,
    by simp, hs, ht, hu, hv, i0, i2, geometricIntersection_eq_zero_of_disjoint_self d02,
    geometricIntersection_eq_zero_of_disjoint_self d0m,
    geometricIntersection_eq_zero_of_disjoint_self d2l.symm,
    geometricIntersection_eq_zero_of_disjoint_self disjoint_sections⟩,
    by simp [hs, hu]⟩

end GenusThreeSquare

/-! ### Triangles and pentagons in every genus -/

section Shapes

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : ℕ}

/-- Property. Three systems any two of which differ by a simple move are `⟨A, x⟩`, `⟨A, y⟩`,
`⟨A, z⟩` with `x`, `y`, `z` meeting pairwise once. -/
theorem isTriangle_of_adj {s t u : CutSystem X g} (h₁ : s.IsSimpleMove t)
    (h₂ : t.IsSimpleMove u) (h₃ : u.IsSimpleMove s) :
    CutSystem.IsTriangle s t u := by
  obtain ⟨A, a, b, ha, hb, hab, hs, ht, iab⟩ := h₁
  obtain ⟨B, b', c, hb', hc, hbc, ht', hu, ibc⟩ := h₂
  obtain ⟨C, c', a', hc', ha', hca, hu', hs', ica⟩ := h₃
  have hA : A.ncard + 1 = g := by
    rw [← s.ncard_curves, hs, ncard_insert_of_notMem ha
      (s.finite_curves.subset (hs ▸ subset_insert a A))]
  by_cases hbb : b' = b
  · subst hbb
    obtain rfl : B = A := by
      rw [← insert_sdiff_self_of_notMem hb, ← ht, ht', insert_sdiff_self_of_notMem hb']
    -- the side from `u` to `s` can only exchange `c` for `a`
    have hac : a ≠ c := by
      rintro rfl
      have e : u = s := CutSystem.ext (hu.trans hs.symm)
      subst e
      exact CutSystem.not_isSimpleMove_self u ⟨C, c', a', hc', ha', hca, hu', hs', ica⟩
    have e1 : a' = a := by
      by_contra hne
      have : a ∈ C := ((hs' ▸ hs ▸ mem_insert a B : a ∈ insert a' C)).resolve_left (Ne.symm hne)
      have : a ∈ insert c B := hu ▸ hu'.symm ▸ mem_insert_of_mem c' this
      exact this.elim hac ha
    have e2 : c' = c := by
      by_contra hne
      have : c ∈ C := ((hu' ▸ hu ▸ mem_insert c B : c ∈ insert c' C)).resolve_left (Ne.symm hne)
      have : c ∈ insert a B := hs ▸ hs'.symm ▸ mem_insert_of_mem a' this
      exact this.elim (fun e => hac e.symm) hc
    subst e1 e2
    exact ⟨B, a', b', c', hA, hs, ht, hu, iab, ibc, ica⟩
  · -- otherwise `u` keeps `b` and takes up `a` again, and these two cross
    have hbB : b ∈ B := ((ht' ▸ ht ▸ mem_insert b A : b ∈ insert b' B)).resolve_left (Ne.symm hbb)
    have hbu : b ∈ u.curves := hu ▸ mem_insert_of_mem c hbB
    have hb'A : b' ∈ A := ((ht ▸ ht' ▸ mem_insert b' B : b' ∈ insert b A)).resolve_left hbb
    have hau : a ∈ u.curves := by
      by_contra hau
      have key : ∀ x ∈ s.curves, x ∉ u.curves → x = a' := fun x hx hxu =>
        (hs' ▸ hx : x ∈ insert a' C).resolve_right fun h => hxu (hu' ▸ mem_insert_of_mem c' h)
      have hb'u : b' ∉ u.curves := fun h => (hu ▸ h : b' ∈ insert c B).elim hbc hb'
      exact ha ((key a (hs ▸ mem_insert a A) hau).trans
        (key b' (hs ▸ mem_insert_of_mem a hb'A) hb'u).symm ▸ hb'A)
    rw [intersection_eq_zero u hau hbu hab] at iab
    exact absurd iab zero_ne_one

/-- Non-example. Systems `⟨A, x⟩`, `⟨A, y⟩` with `x` and `y` disjoint, which are joined in the
complex of cut systems of a handlebody, are not adjacent here and begin no triangle. -/
theorem disjoint_exchange {s t : CutSystem X g} {A : Set (CurveClass X)} {x y : CurveClass X}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) (hs : s.curves = insert x A)
    (ht : t.curves = insert y A) (h0 : x.intersection y = 0) :
    ¬ s.IsSimpleMove t ∧ ∀ u, ¬ CutSystem.IsTriangle s t u := by
  have hne : s ≠ t := fun e => (hs ▸ e ▸ ht ▸ mem_insert y A : y ∈ insert x A).elim
    (fun h => hxy h.symm) hy
  have hadj : ¬ s.IsSimpleMove t := by
    rintro ⟨B, a, b, ha, hb, -, hs', ht', h1⟩
    have e1 : x = a := (hs' ▸ hs ▸ mem_insert x A : x ∈ insert a B).resolve_right fun h =>
      (ht ▸ ht'.symm ▸ mem_insert_of_mem b h : x ∈ insert y A).elim hxy hx
    have e2 : y = b := (ht' ▸ ht ▸ mem_insert y A : y ∈ insert b B).resolve_right fun h =>
      (hs ▸ hs'.symm ▸ mem_insert_of_mem a h : y ∈ insert x A).elim (fun e => hxy e.symm) hy
    rw [← e1, ← e2, h0] at h1
    exact zero_ne_one h1
  exact ⟨hadj, fun u hu => hadj (isTriangle_adj hu hne)⟩

/-- The reversed pentagon is a pentagon. -/
theorem isPentagon_reverse {s : Fin 5 → CutSystem X g} (h : CutSystem.IsPentagon s) :
    CutSystem.IsPentagon fun i => s (-i) := by
  obtain ⟨A, x, hA, h0, h1, h2, h3, h4, hadj, hskip⟩ := h
  refine ⟨A, fun j => x (2 - j), hA, h0.trans (insert_comm _ _ _), ?_, ?_, ?_, ?_, fun j => ?_,
    fun j => ?_⟩
  · simpa [show (-1 : Fin 5) = 4 from rfl, show (2 : Fin 5) - 3 = 4 from rfl] using h4
  · simpa [show (-2 : Fin 5) = 3 from rfl, show (2 : Fin 5) - 1 = 1 from rfl,
      show (2 : Fin 5) - 3 = 4 from rfl] using h3
  · simpa [show (-3 : Fin 5) = 2 from rfl, show (2 : Fin 5) - 1 = 1 from rfl,
      show (2 : Fin 5) - 4 = 3 from rfl] using h2
  · simpa [show (-4 : Fin 5) = 1 from rfl, show (2 : Fin 5) - 4 = 3 from rfl] using h1
  · rw [intersection_comm]
    convert hadj (2 - (j + 1)) using 3
    abel
  · rw [intersection_comm]
    convert hskip (2 - (j + 2)) using 3
    abel

/-- Property. A homeomorphism keeps intersection numbers. -/
theorem intersection_map (h : X ≃ₜ Y) (a b : CurveClass X) :
    (CurveClass.map h a).intersection (CurveClass.map h b) = a.intersection b := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  obtain ⟨D, hD, rfl⟩ := b.exists_mk
  simp [geometricIntersection_image]

end Shapes

section HandlebodyTriangle

open GenusTwo

/-- Non-example. Any two of the systems of left and middle, middle and right, left and right
section have one curve in common and two disjoint ones, as in a triangle of the complex of a
handlebody; here no two of them are adjacent, so no cell is attached along them. -/
theorem genusTwo_disjoint_triangle :
    ¬ sysLM.IsSimpleMove sysMR ∧
      ¬ sysMR.IsSimpleMove sysLR ∧
      ¬ sysLR.IsSimpleMove sysLM := by
  have hLR : sysLR.curves = {leftClass, rightClass} := rfl
  have hLM : sysLM.curves = {leftClass, middleClass} := rfl
  refine ⟨genusTwo_not_isSimpleMove_disjoint, ?_, ?_⟩
  · exact (disjoint_exchange (A := {rightClass}) middle_ne_right left_ne_right
      left_ne_middle.symm sysMR_curves hLR
      ((intersection_comm _ _).trans left_middle_zero)).1
  · exact (disjoint_exchange (A := {leftClass}) left_ne_right.symm left_ne_middle.symm
      middle_ne_right.symm (hLR.trans (pair_comm _ _)) (hLM.trans (pair_comm _ _))
      ((intersection_comm _ _).trans middle_right_zero)).1

end HandlebodyTriangle

section GenusTwoHexagon

open GenusTwo

/-- The fifth curve crosses the right section once. -/
theorem fifth_right : fifthClass.intersection rightClass = 1 := by
  rw [fifthClass, rightClass, CurveClass.intersection_mk, rightSection]
  refine le_antisymm ((geometricIntersection_le_encard_inter_self _ _).trans ?_)
    (one_le_geometricIntersection_of_ne_neg_one
      ⟨fun q => -holeAngle 2 1 q, (holeAngle 2 1).continuous.neg⟩ fifthLoop ?_ ?_)
  · refine encard_le_one_iff.2 ?_
    rintro _ _ ⟨⟨u, rfl⟩, hu, hu₁, -⟩ ⟨⟨v, rfl⟩, hv, hv₁, -⟩
    rw [(fifthLoop_coord u).2.1, fifthY] at hu
    rw [(fifthLoop_coord v).2.1, fifthY] at hv
    rw [(fifthLoop_coord u).1, fifthX] at hu₁
    rw [(fifthLoop_coord v).1, fifthX] at hv₁
    have h₁ := re_sq_add_im_sq u
    have h₂ := re_sq_add_im_sq v
    have him : (u : ℂ).im = (v : ℂ).im := by linarith
    refine congrArg fifthLoop (Circle.ext (Complex.ext ?_ him))
    rcases sq_eq_sq_iff_eq_or_eq_neg.1
        (show (u : ℂ).re ^ 2 = (v : ℂ).re ^ 2 by nlinarith) with h | h
    · exact h
    · linarith
  · intro q hq h
    have h' : holeVector 2 1 q / (‖holeVector 2 1 q‖ : ℂ) = 1 := by
      have h₀ := congrArg Neg.neg h
      simp only [ContinuousMap.coe_mk, neg_neg] at h₀
      exact congrArg Subtype.val h₀
    have hn := norm_pos_iff.2 (holeVector_ne_zero 2 1 q)
    rw [div_eq_iff (by exact_mod_cast hn.ne'), one_mul] at h'
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
    generalize ‖holeVector 2 1 q‖ = n at hn hre
    simp only [holeVector, holeCentre_one] at hre him
    obtain ⟨b1, -, b3⟩ := sheet_bounds q
    rw [him] at b1 b3
    exact hq ⟨him, by nlinarith, by nlinarith⟩
  · intro hn
    have hn' := hn.comp_right (⟨fun z : Circle => -z, continuous_neg⟩ : C(Circle, Circle))
    refine Circle.not_nullhomotopic_id (nullhomotopic_of_homotopic ?_ hn')
    rw [← dirMap_coe]
    refine ContinuousMap.Homotopic.symm ?_
    have e : (⟨fun z : Circle => -z, continuous_neg⟩ : C(Circle, Circle)).comp
        ((⟨fun q => -holeAngle 2 1 q, (holeAngle 2 1).continuous.neg⟩ :
          C(standard 2, Circle)).comp fifthLoop) =
        dirMap ((⟨holeVector 2 1, continuous_holeVector 2 1⟩ : C(standard 2, ℂ)).comp fifthLoop)
          fun _ => holeVector_ne_zero 2 1 _ := by
      ext u
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, neg_neg]
      rfl
    rw [e]
    refine dirMap_homotopic _ _ _ _ fun t u h => ?_
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [holeVector, holeCentre_one, (fifthLoop_coord u).1, (fifthLoop_coord u).2.1, fifthX,
      fifthY] at hre him
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hu := re_sq_add_im_sq u
    have hs : 47 / 60 ≤ (1 - (t : ℝ)) * (47 / 60) + t := by nlinarith
    have ea : ((1 - (t : ℝ)) * (47 / 60) + t) * (u : ℂ).re = (1 - (t : ℝ)) * (7 / 12) := by
      linear_combination hre
    have eb : ((1 - (t : ℝ)) * (47 / 60) + t) * (u : ℂ).im = -((1 - (t : ℝ)) * (1 / 5)) := by
      linear_combination him
    have h3 : ((1 - (t : ℝ)) * (47 / 60) + t) ^ 2 =
        (1 - (t : ℝ)) ^ 2 * ((7 / 12) ^ 2 + (1 / 5) ^ 2) := by
      linear_combination (((1 - (t : ℝ)) * (47 / 60) + t) * (u : ℂ).re +
          (1 - (t : ℝ)) * (7 / 12)) * ea +
        (((1 - (t : ℝ)) * (47 / 60) + t) * (u : ℂ).im - (1 - (t : ℝ)) * (1 / 5)) * eb -
        ((1 - (t : ℝ)) * (47 / 60) + t) ^ 2 * hu
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]

end GenusTwoHexagon

/-! ### All slopes of the torus -/

/-- The circle of a coprime slope is a simple closed curve. -/
theorem isSimpleClosedCurve_slope {p q : ℤ} (h : IsCoprime p q) :
    IsSimpleClosedCurve (range fun z : Circle => (z ^ p, z ^ q)) :=
  ⟨_, Torus.isEmbedding_slopeMap h, rfl⟩

/-- The curve of slope `(p, q)`, for coprime `p` and `q`, does not separate the torus. -/
theorem isConnected_compl_slope {p q : ℤ} (h : IsCoprime p q) :
    IsConnected (range fun z : Circle => (z ^ p, z ^ q))ᶜ := by
  have hC := isSimpleClosedCurve_slope h
  by_contra hn
  have h0 := (isContractibleCurve_range_torus_iff_loopClass_eq_zero
    (γ := ⟨_, Torus.continuous_slopeMap p q⟩) (Torus.isEmbedding_slopeMap h)).1
    (hC.isContractibleCurve_torus_iff_not_isConnected_compl.2 hn)
  rw [Torus.loopClass_slopeMap] at h0
  have hp : p = 0 := by simpa using congrFun h0 0
  have hq : q = 0 := by simpa using congrFun h0 1
  subst hp hq
  exact not_isCoprime_zero_zero h

/-- The cut system of slope `(p, q)`, for coprime `p` and `q`. -/
def fareySystem (p q : ℤ) (h : IsCoprime p q) : CutSystem (Circle × Circle) 1 :=
  single isOfType_torus _ (isSimpleClosedCurve_slope h) (isConnected_compl_slope h)

/-! ### Against the cut systems of an e-surface -/

section Minimal

open scoped Manifold ContDiff
open ESurfaceCutSystemSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] {g : ℕ}

/-- Property. No curve of a cut system can be left out: the others never cut the surface into
pieces of genus zero, whatever family of representatives is taken. -/
theorem not_isCutSystem_sdiff (X : ESurface I S) {c : Fin g → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hd : Pairwise (Disjoint on c))
    (hconn : IsConnected (⋃ i, c i)ᶜ) (i : Fin g) : ¬ X.IsCutSystem (range c \ {c i}) := by
  intro h
  have := X.t2Space
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
  have hS : ∀ x : S, IsPlanarAt x := fun x =>
    (isPlanarAt_iff_isInteriorPoint I X.finrank_eq_two).2 (BoundarylessManifold.isInteriorPoint)
  have hinj : ∀ j, j ≠ i → c j ≠ c i := fun j hj e => by
    obtain ⟨η, -, hr⟩ := hc i
    have := hd hj
    rw [onFun, e, disjoint_self, bot_eq_empty] at this
    exact (hr ▸ range_nonempty η).ne_empty this
  obtain ⟨hopen, hin, hpre, he⟩ :=
    isPreconnected_compl_iUnion_ne hS hc hd hconn.isPreconnected i
  have hK : (⋃₀ (range c \ {c i}))ᶜ = (⋃ j ∈ {j | j ≠ i}, c j)ᶜ := by
    congr 1
    ext x
    simp only [mem_sUnion, mem_sdiff, mem_range, mem_singleton_iff, mem_iUnion, mem_ofPred_eq,
      exists_prop]
    exact ⟨fun ⟨_, ⟨⟨j, rfl⟩, hj⟩, hx⟩ => ⟨j, fun e => hj (e ▸ rfl), hx⟩,
      fun ⟨j, hj, hx⟩ => ⟨c j, ⟨⟨j, rfl⟩, hinj j hj⟩, hx⟩⟩
  obtain ⟨η, hη, hr⟩ := hc i
  have hx : η 1 ∈ (⋃ j ∈ {j | j ≠ i}, c j)ᶜ := hin (hr ▸ mem_range_self 1)
  obtain ⟨f, hf⟩ := h.planar (η 1) (hK ▸ hx)
  have hcomp : connectedComponentIn (⋃₀ (range c \ {c i}))ᶜ (η 1) =
      (⋃ j ∈ {j | j ≠ i}, c j)ᶜ := by
    rw [hK]
    exact (connectedComponentIn_subset _ _).antisymm
      (hpre.subset_connectedComponentIn hx subset_rfl)
  exact not_isEmbedding_sphere_of_isPreconnected_diff hS hopen (hc i) hin
    (he ▸ hconn.isPreconnected) _ (hf.comp (Homeomorph.setCongr hcomp.symm).isEmbedding)

/-- Property. So a cut system, taken among all cut systems of the e-surface, is a minimal one. -/
theorem isMinimal_of_isCutSystem (X : ESurface I S) {c : Fin g → Set S}
    (hd : Pairwise (Disjoint on c)) (hconn : IsConnected (⋃ i, c i)ᶜ)
    (hC : X.IsCutSystem (range c)) : (ESurface.CutSystem.mk _ hC).IsMinimal := by
  refine (isMinimal_mk_iff hC).2 fun d hd' => ?_
  obtain ⟨i, rfl⟩ := hd'.1
  exact not_isCutSystem_sdiff X (fun j => hC.isSimpleClosedCurve _ (mem_range_self j)) hd hconn i
    hd'.2

/-- Property. Every cut system of the torus is, with any representatives, a minimal cut system in
the general sense. -/
theorem torus_isMinimal (s : CutSystem (Circle × Circle) 1) :
    ∃ (c : Fin 1 → Set (Circle × Circle)) (hc : ∀ i, IsSimpleClosedCurve (c i))
      (hC : torus.IsCutSystem (range c)),
      s.curves = range (fun i => CurveClass.mk (c i) (hc i)) ∧
        (ESurface.CutSystem.mk _ hC).IsMinimal := by
  obtain ⟨c, hc, hd, hconn, hs⟩ := s.exists_curves
  have hU : (⋃ i, c i) = c 0 := by
    ext x
    simp [Fin.exists_fin_one]
  obtain ⟨e, he⟩ := (hc 0).exists_homeomorph_image_torus fun hb =>
    (hc 0).boundsDisk_torus_iff_not_isConnected_compl.1 hb (hU ▸ hconn)
  have hC : torus.IsCutSystem (range c) := by
    have h := torus_isCutSystem_meridian.image e (image_boundary torus e)
    rw [image_singleton] at h
    rwa [show range c = {e '' meridian 1} by
      ext x
      simp [meridian, he, Fin.exists_fin_one, eq_comm]]
  exact ⟨c, hc, hC, hs, isMinimal_of_isCutSystem torus hd hconn hC⟩

end Minimal

/-! ### Against the graph of minimal cut systems of an e-surface -/

section EGraph

open FurtherTheory Canon.CutGraphExamples
open scoped Manifold ContDiff

/-- The vertex of a curve of the torus that does not separate, among the minimal cut systems of
the torus as an e-surface. -/
def curveVertex {a : Set (Circle × Circle)} (ha : IsSimpleClosedCurve a) (h : IsConnected aᶜ) :
    {s : Canon.CutGraphExamples.torus.CutSystem // s.IsMinimal} :=
  ⟨_, isMinimal_singleton (torus_isCutSystem Canon.CutGraphExamples.torus ha h)
    (torus_not_isCutSystem_empty Canon.CutGraphExamples.torus)⟩

/-- Property. Every cut system of the torus is a vertex of the e-surface's graph. -/
theorem torus_exists_curveVertex (s : CutSystem (Circle × Circle) 1) :
    ∃ (a : Set (Circle × Circle)) (ha : IsSimpleClosedCurve a) (h : IsConnected aᶜ),
      s = single isOfType_torus a ha h ∧ (curveVertex ha h).1.IsMinimal := by
  obtain ⟨a, ha⟩ := ncard_eq_one.1 s.ncard_curves
  obtain ⟨C, hC, hCa, hconn⟩ := exists_isConnected_compl s (a := a) (ha ▸ rfl)
  refine ⟨C, hC, hconn, CutSystem.ext ?_, (curveVertex hC hconn).2⟩
  rw [ha, ← hCa]
  rfl

/-- Example with boundary. The same graph on the one-holed torus, which has a boundary, joins
the curve and the seam. -/
theorem oneHoled_minimalGraph_adj :
    (((𝓡∂ 2).boundary BordismPresentation.OneHoledTorus.Body).Nonempty) ∧
      (CutGraph.minimalGraph BordismPresentation.OneHoledTorus.eSurface).Adj
        CutGraphSanity.curveVertex CutGraphSanity.seamVertex :=
  ⟨CutGraphSanity.oneHoled_adj.1, CutGraphSanity.oneHoled_adj.2.2⟩

end EGraph

/-! ### The standard surface of any genus -/

section Standard

open scoped Manifold ContDiff
open ESurfaceCutSystemSanity Export.HoleCircles

/-- The standard surface of genus `g` as an e-surface. -/
def standardESurface (g : ℕ) : ESurface (𝓡 2) (standard g) where
  orientation := standardOrientation g
  finrank_eq_two := by simp
  t2Space := inferInstance
  compactSpace := isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g)
  markedPoints := ∅
  markedPoints_subset := empty_subset _
  existsUnique_markedPoint x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- The classes of two different hole circles differ: the angle round the one hole winds once
round its circle and not at all round the other. -/
theorem circle_class_injective (g : ℕ) :
    Injective fun i => CurveClass.mk (circle g i) (isSimpleClosedCurve_circle i) := by
  intro i j h
  by_contra hij
  obtain ⟨k, hk, hk0, -, hk1⟩ := CurveClass.mk_eq_mk_iff.1 h
  have hdeg := degree_comp_eq_of_isotopy (holeAngle g i) (holeLoop g i) k hk hk0
  rw [show (holeAngle g i).comp (holeLoop g i) = ContinuousMap.id Circle from
    ContinuousMap.ext (holeAngle_holeLoop g i), Circle.degree_id] at hdeg
  have hsep := holeRadius_sq_lt_dist_sq (Ne.symm hij)
  let a : Circle := if holeCentre g i < holeCentre g j then -1 else 1
  have hmiss : ∀ z, (holeAngle g i).comp
      (((k 1 : standard g ≃ₜ standard g) : C(standard g, standard g)).comp (holeLoop g i)) z ≠ a := by
    intro z hz
    have hmem : k 1 (holeLoop g i z) ∈ circle g j :=
      hk1 ▸ mem_image_of_mem _ (circle_eq_range i ▸ mem_range_self z)
    obtain ⟨w, hw⟩ := circle_eq_range j ▸ hmem
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply] at hz
    have hre : (holeVector g i (holeLoop g j w) / (‖holeVector g i (holeLoop g j w)‖ : ℂ)).re =
        (a : ℂ).re := by
      have := congrArg (fun u : Circle => (u : ℂ).re) hz
      simp only [ContinuousMap.coe_coe] at this
      rw [← hw] at this
      exact this
    have hv : (holeVector g i (holeLoop g j w)).re =
        holeCentre g j + holeRadius g * (w : ℂ).re - holeCentre g i := rfl
    have hw1 : (w : ℂ).re ^ 2 ≤ 1 := by
      have := Circle.normSq_coe w
      rw [Complex.normSq_apply] at this
      nlinarith [sq_nonneg (w : ℂ).im]
    have hn : 0 < ‖holeVector g i (holeLoop g j w)‖ := norm_pos_iff.2 (holeVector_ne_zero g i _)
    have hr := holeRadius_pos i
    rw [Complex.div_ofReal_re, hv, div_eq_iff hn.ne'] at hre
    have hwr := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hw1)
    rcases lt_or_ge (holeCentre g i) (holeCentre g j) with hlt | hge
    · simp only [a, if_pos hlt, Circle.coe_neg, Circle.coe_one, Complex.neg_re,
        Complex.one_re] at hre
      nlinarith
    · simp only [a, if_neg hge.not_gt, Circle.coe_one, Complex.one_re] at hre
      nlinarith
  rw [Circle.degree_eq_zero_iff_nullhomotopic.2 (Circle.nullhomotopic_of_forall_ne _ a hmiss)] at hdeg
  exact one_ne_zero hdeg

/-- Example. In every genus the circles round the holes of the standard surface are a cut system,
and among all cut systems of that e-surface a minimal one. -/
theorem standard_isMinimal (g : ℕ) :
    ∃ (s : CutSystem (standard g) g) (hC : (standardESurface g).IsCutSystem (range (circle g))),
      s.curves = range (fun i => CurveClass.mk (circle g i) (isSimpleClosedCurve_circle i)) ∧
        (ESurface.CutSystem.mk _ hC).IsMinimal := by
  have hT : IsOfType (standard g) g 0 0 := by
    refine ⟨Fin.elim0, ∅, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, rfl, ⟨?_⟩⟩
    exact (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by simp))
  have hconn : IsConnected (⋃ i, circle g i)ᶜ :=
    isConnected_iff_connectedSpace.2 (isOfType_compl_iUnion g).connectedSpace
  have hC : (standardESurface g).IsCutSystem (range (circle g)) :=
    ⟨finite_range _, forall_mem_range.2 isSimpleClosedCurve_circle,
      by simp [ModelWithCorners.Boundaryless.boundary_eq_empty],
      Export.HoleCircles.pairwise_disjoint.range_pairwise,
      fun x _ => exists_isEmbedding_sphere_mono (connectedComponentIn_subset _ _)
        (by rw [sUnion_range]; exact (isOfType_compl_iUnion g).exists_isEmbedding_sphere)⟩
  refine ⟨⟨_, hT, ?_, circle g, isSimpleClosedCurve_circle, Export.HoleCircles.pairwise_disjoint,
    hconn, rfl⟩, hC, rfl, isMinimal_of_isCutSystem _ Export.HoleCircles.pairwise_disjoint hconn hC⟩
  rw [← image_univ, ncard_image_of_injective _ (circle_class_injective g), ncard_univ,
    Nat.card_fin]

end Standard

/-! ### Closed surfaces of every genus -/

section Closed

open FurtherTheory ESurfaceCutSystemSanity
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {g : ℕ}

/-- The isotopy classes of the curves of a family. -/
def classes (C : Set (Set S)) : Set (CurveClass S) :=
  {a | ∃ c ∈ C, ∃ hc : IsSimpleClosedCurve c, CurveClass.mk c hc = a}

omit [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The classes of an indexed family. -/
theorem classes_range {ι : Type*} {c : ι → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i)) :
    classes (range c) = range fun i => CurveClass.mk (c i) (hc i) := by
  ext a
  simp [classes, hc]

omit [ChartedSpace H S] [IsManifold I ∞ S] in
/-- One more curve gives one more class. -/
theorem classes_insert {c : Set S} (hc : IsSimpleClosedCurve c) (C : Set (Set S)) :
    classes (insert c C) = insert (CurveClass.mk c hc) (classes C) := by
  ext a
  simp [classes, hc, eq_comm]

/-- A closed e-surface has no boundary. -/
theorem boundary_eq_empty (X : ESurface I S) (hS : IsOfType S g 0 0) : I.boundary S = ∅ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
  rw [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two]
  exact eq_empty_of_forall_notMem fun x hx => hx (hS.isPlanarAt_of_closed x)

/-- Curves with connected complement, as many as the genus, are a general cut system. -/
theorem isCutSystem_range (X : ESurface I S) (hS : IsOfType S g 0 0) {c : Fin g → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hd : Pairwise (Disjoint on c))
    (hconn : IsConnected (⋃ i, c i)ᶜ) : X.IsCutSystem (range c) :=
  ⟨finite_range _, forall_mem_range.2 hc, by simp [boundary_eq_empty X hS],
    hd.range_pairwise, fun x _ => exists_isEmbedding_sphere_mono (connectedComponentIn_subset _ _)
      (by rw [sUnion_range]; exact CurveSurgery.exists_isEmbedding_compl_iUnion hS hc hd hconn)⟩

/-- A general cut system contains curves with connected complement, as many as the genus. -/
theorem exists_range_subset (X : ESurface I S) (hS : IsOfType S g 0 0) {C : Set (Set S)}
    (hC : X.IsCutSystem C) :
    ∃ c : Fin g → Set S, range c ⊆ C ∧ Injective c ∧ IsConnected (⋃ i, c i)ᶜ := by
  have := hC.finite.fintype
  let d : Fin (Fintype.card C) → Set S := fun i => (Fintype.equivFin C).symm i
  have hd : ∀ i, d i ∈ C := fun i => ((Fintype.equivFin C).symm i).2
  have hdi : Injective d := Subtype.val_injective.comp (Fintype.equivFin C).symm.injective
  have hU : (⋃ i, d i) = ⋃₀ C := by
    rw [sUnion_eq_iUnion]
    exact (Fintype.equivFin C).symm.surjective.iUnion_comp fun c : C => (c : Set S)
  obtain ⟨T, hT, hconn⟩ := CurveSurgery.exists_isConnected_compl_of_planar hS
    (fun i => hC.isSimpleClosedCurve _ (hd i))
    (fun i j hij => hC.pairwise_disjoint (hd i) (hd j) (hdi.ne hij)) (hU ▸ hC.planar)
  refine ⟨fun k => d ((T.equivFinOfCardEq hT).symm k), by rintro _ ⟨k, rfl⟩; exact hd _,
    hdi.comp (Subtype.val_injective.comp (T.equivFinOfCardEq hT).symm.injective), ?_⟩
  convert hconn using 2
  rw [(T.equivFinOfCardEq hT).symm.surjective.iUnion_comp fun i : T => d i, iUnion_subtype]

/-- The cut system of curves with connected complement. -/
def ofCurves (hS : IsOfType S g 0 0) (c : Fin g → Set S) (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : Pairwise (Disjoint on c)) (hconn : IsConnected (⋃ i, c i)ᶜ) : CutSystem S g where
  curves := range fun i => CurveClass.mk (c i) (hc i)
  isOfType := hS
  ncard_curves := by
    rw [← image_univ, ncard_image_of_injective _
      (CurveSurgery.curveClass_injective hS hc hd hconn.isPreconnected), ncard_univ, Nat.card_fin]
  exists_curves := ⟨c, hc, hd, hconn, rfl⟩

/-- The cuts of a minimal system are as many as the genus and have connected complement. -/
theorem exists_eq_range (X : ESurface I S) (hS : IsOfType S g 0 0) {C : Set (Set S)}
    (hC : X.IsCutSystem C) (hmin : (ESurface.CutSystem.mk C hC).IsMinimal) :
    ∃ c : Fin g → Set S, C = range c ∧ Injective c ∧ IsConnected (⋃ i, c i)ᶜ := by
  obtain ⟨c, hcC, hci, hconn⟩ := exists_range_subset X hS hC
  refine ⟨c, hcC.antisymm' fun d hd => by_contra fun hdc => ?_, hci, hconn⟩
  have hsub : range c ⊆ C \ {d} := fun x hx => ⟨hcC hx, fun h => hdc (h ▸ hx)⟩
  exact (isMinimal_mk_iff hC).1 hmin d ⟨hd, isCutSystem_of_subset
    (isCutSystem_range X hS (fun i => hC.isSimpleClosedCurve _ (hcC (mem_range_self i)))
      (fun i j hij => hC.pairwise_disjoint (hcC (mem_range_self i)) (hcC (mem_range_self j))
        (hci.ne hij)) hconn) hsub (hC.finite.subset sdiff_subset)
    (fun x hx => hC.isSimpleClosedCurve x hx.1) (fun x hx => hC.disjoint_boundary x hx.1)
    (hC.pairwise_disjoint.mono sdiff_subset)⟩

/-- Different cuts of a minimal system are not isotopic. -/
theorem eq_of_mk_eq (X : ESurface I S) (hS : IsOfType S g 0 0) {C : Set (Set S)}
    (hC : X.IsCutSystem C) (hmin : (ESurface.CutSystem.mk C hC).IsMinimal) {c d : Set S}
    (hc : c ∈ C) (hd : d ∈ C)
    (h : CurveClass.mk c (hC.isSimpleClosedCurve c hc) =
      CurveClass.mk d (hC.isSimpleClosedCurve d hd)) : c = d := by
  obtain ⟨e, rfl, he, hconn⟩ := exists_eq_range X hS hC hmin
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, rfl⟩ := hd
  exact congrArg e (CurveSurgery.curveClass_injective hS
    (fun i => hC.isSimpleClosedCurve _ (mem_range_self i))
    (fun i j hij => hC.pairwise_disjoint (mem_range_self i) (mem_range_self j) (he.ne hij))
    hconn.isPreconnected h)

/-- Isotopic cut systems have cuts in the same isotopy classes. -/
theorem classes_eq_of_mk_eq {X : ESurface I S} {C D : Set (Set S)} {hC : X.IsCutSystem C}
    {hD : X.IsCutSystem D} (h : ESurface.CutSystem.mk C hC = ESurface.CutSystem.mk D hD) :
    classes C = classes D := by
  suffices ∀ {C D : Set (Set S)} {hC : X.IsCutSystem C} {hD : X.IsCutSystem D},
      ESurface.CutSystem.mk C hC = ESurface.CutSystem.mk D hD → classes C ⊆ classes D from
    (this h).antisymm (this h.symm)
  rintro C D hC hD h _ ⟨c, hc, hcs, rfl⟩
  obtain ⟨k, hk, hk0, hkK, hk1⟩ := Quotient.exact h
  have himg : (fun c => k 1 '' c) '' C = D :=
    eq_of_sUnion_eq (hC.image _ (image_boundary X (k 1))) hD (image_sUnion.symm.trans hk1)
  exact ⟨k 1 '' c, himg ▸ mem_image_of_mem _ hc, hcs.image (k 1).isEmbedding,
    (CurveClass.mk_eq_mk_iff.2 ⟨k, hk, hk0, hkK, rfl⟩).symm⟩

/-- The classes of the cuts of a minimal system are a cut system. -/
theorem exists_ofMinimal (X : ESurface I S) (hS : IsOfType S g 0 0)
    (s : {s : X.CutSystem // s.IsMinimal}) :
    ∃ t : CutSystem S g, ∀ C hC, ESurface.CutSystem.mk C hC = s.1 → t.curves = classes C := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨C, hC, rfl, -⟩ := id hs
  obtain ⟨c, rfl, hc, hconn⟩ := exists_eq_range X hS hC hs
  refine ⟨ofCurves hS c (fun i => hC.isSimpleClosedCurve _ (mem_range_self i))
    (fun i j hij => hC.pairwise_disjoint (mem_range_self i) (mem_range_self j) (hc.ne hij)) hconn,
    fun D hD h => ?_⟩
  rw [classes_eq_of_mk_eq h, classes_range fun i => hC.isSimpleClosedCurve _ (mem_range_self i)]
  rfl

/-- Property. In every genus the cut systems of a closed surface are the minimal ones among the
general cut systems of an e-surface: the same sets of isotopy classes occur. -/
theorem range_curves (X : ESurface I S) (hS : IsOfType S g 0 0) :
    range (CutSystem.curves : CutSystem S g → Set (CurveClass S)) =
      {K | ∃ (C : Set (Set S)) (hC : X.IsCutSystem C),
        (ESurface.CutSystem.mk C hC).IsMinimal ∧ classes C = K} := by
  ext K
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨c, hc, hd, hconn, hs⟩ := s.exists_curves
    have hC := isCutSystem_range X hS hc hd hconn
    refine ⟨range c, hC, (isMinimal_mk_iff hC).2 fun d hdc => ?_, (classes_range hc).trans hs.symm⟩
    obtain ⟨e, he, hei, -⟩ := exists_range_subset X hS hdc.2
    have h1 := ncard_le_ncard he (hdc.2.finite)
    have h2 := ncard_sdiff_singleton_lt_of_mem hdc.1 (finite_range c)
    have h3 : (range c).ncard ≤ g := by
      rw [← image_univ]
      exact (ncard_image_le finite_univ).trans (by simp)
    rw [← image_univ (f := e), ncard_image_of_injective _ hei, ncard_univ, Nat.card_fin] at h1
    omega
  · rintro ⟨C, hC, hmin, rfl⟩
    obtain ⟨t, ht⟩ := exists_ofMinimal X hS ⟨_, hmin⟩
    exact ⟨t, ht C hC rfl⟩

/-- Property. The general cut systems come back: on a closed surface they are the finite families
of disjoint curves that contain the curves of a cut system. -/
theorem isCutSystem_iff (X : ESurface I S) (hS : IsOfType S g 0 0) {C : Set (Set S)}
    (hfin : C.Finite) (hC : ∀ c ∈ C, IsSimpleClosedCurve c) (hd : C.Pairwise Disjoint) :
    X.IsCutSystem C ↔ ∃ (s : CutSystem S g) (c : Fin g → Set S), range c ⊆ C ∧
      IsConnected (⋃ i, c i)ᶜ ∧ s.curves = classes (range c) := by
  constructor
  · intro h
    obtain ⟨c, hcC, hci, hconn⟩ := exists_range_subset X hS h
    have hc := fun i => hC _ (hcC (mem_range_self i))
    exact ⟨ofCurves hS c hc (fun i j hij => hd (hcC (mem_range_self i)) (hcC (mem_range_self j))
      (hci.ne hij)) hconn, c, hcC, hconn, (classes_range hc).symm⟩
  · rintro ⟨s, c, hcC, hconn, hs⟩
    have hc := fun i => hC _ (hcC (mem_range_self i))
    have hci : Injective c := by
      have h1 := s.ncard_curves
      rw [hs, classes_range hc, ← image_univ] at h1
      have h2 := (ncard_image_iff finite_univ).1 (h1.trans (by simp))
      exact fun i j h => h2 (mem_univ i) (mem_univ j) (by simp only [h])
    exact isCutSystem_of_subset (isCutSystem_range X hS hc (fun i j hij =>
      hd (hcC (mem_range_self i)) (hcC (mem_range_self j)) (hci.ne hij)) hconn) hcC hfin hC
      (by simp [boundary_eq_empty X hS]) hd

end Closed

end

end Surface.CutSystemSanity
