import Canon.Skein.Teichmuller.Higher.Lamination
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Canon.Topology.Surface.MarkedSurface.Triangulation
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section

open Set Filter Topology

namespace PuncturedSurface.Sanity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (Sp : PuncturedSurface 𝓜 F) (o : DiscOrientation Sp.carrier)

/-- The presentation with no leaves and hole orientations `ε`. -/
def emptyLamination (ε : Sp.punctures → ℤˣ) : Sp.FiniteXLamination where
  leaves := ∅
  weight := 0
  orientation := ε
  isLeaf := by simp
  weight_pos := by simp
  pairwiseDisjoint := by simp

variable {Sp} in
/-- The presentation `L` with every weight multiplied by `r > 0`. -/
def scale (r : ℝ) (hr : 0 < r) (L : Sp.FiniteXLamination) : Sp.FiniteXLamination where
  leaves := L.leaves
  weight := fun C => r * L.weight C
  orientation := L.orientation
  isLeaf := L.isLeaf
  weight_pos := fun C hC => mul_pos hr (L.weight_pos C hC)
  pairwiseDisjoint := L.pairwiseDisjoint

variable {Sp} in
/-- The presentation `L` with only the leaves in `s ⊆ L.leaves`. -/
def restrict (L : Sp.FiniteXLamination) (s : Finset (Set Sp.carrier)) (hs : s ⊆ L.leaves) :
    Sp.FiniteXLamination where
  leaves := s
  weight := L.weight
  orientation := L.orientation
  isLeaf C hC := L.isLeaf C (hs hC)
  weight_pos C hC := L.weight_pos C (hs hC)
  pairwiseDisjoint := L.pairwiseDisjoint.subset (by exact_mod_cast hs)

/-- The once-punctured torus cut into two triangles: two faces, side `i` of each carrying the edge
`i` (the unit square cut along its diagonal). -/
abbrev torusΔ : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The faces and entry sides of the meridian `{-1} × S¹`: bottom of face `0`, diagonal of face
`1`. -/
def meridianEntry (k : ℤ) : Fin 2 × Fin 3 := if k % 2 = 0 then (0, 0) else (1, 2)

/-- The turns of the meridian: left in face `0`, right in face `1`. -/
def meridianTurn (k : ℤ) : Bool := decide (k % 2 = 0)

/-- With no leaves the hole orientations are not recorded (FG Def. 12.2 b): all empty
presentations give one finite real X-lamination.
Catalogue: qt-def-finite-real-x-lamination. -/
theorem mk_emptyLamination_eq (ε ε' : Sp.punctures → ℤˣ) :
    (Quot.mk _ (emptyLamination Sp ε) : Sp.FiniteRealXLamination) =
      Quot.mk _ (emptyLamination Sp ε') :=
  Quot.sound (Or.inr (Or.inr (Or.inr ⟨rfl, by simp [emptyLamination],
    by simp [emptyLamination]⟩)))

/-- Removing a leaf retractable to a hole does not change the finite real X-lamination.
Catalogue: qt-def-finite-real-x-lamination. -/
theorem mk_eq_of_erase_removable (L L' : Sp.FiniteXLamination) (C : Set Sp.carrier)
    (hC : C ∈ L.leaves) (hr : Sp.IsRemovableLeaf C) (h₁ : L'.leaves = L.leaves.erase C)
    (h₂ : ∀ D ∈ L'.leaves, L'.weight D = L.weight D) (h₃ : L'.orientation = L.orientation) :
    (Quot.mk _ L : Sp.FiniteRealXLamination) = Quot.mk _ L' :=
  Quot.sound (Or.inr (Or.inl ⟨C, hC, hr, h₁, h₂, h₃⟩))

/-- A simple closed curve in `S` is not the trace of an arc between holes: it is compact, so its
closure in `S̄` misses the punctures, while a hole arc accumulates at its end holes.
Catalogue: qt-def-finite-real-x-lamination. -/
theorem not_isHoleArc_of_isSimpleClosedCurve (C : Set Sp.carrier) (hC : Surface.IsSimpleClosedCurve C) :
    ¬ Sp.IsHoleArc C := by
  rintro ⟨a, ha, -, hCa⟩
  obtain ⟨γ, hγ, rfl⟩ := hC
  have := Sp.t2Space
  have hK : IsClosed (Subtype.val '' range γ : Set F) :=
    ((isCompact_range hγ.continuous).image continuous_subtype_val).isClosed
  have hsub : a '' Ioo 0 1 ⊆ Subtype.val '' range γ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hCa]
    refine ⟨mem_range_self t, fun hp => ?_⟩
    rcases (ha t).1 hp with h | h
    · exact ht.1.ne' h
    · exact ht.2.ne h
  have h0 : (0 : unitInterval) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.2 zero_le_one
  obtain ⟨x, -, hx⟩ := hK.closure_subset (closure_mono hsub (mem_closure_image
    a.continuous.continuousAt h0))
  exact x.2 (hx ▸ (ha 0).2 (Or.inl rfl))

/-- The empty finite real X-lamination is special (vacuously).
Catalogue: qt-def-special-real-x-lamination. -/
theorem isSpecial_empty (ε : Sp.punctures → ℤˣ) :
    FiniteRealXLamination.IsSpecial (Quot.mk _ (emptyLamination Sp ε)) :=
  ⟨_, rfl, by simp [emptyLamination]⟩

/-- A presentation all of whose leaves are arcs between holes is special.
Catalogue: qt-def-special-real-x-lamination. -/
theorem isSpecial_mk_of_isHoleArc (L : Sp.FiniteXLamination)
    (h : ∀ C ∈ L.leaves, Sp.IsHoleArc C) :
    FiniteRealXLamination.IsSpecial (Quot.mk _ L) :=
  ⟨L, rfl, h⟩

/-- A presentation whose leaves are arcs between holes or leaves retractable to a hole is special:
deleting the retractable non-arc leaves one at a time (relation of FG Def. 12.2) leaves arcs only.
Catalogue: qt-def-special-real-x-lamination. -/
theorem isSpecial_mk_of_isHoleArc_or_isRemovableLeaf (L : Sp.FiniteXLamination)
    (h : ∀ C ∈ L.leaves, Sp.IsHoleArc C ∨ Sp.IsRemovableLeaf C) :
    FiniteRealXLamination.IsSpecial (Quot.mk _ L) := by
  classical
  suffices H : ∀ n (s : Finset (Set Sp.carrier)) (hs : s ⊆ L.leaves),
      (s.filter fun C => ¬ Sp.IsHoleArc C).card = n →
        FiniteRealXLamination.IsSpecial (Quot.mk _ (restrict L s hs)) from
    H _ L.leaves subset_rfl rfl
  intro n
  induction n with
  | zero =>
    intro s hs hn
    refine ⟨restrict L s hs, rfl, fun C hC => ?_⟩
    by_contra hC'
    exact Finset.notMem_empty C (Finset.card_eq_zero.1 hn ▸ Finset.mem_filter.2 ⟨hC, hC'⟩)
  | succ n ih =>
    intro s hs hn
    obtain ⟨C, hC⟩ := Finset.card_pos.1 (by rw [hn]; exact n.succ_pos)
    obtain ⟨hCs, hCa⟩ := Finset.mem_filter.1 hC
    have hr : Sp.IsRemovableLeaf C := (h C (hs hCs)).resolve_left hCa
    have hs' : s.erase C ⊆ L.leaves := (Finset.erase_subset C s).trans hs
    have e : (Quot.mk _ (restrict L s hs) : Sp.FiniteRealXLamination) =
        Quot.mk _ (restrict L (s.erase C) hs') :=
      Quot.sound (Or.inr (Or.inl ⟨C, hCs, hr, rfl, fun _ _ => rfl, rfl⟩))
    rw [e]
    refine ih _ hs' ?_
    rw [Finset.filter_erase, Finset.card_erase_of_mem hC, hn, Nat.add_sub_cancel]

/-- A leaf wound in the induced directions at both ends (left turns out of its first hole, right
turns into its last) and crossing one edge between the two spirals has coordinate `+1` at that edge
and `0` elsewhere (FG §14.3, Fig. 14.1).
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem diagonalCount_spiral (Δ : CombinatorialTriangulation) (entry : ℤ → Δ.Face × Fin 3)
    (e : Δ.Edge) :
    Δ.diagonalCount 0 entry (fun k => decide (k < 0)) e =
      if Δ.side (Δ.exitSide (entry (-1)) true).1 (Δ.exitSide (entry (-1)) true).2 = e then 1
      else 0 := by
  unfold CombinatorialTriangulation.diagonalCount
  simp only [true_or, finsum_true]
  rw [finsum_eq_single _ (-1)]
  · simp
  · intro k hk
    by_cases h : k < 0
    · have h' : k + 1 < 0 := by omega
      simp [h, h']
    · have h' : ¬ k + 1 < 0 := by omega
      simp [h, h']

/-- A path turning always the same way (around one hole) runs diagonally along no edge: its
coordinates vanish.
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem diagonalCount_const (Δ : CombinatorialTriangulation) (N : ℕ)
    (entry : ℤ → Δ.Face × Fin 3) (b : Bool) (e : Δ.Edge) :
    Δ.diagonalCount N entry (fun _ => b) e = 0 := by
  simp [CombinatorialTriangulation.diagonalCount]

/-- The meridian `{-1} × S¹` of the once-punctured torus, read in the dual graph of the
two-triangle ideal triangulation (period `2`: left in face `0`, right in face `1`), has coordinate
`+1` at the diagonal (edge `2`), `-1` at the bottom (edge `0`) and `0` at the side (edge `1`).
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem diagonalCount_meridian (e : Fin 3) :
    torusΔ.diagonalCount 2 meridianEntry meridianTurn e =
      if e = 2 then 1 else if e = 0 then -1 else 0 := by
  unfold CombinatorialTriangulation.diagonalCount
  simp only [finsum_eq_if]
  rw [finsum_eq_sum_of_support_subset _ (s := ({0, 1} : Finset ℤ)) fun k hk => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
    obtain ⟨hk, -⟩ := hk
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    omega]
  rw [Finset.sum_pair zero_ne_one]
  fin_cases e <;> simp [meridianEntry, meridianTurn, CombinatorialTriangulation.exitSide]

/-- An arc wound in the induced directions at both ends (`ε = 1`: out of its first hole by left
turns, into its last by right turns) turns left then right at some step: it runs diagonally along
some edge with a `+1` passage (FG §14.3, the half of FG Lemma 14.2 saying `π₂` is onto for arcs).
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem WoundPath.exists_turn_left_right {T : Sp.IdealTriangulation} {C : Set Sp.carrier}
    (w : WoundPath T 1 C) (h0 : w.period = 0) :
    ∃ k, w.turn k = true ∧ w.turn (k + 1) = false := by
  have hw := w.winds
  rw [if_pos h0] at hw
  obtain ⟨-, -, -, q, p, -, -, htop, hbot, -⟩ := hw
  simp only [Pi.one_apply, decide_true, Bool.not_true] at htop hbot
  obtain ⟨a, ha⟩ := eventually_atBot.1 hbot
  obtain ⟨b, hb⟩ := eventually_atTop.1 htop
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hall : ∀ n : ℕ, w.turn (a + n) = true := by
    intro n
    induction n with
    | zero => simpa using ha a le_rfl
    | succ n ih =>
      have := hne _ ih
      push_cast
      rw [← add_assoc]
      simpa using this
  have hb' := hb (max a b) (le_max_right _ _)
  have ha' := hall (max a b - a).toNat
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at ha'
  rw [ha'] at hb'
  exact Bool.noConfusion hb'

variable {Sp} in
/-- Isotopic leaves have the same coordinates: the isotopy class of `h '' C` is that of `C`.
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem leafCoordinate_image (T : Sp.IdealTriangulation) (ε : Sp.punctures → ℤˣ)
    (C : Set Sp.carrier) (h : Sp.carrier ≃ₜ Sp.carrier)
    (hh : h ∈
      Subgroup.normalClosure {f : Sp.carrier ≃ₜ Sp.carrier | (Homeomorph.refl _).IsotopicB f})
    (e : T.1.Edge) : leafCoordinate T ε (h '' C) e = leafCoordinate T ε C e := by
  have hc : Sp.isotopyClass (h '' C) = Sp.isotopyClass C := by
    ext D
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g * h, mul_mem hg hh, by rw [image_image]; rfl⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g * h⁻¹, mul_mem hg (inv_mem hh), ?_⟩
      rw [image_image]
      exact image_congr fun x _ => by simp [Homeomorph.mul_apply]
  unfold leafCoordinate
  rw [hc]

/-- The X-coordinates are invariant under the isotopy relation of `Move` (the presentation
moved by a homeomorphism isotopic to the identity, weights carried along).
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem xCoordinate_eq_of_move_isotopy (L L' : Sp.FiniteXLamination)
    (hm : ∃ h ∈
        Subgroup.normalClosure {f : Sp.carrier ≃ₜ Sp.carrier | (Homeomorph.refl _).IsotopicB f},
      L'.leaves = L.leaves.image (h '' ·) ∧
      (∀ C ∈ L.leaves, L'.weight (h '' C) = L.weight C) ∧ L'.orientation = L.orientation)
    (T : Sp.IdealTriangulation) (η : Sp.punctures → ℤˣ) (e : T.1.Edge) :
    L'.xCoordinate T η e = L.xCoordinate T η e := by
  classical
  obtain ⟨h, hh, h₁, h₂, h₃⟩ := hm
  unfold FiniteXLamination.xCoordinate
  rw [h₁, h₃, Finset.sum_image (h.injective.image_injective.injOn)]
  exact Finset.sum_congr rfl fun C hC => by rw [h₂ C hC, leafCoordinate_image T _ C h hh]

/-- Multiplying all weights by `r > 0` multiplies all coordinates by `r`.
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem xCoordinate_scale (r : ℝ) (hr : 0 < r) (L : Sp.FiniteXLamination)
    (T : Sp.IdealTriangulation) (o : Sp.punctures → ℤˣ) (e : T.1.Edge) :
    (scale r hr L).xCoordinate T o e = r * L.xCoordinate T o e := by
  simp [FiniteXLamination.xCoordinate, scale, Finset.mul_sum, mul_assoc]

/-- The empty lamination has all coordinates zero.
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem xCoordinate_empty (ε : Sp.punctures → ℤˣ) (T : Sp.IdealTriangulation)
    (o : Sp.punctures → ℤˣ) (e : T.1.Edge) : (emptyLamination Sp ε).xCoordinate T o e = 0 := by
  simp [FiniteXLamination.xCoordinate, emptyLamination]

/-- An edge along which no leaf runs diagonally carries the coordinate `0` in the standard chart.
Catalogue: qt-def-incidence-correspondence-between-edges-of-the-dual-graph-and. -/
theorem xCoordinate_eq_zero_of_notMem_incidence (L : Sp.FiniteXLamination)
    (T : Sp.IdealTriangulation) (e : T.1.Edge) (h : ∀ α, (e, α) ∉ L.incidence T) :
    L.xCoordinate T 1 e = 0 := by
  unfold FiniteXLamination.xCoordinate
  refine Finset.sum_eq_zero fun C hC => ?_
  rw [one_mul]
  suffices hz : leafCoordinate T L.orientation C e = 0 by simp [hz]
  unfold leafCoordinate
  split_ifs with hw
  · apply finsum_eq_zero_of_forall_eq_zero
    intro k
    rw [finsum_eq_if]
    set w := Classical.choice hw
    by_cases hs : T.1.side (T.1.exitSide (w.2.entry k) (w.2.turn k)).1
        (T.1.exitSide (w.2.entry k) (w.2.turn k)).2 = e
    · have ht : w.2.turn k = w.2.turn (k + 1) := by
        by_contra hne
        exact h ⟨C, hC⟩ ⟨w.1.1, w.1.2, w.2, k, hs, hne⟩
      simp only [hs, ite_true]
      rw [ht, sub_self, ite_self]
    · simp [hs]
  · rfl

/-- Only interior edges are run along diagonally: a wound path leaves each face through a side
paired with a different side, so an edge of the incidence carries two sides.
Catalogue: qt-def-incidence-correspondence-between-edges-of-the-dual-graph-and. -/
theorem isInteriorEdge_of_mem_incidence (L : Sp.FiniteXLamination) (T : Sp.IdealTriangulation)
    (x : T.1.Edge × L.leaves) (hx : x ∈ L.incidence T) : T.1.IsInteriorEdge x.1 := by
  obtain ⟨D, -, w, k, hs, -⟩ := hx
  obtain ⟨hn, hne⟩ := w.next k
  set p := T.1.exitSide (w.entry k) (w.turn k)
  have hp : T.1.dualPairing p ≠ p := hn ▸ hne
  unfold CombinatorialTriangulation.dualPairing at hp
  split_ifs at hp with h
  · obtain ⟨hq, hq'⟩ := h.choose_spec
    have hcard := T.1.card_side x.1
    rw [← hs] at hcard ⊢
    unfold CombinatorialTriangulation.IsInteriorEdge
    have h2 : 1 < Nat.card {q : T.1.Face × Fin 3 // T.1.side q.1 q.2 = T.1.side p.1 p.2} := by
      have : Finite {q : T.1.Face × Fin 3 // T.1.side q.1 q.2 = T.1.side p.1 p.2} := by
        by_contra hinf
        rw [not_finite_iff_infinite] at hinf
        rw [Nat.card_eq_zero_of_infinite] at hcard
        simp at hcard
      exact Finite.one_lt_card_iff_nontrivial.2
        ⟨⟨⟨p, rfl⟩, ⟨h.choose, hq'⟩, fun e => hq (congrArg Subtype.val e).symm⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcard
    omega
  · exact absurd rfl hp

/-- A presentation is exactly its leaves, weights and hole orientations subject to three
conditions, the last of which is that the leaves are mutually non-intersecting: the constructor
takes the disjointness of the leaves as an argument. Catches a presentation whose leaves may cross.
Catalogue: qt-def-finite-real-x-lamination. -/
theorem finiteXLamination_mk_eq_mk_iff {l l' : Finset (Set Sp.carrier)}
    {w w' : Set Sp.carrier → ℝ} {ε ε' : Sp.punctures → ℤˣ}
    (hl : ∀ C ∈ l, Sp.IsHoleArc C ∨ Surface.IsSimpleClosedCurve C) (hw : ∀ C ∈ l, 0 < w C)
    (hd : (l : Set (Set Sp.carrier)).PairwiseDisjoint id)
    (hl' : ∀ C ∈ l', Sp.IsHoleArc C ∨ Surface.IsSimpleClosedCurve C) (hw' : ∀ C ∈ l', 0 < w' C)
    (hd' : (l' : Set (Set Sp.carrier)).PairwiseDisjoint id) :
    FiniteXLamination.mk l w ε hl hw hd = FiniteXLamination.mk l' w' ε' hl' hw' hd' ↔
      l = l' ∧ w = w' ∧ ε = ε' := by
  constructor
  · intro h
    injection h with h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

namespace TorusWitness

open Real
open scoped Manifold

/-- The torus. -/
abbrev Torus : Type := Circle × Circle

/-- The once-punctured torus `S¹ × S¹ ∖ {(1, 1)}`. -/
def torusPunctured : PuncturedSurface ((𝓡 1).prod (𝓡 1)) Torus where
  punctures := {(1, 1)}
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

/-- `s ↦ e^{2πis}`. -/
def ang (s : ℝ) : Circle := Circle.exp (2 * π * s)

theorem ang_half : ang (1 / 2) = -1 := by
  refine Subtype.ext ?_
  rw [ang, Circle.coe_exp, show (2 * π * (1 / 2) : ℝ) = π by ring]
  simp [Complex.exp_pi_mul_I]

theorem mem_carrier {z : Torus} : z ∈ torusPunctured.carrier ↔ z ≠ (1, 1) := by
  simp [PuncturedSurface.carrier, torusPunctured]

theorem meridian_mem (z : Circle) : (ang (1 / 2), z) ∈ torusPunctured.carrier := by
  rw [mem_carrier, ang_half]
  intro h
  have h1 := congrArg (fun w : Circle => (w : ℂ)) (congrArg Prod.fst h)
  norm_num at h1

/-- The meridian `z ↦ (-1, z)` of the punctured torus. -/
def meridianMap : C(Circle, torusPunctured.carrier) where
  toFun z := ⟨(ang (1 / 2), z), meridian_mem z⟩
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _

theorem isEmbedding_meridianMap : IsEmbedding meridianMap := by
  have : T2Space torusPunctured.carrier := inferInstance
  refine (meridianMap.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  exact congrArg Prod.snd (congrArg Subtype.val h)

/-- The meridian `{-1} × S¹`, a simple closed curve in the punctured torus. -/
def meridian : Set torusPunctured.carrier := range meridianMap

theorem isSimpleClosedCurve_meridian : Surface.IsSimpleClosedCurve meridian :=
  ⟨meridianMap, isEmbedding_meridianMap, rfl⟩

open unitInterval CombinatorialTriangulation

section Winding

open Set Real

/-- The point `1/2` of `[0,1]`. -/
def half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `Circle.exp : ℝ → S¹` is a covering map. -/
theorem isCoveringMap_circleExp : IsCoveringMap Circle.exp := by
  have := (AddCircle.isCoveringMap_coe (2 * π)).homeomorph_comp AddCircle.homeomorphCircle'
  convert this using 1
  funext x
  exact (AddCircle.homeomorphCircle'_apply_mk x).symm

/-- Lifts along `Circle.exp` of the same point differ by a multiple of `2π`. -/
theorem exists_sub_eq_zmul {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    ∃ m : ℤ, a - b = m * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨m, by rw [hm]; ring⟩

/-- The direction `z / ‖z‖` of a nowhere-zero continuous map to `ℂ`. -/
def normC {Y : Type*} [TopologicalSpace Y] (F : C(Y, ℂ)) (hF : ∀ y, F y ≠ 0) : C(Y, Circle) where
  toFun y := ⟨F y / ‖F y‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hF y))])⟩
  continuous_toFun := continuous_induced_rng.2 <|
    F.continuous.div (Complex.continuous_ofReal.comp F.continuous.norm) fun y => by
      exact_mod_cast norm_ne_zero_iff.2 (hF y)

theorem normC_mul {Y : Type*} [TopologicalSpace Y] (F : C(Y, ℂ)) (hF : ∀ y, F y ≠ 0) (y : Y) :
    (normC F hF y : ℂ) * ‖F y‖ = F y :=
  div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hF y))

end Winding

theorem continuous_ang : Continuous ang := Circle.exp.continuous.comp (by fun_prop)

theorem ang_zero : ang 0 = 1 := by simp [ang]

theorem ang_one : ang 1 = 1 := by simp [ang]

theorem ang_eq_iff {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    ang s = ang s' ↔ s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have e : s = s' + m := by nlinarith [pi_pos]
    have h1 : (m : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
    have h2 : -1 ≤ (m : ℝ) := by linarith [hs.1, hs'.2]
    have h1' : m ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ m := by exact_mod_cast h2
    interval_cases m
    · right; left; constructor <;> push_cast at e <;> linarith [hs.1, hs'.2]
    · left; simpa using e
    · right; right; constructor <;> push_cast at e <;> linarith [hs.2, hs'.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [ang_zero, ang_one]
    · rw [ang_zero, ang_one]

theorem ang_eq_one_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ang s = 1 ↔ s = 0 ∨ s = 1 := by
  rw [← ang_zero, ang_eq_iff hs ⟨le_rfl, zero_le_one⟩]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact absurd h zero_ne_one
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

theorem exists_ang (a : Circle) : ∃ s ∈ Ico (0 : ℝ) 1, ang s = a := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
  refine ⟨Int.fract (θ / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩⟩
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- The point of the square hit by the point `x` of face `f`. -/
def sq (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  if f = 0 then (x.1 1 + x.1 2, x.1 2) else (x.1 0, 1 - x.1 2)

theorem sq_zero (x : stdSimplex ℝ (Fin 3)) : sq 0 x = (x.1 1 + x.1 2, x.1 2) := rfl

theorem sq_one (x : stdSimplex ℝ (Fin 3)) : sq 1 x = (x.1 0, 1 - x.1 2) := rfl

theorem sum_three (x : stdSimplex ℝ (Fin 3)) : x.1 0 + x.1 1 + x.1 2 = 1 := by
  have := x.2.2
  rwa [Fin.sum_univ_three] at this

/-- The gluing of the two faces onto the torus, vertices included. -/
def torusMap : C(Σ _ : Fin 2, stdSimplex ℝ (Fin 3), Torus) where
  toFun p := (ang (sq p.1 p.2).1, ang (sq p.1 p.2).2)
  continuous_toFun := by
    refine continuous_sigma fun f => ?_
    have hc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    fin_cases f
    · exact (continuous_ang.comp ((hc 1).add (hc 2))).prodMk (continuous_ang.comp (hc 2))
    · exact (continuous_ang.comp (hc 0)).prodMk
        (continuous_ang.comp (continuous_const.sub (hc 2)))

theorem torusMap_apply (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    torusMap ⟨f, x⟩ = (ang (sq f x).1, ang (sq f x).2) := rfl

/-- A vertex of a face is sent to the puncture. -/
theorem torusMap_vertex (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) {j : Fin 3} (hj : x.1 j = 1) :
    torusMap ⟨f, x⟩ = (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  fin_cases f <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;>
    simp only [sq_zero, sq_one] <;>
    first
    | (rw [show x.1 1 + x.1 2 = 0 by linarith, show x.1 2 = 0 by linarith, ang_zero])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, show x.1 2 = 0 by linarith, ang_zero, ang_one])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, hj, ang_one])
    | (rw [hj, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_one])
    | (rw [show x.1 0 = 0 by linarith, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_zero, ang_one])
    | (rw [show x.1 0 = 0 by linarith, hj, sub_self, ang_zero])

/-- Only the vertices of the faces are sent to the puncture. -/
theorem torusMap_ne (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) (hx : ∀ j, x.1 j ≠ 1) :
    torusMap ⟨f, x⟩ ≠ (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  intro h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 0 (by linarith)
    · exact hx 2 hb
    · exact hx 1 (by linarith)
    · exact hx 2 hb
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 2 (by linarith)
    · exact hx 1 (by linarith)
    · exact hx 0 ha
    · exact hx 0 ha

theorem ang_eq_of {s s' : ℝ} (h : s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0)) :
    ang s = ang s' := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [ang_zero, ang_one]
  · rw [ang_zero, ang_one]

/-- The point `(a, b, c)` of the triangle. -/
def mk3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    stdSimplex ℝ (Fin 3) :=
  ⟨![a, b, c], fun j => by fin_cases j <;> simpa, by simpa [Fin.sum_univ_three] using h⟩

theorem ext3 {x y : stdSimplex ℝ (Fin 3)} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1)
    (h2 : x.1 2 = y.1 2) : x = y :=
  Subtype.ext (funext fun j => by fin_cases j <;> assumption)

/-- The faces minus their vertices inside the faces. -/
def incl : torusΔ.CutSurface → Σ _ : Fin 2, stdSimplex ℝ (Fin 3) :=
  Sigma.map id fun _ => Subtype.val

theorem isInducing_incl : IsInducing incl :=
  (isInducing_sigmaMap Function.injective_id).2 fun _ => IsInducing.subtypeVal

theorem mem_range_incl {k : Σ _ : Fin 2, stdSimplex ℝ (Fin 3)} (hk : torusMap k ≠ (1, 1)) :
    k ∈ range incl :=
  ⟨⟨k.1, k.2, fun _ hj => hk (torusMap_vertex k.1 k.2 hj)⟩, rfl⟩

/-- The gluing map of the two ideal triangles onto the once-punctured torus. -/
def realMap : C(torusΔ.CutSurface, torusPunctured.carrier) where
  toFun p := ⟨torusMap (incl p), mem_carrier.2 (torusMap_ne p.1 p.2.1 p.2.2)⟩
  continuous_toFun := (torusMap.continuous.comp
    (continuous_sigma_map.2 fun _ => continuous_subtype_val)).subtype_mk _

theorem isClosedMap_realMap : IsClosedMap realMap := by
  intro C hC
  have hCK : C = incl ⁻¹' closure (incl '' C) := by
    rw [← isInducing_incl.closure_eq_preimage_closure_image, hC.closure_eq]
  have e : realMap '' C = Subtype.val ⁻¹' (torusMap '' closure (incl '' C)) := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨incl c, (Set.ext_iff.1 hCK c).1 hc, rfl⟩
    · rintro ⟨k, hk, hkz⟩
      obtain ⟨c, rfl⟩ := mem_range_incl (hkz ▸ mem_carrier.1 z.2)
      exact ⟨c, (Set.ext_iff.1 hCK c).2 hk, Subtype.ext hkz⟩
  rw [e]
  exact (isClosed_closure.isCompact.image torusMap.continuous).isClosed.preimage
    continuous_subtype_val

theorem realMap_surjective : Function.Surjective realMap := by
  rintro ⟨⟨a, b⟩, hz⟩
  rw [mem_carrier] at hz
  obtain ⟨s, hs, rfl⟩ := exists_ang a
  obtain ⟨t, ht, rfl⟩ := exists_ang b
  have hst : ¬ (s = 0 ∧ t = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hz (by rw [ang_zero])
  rcases le_or_gt t s with h | h
  · refine ⟨⟨0, mk3 (1 - s) (s - t) t (by linarith [hs.2]) (by linarith) ht.1 (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · exact hst ⟨by linarith, by linarith [ht.1]⟩
      · linarith [hs.2, ht.1]
      · linarith [ht.2]
    · refine Subtype.ext ?_
      change torusMap ⟨0, _⟩ = _
      rw [torusMap_apply, sq_zero]
      simp [mk3]
  · refine ⟨⟨1, mk3 s (t - s) (1 - t) hs.1 (by linarith) (by linarith [ht.2]) (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · linarith [hs.2]
      · linarith [ht.2, hs.1]
      · linarith [hs.1]
    · refine Subtype.ext ?_
      change torusMap ⟨1, _⟩ = _
      rw [torusMap_apply, sq_one]
      simp [mk3]

theorem eq_of_torusMap_eq {f : Fin 2} {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (hy : ∀ j, y.1 j ≠ 1) (h : torusMap ⟨f, x⟩ = torusMap ⟨f, y⟩) : x = y := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨ha, -⟩ | ⟨-, ha⟩
    · rcases hb with hb | ⟨-, hb⟩ | ⟨hb, -⟩
      · exact ext3 (by linarith) (by linarith) hb
      · exact absurd hb (hy 2)
      · exact absurd hb (hx 2)
    · exact absurd (by linarith) (hx 0)
    · exact absurd (by linarith) (hy 0)
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨-, ha⟩ | ⟨ha, -⟩
    · rcases hb with hb | ⟨hb, -⟩ | ⟨-, hb⟩
      · exact ext3 ha (by linarith) (by linarith)
      · exact absurd (by linarith) (hx 2)
      · exact absurd (by linarith) (hy 2)
    · exact absurd ha (hy 0)
    · exact absurd ha (hx 0)

theorem glue_of_torusMap_eq {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (h : torusMap ⟨0, x⟩ = torusMap ⟨1, y⟩) :
    ∃ i t, x = triangleEdge i t ∧ y = triangleEdge i (σ t) := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
  rcases ha with ha | ⟨ha, -⟩ | ⟨ha, ha'⟩
  · rcases hb with hb | ⟨hb, hb'⟩ | ⟨hb, -⟩
    · refine ⟨2, ⟨x.1 0, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · refine ⟨0, ⟨x.1 1, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd hb (hx 2)
  · exact absurd (by linarith) (hx 0)
  · rcases hb with hb | ⟨hb, -⟩ | ⟨hb, -⟩
    · refine ⟨1, ⟨x.1 2, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd (by linarith) (hx 1)
    · exact absurd hb (hx 2)

/-- Glued sides have one image on the torus. -/
theorem torusMap_triangleEdge (i : Fin 3) (t : I) :
    torusMap ⟨0, triangleEdge i t⟩ = torusMap ⟨1, triangleEdge i (σ t)⟩ := by
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one, Prod.mk.injEq]
  refine ⟨ang_eq_of ?_, ang_eq_of ?_⟩ <;> fin_cases i <;> simp [triangleEdge]

/-- The once-punctured torus is glued from two ideal triangles along three edges. -/
def torusRealization : torusΔ.IdealRealization torusPunctured.carrier where
  toFun := realMap
  isQuotientMap := isClosedMap_realMap.isQuotientMap realMap.continuous realMap_surjective
  apply_eq_iff p q := by
    constructor
    · intro h
      have h' : torusMap (incl p) = torusMap (incl q) := congrArg Subtype.val h
      obtain ⟨f, x, hx⟩ := p
      obtain ⟨g, y, hy⟩ := q
      change torusMap ⟨f, x⟩ = torusMap ⟨g, y⟩ at h'
      fin_cases f <;> fin_cases g
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
      · obtain ⟨i, t, hxi, hyi⟩ := glue_of_torusMap_eq hx h'
        exact .rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e), rfl,
          rfl, hxi, rfl, hyi⟩
      · obtain ⟨i, t, hyi, hxi⟩ := glue_of_torusMap_eq hy h'.symm
        exact .symm _ _ (.rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e),
          rfl, rfl, hyi, rfl, hxi⟩)
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
    · intro h
      induction h with
      | rel a b hab =>
        obtain ⟨f, g, i, j, t, hne, hs, ha, hta, hb, htb⟩ := hab
        change i = j at hs
        subst hs
        obtain ⟨f', a⟩ := a
        obtain ⟨g', b⟩ := b
        obtain rfl : f' = f := ha
        obtain rfl : g' = g := hb
        refine Subtype.ext ?_
        change torusMap ⟨f', a.1⟩ = torusMap ⟨g', b.1⟩
        rw [hta, htb]
        fin_cases f' <;> fin_cases g'
        · exact absurd rfl hne
        · exact torusMap_triangleEdge i t
        · rw [← symm_symm t, symm_symm (σ t)]
          exact (torusMap_triangleEdge i (σ t)).symm
        · exact absurd rfl hne
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The ideal triangulation of the once-punctured torus by two triangles and three edges. -/
def torusIdealTriangulation : torusPunctured.IdealTriangulation := ⟨torusΔ, torusRealization⟩

/-- The meridian run upwards at unit speed: `s ↦ (-1, e^{2πis})`. -/
def meridianCurve (s : ℝ) : torusPunctured.carrier := meridianMap (ang s)

/-- The crossings happen at the half-integers. -/
def meridianTime (k : ℤ) : ℝ := k / 2

theorem dualPairing_torus (f : Fin 2) (i : Fin 3) : torusΔ.dualPairing (f, i) = (1 - f, i) := by
  unfold CombinatorialTriangulation.dualPairing
  have hex : ∃ q : Fin 2 × Fin 3, q ≠ (f, i) ∧ torusΔ.side q.1 q.2 = torusΔ.side f i :=
    ⟨(1 - f, i), by fin_cases f <;> simp, rfl⟩
  rw [dif_pos hex]
  obtain ⟨hne, hs⟩ := hex.choose_spec
  generalize hex.choose = q at hne hs ⊢
  obtain ⟨g, j⟩ := q
  change j = i at hs
  subst hs
  fin_cases f <;> fin_cases g <;> simp_all

/-- The clamped parameter in a face, from `0` to `1/2`. -/
def clampHalf (u : ℝ) : ℝ := max 0 (min (1 / 2) u)

theorem clampHalf_nonneg (u : ℝ) : 0 ≤ clampHalf u := le_max_left _ _

theorem clampHalf_le (u : ℝ) : clampHalf u ≤ 1 / 2 :=
  max_le (by norm_num) (min_le_left _ _)

theorem clampHalf_eq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : clampHalf u = u := by
  rw [clampHalf, min_eq_right h1, max_eq_right h0]

theorem continuous_clampHalf : Continuous clampHalf := by
  unfold clampHalf; fun_prop

/-- The point `(1/2, 1/2 - u, u)` of face `0`. -/
def pt0 (u : ℝ) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨mk3 (1 / 2) (1 / 2 - clampHalf u) (clampHalf u) (by norm_num)
    (by linarith [clampHalf_le u]) (clampHalf_nonneg u) (by ring), fun j => by
      have := clampHalf_nonneg u; have := clampHalf_le u
      fin_cases j <;> simp [mk3] <;> linarith⟩

/-- The point `(1/2, u, 1/2 - u)` of face `1`. -/
def pt1 (u : ℝ) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨mk3 (1 / 2) (clampHalf u) (1 / 2 - clampHalf u) (by norm_num) (clampHalf_nonneg u)
    (by linarith [clampHalf_le u]) (by ring), fun j => by
      have := clampHalf_nonneg u; have := clampHalf_le u
      fin_cases j <;> simp [mk3] <;> linarith⟩

theorem continuous_pt0 : Continuous pt0 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine continuous_pi fun j => ?_
  fin_cases j <;>
    first
    | exact continuous_const
    | exact continuous_clampHalf
    | exact continuous_const.sub continuous_clampHalf

theorem continuous_pt1 : Continuous pt1 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine continuous_pi fun j => ?_
  fin_cases j <;>
    first
    | exact continuous_const
    | exact continuous_clampHalf
    | exact continuous_const.sub continuous_clampHalf

theorem clampHalf_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) : 0 < clampHalf u := by
  rw [clampHalf_eq h0.le h1.le]; exact h0

theorem clampHalf_lt {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) : clampHalf u < 1 / 2 := by
  rw [clampHalf_eq h0.le h1.le]; exact h1

theorem pt0_zero_mem : (pt0 0).1 ∈ idealTriangleSide 0 :=
  ⟨(pt0 0).2, by simp [pt0, mk3, clampHalf]⟩

theorem pt0_half_mem : (pt0 (1 / 2)).1 ∈ idealTriangleSide 2 :=
  ⟨(pt0 _).2, by
    simp only [pt0, mk3, clampHalf_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl, sub_self]
    rfl⟩

theorem pt1_zero_mem : (pt1 0).1 ∈ idealTriangleSide 2 :=
  ⟨(pt1 0).2, by simp [pt1, mk3, clampHalf]⟩

theorem pt1_half_mem : (pt1 (1 / 2)).1 ∈ idealTriangleSide 0 :=
  ⟨(pt1 _).2, by
    simp only [pt1, mk3, clampHalf_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl, sub_self]
    rfl⟩

theorem pt0_notMem {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) (j : Fin 3) :
    (pt0 u).1 ∉ idealTriangleSide j := by
  rintro ⟨-, h⟩
  have := clampHalf_pos h0 h1; have := clampHalf_lt h0 h1
  fin_cases j <;> simp [pt0, mk3] at h <;> linarith

theorem pt1_notMem {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) (j : Fin 3) :
    (pt1 u).1 ∉ idealTriangleSide j := by
  rintro ⟨-, h⟩
  have := clampHalf_pos h0 h1; have := clampHalf_lt h0 h1
  fin_cases j <;> simp [pt1, mk3] at h <;> linarith

theorem torusMap_pt0 (u : ℝ) : torusMap ⟨0, (pt0 u).1⟩ = (ang (1 / 2), ang (clampHalf u)) := by
  rw [torusMap_apply, sq_zero]
  simp [pt0, mk3]

theorem torusMap_pt1 (u : ℝ) :
    torusMap ⟨1, (pt1 u).1⟩ = (ang (1 / 2), ang (1 / 2 + clampHalf u)) := by
  rw [torusMap_apply, sq_one]
  simp [pt1, mk3]
  ring_nf

theorem ang_add_int (s : ℝ) (m : ℤ) : ang (s + m) = ang s := by
  unfold ang
  rw [Circle.exp_eq_exp]
  exact ⟨m, by ring⟩

end TorusWitness

open TorusWitness in
/-- The finite X-lamination of the once-punctured torus with the one leaf `{-1} × S¹` (an essential
simple closed curve) of weight `1` and the induced orientation of the hole (FG §14.3).
Catalogue: qt-def-finite-real-x-lamination. -/
def meridianXLam_prepWitness : torusPunctured.FiniteXLamination where
  leaves := {meridian}
  weight := 1
  orientation := 1
  isLeaf C hC := by
    rw [Finset.mem_singleton.1 hC]
    exact Or.inr isSimpleClosedCurve_meridian
  weight_pos C _ := by simp
  pairwiseDisjoint := by simp

open TorusWitness CombinatorialTriangulation in
/-- The meridian `{-1} × S¹` of the once-punctured torus (a closed leaf, so its winding is
trivial) in normal position for the two-triangle ideal triangulation, read in its dual graph: a
period-`2` path entering face `0` by the bottom and turning left to the diagonal, entering face `1`
by the diagonal and turning right to the top (FG §14.3).
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
def meridianWoundPath_prepWitness :
    torusPunctured.WoundPath torusIdealTriangulation 1 meridian where
  period := 2
  entry := meridianEntry
  turn := meridianTurn
  curve := meridianCurve
  time := meridianTime
  next k := by
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 = 1 := by omega
      simp only [meridianEntry, meridianTurn, h, h', if_true, decide_true]
      show ((1 : Fin 2), (2 : Fin 3)) = torusΔ.dualPairing ((0 : Fin 2), (0 : Fin 3) + 2) ∧
        ((1 : Fin 2), (2 : Fin 3)) ≠ ((0 : Fin 2), (0 : Fin 3) + 2)
      rw [dualPairing_torus]
      exact ⟨rfl, by simp⟩
    · have h' : (k + 1) % 2 = 0 := by omega
      simp only [meridianEntry, meridianTurn, h, h', if_true, one_ne_zero, if_false,
        decide_false]
      show ((0 : Fin 2), (0 : Fin 3)) = torusΔ.dualPairing ((1 : Fin 2), (2 : Fin 3) + 1) ∧
        ((0 : Fin 2), (0 : Fin 3)) ≠ ((1 : Fin 2), (2 : Fin 3) + 1)
      rw [dualPairing_torus]
      exact ⟨rfl, by simp⟩
  periodic k := by
    have h : (k + 2) % 2 = k % 2 := by omega
    simp only [meridianEntry, meridianTurn, Nat.cast_ofNat, h]
    exact ⟨rfl, trivial⟩
  strictMono_time := fun a b h => by
    unfold meridianTime
    have : (a : ℝ) < b := by exact_mod_cast h
    linarith
  normal k := by
    have hstep : meridianTime (k + 1) = meridianTime k + 1 / 2 := by
      simp only [meridianTime]; push_cast; ring
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · have he : (2 * m) % 2 = 0 := by omega
      have hm : meridianTime (2 * m) = m := by simp only [meridianTime]; push_cast; ring
      simp only [meridianEntry, meridianTurn, he, if_true, decide_true]
      refine ⟨fun s => pt0 (s - meridianTime (2 * m)),
        (continuous_pt0.comp (continuous_id.sub continuous_const)).continuousOn,
        fun s hs => ?_, by simpa using pt0_zero_mem, ?_, fun s hs j => ?_⟩
      · rw [hstep] at hs
        refine Subtype.ext ?_
        change (ang (1 / 2), ang s) = torusMap ⟨0, (pt0 _).1⟩
        rw [torusMap_pt0, clampHalf_eq (by linarith [hs.1]) (by linarith [hs.2]), hm,
          sub_eq_add_neg, ← Int.cast_neg, ang_add_int]
      · show (pt0 (meridianTime (2 * m + 1) - meridianTime (2 * m))).1 ∈ idealTriangleSide 2
        rw [hstep, add_sub_cancel_left]
        exact pt0_half_mem
      · rw [hstep] at hs
        exact pt0_notMem (by linarith [hs.1]) (by linarith [hs.2]) j
    · have he : (2 * m + 1) % 2 = 1 := by omega
      have hm : meridianTime (2 * m + 1) = m + 1 / 2 := by
        simp only [meridianTime]; push_cast; ring
      simp only [meridianEntry, meridianTurn, he, one_ne_zero, if_false, decide_false]
      refine ⟨fun s => pt1 (s - meridianTime (2 * m + 1)),
        (continuous_pt1.comp (continuous_id.sub continuous_const)).continuousOn,
        fun s hs => ?_, by simpa using pt1_zero_mem, ?_, fun s hs j => ?_⟩
      · rw [hstep] at hs
        refine Subtype.ext ?_
        change (ang (1 / 2), ang s) = torusMap ⟨1, (pt1 _).1⟩
        rw [torusMap_pt1, clampHalf_eq (by linarith [hs.1]) (by linarith [hs.2]), hm,
          show 1 / 2 + (s - (m + 1 / 2)) = s + ((-m : ℤ) : ℝ) by push_cast; ring, ang_add_int]
      · show (pt1 (meridianTime (2 * m + 1 + 1) - meridianTime (2 * m + 1))).1 ∈
          idealTriangleSide 0
        rw [hstep, add_sub_cancel_left]
        exact pt1_half_mem
      · rw [hstep] at hs
        exact pt1_notMem (by linarith [hs.1]) (by linarith [hs.2]) j
  winds := by
    rw [if_neg (by norm_num)]
    refine ⟨fun s => ?_, fun s hs t ht h => ?_, ?_, fun k => ?_⟩
    · simp only [meridianCurve]
      rw [show s + 1 = s + ((1 : ℤ) : ℝ) by norm_num, ang_add_int]
    · have h' := congrArg (fun z : torusPunctured.carrier => z.1.2) h
      simp only [meridianCurve, meridianMap, ContinuousMap.coe_mk] at h'
      rcases (ang_eq_iff ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩).1 h' with e | ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · exact absurd e ht.2.ne
      · exact absurd e hs.2.ne
    · ext z
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨ang s, rfl⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨s, -, rfl⟩ := exists_ang w
        exact ⟨s, rfl⟩
    · simp only [meridianTime]
      push_cast
      ring

end PuncturedSurface.Sanity

namespace PuncturedSurface.Sanity

open TorusWitness Real
open scoped Manifold

/-- In the two-triangle triangulation of the torus, a path entering face `0` by side `1` and
turning left leaves by side `1 + 2 = 0` (sides counted mod `3`); a path entering face `1` by side
`2` and turning right leaves by side `2 + 1 = 0`. The face is kept. A definition returning the
entry side, or turning the other way, gives side `1` or `2` in the first case.
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem exitSide_test_torus :
    torusΔ.exitSide ((0 : Fin 2), (1 : Fin 3)) true = ((0 : Fin 2), (0 : Fin 3)) ∧
      torusΔ.exitSide ((1 : Fin 2), (2 : Fin 3)) false = ((1 : Fin 2), (0 : Fin 3)) :=
  ⟨Prod.ext rfl (by decide), Prod.ext rfl (by decide)⟩

/-- The meridian path of the torus (period `2`: into face `0` by the bottom, left to the diagonal;
into face `1` by the diagonal, right to the top) read over two periods (`N = 4`): the
steps `0` and `2` leave face `0` by the diagonal (edge `2`) turning left, and the next step turns
right, so each counts `+1`; the steps `1` and `3` leave by the bottom (edge `0`). So the count at
the diagonal is `2`; a constant or zero count, or one ignoring `N`, misses it.
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem diagonalCount_test_twoPeriods :
    torusΔ.diagonalCount 4 meridianEntry meridianTurn 2 = 2 := by
  unfold CombinatorialTriangulation.diagonalCount
  simp only [finsum_eq_if]
  rw [finsum_eq_sum_of_support_subset _ (s := ({0, 1, 2, 3} : Finset ℤ)) fun k hk => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
    obtain ⟨hk, -⟩ := hk
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    omega]
  simp [Finset.sum_insert, meridianEntry, meridianTurn, CombinatorialTriangulation.exitSide]

open Classical in
/-- The torus with two holes, `(1, 1)` and `(-1, 1)`. -/
def twoHoleTorus : PuncturedSurface ((𝓡 1).prod (𝓡 1)) Torus where
  punctures := {(1, 1), (-1, 1)}
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The inversion `(z, w) ↦ (z⁻¹, w⁻¹)` of the torus: the half turn about `(1, 1)`. -/
def inversionTorus : Torus ≃ₜ Torus := (Homeomorph.inv Circle).prodCongr (Homeomorph.inv Circle)

/-- The inversion of the once-punctured torus (it fixes the hole). -/
def inversion : torusPunctured.carrier ≃ₜ torusPunctured.carrier :=
  inversionTorus.subtype fun x => by
    rw [mem_carrier, mem_carrier]
    simp [inversionTorus, Prod.ext_iff]

/-- On the once-punctured torus (hole `(1, 1)`), the circle `{1} × S¹` less the hole is the trace
of the arc `t ↦ (1, e^{2πit})`, `t ∈ [0, 1]`, which meets the hole exactly at its two ends and
is injective off them: it is an arc from the hole to itself. The meridian `{-1} × S¹` is a simple
closed curve of the surface, whose closure stays away from the hole: it is not an arc between
holes. A definition true of every set fails the second half, one false of every set the first.
Catalogue: qt-def-finite-real-x-lamination. -/
theorem isHoleArc_test_longitude :
    torusPunctured.IsHoleArc {x : torusPunctured.carrier | (x : Torus).1 = 1} ∧
      ¬ torusPunctured.IsHoleArc meridian := by
  refine ⟨⟨⟨fun t => ((1 : Circle), ang t),
    continuous_const.prodMk (continuous_ang.comp continuous_subtype_val)⟩, fun t => ?_,
    fun s t h => ?_, ?_⟩,
    not_isHoleArc_of_isSimpleClosedCurve torusPunctured meridian isSimpleClosedCurve_meridian⟩
  · have hp : ∀ y : Torus, y ∈ torusPunctured.punctures ↔ y = (1, 1) := fun y =>
      Finset.mem_singleton
    simp only [ContinuousMap.coe_mk, hp, Prod.mk.injEq, true_and]
    rw [ang_eq_one_iff ⟨t.2.1, t.2.2⟩, Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one]
  · have h' : ang s = ang t := congrArg Prod.snd h
    rcases (ang_eq_iff ⟨s.2.1, s.2.2⟩ ⟨t.2.1, t.2.2⟩).1 h' with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl (Subtype.ext e)
    · refine Or.inr (Finset.mem_singleton.2 ?_)
      simp only [ContinuousMap.coe_mk, e, ang_zero]
    · refine Or.inr (Finset.mem_singleton.2 ?_)
      simp only [ContinuousMap.coe_mk, e, ang_one]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, e⟩ := exists_ang (x : Torus).2
      refine ⟨⟨⟨s, hs.1, hs.2.le⟩, ?_⟩, fun hm =>
        (TorusWitness.mem_carrier.1 x.2) (Finset.mem_singleton.1 hm)⟩
      exact Prod.ext hx.symm e
    · rintro ⟨⟨t, rfl⟩, ht⟩
      exact ⟨⟨_, TorusWitness.mem_carrier.2 fun h => ht (Finset.mem_singleton.2 h)⟩, rfl,
        rfl⟩

/-- On the once-punctured torus, the circle `{(e^{i(π + a)}, e^{ib}) : a² + b² = 1}` (the circle
of radius `1` about `(-1, 1)` in the angle coordinates, away from the hole) bounds the embedded
disc `z ↦ (e^{i(π + Re z)}, e^{i Im z})`, `‖z‖ ≤ 1`, which holds no puncture: it is a
removable leaf. The single point `(-1, -1)` is not: its closure is a point, while an embedded
disc has a boundary circle with more than one point. A definition true of every set fails the
second half, one false of every set the first.
Catalogue: qt-def-finite-real-x-lamination. -/
theorem isRemovableLeaf_test_circle :
    torusPunctured.IsRemovableLeaf {x : torusPunctured.carrier | ∃ z : ℂ, ‖z‖ = 1 ∧
      (x : Torus) = (Circle.exp (π + z.re), Circle.exp z.im)} ∧
      ¬ torusPunctured.IsRemovableLeaf {x : torusPunctured.carrier | (x : Torus) = (-1, -1)} := by
  constructor
  · have key : ∀ a b : ℝ, Circle.exp a = Circle.exp b → |a - b| < 2 * π → a = b := by
      intro a b h hab
      obtain ⟨m, hm⟩ := exists_sub_eq_zmul h
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hm
        exact hm
      · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hm0
        rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hab
        nlinarith [Real.pi_pos]
    have hre : ∀ z : Metric.closedBall (0 : ℂ) 1, |(z : ℂ).re| ≤ 1 := fun z =>
      (Complex.abs_re_le_norm _).trans
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2)
    have him : ∀ z : Metric.closedBall (0 : ℂ) 1, |(z : ℂ).im| ≤ 1 := fun z =>
      (Complex.abs_im_le_norm _).trans
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2)
    have h3 := Real.two_le_pi
    let e : Metric.closedBall (0 : ℂ) 1 → Torus := fun z =>
      (Circle.exp (π + (z : ℂ).re), Circle.exp (z : ℂ).im)
    have hc : Continuous e := by fun_prop
    have hinj : Function.Injective e := by
      intro z w h
      have h1 := key _ _ (congrArg Prod.fst h) (by
        rw [add_sub_add_left_eq_sub]
        exact (abs_sub _ _).trans_lt (by linarith [hre z, hre w]))
      have h2 := key _ _ (congrArg Prod.snd h)
        ((abs_sub _ _).trans_lt (by linarith [him z, him w]))
      exact Subtype.ext (Complex.ext (by linarith) h2)
    have hne : ∀ z, e z ∈ torusPunctured.carrier := fun z => by
      rw [TorusWitness.mem_carrier]
      intro h
      have h0 := key _ 0 ((congrArg Prod.fst h).trans Circle.exp_zero.symm) (by
        rw [sub_zero, abs_of_pos (by linarith [abs_le.1 (hre z)])]
        linarith [abs_le.1 (hre z)])
      linarith [abs_le.1 (hre z)]
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
    have hS : IsCompact {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
      (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact
    have himg : Subtype.val '' {x : torusPunctured.carrier | ∃ z : ℂ, ‖z‖ = 1 ∧
        (x : Torus) = (Circle.exp (π + z.re), Circle.exp z.im)} =
        e '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
      ext y
      constructor
      · rintro ⟨x, ⟨z, hz, hx⟩, rfl⟩
        exact ⟨⟨z, by simp only [Metric.mem_closedBall, dist_zero_right, hz, le_refl]⟩, hz,
          hx.symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨e z, hne z⟩, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨e, (hc.isClosedEmbedding hinj).isEmbedding, ?_, fun a ha b hb =>
      (Finset.mem_singleton.1 ha.1).trans (Finset.mem_singleton.1 hb.1).symm⟩
    rw [himg, (hS.image hc).isClosed.closure_eq]
  · rintro ⟨e, he, himg, -⟩
    have hsub : closure (Subtype.val ''
        {x : torusPunctured.carrier | (x : Torus) = (-1, -1)}) ⊆
          {((-1 : Circle), (-1 : Circle))} :=
      closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact hx) isClosed_singleton
    have hp : ∀ w : Metric.closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → e w = (-1, -1) :=
      fun w hw => hsub (himg ▸ mem_image_of_mem e hw)
    have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
    have h2 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
    have e12 := he.injective ((hp ⟨1, by simp only [Metric.mem_closedBall, dist_zero_right,
      h1, le_refl]⟩ h1).trans (hp ⟨-1, by simp only [Metric.mem_closedBall, dist_zero_right,
      h2, le_refl]⟩ h2).symm)
    have e12' := congrArg (fun w : Metric.closedBall (0 : ℂ) 1 => ((w : ℂ)).re) e12
    norm_num at e12'

end PuncturedSurface.Sanity

namespace PuncturedSurface.Sanity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (Sp : PuncturedSurface 𝓜 F) (o : DiscOrientation Sp.carrier)

variable {Sp} in
/-- A wound arc turns the same way at all but finitely many steps: from some step on it spirals
into its last hole, and up to some step it spirals out of its first, each time turning one way.
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem WoundPath.finite_turn_change {T : Sp.IdealTriangulation} {ε : Sp.punctures → ℤˣ}
    {C : Set Sp.carrier} (w : WoundPath T ε C) (h0 : w.period = 0) :
    {k : ℤ | w.turn k ≠ w.turn (k + 1)}.Finite := by
  have hw := w.winds
  rw [if_pos h0] at hw
  obtain ⟨-, -, -, q, p, -, -, htop, hbot, -⟩ := hw
  obtain ⟨a, ha⟩ := eventually_atBot.1 hbot
  obtain ⟨b, hb⟩ := eventually_atTop.1 htop
  refine (Set.finite_Icc a b).subset fun k hk => ?_
  change w.turn k ≠ w.turn (k + 1) at hk
  by_contra hn
  simp only [mem_Icc, not_and_or, not_le] at hn
  rcases hn with h | h
  · exact hk ((ha k h.le).trans (ha (k + 1) (by omega)).symm)
  · exact hk ((hb k h.le).trans (hb (k + 1) (by omega)).symm)

/-- The diagonal count of an `N`-periodic path (or of a bi-infinite one, `N = 0`) does not depend
on the step it is read from: shifting the steps by `m` leaves it unchanged.
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem diagonalCount_shift (Δ : CombinatorialTriangulation) (N : ℕ)
    (entry : ℤ → Δ.Face × Fin 3) (turn : ℤ → Bool)
    (hp : ∀ k, entry (k + N) = entry k ∧ turn (k + N) = turn k) (m : ℤ) (e : Δ.Edge) :
    Δ.diagonalCount N (fun k => entry (k + m)) (fun k => turn (k + m)) e =
      Δ.diagonalCount N entry turn e := by
  have key : ∀ G : ℤ → ℤ, Function.Periodic G N →
      ∑ᶠ (k : ℤ) (_ : N = 0 ∨ (0 ≤ k ∧ k < N)), G (k + m) =
        ∑ᶠ (k : ℤ) (_ : N = 0 ∨ (0 ≤ k ∧ k < N)), G k := by
    intro G hG
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp only [hN, true_or, finsum_true]
      exact finsum_comp_equiv (Equiv.addRight m)
    · have hN' : (0 : ℤ) < N := by exact_mod_cast hN
      simp only [hN.ne', false_or]
      have hconv : ∀ f : ℤ → ℤ, ∑ᶠ (k : ℤ) (_ : 0 ≤ k ∧ k < (N : ℤ)), f k =
          ∑ k ∈ Finset.Ico (0 : ℤ) N, f k := fun f => by
        rw [← finsum_mem_coe_finset, Finset.coe_Ico]
        rfl
      rw [hconv, hconv]
      refine Finset.sum_nbij' (fun k => (k + m) % N) (fun k => (k - m) % N) ?_ ?_ ?_ ?_ ?_
      · intro a _
        exact Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩
      · intro a _
        exact Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩
      · intro a ha
        rw [Finset.mem_Ico] at ha
        rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right,
          Int.emod_eq_of_lt ha.1 ha.2]
      · intro a ha
        rw [Finset.mem_Ico] at ha
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
          Int.emod_eq_of_lt ha.1 ha.2]
      · intro a _
        rw [Int.emod_def, mul_comm]
        exact (hG.sub_int_mul_eq ((a + m) / N)).symm
  unfold CombinatorialTriangulation.diagonalCount
  have h1 : ∀ k, turn (k + 1 + m) = turn (k + m + 1) := fun k => by rw [add_right_comm]
  simp only [h1]
  exact key (fun k => if Δ.side (Δ.exitSide (entry k) (turn k)).1
      (Δ.exitSide (entry k) (turn k)).2 = e then
      (if turn k then 1 else 0) - (if turn (k + 1) then 1 else 0) else 0) fun k => by
    simp only [show k + (N : ℤ) + 1 = k + 1 + N by ring, (hp k).1, (hp k).2, (hp (k + 1)).2]

variable {Sp} in
/-- The X-coordinates do not change when two isotopic leaves `C` and `D = h '' C` are merged into
`C` with the sum of their weights: `D` reads the coordinates of `C`.
Catalogue: qt-con-winding-procedure-computing-the-x-coordinates-of-a-finite-x. -/
theorem xCoordinate_eq_of_move_merge (L L' : Sp.FiniteXLamination)
    (hm : ∃ C ∈ L.leaves, ∃ D ∈ L.leaves, C ≠ D ∧
      (∃ h ∈ Subgroup.normalClosure {f : Sp.carrier ≃ₜ Sp.carrier | (Homeomorph.refl _).IsotopicB f},
        h '' C = D) ∧
      L'.leaves = L.leaves.erase D ∧ L'.weight C = L.weight C + L.weight D ∧
      (∀ B ∈ L'.leaves, B ≠ C → L'.weight B = L.weight B) ∧ L'.orientation = L.orientation)
    (T : Sp.IdealTriangulation) (η : Sp.punctures → ℤˣ) (e : T.1.Edge) :
    L'.xCoordinate T η e = L.xCoordinate T η e := by
  classical
  obtain ⟨C, hC, D, hD, hCD, ⟨h, hh, hD'⟩, hl, hwC, hwB, ho⟩ := hm
  have hC' : C ∈ L.leaves.erase D := Finset.mem_erase.2 ⟨hCD, hC⟩
  have hs : ∑ B ∈ (L.leaves.erase D).erase C,
      L'.weight B * (leafCoordinate T (η * L.orientation) B e : ℝ) =
      ∑ B ∈ (L.leaves.erase D).erase C,
        L.weight B * (leafCoordinate T (η * L.orientation) B e : ℝ) :=
    Finset.sum_congr rfl fun B hB => by
      rw [hwB B (hl ▸ Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB)]
  have hlc : leafCoordinate T (η * L.orientation) D e =
      leafCoordinate T (η * L.orientation) C e := by
    rw [← hD']
    exact leafCoordinate_image T _ C h hh e
  unfold FiniteXLamination.xCoordinate
  rw [hl, ho, ← Finset.add_sum_erase _ _ hD, ← Finset.add_sum_erase _ _ hC',
    ← Finset.add_sum_erase _ _ hC', hs, hwC, hlc]
  ring

end PuncturedSurface.Sanity

namespace PuncturedSurface.Sanity

section RemovableLeaves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (Sp : PuncturedSurface 𝓜 F)

/-- A single point is not a leaf retractable to a hole: the boundary circle of an embedded disc
has more than one point.  Catches a disc which need not be embedded. -/
theorem not_isRemovableLeaf_singleton (x : Sp.carrier) : ¬ Sp.IsRemovableLeaf {x} := by
  rintro ⟨e, he, himg, -⟩
  have := Sp.t2Space
  rw [image_singleton, closure_singleton] at himg
  have h1 : e ⟨1, by simp⟩ ∈ ({x.1} : Set F) := himg ▸ mem_image_of_mem e (by simp)
  have h2 : e ⟨-1, by simp⟩ ∈ ({x.1} : Set F) := himg ▸ mem_image_of_mem e (by simp)
  have h3 := congrArg Subtype.val (he.injective (h1.trans h2.symm))
  norm_num at h3

/-- Two presentations without leaves are related by a move, whatever their hole orientations:
the orientation of a hole which no leaf enters is not recorded. -/
theorem move_emptyLamination (ε ε' : Sp.punctures → ℤˣ) :
    FiniteXLamination.Move (emptyLamination Sp ε) (emptyLamination Sp ε') :=
  Or.inr (Or.inr (Or.inr ⟨rfl, by simp [emptyLamination], by simp [emptyLamination]⟩))

end RemovableLeaves

namespace TorusWitness

open Real

/-- On the once-punctured torus no point is a leaf retractable to a hole. -/
theorem not_isRemovableLeaf_torus_singleton (x : torusPunctured.carrier) :
    ¬ torusPunctured.IsRemovableLeaf {x} :=
  not_isRemovableLeaf_singleton torusPunctured x

/-- On the once-punctured torus the two presentations without leaves, with the two orientations
of the hole, are related by a move. -/
theorem move_emptyLamination_torus (ε ε' : torusPunctured.punctures → ℤˣ) :
    FiniteXLamination.Move (emptyLamination torusPunctured ε) (emptyLamination torusPunctured ε') :=
  move_emptyLamination torusPunctured ε ε'

/-- The disc of radius `1` around the puncture of the torus, in the coordinates of the two
angles. -/
def punctureDisc (z : Metric.closedBall (0 : ℂ) 1) : Torus :=
  (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)

/-- The loop around the puncture of the torus: the boundary of the disc `punctureDisc`. -/
def punctureLoop : Set torusPunctured.carrier :=
  Subtype.val ⁻¹' (punctureDisc '' {z | ‖(z : ℂ)‖ = 1})

theorem continuous_punctureDisc : Continuous punctureDisc := by
  unfold punctureDisc
  exact ((Circle.exp.continuous.comp (Complex.continuous_re.comp continuous_subtype_val)).prodMk
    (Circle.exp.continuous.comp (Complex.continuous_im.comp continuous_subtype_val)))

theorem punctureDisc_injective : Function.Injective punctureDisc := by
  intro z w h
  have hz := mem_closedBall_zero_iff.1 z.2
  have hw := mem_closedBall_zero_iff.1 w.2
  have key : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → Circle.exp a = Circle.exp b → a = b := by
    intro a b ha hb hab
    obtain ⟨m, hm⟩ := exists_sub_eq_zmul hab
    have h1 : |a - b| ≤ 2 := (abs_sub a b).trans (by linarith)
    rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h1
    have hm0 : m = 0 := by
      by_contra hne
      have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      nlinarith [Real.two_le_pi]
    rw [hm0] at hm
    simpa [sub_eq_zero] using hm
  have hre := key _ _ ((Complex.abs_re_le_norm _).trans hz) ((Complex.abs_re_le_norm _).trans hw)
    (congrArg Prod.fst h)
  have him := key _ _ ((Complex.abs_im_le_norm _).trans hz) ((Complex.abs_im_le_norm _).trans hw)
    (congrArg Prod.snd h)
  exact Subtype.ext (Complex.ext hre him)

/-- The loop around the puncture of the torus is a leaf retractable to a hole: it bounds a disc
which contains the puncture and no other. -/
theorem isRemovableLeaf_punctureLoop : torusPunctured.IsRemovableLeaf punctureLoop := by
  have hemb : IsEmbedding punctureDisc :=
    (continuous_punctureDisc.isClosedEmbedding punctureDisc_injective).isEmbedding
  refine ⟨punctureDisc, hemb, ?_, ?_⟩
  · have hcl : IsClosed (punctureDisc '' {z | ‖(z : ℂ)‖ = 1}) :=
      (((isClosed_eq (continuous_norm.comp continuous_subtype_val)
        continuous_const).isCompact).image continuous_punctureDisc).isClosed
    have himg : Subtype.val '' punctureLoop = punctureDisc '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [punctureLoop, Subtype.image_preimage_coe]
      refine inter_eq_right.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_carrier]
      intro h
      have h0 : punctureDisc ⟨0, by simp⟩ = (1, 1) := by simp [punctureDisc]
      have hz0 := congrArg Subtype.val (punctureDisc_injective (h.trans h0.symm))
      have hz1 : ‖(z : ℂ)‖ = 1 := hz
      rw [hz0] at hz1
      simp at hz1
    rw [himg, hcl.closure_eq]
  · refine Set.Subsingleton.anti ?_ inter_subset_left
    simp [torusPunctured]

end TorusWitness

end PuncturedSurface.Sanity

namespace PuncturedSurface.Sanity

open TorusWitness Real
open scoped Manifold

section NonRemovable

/-- The closed unit disc of the plane, the domain of the discs which leaves retractable to a
hole bound. -/
abbrev Disc : Type := Metric.closedBall (0 : ℂ) 1

/-- The radial retraction `z ↦ z / max(1, ‖z‖)` of the plane onto the closed unit disc. -/
def discRetract : C(ℂ, Disc) where
  toFun z := ⟨((max 1 ‖z‖ : ℝ) : ℂ)⁻¹ * z, by
    have h1 : (0 : ℝ) < max 1 ‖z‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h1, inv_mul_le_iff₀ h1, mul_one]
    exact le_max_right _ _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.mul (Continuous.inv₀
      (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)) fun z => ?_)
      continuous_id) _
    exact Complex.ofReal_ne_zero.2 (lt_max_of_lt_left one_pos : (0 : ℝ) < max 1 ‖z‖).ne'

theorem discRetract_coe (z : Disc) : discRetract (z : ℂ) = z := by
  refine Subtype.ext ?_
  change ((max 1 ‖(z : ℂ)‖ : ℝ) : ℂ)⁻¹ * (z : ℂ) = z
  rw [max_eq_left (mem_closedBall_zero_iff.1 z.2), Complex.ofReal_one, inv_one, one_mul]

/-- A continuous map of the closed disc to the circle lifts along `Circle.exp : ℝ → S¹`: it has a
continuous angle. -/
theorem exists_lift_disc (Ψ : Disc → Circle) (hΨ : Continuous Ψ) :
    ∃ θ : Disc → ℝ, Continuous θ ∧ ∀ z, Circle.exp (θ z) = Ψ z := by
  obtain ⟨G, ⟨-, hG⟩, -⟩ := isCoveringMap_circleExp.existsUnique_continuousMap_lifts
    ((⟨Ψ, hΨ⟩ : C(Disc, Circle)).comp discRetract) 0 (Complex.arg (Ψ (discRetract 0)))
    (Circle.exp_arg _)
  refine ⟨fun z => G z, G.continuous.comp continuous_subtype_val, fun z => ?_⟩
  have h := congrFun hG (z : ℂ)
  simpa [discRetract_coe] using h

/-- No continuous real function on the circle is injective: `s ↦ g(e^{is}) - g(e^{i(s + π)})`
changes sign between `0` and `π`, so `g` takes the same value at two antipodal points. -/
theorem not_injective_circle_real (g : Circle → ℝ) (hg : Continuous g) :
    ¬ Function.Injective g := by
  intro hinj
  let φ : ℝ → ℝ := fun s => g (Circle.exp s) - g (Circle.exp (s + π))
  have hφ : Continuous φ :=
    (hg.comp Circle.exp.continuous).sub (hg.comp (Circle.exp.continuous.comp (by fun_prop)))
  have h0π : φ π = -φ 0 := by
    simp only [φ]
    rw [zero_add, show π + π = 2 * π by ring, Circle.exp_two_pi, Circle.exp_zero]
    ring
  have hmem : (0 : ℝ) ∈ uIcc (φ 0) (φ π) := by
    rw [h0π, mem_uIcc]
    rcases le_total 0 (φ 0) with h | h
    · exact Or.inr ⟨by linarith, h⟩
    · exact Or.inl ⟨h, by linarith⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (hφ.continuousOn (s := uIcc 0 π)) hmem
  obtain ⟨m, hm⟩ := exists_sub_eq_zmul (hinj (sub_eq_zero.1 hs))
  have h1 : π * (2 * (m : ℝ) + 1) = 0 := by linarith
  have h2 : (2 * (m : ℝ) + 1) = 0 := (mul_eq_zero.1 h1).resolve_left pi_pos.ne'
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- The point of the boundary circle of the closed disc at a point of the circle. -/
def discBoundary (ζ : Circle) : Disc :=
  ⟨(ζ : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩

theorem continuous_discBoundary : Continuous discBoundary :=
  Continuous.subtype_mk continuous_subtype_val _

theorem norm_discBoundary (ζ : Circle) : ‖((discBoundary ζ : Disc) : ℂ)‖ = 1 := Circle.norm_coe ζ

/-- A continuous map of the closed disc to the circle is not injective on the boundary circle
(a loop which bounds a disc in the circle does not go once around it). -/
theorem not_injOn_circle_of_circleValued (Ψ : Disc → Circle) (hΨ : Continuous Ψ) :
    ¬ InjOn Ψ {z | ‖(z : ℂ)‖ = 1} := by
  obtain ⟨θ, hθ, h⟩ := exists_lift_disc Ψ hΨ
  intro hinj
  refine not_injective_circle_real (fun ζ => θ (discBoundary ζ))
    (hθ.comp continuous_discBoundary) fun ζ ζ' hζ => ?_
  have h1 : Ψ (discBoundary ζ) = Ψ (discBoundary ζ') := by
    rw [← h, ← h]
    exact congrArg Circle.exp hζ
  exact Circle.ext (congrArg (fun z : Disc => (z : ℂ))
    (hinj (norm_discBoundary ζ) (norm_discBoundary ζ') h1))

/-- The meridian `{-1} × S¹` of the once-punctured torus is an embedded circle which is not a leaf
retractable to a hole: it bounds no embedded disc at all, because the second angle of such a disc
would be a map of the disc to the circle which goes once around it on the boundary. -/
theorem not_isRemovableLeaf_meridian :
    Surface.IsSimpleClosedCurve meridian ∧ ¬ torusPunctured.IsRemovableLeaf meridian := by
  refine ⟨isSimpleClosedCurve_meridian, ?_⟩
  rintro ⟨e, he, himg, -⟩
  have hsub : closure (Subtype.val '' meridian) ⊆ {x : Torus | x.1 = ang (1 / 2)} := by
    refine closure_minimal ?_ (isClosed_eq continuous_fst continuous_const)
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    rfl
  have hmer : ∀ z : Disc, ‖(z : ℂ)‖ = 1 → (e z).1 = ang (1 / 2) := fun z hz =>
    hsub (himg ▸ mem_image_of_mem e hz)
  refine not_injOn_circle_of_circleValued (fun z => (e z).2)
    (continuous_snd.comp he.continuous) fun z hz w hw hzw => ?_
  exact he.injective (Prod.ext ((hmer z hz).trans (hmer w hw).symm) hzw)

/-- A continuous map `f` of the closed disc to the plane which is injective on the boundary
circle and maps it into the circle of radius `r` about `c` takes every value `w` of the open disc
of radius `r` about `c`.  Otherwise `f - w` would have a continuous angle `θ` on the disc; on the
boundary `(f - w) / (f - c)` lies within `1` of `1`, so `θ - arg ((f - w) / (f - c))` would be a
continuous angle of `f - c` there, an injective real function on the circle. -/
theorem mem_range_of_injOn_circle (f : Disc → ℂ) (hf : Continuous f) (c : ℂ) {r : ℝ}
    (hinj : InjOn f {z | ‖(z : ℂ)‖ = 1}) (hcirc : ∀ z : Disc, ‖(z : ℂ)‖ = 1 → ‖f z - c‖ = r)
    {w : ℂ} (hw : ‖w - c‖ < r) : w ∈ range f := by
  by_contra hwr
  have hr : 0 < r := (norm_nonneg _).trans_lt hw
  have hne : ∀ z, (⟨fun z => f z - w, hf.sub continuous_const⟩ : C(Disc, ℂ)) z ≠ 0 := fun z h =>
    hwr ⟨z, sub_eq_zero.1 h⟩
  obtain ⟨θ, hθ, hθe⟩ := exists_lift_disc (normC _ hne) (normC _ hne).continuous
  have hfb : Continuous fun ζ : Circle => f (discBoundary ζ) := hf.comp continuous_discBoundary
  have hden : ∀ ζ : Circle, f (discBoundary ζ) - c ≠ 0 := fun ζ =>
    norm_pos_iff.1 (by rw [hcirc _ (norm_discBoundary ζ)]; exact hr)
  let q : Circle → ℂ := fun ζ => (f (discBoundary ζ) - w) / (f (discBoundary ζ) - c)
  have hq : Continuous q := (hfb.sub continuous_const).div (hfb.sub continuous_const) hden
  have hqs : ∀ ζ, q ζ ∈ Complex.slitPlane := fun ζ => by
    have h1 : q ζ - 1 = (c - w) / (f (discBoundary ζ) - c) := by
      simp only [q]
      field_simp [hden ζ]
      ring
    have h2 : ‖q ζ - 1‖ < 1 := by
      rw [h1, norm_div, hcirc _ (norm_discBoundary ζ), div_lt_one hr, ← norm_neg, neg_sub]
      exact hw
    have h3 : |(q ζ - 1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt h2
    rw [Complex.sub_re, Complex.one_re] at h3
    exact Or.inl (by linarith [abs_lt.1 h3])
  let g : Circle → ℝ := fun ζ => θ (discBoundary ζ) - Complex.arg (q ζ)
  have hg : Continuous g := (hθ.comp continuous_discBoundary).sub
    (continuous_iff_continuousAt.2 fun ζ => (Complex.continuousAt_arg (hqs ζ)).comp
      hq.continuousAt)
  have key : ∀ ζ, f (discBoundary ζ) - c = r * Complex.exp (g ζ * Complex.I) := fun ζ => by
    have hA : f (discBoundary ζ) - w =
        Complex.exp (θ (discBoundary ζ) * Complex.I) * ‖f (discBoundary ζ) - w‖ := by
      have h := normC_mul _ hne (discBoundary ζ)
      rw [← hθe, Circle.coe_exp] at h
      exact h.symm
    have hAn : (‖f (discBoundary ζ) - w‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne (discBoundary ζ)))
    have hqn : ‖q ζ‖ = ‖f (discBoundary ζ) - w‖ / r := by
      simp only [q]
      rw [norm_div, hcirc _ (norm_discBoundary ζ)]
    have hBq : (f (discBoundary ζ) - c) * q ζ = f (discBoundary ζ) - w :=
      mul_div_cancel₀ _ (hden ζ)
    refine mul_right_cancel₀ (Complex.slitPlane_ne_zero (hqs ζ)) ?_
    rw [hBq]
    calc f (discBoundary ζ) - w
        = Complex.exp (θ (discBoundary ζ) * Complex.I) * ‖f (discBoundary ζ) - w‖ := hA
      _ = r * (‖q ζ‖ * (Complex.exp (g ζ * Complex.I) *
            Complex.exp (Complex.arg (q ζ) * Complex.I))) := by
          rw [← Complex.exp_add, hqn]
          have : g ζ * Complex.I + Complex.arg (q ζ) * Complex.I =
              θ (discBoundary ζ) * Complex.I := by
            simp only [g]
            push_cast
            ring
          have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
          rw [this]
          push_cast
          field_simp
      _ = r * Complex.exp (g ζ * Complex.I) *
            (‖q ζ‖ * Complex.exp (Complex.arg (q ζ) * Complex.I)) := by ring
      _ = r * Complex.exp (g ζ * Complex.I) * q ζ := by
          rw [Complex.norm_mul_exp_arg_mul_I]
  refine not_injective_circle_real g hg fun ζ ζ' h => ?_
  have h1 : f (discBoundary ζ) = f (discBoundary ζ') :=
    sub_left_injective ((key ζ).trans ((congrArg
      (fun t : ℝ => (r : ℂ) * Complex.exp (t * Complex.I)) h).trans (key ζ').symm))
  exact Circle.ext (congrArg (fun z : Disc => (z : ℂ))
    (hinj (norm_discBoundary ζ) (norm_discBoundary ζ') h1))

/-- The disc of radius `r` about `(c, 0)` in the angle coordinates of the torus,
`z ↦ (e^{i(c + r Re z)}, e^{i r Im z})` for `‖z‖ ≤ 1`. -/
def angleDisc (c r : ℝ) (z : Disc) : Torus :=
  (Circle.exp (c + r * (z : ℂ).re), Circle.exp (r * (z : ℂ).im))

theorem continuous_angleDisc (c r : ℝ) : Continuous (angleDisc c r) := by
  unfold angleDisc
  fun_prop

/-- A disc of radius less than `π` in the angle coordinates is embedded in the torus. -/
theorem angleDisc_injective (c : ℝ) {r : ℝ} (hr : 0 < r) (hrπ : r < π) :
    Function.Injective (angleDisc c r) := by
  intro z w h
  have hz := mem_closedBall_zero_iff.1 z.2
  have hw := mem_closedBall_zero_iff.1 w.2
  have key : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → ∀ k : ℝ,
      Circle.exp (k + r * a) = Circle.exp (k + r * b) → a = b := by
    intro a b ha hb k hab
    obtain ⟨m, hm⟩ := exists_sub_eq_zmul hab
    have h2 : r * (a - b) = m * (2 * π) := by linarith
    have h3 : |a - b| ≤ 2 := (abs_sub a b).trans (by linarith)
    have hm0 : m = 0 := by
      by_contra hne
      have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h5 : r * |a - b| = |(m : ℝ)| * (2 * π) := by
        rw [← abs_of_pos hr, ← abs_mul, h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      nlinarith [pi_pos, abs_nonneg (a - b)]
    rw [hm0, Int.cast_zero, zero_mul] at h2
    linarith [(mul_eq_zero.1 h2).resolve_left hr.ne']
  have hre := key _ _ ((Complex.abs_re_le_norm _).trans hz) ((Complex.abs_re_le_norm _).trans hw)
    c (congrArg Prod.fst h)
  have him := key _ _ ((Complex.abs_im_le_norm _).trans hz) ((Complex.abs_im_le_norm _).trans hw)
    0 (by simpa [angleDisc] using congrArg Prod.snd h)
  exact Subtype.ext (Complex.ext hre him)

theorem isEmbedding_angleDisc (c : ℝ) {r : ℝ} (hr : 0 < r) (hrπ : r < π) :
    IsEmbedding (angleDisc c r) :=
  ((continuous_angleDisc c r).isClosedEmbedding (angleDisc_injective c hr hrπ)).isEmbedding

theorem isClosed_image_angleDisc (c r : ℝ) :
    IsClosed (angleDisc c r '' {z | ‖(z : ℂ)‖ = 1}) :=
  (((isClosed_eq (continuous_norm.comp continuous_subtype_val)
    continuous_const).isCompact).image (continuous_angleDisc c r)).isClosed

/-- An injective continuous map `e` of the closed disc to the torus whose boundary circle is
that of a disc of radius `r < π` in the angle coordinates covers the interior of that disc.
Indeed the two angles of `e` lift to a map `f` of the disc to the plane which maps the boundary
circle injectively into one of the circles of radius `r` about the points `(c, 0) + 2π(m, n)`,
any two of which are at least `2π - 2r > 0` apart, so `f` covers the open disc inside that
circle (`mem_range_of_injOn_circle`). -/
theorem angleDisc_mem_range (c : ℝ) {r : ℝ} (hr : 0 < r) (hrπ : r < π) {e : Disc → Torus}
    (he : Continuous e) (hinj : Function.Injective e)
    (himg : e '' {z | ‖(z : ℂ)‖ = 1} = angleDisc c r '' {z | ‖(z : ℂ)‖ = 1}) {w : Disc}
    (hw : ‖(w : ℂ)‖ < 1) : angleDisc c r w ∈ range e := by
  have hp := pi_pos
  have hS : ∀ z : Disc, ‖(z : ℂ)‖ = 1 → ∃ u : Disc, ‖(u : ℂ)‖ = 1 ∧ angleDisc c r u = e z :=
    fun z hz => by
      have h := mem_image_of_mem e (show z ∈ {z : Disc | ‖(z : ℂ)‖ = 1} from hz)
      rw [himg] at h
      exact h
  obtain ⟨a, ha, hae⟩ := exists_lift_disc (fun z => (e z).1) (continuous_fst.comp he)
  obtain ⟨b, hb, hbe⟩ := exists_lift_disc (fun z => (e z).2) (continuous_snd.comp he)
  let f : Disc → ℂ := fun z => ((a z - c : ℝ) : ℂ) + ((b z : ℝ) : ℂ) * Complex.I
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp (ha.sub continuous_const)).add
      ((Complex.continuous_ofReal.comp hb).mul continuous_const)
  let lat : ℤ → ℤ → ℂ := fun m n =>
    ((m * (2 * π) : ℝ) : ℂ) + ((n * (2 * π) : ℝ) : ℂ) * Complex.I
  have hlat : ∀ z : Disc, ‖(z : ℂ)‖ = 1 → ∃ m n : ℤ, ‖f z - lat m n‖ = r := fun z hz => by
    obtain ⟨u, hu, hue⟩ := hS z hz
    obtain ⟨m, hm⟩ := exists_sub_eq_zmul ((hae z).trans (congrArg Prod.fst hue).symm)
    obtain ⟨n, hn⟩ := exists_sub_eq_zmul ((hbe z).trans (congrArg Prod.snd hue).symm)
    refine ⟨m, n, ?_⟩
    have h1 : f z - lat m n = ((r : ℝ) : ℂ) * (u : ℂ) := by
      apply Complex.ext
      · simp [f, lat]
        linarith
      · simp [f, lat]
        linarith
    rw [h1, norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  obtain ⟨m₀, n₀, h₀⟩ := hlat (discBoundary 1) (norm_discBoundary 1)
  have hval : ∀ z : Disc, ‖(z : ℂ)‖ = 1 →
      ‖f z - lat m₀ n₀‖ = r ∨ 2 * π - r ≤ ‖f z - lat m₀ n₀‖ := fun z hz => by
    obtain ⟨m, n, h⟩ := hlat z hz
    by_cases hmn : m = m₀ ∧ n = n₀
    · obtain ⟨rfl, rfl⟩ := hmn
      exact Or.inl h
    · right
      have h1 : 2 * π ≤ ‖lat m n - lat m₀ n₀‖ := by
        rcases not_and_or.1 hmn with hm | hn
        · refine le_trans ?_ (Complex.abs_re_le_norm _)
          have h3 : (lat m n - lat m₀ n₀).re = ((m - m₀ : ℤ) : ℝ) * (2 * π) := by
            simp [lat]
            ring
          have h4 : (1 : ℝ) ≤ |((m - m₀ : ℤ) : ℝ)| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
          rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          nlinarith
        · refine le_trans ?_ (Complex.abs_im_le_norm _)
          have h3 : (lat m n - lat m₀ n₀).im = ((n - n₀ : ℤ) : ℝ) * (2 * π) := by
            simp [lat]
            ring
          have h4 : (1 : ℝ) ≤ |((n - n₀ : ℤ) : ℝ)| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hn)
          rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          nlinarith
      have h2 : ‖lat m n - lat m₀ n₀‖ ≤ ‖f z - lat m₀ n₀‖ + ‖f z - lat m n‖ := by
        have h3 : lat m n - lat m₀ n₀ = (f z - lat m₀ n₀) - (f z - lat m n) := by ring
        rw [h3]
        exact norm_sub_le _ _
      linarith
  have hall : ∀ z : Disc, ‖(z : ℂ)‖ = 1 → ‖f z - lat m₀ n₀‖ = r := fun z hz => by
    refine (hval z hz).resolve_right fun h5 => ?_
    have hk : Continuous fun ζ : Circle => ‖f (discBoundary ζ) - lat m₀ n₀‖ :=
      ((hf.comp continuous_discBoundary).sub continuous_const).norm
    obtain ⟨ζ, hζ⟩ := intermediate_value_univ (1 : Circle)
      ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩ hk
      (show π ∈ Icc (‖f (discBoundary 1) - lat m₀ n₀‖) (‖f z - lat m₀ n₀‖) from
        ⟨by rw [h₀]; linarith, by linarith⟩)
    replace hζ : ‖f (discBoundary ζ) - lat m₀ n₀‖ = π := hζ
    rcases hval (discBoundary ζ) (norm_discBoundary ζ) with h | h <;> linarith
  have hfinj : InjOn f {z | ‖(z : ℂ)‖ = 1} := fun z _ z' _ h => hinj (by
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [f] at hre him
    exact Prod.ext ((hae z).symm.trans ((congrArg Circle.exp hre).trans (hae z')))
      ((hbe z).symm.trans ((congrArg Circle.exp him).trans (hbe z'))))
  obtain ⟨z₁, hz₁⟩ := mem_range_of_injOn_circle f hf (lat m₀ n₀) hfinj hall
    (w := lat m₀ n₀ + ((r : ℝ) : ℂ) * (w : ℂ)) (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith)
  refine ⟨z₁, ?_⟩
  have hre := congrArg Complex.re hz₁
  have him := congrArg Complex.im hz₁
  simp [f, lat] at hre him
  refine Prod.ext ((hae z₁).symm.trans ?_) ((hbe z₁).symm.trans ?_)
  · exact Circle.exp_eq_exp.2 ⟨m₀, by linarith⟩
  · exact Circle.exp_eq_exp.2 ⟨n₀, by linarith⟩

/-- The disc of radius `3π/4` about `(π/2, 0)` in the angle coordinates of the torus,
`z ↦ (e^{i(π/2 + (3π/4) Re z)}, e^{i(3π/4) Im z})` for `‖z‖ ≤ 1`.  It contains both `(1, 1)`, at
`z = -2/3`, and `(-1, 1)`, at `z = 2/3`. -/
def twoHoleDisc (z : Disc) : Torus :=
  (Circle.exp (π / 2 + 3 * π / 4 * (z : ℂ).re), Circle.exp (3 * π / 4 * (z : ℂ).im))

theorem continuous_twoHoleDisc : Continuous twoHoleDisc :=
  continuous_angleDisc (π / 2) (3 * π / 4)

theorem twoHoleDisc_injective : Function.Injective twoHoleDisc :=
  angleDisc_injective (π / 2) (r := 3 * π / 4) (by positivity) (by linarith [pi_pos])

theorem isEmbedding_twoHoleDisc : IsEmbedding twoHoleDisc :=
  (continuous_twoHoleDisc.isClosedEmbedding twoHoleDisc_injective).isEmbedding

/-- The point `t` of the real diameter of the closed unit disc, for `|t| ≤ 1`. -/
def discReal (t : ℝ) (ht : |t| ≤ 1) : Disc :=
  ⟨(t : ℂ), by rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]⟩

/-- The two holes of the two-hole torus lie inside the disc `twoHoleDisc`, at `∓2/3`. -/
theorem twoHoleDisc_hole :
    twoHoleDisc (discReal (-(2 / 3)) (by rw [abs_neg, abs_of_pos] <;> norm_num)) = (1, 1) ∧
      twoHoleDisc (discReal (2 / 3) (by rw [abs_of_pos] <;> norm_num)) = (-1, 1) := by
  constructor
  · refine Prod.ext ?_ ?_
    · simp only [twoHoleDisc, discReal, Complex.ofReal_re]
      rw [show π / 2 + 3 * π / 4 * -(2 / 3) = 0 by ring, Circle.exp_zero]
    · simp [twoHoleDisc, discReal]
  · refine Prod.ext ?_ ?_
    · simp only [twoHoleDisc, discReal, Complex.ofReal_re]
      rw [show π / 2 + 3 * π / 4 * (2 / 3) = 2 * π * (1 / 2) by ring]
      exact ang_half
    · simp [twoHoleDisc, discReal]

/-- The loop around both holes of the two-hole torus: the boundary circle of the disc
`twoHoleDisc`, that is, the circle of radius `3π/4` about `(π/2, 0)` in the angle coordinates. -/
def twoHoleLoop : Set twoHoleTorus.carrier :=
  Subtype.val ⁻¹' (twoHoleDisc '' {z | ‖(z : ℂ)‖ = 1})

theorem mem_twoHoleTorus_carrier {x : Torus} :
    x ∈ twoHoleTorus.carrier ↔ x ≠ (1, 1) ∧ x ≠ (-1, 1) := by
  simp [PuncturedSurface.carrier, twoHoleTorus]

theorem twoHoleDisc_mem_carrier {z : Disc} (hz : ‖(z : ℂ)‖ = 1) :
    twoHoleDisc z ∈ twoHoleTorus.carrier := by
  rw [mem_twoHoleTorus_carrier]
  constructor
  · intro h
    have h0 := congrArg Subtype.val (twoHoleDisc_injective (h.trans twoHoleDisc_hole.1.symm))
    rw [h0] at hz
    simp only [discReal, Complex.norm_real, norm_neg, Real.norm_eq_abs] at hz
    rw [abs_of_pos (by norm_num)] at hz
    norm_num at hz
  · intro h
    have h0 := congrArg Subtype.val (twoHoleDisc_injective (h.trans twoHoleDisc_hole.2.symm))
    rw [h0] at hz
    simp only [discReal, Complex.norm_real, Real.norm_eq_abs] at hz
    rw [abs_of_pos (by norm_num)] at hz
    norm_num at hz

theorem image_twoHoleLoop :
    Subtype.val '' twoHoleLoop = twoHoleDisc '' {z | ‖(z : ℂ)‖ = 1} := by
  rw [twoHoleLoop, Subtype.image_preimage_coe]
  refine inter_eq_right.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  exact twoHoleDisc_mem_carrier hz

theorem isClosed_image_twoHoleDisc : IsClosed (twoHoleDisc '' {z | ‖(z : ℂ)‖ = 1}) :=
  (((isClosed_eq (continuous_norm.comp continuous_subtype_val)
    continuous_const).isCompact).image continuous_twoHoleDisc).isClosed

/-- The loop around both holes is closed in the torus: its closure there is the boundary circle
of the disc `twoHoleDisc`. -/
theorem closure_image_twoHoleLoop :
    closure (Subtype.val '' twoHoleLoop) = twoHoleDisc '' {z | ‖(z : ℂ)‖ = 1} := by
  rw [image_twoHoleLoop, isClosed_image_twoHoleDisc.closure_eq]

/-- The loop around both holes is an embedded circle in the two-hole torus, so it may be a leaf
of a lamination. -/
theorem isSimpleClosedCurve_twoHoleLoop : Surface.IsSimpleClosedCurve twoHoleLoop := by
  have : T2Space twoHoleTorus.carrier := inferInstance
  let γ : C(Circle, twoHoleTorus.carrier) :=
    ⟨fun ζ => ⟨twoHoleDisc (discBoundary ζ), twoHoleDisc_mem_carrier (norm_discBoundary ζ)⟩,
      (continuous_twoHoleDisc.comp continuous_discBoundary).subtype_mk _⟩
  refine ⟨γ, (γ.continuous.isClosedEmbedding fun ζ ζ' h => ?_).isEmbedding, ?_⟩
  · exact Circle.ext (congrArg (fun z : Disc => (z : ℂ))
      (twoHoleDisc_injective (congrArg Subtype.val h)))
  · ext x
    constructor
    · rintro ⟨ζ, rfl⟩
      exact ⟨discBoundary ζ, norm_discBoundary ζ, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext hzx⟩

/-- The loop around both holes of the two-hole torus is an embedded circle, the boundary of the
embedded disc `twoHoleDisc`, which holds both holes; and it is not a leaf retractable to a hole.
What fails is the count of the holes: every embedded disc `e` bounded by the loop contains both
of them, since it covers the interior of `twoHoleDisc` (`angleDisc_mem_range`). -/
theorem not_isRemovableLeaf_twoHoleLoop :
    Surface.IsSimpleClosedCurve twoHoleLoop ∧ IsEmbedding twoHoleDisc ∧
      twoHoleDisc '' {z | ‖(z : ℂ)‖ = 1} = closure (Subtype.val '' twoHoleLoop) ∧
      (twoHoleTorus.punctures : Set Torus) ⊆ range twoHoleDisc ∧
      ¬ twoHoleTorus.IsRemovableLeaf twoHoleLoop := by
  refine ⟨isSimpleClosedCurve_twoHoleLoop, isEmbedding_twoHoleDisc,
    closure_image_twoHoleLoop.symm, fun x hx => ?_, ?_⟩
  · have hx' : x = (1, 1) ∨ x = (-1, 1) := by simpa [twoHoleTorus] using hx
    rcases hx' with rfl | rfl
    · exact ⟨_, twoHoleDisc_hole.1⟩
    · exact ⟨_, twoHoleDisc_hole.2⟩
  rintro ⟨e, he, himg, hsub⟩
  rw [closure_image_twoHoleLoop] at himg
  have hcover : ∀ w : Disc, ‖(w : ℂ)‖ < 1 → twoHoleDisc w ∈ range e := fun w hw =>
    angleDisc_mem_range (π / 2) (r := 3 * π / 4) (by positivity) (by linarith [pi_pos])
      he.continuous he.injective himg hw
  have hmem1 : ((1 : Circle), (1 : Circle)) ∈ (twoHoleTorus.punctures : Set Torus) ∩ range e := by
    refine ⟨by simp [twoHoleTorus], ?_⟩
    rw [← twoHoleDisc_hole.1]
    refine hcover _ ?_
    simp only [discReal, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_neg, abs_of_pos (by norm_num)]
    norm_num
  have hmem2 : ((-1 : Circle), (1 : Circle)) ∈ (twoHoleTorus.punctures : Set Torus) ∩ range e := by
    refine ⟨by simp [twoHoleTorus], ?_⟩
    rw [← twoHoleDisc_hole.2]
    refine hcover _ ?_
    simp only [discReal, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num)]
    norm_num
  have h12 := congrArg (fun x : Torus => ((x.1 : Circle) : ℂ)) (hsub hmem1 hmem2)
  norm_num at h12

/-- The same circle on the torus with the single hole `(1, 1)` is a leaf retractable to a hole:
there the disc `twoHoleDisc` holds one hole only.  With `not_isRemovableLeaf_twoHoleLoop`, it is
the second hole inside the disc which keeps the loop from being retractable. -/
theorem isRemovableLeaf_oneHoleLoop :
    torusPunctured.IsRemovableLeaf (Subtype.val ⁻¹' (twoHoleDisc '' {z | ‖(z : ℂ)‖ = 1})) := by
  refine ⟨twoHoleDisc, isEmbedding_twoHoleDisc, ?_,
    Set.Subsingleton.anti (by simp [torusPunctured]) inter_subset_left⟩
  have hsub : twoHoleDisc '' {z | ‖(z : ℂ)‖ = 1} ⊆ torusPunctured.carrier := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_carrier.2 (mem_twoHoleTorus_carrier.1 (twoHoleDisc_mem_carrier hz)).1
  rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub, isClosed_image_twoHoleDisc.closure_eq]

end NonRemovable

section ArcProperty

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (Sp : PuncturedSurface 𝓜 F)

/-- An arc which joins two different holes is never a leaf retractable to a hole, on any surface.
Such an arc `a` is injective on the whole interval, so it embeds the interval in the closed
surface, and the closure of the leaf lies in its image.  The boundary circle of a disc bounded
by that closure would then embed in the interval: an injective real function on the circle. -/
theorem not_isRemovableLeaf_of_arc (C : Set Sp.carrier) (a : C(unitInterval, F))
    (ha : ∀ t, a t ∈ Sp.punctures ↔ t = 0 ∨ t = 1)
    (hinj : ∀ s t, a s = a t → s = t ∨ a s ∈ Sp.punctures)
    (hC : Subtype.val '' C = range a \ (Sp.punctures : Set F)) (hne : a 0 ≠ a 1) :
    ¬ Sp.IsRemovableLeaf C := by
  have := Sp.t2Space
  have hinj' : Function.Injective a := fun s t h => by
    rcases hinj s t h with e | hs
    · exact e
    · have ht : a t ∈ Sp.punctures := h ▸ hs
      rcases (ha s).1 hs with rfl | rfl <;> rcases (ha t).1 ht with rfl | rfl
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
  have hemb : IsEmbedding a := (a.continuous.isClosedEmbedding hinj').isEmbedding
  rintro ⟨e, he, himg, -⟩
  have hsub : closure (Subtype.val '' C) ⊆ range a :=
    closure_minimal (hC ▸ sdiff_subset) (isCompact_range a.continuous).isClosed
  have hmem : ∀ ζ : Circle, e (discBoundary ζ) ∈ range a := fun ζ =>
    hsub (himg ▸ mem_image_of_mem e (norm_discBoundary ζ))
  refine not_injective_circle_real
    (fun ζ => ((hemb.toHomeomorph.symm ⟨e (discBoundary ζ), hmem ζ⟩ : unitInterval) : ℝ))
    (continuous_subtype_val.comp (hemb.toHomeomorph.symm.continuous.comp
      ((he.continuous.comp continuous_discBoundary).subtype_mk hmem))) fun ζ ζ' h => ?_
  have h1 := congrArg Subtype.val (hemb.toHomeomorph.symm.injective (Subtype.ext h))
  exact Circle.ext (congrArg (fun z : Disc => (z : ℂ)) (he.injective h1))

end ArcProperty

section Arcs

/-- The disc of radius `3π/4` about `(3π/4, 0)` in the angle coordinates of the torus.  Its
boundary circle passes through `(1, 1)`, at `z = -1`, and it holds `(-1, 1)` inside, at
`z = 1/3`. -/
def arcDisc : Disc → Torus := angleDisc (3 * π / 4) (3 * π / 4)

theorem arcDisc_injective : Function.Injective arcDisc :=
  angleDisc_injective _ (by positivity) (by linarith [pi_pos])

theorem isEmbedding_arcDisc : IsEmbedding arcDisc :=
  isEmbedding_angleDisc _ (by positivity) (by linarith [pi_pos])

/-- The hole `(1, 1)` lies on the boundary circle of `arcDisc`, at `z = -1`. -/
theorem arcDisc_neg_one : arcDisc (discBoundary (-1)) = (1, 1) := by
  refine Prod.ext ?_ ?_
  · simp only [arcDisc, angleDisc, discBoundary, Circle.coe_neg, Circle.coe_one, Complex.neg_re,
      Complex.one_re]
    rw [show 3 * π / 4 + 3 * π / 4 * -1 = 0 by ring, Circle.exp_zero]
  · simp [arcDisc, angleDisc, discBoundary]

/-- The point `(-1, 1)` lies inside `arcDisc`, at `z = 1/3`. -/
theorem arcDisc_third :
    arcDisc (discReal (1 / 3) (by rw [abs_of_pos] <;> norm_num)) = (-1, 1) := by
  refine Prod.ext ?_ ?_
  · simp only [arcDisc, angleDisc, discReal, Complex.ofReal_re]
    rw [show 3 * π / 4 + 3 * π / 4 * (1 / 3) = 2 * π * (1 / 2) by ring]
    exact ang_half
  · simp [arcDisc, angleDisc, discReal]

/-- The loop `t ↦ arcDisc (-e^{2πit})`, `t ∈ [0, 1]`, which starts and ends at `(1, 1)` and goes
once around the boundary circle of `arcDisc`. -/
def arcPath : C(unitInterval, Torus) where
  toFun t := arcDisc (discBoundary (-ang t))
  continuous_toFun := (continuous_angleDisc _ _).comp (continuous_discBoundary.comp
    (continuous_induced_rng.2 ((continuous_subtype_val.comp
      (continuous_ang.comp continuous_subtype_val)).neg)))

theorem arcPath_eq_hole {t : unitInterval} : arcPath t = (1, 1) ↔ t = 0 ∨ t = 1 := by
  rw [← arcDisc_neg_one]
  constructor
  · intro h
    have h2 : -ang t = -1 :=
      Circle.ext (congrArg (fun z : Disc => (z : ℂ)) (arcDisc_injective h))
    have h3 : ang t = 1 := neg_inj.1 h2
    rwa [ang_eq_one_iff ⟨t.2.1, t.2.2⟩, Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one] at h3
  · rintro (rfl | rfl)
    · change arcDisc (discBoundary (-ang ((0 : unitInterval) : ℝ))) = _
      rw [Set.Icc.coe_zero, ang_zero]
    · change arcDisc (discBoundary (-ang ((1 : unitInterval) : ℝ))) = _
      rw [Set.Icc.coe_one, ang_one]

theorem arcPath_ne (t : unitInterval) : arcPath t ≠ (-1, 1) := by
  rw [← arcDisc_third]
  intro h
  have h1 := congrArg (fun z : Disc => ‖(z : ℂ)‖) (arcDisc_injective h)
  simp only [discReal, Complex.norm_real, Real.norm_eq_abs] at h1
  rw [norm_discBoundary, abs_of_pos (by norm_num)] at h1
  norm_num at h1

theorem arcPath_inj {s t : unitInterval} (h : arcPath s = arcPath t) :
    s = t ∨ arcPath s = (1, 1) := by
  have h2 : -ang s = -ang t :=
    Circle.ext (congrArg (fun z : Disc => (z : ℂ)) (arcDisc_injective h))
  rcases (ang_eq_iff ⟨s.2.1, s.2.2⟩ ⟨t.2.1, t.2.2⟩).1 (neg_inj.1 h2) with e | ⟨e, -⟩ | ⟨e, -⟩
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr (arcPath_eq_hole.2 (Or.inl (Subtype.ext e)))
  · exact Or.inr (arcPath_eq_hole.2 (Or.inr (Subtype.ext e)))

theorem range_arcPath : range arcPath = arcDisc '' {z | ‖(z : ℂ)‖ = 1} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, norm_discBoundary _, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = (z : ℂ) :=
      ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
    obtain ⟨s, hs, e⟩ := exists_ang (-ζ)
    refine ⟨⟨s, hs.1, hs.2.le⟩, ?_⟩
    change arcDisc (discBoundary (-ang s)) = arcDisc z
    rw [e, neg_neg]
    exact congrArg arcDisc (Subtype.ext hζ)

/-- The boundary circle of `arcDisc` less the hole `(1, 1)` is not closed in the torus: the hole
is a limit of its points, and its closure is the whole circle. -/
theorem closure_arc :
    closure (arcDisc '' {z | ‖(z : ℂ)‖ = 1} \ {((1 : Circle), (1 : Circle))}) =
      arcDisc '' {z | ‖(z : ℂ)‖ = 1} := by
  refine subset_antisymm (closure_minimal sdiff_subset (isClosed_image_angleDisc _ _)) ?_
  have hp := pi_pos
  let ψ : ℝ → Torus := fun s => arcDisc (discBoundary (-Circle.exp s))
  have hψ : Continuous ψ := (continuous_angleDisc _ _).comp (continuous_discBoundary.comp
    (continuous_induced_rng.2 ((continuous_subtype_val.comp Circle.exp.continuous).neg)))
  have hψ0 : ψ 0 = (1, 1) := by
    simp only [ψ]
    rw [Circle.exp_zero, arcDisc_neg_one]
  have hmem : ((1 : Circle), (1 : Circle)) ∈
      closure (arcDisc '' {z | ‖(z : ℂ)‖ = 1} \ {((1 : Circle), (1 : Circle))}) := by
    refine mem_closure_of_tendsto (b := 𝓝[≠] (0 : ℝ)) (f := ψ)
      (hψ0 ▸ (hψ.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ∈ ({0}ᶜ : Set ℝ) ∧ s ∈ Ioo (-(2 * π)) (2 * π) :=
      eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
    refine hev.mono fun s hs => ⟨⟨_, norm_discBoundary _, rfl⟩, fun h => hs.1 ?_⟩
    have h1 : ψ s = arcDisc (discBoundary (-1)) := (mem_singleton_iff.1 h).trans
      arcDisc_neg_one.symm
    have h2 : -Circle.exp s = -1 :=
      Circle.ext (congrArg (fun z : Disc => (z : ℂ)) (arcDisc_injective h1))
    obtain ⟨m, hm⟩ := exists_sub_eq_zmul ((neg_inj.1 h2).trans Circle.exp_zero.symm)
    rw [sub_zero] at hm
    have hm0 : m = 0 := by
      by_contra hne
      have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h5 : |s| = |(m : ℝ)| * (2 * π) := by
        rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have h6 : |s| < 2 * π := abs_lt.2 hs.2
      nlinarith
    rw [hm0, Int.cast_zero, zero_mul] at hm
    exact hm
  rintro x hx
  by_cases h : x = (1, 1)
  · rw [h]
    exact hmem
  · exact subset_closure ⟨hx, h⟩

/-- The arc on the once-punctured torus from the hole `(1, 1)` back to itself along the circle
of radius `3π/4` about `(3π/4, 0)` in the angle coordinates. -/
def oneHoleArc : Set torusPunctured.carrier :=
  Subtype.val ⁻¹' (arcDisc '' {z | ‖(z : ℂ)‖ = 1})

theorem image_oneHoleArc : Subtype.val '' oneHoleArc =
    arcDisc '' {z | ‖(z : ℂ)‖ = 1} \ {((1 : Circle), (1 : Circle))} := by
  rw [oneHoleArc, Subtype.image_preimage_coe]
  ext x
  simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff, mem_carrier]
  tauto

/-- On the once-punctured torus, the arc from the hole `(1, 1)` back to itself along the circle
of radius `3π/4` about `(3π/4, 0)` is an arc between holes and a leaf retractable to a hole: the
arc with the hole put back bounds the embedded disc `arcDisc`, which holds no further hole.  The
arc itself is not closed in the torus, so it is the boundary circle of no disc: the disc is
bounded by the closure of the arc. -/
theorem isRemovableLeaf_oneHoleArc :
    torusPunctured.IsHoleArc oneHoleArc ∧ ¬ IsClosed (Subtype.val '' oneHoleArc) ∧
      torusPunctured.IsRemovableLeaf oneHoleArc := by
  have hp : ∀ y : Torus, y ∈ torusPunctured.punctures ↔ y = (1, 1) := fun y =>
    Finset.mem_singleton
  refine ⟨⟨arcPath, fun t => (hp _).trans arcPath_eq_hole, fun s t h => ?_, ?_⟩, fun hcl => ?_,
    arcDisc, isEmbedding_arcDisc, ?_,
    Set.Subsingleton.anti (by simp [torusPunctured]) inter_subset_left⟩
  · exact (arcPath_inj h).imp_right (hp _).2
  · rw [image_oneHoleArc, range_arcPath]
    congr 1
    ext y
    exact (hp y).symm
  · have h1 := hcl.closure_eq
    rw [image_oneHoleArc, closure_arc] at h1
    have h2 : ((1 : Circle), (1 : Circle)) ∈ arcDisc '' {z : Disc | ‖(z : ℂ)‖ = 1} :=
      ⟨_, norm_discBoundary _, arcDisc_neg_one⟩
    rw [h1] at h2
    exact h2.2 rfl
  · rw [image_oneHoleArc, closure_arc]

/-- The same arc on the two-hole torus, from the hole `(1, 1)` back to itself around the hole
`(-1, 1)`. -/
def holeArc : Set twoHoleTorus.carrier :=
  Subtype.val ⁻¹' (arcDisc '' {z | ‖(z : ℂ)‖ = 1})

theorem image_holeArc : Subtype.val '' holeArc =
    arcDisc '' {z | ‖(z : ℂ)‖ = 1} \ {((1 : Circle), (1 : Circle))} := by
  rw [holeArc, Subtype.image_preimage_coe]
  ext x
  simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff, mem_twoHoleTorus_carrier]
  refine ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, ?_⟩, h.1⟩⟩
  rintro rfl
  rw [← range_arcPath] at h
  obtain ⟨t, ht⟩ := h.1
  exact arcPath_ne t ht

/-- On the two-hole torus the arc from the hole `(1, 1)` back to itself around the hole
`(-1, 1)` is an arc between holes whose closure bounds the embedded disc `arcDisc`, and it is
not retractable to a hole.  What fails is the count of the holes in the closed disc: every
embedded disc bounded by the arc has `(1, 1)` on its boundary and `(-1, 1)` inside
(`angleDisc_mem_range`).  The open disc inside `arcDisc` holds one hole only, so the hole on the
boundary has to count. -/
theorem not_isRemovableLeaf_holeArc :
    twoHoleTorus.IsHoleArc holeArc ∧ IsEmbedding arcDisc ∧
      arcDisc '' {z | ‖(z : ℂ)‖ = 1} = closure (Subtype.val '' holeArc) ∧
      ((twoHoleTorus.punctures : Set Torus) ∩ arcDisc '' {z | ‖(z : ℂ)‖ < 1}).Subsingleton ∧
      ¬ twoHoleTorus.IsRemovableLeaf holeArc := by
  have hp : ∀ y : Torus, y ∈ twoHoleTorus.punctures ↔ y = (1, 1) ∨ y = (-1, 1) := fun y => by
    simp [twoHoleTorus]
  have hcl : closure (Subtype.val '' holeArc) = arcDisc '' {z | ‖(z : ℂ)‖ = 1} := by
    rw [image_holeArc, closure_arc]
  refine ⟨⟨arcPath, fun t => ?_, fun s t h => ?_, ?_⟩, isEmbedding_arcDisc, hcl.symm, ?_, ?_⟩
  · rw [hp, ← arcPath_eq_hole]
    exact or_iff_left (arcPath_ne t)
  · exact (arcPath_inj h).imp_right fun h1 => (hp _).2 (Or.inl h1)
  · rw [image_holeArc, range_arcPath]
    ext y
    simp only [Set.mem_sdiff, mem_singleton_iff, Finset.mem_coe, hp, not_or]
    refine ⟨fun h => ⟨h.1, h.2, ?_⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rintro rfl
    rw [← range_arcPath] at h
    obtain ⟨t, ht⟩ := h.1
    exact arcPath_ne t ht
  · have hone : ∀ x ∈ (twoHoleTorus.punctures : Set Torus) ∩ arcDisc '' {z | ‖(z : ℂ)‖ < 1},
        x = (-1, 1) := by
      rintro x ⟨hx, z, hz, rfl⟩
      refine ((hp _).1 hx).resolve_left fun h => ?_
      have h1 := congrArg (fun z : Disc => ‖(z : ℂ)‖)
        (arcDisc_injective (h.trans arcDisc_neg_one.symm))
      simp only [norm_discBoundary] at h1
      exact (ne_of_lt hz) h1
    exact fun x hx y hy => (hone x hx).trans (hone y hy).symm
  · rintro ⟨e, he, himg, hsub⟩
    rw [hcl] at himg
    have hmem1 : ((1 : Circle), (1 : Circle)) ∈
        (twoHoleTorus.punctures : Set Torus) ∩ range e := by
      refine ⟨(hp _).2 (Or.inl rfl), ?_⟩
      have h1 : ((1 : Circle), (1 : Circle)) ∈ e '' {z : Disc | ‖(z : ℂ)‖ = 1} := by
        rw [himg]
        exact ⟨_, norm_discBoundary _, arcDisc_neg_one⟩
      exact image_subset_range _ _ h1
    have hmem2 : ((-1 : Circle), (1 : Circle)) ∈
        (twoHoleTorus.punctures : Set Torus) ∩ range e := by
      refine ⟨(hp _).2 (Or.inr rfl), ?_⟩
      rw [← arcDisc_third]
      refine angleDisc_mem_range _ (by positivity) (by linarith [pi_pos]) he.continuous
        he.injective himg ?_
      simp only [discReal, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by norm_num)]
      norm_num
    have h12 := congrArg (fun x : Torus => ((x.1 : Circle) : ℂ)) (hsub hmem1 hmem2)
    norm_num at h12

/-- The arc from the hole to itself along `{1} × S¹` on the once-punctured torus goes once around
the torus.  It is an arc between holes which is not retractable to a hole: its closure, the
circle `{1} × S¹`, bounds no embedded disc at all, because the second angle of such a disc would
be a map of the disc to the circle which goes once around it on the boundary. -/
theorem not_isRemovableLeaf_longitude :
    torusPunctured.IsHoleArc {x : torusPunctured.carrier | (x : Torus).1 = 1} ∧
      ¬ torusPunctured.IsRemovableLeaf {x : torusPunctured.carrier | (x : Torus).1 = 1} := by
  refine ⟨isHoleArc_test_longitude.1, ?_⟩
  rintro ⟨e, he, himg, -⟩
  have hsub : closure (Subtype.val '' {x : torusPunctured.carrier | (x : Torus).1 = 1}) ⊆
      {x : Torus | x.1 = 1} := by
    refine closure_minimal ?_ (isClosed_eq continuous_fst continuous_const)
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hlon : ∀ z : Disc, ‖(z : ℂ)‖ = 1 → (e z).1 = 1 := fun z hz =>
    hsub (himg ▸ mem_image_of_mem e hz)
  refine not_injOn_circle_of_circleValued (fun z => (e z).2)
    (continuous_snd.comp he.continuous) fun z hz w hw hzw => ?_
  exact he.injective (Prod.ext ((hlon z hz).trans (hlon w hw).symm) hzw)

/-- The arc from the hole `(1, 1)` to the hole `(-1, 1)` of the two-hole torus along the upper
half of the circle `S¹ × {1}`. -/
def crossArc : Set twoHoleTorus.carrier :=
  {x | ∃ θ ∈ Ioo 0 π, (x : Torus) = (Circle.exp θ, 1)}

/-- The path `t ↦ (e^{iπt}, 1)`, `t ∈ [0, 1]`, from `(1, 1)` to `(-1, 1)`. -/
def crossPath : C(unitInterval, Torus) where
  toFun t := (Circle.exp (π * t), 1)
  continuous_toFun :=
    (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)).prodMk
      continuous_const

theorem exp_pi_mul_eq_iff {s t : ℝ} (hst : |s - t| < 2) :
    Circle.exp (π * s) = Circle.exp (π * t) ↔ s = t := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨m, hm⟩ := exists_sub_eq_zmul h
  have h1 : π * (s - t - 2 * m) = 0 := by linarith
  have h2 : s - t = 2 * m := by linarith [(mul_eq_zero.1 h1).resolve_left pi_pos.ne']
  rw [h2, abs_mul, abs_two] at hst
  have h3 : |(m : ℝ)| < 1 := by linarith
  have h4 : |m| < 1 := by exact_mod_cast h3
  rw [Int.abs_lt_one_iff.1 h4, Int.cast_zero, mul_zero] at h2
  linarith

theorem exp_pi : Circle.exp π = -1 := by
  rw [show π = 2 * π * (1 / 2) by ring]
  exact ang_half

/-- The upper half of the circle `S¹ × {1}` of the two-hole torus, from the hole `(1, 1)` to the
hole `(-1, 1)`, is an arc between holes which is not retractable to a hole
(`not_isRemovableLeaf_of_arc`): its closure, the arc with its two ends, is no circle. -/
theorem not_isRemovableLeaf_crossArc :
    twoHoleTorus.IsHoleArc crossArc ∧ ¬ twoHoleTorus.IsRemovableLeaf crossArc := by
  have hp : ∀ y : Torus, y ∈ twoHoleTorus.punctures ↔ y = (1, 1) ∨ y = (-1, 1) := fun y => by
    simp [twoHoleTorus]
  have hpi := pi_pos
  have h0 : ∀ t : unitInterval, crossPath t = (1, 1) ↔ t = 0 := fun t => by
    have h1 : |(t : ℝ) - 0| < 2 := by
      rw [sub_zero, abs_of_nonneg t.2.1]
      linarith [t.2.2]
    constructor
    · intro h
      have h2 : Circle.exp (π * t) = Circle.exp (π * 0) := by
        rw [mul_zero, Circle.exp_zero]
        exact congrArg Prod.fst h
      exact Subtype.ext ((exp_pi_mul_eq_iff h1).1 h2)
    · rintro rfl
      change ((Circle.exp (π * ((0 : unitInterval) : ℝ)), (1 : Circle)) : Torus) = _
      rw [Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
  have h1 : ∀ t : unitInterval, crossPath t = (-1, 1) ↔ t = 1 := fun t => by
    have h1 : |(t : ℝ) - 1| < 2 := by
      rw [abs_lt]
      constructor <;> linarith [t.2.1, t.2.2]
    constructor
    · intro h
      have h2 : Circle.exp (π * t) = Circle.exp (π * 1) := by
        rw [mul_one, exp_pi]
        exact congrArg Prod.fst h
      exact Subtype.ext ((exp_pi_mul_eq_iff h1).1 h2)
    · rintro rfl
      change ((Circle.exp (π * ((1 : unitInterval) : ℝ)), (1 : Circle)) : Torus) = _
      rw [Set.Icc.coe_one, mul_one, exp_pi]
  have hi : ∀ t, crossPath t ∈ twoHoleTorus.punctures ↔ t = 0 ∨ t = 1 := fun t => by
    rw [hp, h0, h1]
  have hii : ∀ s t, crossPath s = crossPath t → s = t ∨ crossPath s ∈ twoHoleTorus.punctures :=
    fun s t h => Or.inl (by
      have hst : |(s : ℝ) - t| < 2 := by
        rw [abs_lt]
        constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
      exact Subtype.ext ((exp_pi_mul_eq_iff hst).1 (congrArg Prod.fst h)))
  have hiii : Subtype.val '' crossArc =
      range crossPath \ (twoHoleTorus.punctures : Set Torus) := by
    ext y
    constructor
    · rintro ⟨x, ⟨θ, hθ, hx⟩, rfl⟩
      refine ⟨⟨⟨θ / π, div_nonneg hθ.1.le hpi.le, (div_le_one hpi).2 hθ.2.le⟩, ?_⟩, fun hm => ?_⟩
      · rw [hx]
        change ((Circle.exp (π * (θ / π)), (1 : Circle)) : Torus) = _
        rw [mul_div_cancel₀ _ hpi.ne']
      · have hc := mem_twoHoleTorus_carrier.1 x.2
        rcases (hp _).1 hm with h | h
        · exact hc.1 h
        · exact hc.2 h
    · rintro ⟨⟨t, rfl⟩, ht⟩
      have ht0 : t ≠ 0 := fun h => ht ((hp _).2 (Or.inl ((h0 t).2 h)))
      have ht1 : t ≠ 1 := fun h => ht ((hp _).2 (Or.inr ((h1 t).2 h)))
      have hc : crossPath t ∈ twoHoleTorus.carrier :=
        mem_twoHoleTorus_carrier.2 ⟨fun h => ht0 ((h0 t).1 h), fun h => ht1 ((h1 t).1 h)⟩
      refine ⟨⟨crossPath t, hc⟩, ⟨π * t, ⟨?_, ?_⟩, rfl⟩, rfl⟩
      · exact mul_pos hpi (lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm))
      · have : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)
        nlinarith
  refine ⟨⟨crossPath, hi, hii, hiii⟩,
    not_isRemovableLeaf_of_arc twoHoleTorus crossArc crossPath hi hii hiii fun h => ?_⟩
  have h2 := congrArg Subtype.val ((h0 1).1 (h.symm.trans ((h0 0).2 rfl)))
  norm_num at h2

end Arcs

end PuncturedSurface.Sanity
