/-
Tests of the 3D index of ideal triangulations.
-/
import Canon.ThreeDIndex.Index
import Canon.KnotResurgence.ThreeDIndex.Sanity
import Canon.Lemmas.ThreeDIndex.BasicEdges
import Canon.Lemmas.ThreeDIndex.Homology.Turning
import Canon.Lemmas.ThreeDIndex.ChargeIndex
import Canon.Lemmas.ThreeDIndex.Curves
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Canon.Lemmas.ThreeDIndex.PeripheralBasis
import Canon.Lemmas.ThreeDIndex.WellDefined
import Canon.ThreeDIndex.CuspTriangulation.Sanity
import Canon.ThreeDIndex.NormalMulticurve.Sanity
import Canon.ThreeDIndex.NormalSurface.Sanity

/-!
# Tests: the 3D index

* On the figure-eight triangulation either edge alone is basic and none or both are not; on a
  triangulation with two cusps two edges with independent rows need not give an integer basis.
* The summand of every quad choice is the symmetric summand; the index is well defined on the
  figure-eight triangulation and not on the twisted double, which is not 1-efficient.
* Every edge has two ends; the relation of the figure-eight cusp is `(2, 2)`, its real span holds
  every real multiple of `(1, 1)` and nothing else, and the integer points are the diagonal; the sum over
  classes agrees with the sum with one omitted edge on every triangulation with one cusp, and with the sum over basic edges; at zero it
  begins `1 - 2q`, at the class of a meridian `-2q`.
* A loop around a vertex multiplies the sum by `q⁻¹`; among essential multicurves the index
  depends only on the class.
* The index at the turning numbers of a charge `(m, e)` is the index at the class `∑ (e μ - m λ)`;
  on the figure-eight those numbers are the turning numbers of that class up to rows of edges and
  constants.
* Meridians and longitudes of two cusps exist, and two longitudes cannot change places; a
  triangulation without multicurves has no index at any class.
-/

noncomputable section

open Finset Equiv HahnSeries

namespace TuraevViro.GluedTetrahedra.IndexSanity

open ThreeDIndex IdealExamples IndexExamples FigureEightCusp

/-! ### Rows and basic edges -/

theorem edgeEquationRow_figureEight :
    (∀ t, figureEight.edgeEquationRow (fun _ => 0) edgeA t = if t then (1, -1) else (-2, -1)) ∧
      (∀ t, figureEight.edgeEquationRow (fun _ => 1) edgeA t = if t then (1, 2) else (1, -1)) ∧
      (∀ t, figureEight.edgeEquationRow (fun _ => 0) edgeB t = if t then (-1, 1) else (2, 1)) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩ <;>
  · simp only [edgeEquationRow, (edgeCount_figureEight _ _).1, (edgeCount_figureEight _ _).2]
    cases t <;> decide

open scoped Classical in
/-- One edge is basic, no edge and both edges are not. -/
theorem isBasicEdges_figureEight :
    figureEight.IsBasicEdges (fun _ => 0) {edgeA} ∧
      ¬figureEight.IsBasicEdges (fun _ => 0) ∅ ∧
      ¬figureEight.IsBasicEdges (fun _ => 0) {edgeA, edgeB} := by
  classical
  obtain ⟨hA, -, hB⟩ := edgeEquationRow_figureEight
  have hc : Fintype.card figureEight.Cusp = 1 := CuspTriangulationSanity.card_cusp_examples.1
  refine ⟨⟨by rw [card_singleton, hc]; rfl, ?_, fun e => ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨i, hi⟩ := i
    obtain rfl := Finset.mem_singleton.1 hi
    have h0 := congrArg Prod.fst (congrFun hg true)
    simp [hA] at h0
    exact h0
  · rw [Submodule.mem_span_range_iff_exists_fun]
    rcases edge_cases e with rfl | rfl
    · refine ⟨fun _ => 1, funext fun t => ?_⟩
      simp [hA]
    · refine ⟨fun _ => -1, funext fun t => ?_⟩
      simp only [hA, hB, Finset.sum_apply, Pi.smul_apply]
      cases t <;> simp [hA]
  · have := h.1
    rw [card_empty, hc] at this
    exact absurd this (by decide)
  · have := h.1
    rw [card_pair edges_figureEight_ne, hc] at this
    exact absurd this (by decide)

/-- A triangulation with two torus cusps and four tetrahedra where two edges are as many as basic
edges must be, but give only a sublattice of the row space. -/
theorem not_isBasicEdges_twoCusped :
    Fintype.card twoCusped.Cusp = 2 ∧ twoCusped.IsTorusCusped ∧
      ∀ B : Finset twoCusped.Edge, (∀ e, e ∈ B ↔ twoCuspedEdgeEquiv e ≤ 1) →
        B.card + Fintype.card twoCusped.Cusp = Fintype.card twoCusped.Tet ∧
          ¬twoCusped.IsBasicEdges (fun _ => 0) B := by
  classical
  have hc : Fintype.card twoCusped.Cusp = 2 := by
    rw [Fintype.card_congr twoCuspedCuspEquiv]; rfl
  refine ⟨hc, ⟨⟨fun _ _ => trivial, by decide⟩, (forall_two_mul_card_iff twoCuspedVertexEquiv
    twoCuspedCuspEquiv ![0, 0, 0, 1, 1, 1, 1, 0] (by decide +kernel)).2 (by decide +kernel)⟩,
    fun B hB => ⟨?_, fun h => ?_⟩⟩
  · have : B.card = 2 := by
      rw [Finset.card_equiv twoCuspedEdgeEquiv (t := ({0, 1} : Finset (Fin 4))) fun e => ?_]
      · rfl
      · rw [hB]
        generalize twoCuspedEdgeEquiv e = i
        revert i
        decide
    rw [this, hc]
    rfl
  have cnt : ∀ (i : Fin 4) (t : Fin 4) (j : Fin 3),
      twoCusped.edgeCount (twoCuspedEdgeEquiv.symm i) t j =
        #{s : TetEdge | twoCuspedEdgeNumber (t, s) = i ∧ s.parameterIndex = j} := fun i t j =>
    congrArg Finset.card (Finset.filter_congr fun s _ => and_congr_left' <| by
      rw [Equiv.eq_symm_apply]; rfl)
  have num : ∀ i : Fin 4, #{s : TetEdge | twoCuspedEdgeNumber (0, s) = i ∧ s.parameterIndex = 2} =
      ![0, 0, 1, 1] i ∧ #{s : TetEdge | twoCuspedEdgeNumber (0, s) = i ∧ s.parameterIndex = 0} =
      ![2, 0, 0, 0] i := by decide +kernel
  have row : ∀ i : Fin 4, (twoCusped.edgeEquationRow (fun _ => 0) (twoCuspedEdgeEquiv.symm i)
      (0 : Fin 4)).1 = ((![0, 0, 1, 1] i : ℕ) : ℤ) - (![2, 0, 0, 0] i : ℕ) := fun i => by
    simp only [edgeEquationRow, show ((0 : Fin 3) + 2) = 2 from rfl, cnt, num]
  have even : ∀ v ∈ Submodule.span ℤ (Set.range fun e : {e // e ∈ B} =>
      twoCusped.edgeEquationRow (fun _ => 0) e.1), (2 : ℤ) ∣ (v (0 : Fin 4)).1 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨e, he⟩, rfl⟩ := hx
      show (2 : ℤ) ∣ (twoCusped.edgeEquationRow (fun _ => 0) e (0 : Fin 4)).1
      rw [← twoCuspedEdgeEquiv.symm_apply_apply e, row]
      have := (hB e).1 he
      generalize twoCuspedEdgeEquiv e = i at this ⊢
      revert i
      decide
    | zero => simp
    | add x y _ _ hx hy => exact dvd_add hx hy
    | smul c x _ hx => exact dvd_mul_of_dvd_right hx c
  have := even _ (h.2.2 (twoCuspedEdgeEquiv.symm 2))
  rw [row] at this
  revert this
  decide

open scoped Classical in
/-- Two edges whose rows span a sublattice of index two are not basic. -/
theorem not_isBasicEdges_sublattice :
    ¬twoCusped.IsBasicEdges (fun _ => 0)
      {twoCuspedEdgeEquiv.symm 0, twoCuspedEdgeEquiv.symm 1} := by
  refine ((not_isBasicEdges_twoCusped.2.2 _ fun e => ?_).2)
  simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.eq_symm_apply]
  generalize twoCuspedEdgeEquiv e = i
  revert i
  decide

/-- The quad choice does not matter. -/
theorem quadSummand_eq {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (Q : T.Tet → Fin 3) (ω : T.Tet → Fin 3 → ℤ) (k : T.Edge → ℤ) :
    T.quadSummand Q ω k = T.indexSummand ω k :=
  T.quadSummand_eq_indexSummand Q ω k

/-- The summand of weight zero at zero begins with `1`. -/
theorem coeff_quadSummand_zero :
    (figureEight.quadSummand (fun _ => 0) (fun _ _ => 0) fun _ => 1).coeff 0 = 1 := by
  rw [quadSummand_eq]
  exact ThreeDIndexSanity.coeff_indexSummand_values.1

/-- On one tetrahedron with weight one on both edges the summand at zero is `q` times
`I_Δ(0, 0)`. -/
theorem coeff_quadSummand_weights :
    (foldedTetrahedron.quadSummand (fun _ => 0) (fun _ _ => 0) fun _ => 1).coeff 2 = 1 := by
  have hcard : Fintype.card foldedTetrahedron.Edge = 2 := by
    rw [Fintype.card_congr foldedEdgeEquiv]; rfl
  have h2 : ∀ t j, (∑ e, (foldedTetrahedron.edgeCount e t j : ℤ)) = 2 := fun t j => by
    exact_mod_cast foldedTetrahedron.sum_edgeCount t j
  have hw : ∀ t j, foldedTetrahedron.weightedRow (fun _ => 1) (fun _ _ => 0) t j = 0 + 2 :=
    fun t j => by simp [weightedRow, h2]
  rw [quadSummand_eq, indexSummand, sum_const, card_univ, hcard]
  simp only [hw, symmetricIndex_add, Fin.prod_univ_one, ← mul_assoc, ← negVarPow_add]
  norm_num [negVarPow, coeff_single_mul, coeff_symmetricIndex_zero_low.1]
  exact Int.negOnePow_even 2 even_two

/-- Unequal turnings at two types are told apart: the summand starts above degree zero. -/
theorem coeff_quadSummand_pairs :
    (foldedTetrahedron.quadSummand (fun _ => 0) (fun _ j => if j = 1 then -1 else 0)
      fun _ => 0).coeff 0 = 0 := by
  rw [quadSummand_eq, indexSummand]
  simp only [weightedRow, zero_mul, sum_const_zero, add_zero, mul_zero, Fin.prod_univ_one]
  rw [show negVarPow 0 = (1 : LaurentSeries ℤ) by simp [negVarPow], one_mul]
  exact coeff_symmetricIndex_eq_zero (by decide)

/-! ### Well-definedness -/

open scoped Classical in
/-- Well-definedness holds at every row, for every quad choice. -/
theorem isWellDefinedAt_figureEight (Q : Bool → Fin 3) (ω : Bool → Fin 3 → ℤ) :
    figureEight.IsWellDefinedAt Q {edgeA} ω := by
  intro n
  have h := CuspTriangulationSanity.isTorusCusped_figureEight.isWellDefinedAt
    NormalSurfaceSanity.isOneEfficient_figureEight isBasicEdges_figureEight.1 ω n
  simp only [quadSummand_eq] at h ⊢
  exact h

theorem not_isWellDefinedAt_twistedDouble :
    ∃ Q B, twistedDouble.IsBasicEdges Q B ∧ ¬twistedDouble.IsWellDefinedAt Q B 0 := by
  have hT := CuspTriangulationSanity.isTorusCusped_twistedDouble
  obtain ⟨B, hB⟩ := hT.exists_isBasicEdges fun _ => 0
  exact ⟨_, B, hB, fun h => NormalSurfaceSanity.not_isOneEfficient_twistedDouble
    (hT.isOneEfficient_of_isWellDefinedAt hB h)⟩

/-- With torus cusps all quad choices and sets of basic edges give one answer, and it is yes
exactly when the sum over classes of edge weights exists at every row. -/
theorem isWellDefinedAt_zero_iff {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsTorusCusped) {Q Q' : T.Tet → Fin 3} {B B' : Finset T.Edge}
    (hB : T.IsBasicEdges Q B) (hB' : T.IsBasicEdges Q' B') :
    (T.IsWellDefinedAt Q B 0 ↔ T.IsWellDefinedAt Q' B' 0) ∧
      (T.IsWellDefinedAt Q B 0 ↔ ∀ ω, ∃ I, T.IsIndexSum ω I) :=
  ⟨hT.isWellDefinedAt_zero_iff hB hB', hT.isWellDefinedAt_zero_iff_exists_isIndexSum hB⟩

open scoped Classical in
/-- Where the sum over classes is defined the index is well defined at that row, and the sum over
the weights on basic edges is that sum. -/
theorem isWellDefinedAt_of_isIndexSum {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsTorusCusped) {Q : T.Tet → Fin 3} {B : Finset T.Edge} (hB : T.IsBasicEdges Q B)
    {ω : T.Tet → Fin 3 → ℤ} {I : LaurentSeries ℤ} (h : T.IsIndexSum ω I) :
    T.IsWellDefinedAt Q B ω ∧ ∃ s : HahnSeries.SummableFamily ℤ ℤ ({e // e ∈ B} → ℤ),
      (∀ k, s k = T.quadSummand Q ω (T.extendWeights B k)) ∧ s.hsum = I := by
  obtain ⟨s, hs, hI⟩ := h.exists_family_basic hT hB
  refine ⟨fun n => ?_, s, hs, hI⟩
  obtain ⟨m, hm⟩ : BddBelow (⋃ x, (s x).support) := by
    rcases (⋃ x, (s x).support).eq_empty_or_nonempty with hU | hU
    · rw [hU]; exact bddBelow_empty
    · exact ⟨_, fun d hd => Set.IsWF.min_le s.isPWO_iUnion_support.isWF hU hd⟩
  refine ((Set.finite_Icc m n).biUnion fun d _ => s.finite_co_support d).subset ?_
  rintro k ⟨d, hd, hne⟩
  rw [← hs k] at hne
  exact Set.mem_biUnion ⟨hm (Set.mem_iUnion.2 ⟨k, hne⟩), hd⟩ hne

/-! ### Lattice and sum over classes -/

/-- Both edges of the figure-eight triangulation have two ends on its cusp. -/
theorem cuspIncidence_figureEight (h : figureEight.Cusp) (e : figureEight.Edge) :
    figureEight.cuspIncidence h e = 2 := by
  classical
  induction e using Quot.ind with | mk x => ?_
  have hone : ∀ a, figureEight.cuspAt x.1 a = h := fun a =>
    figureEightCuspEquiv.injective (Subsingleton.elim _ _)
  change (x.2.1.filter fun a => figureEight.cuspAt x.1 a = h).card = 2
  rw [Finset.filter_true_of_mem fun a _ => hone a]
  exact x.2.2

/-- Every column of the incidence matrix has the sum two. -/
theorem sum_cuspIncidence {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M) (e : T.Edge) :
    ∑ h, T.cuspIncidence h e = 2 := by
  classical
  induction e using Quot.ind with | mk x => ?_
  exact (Finset.card_eq_sum_card_fiberwise (f := T.cuspAt x.1) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _).symm.trans x.2.2

/-- All real multiples of `(1, 1)`, and nothing with two different values, are in the span of the figure-eight cusp
relation. -/
theorem mem_cuspRelationSpan_figureEight :
    (∀ r : ℝ, (fun _ => r) ∈ figureEight.cuspRelationSpan) ∧
      ∀ s : figureEight.Edge → ℝ, s edgeA ≠ s edgeB → s ∉ figureEight.cuspRelationSpan := by
  classical
  have h0 : ∀ h e, (figureEight.cuspIncidence h e : ℝ) = 2 := fun h e => by
    rw [cuspIncidence_figureEight]; norm_num
  constructor
  · intro r
    have : (fun _ : figureEight.Edge => r) =
        (r / 2) • fun e => (figureEight.cuspIncidence (figureEight.cuspAt false 0) e : ℝ) := by
      funext e
      simp [h0]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · intro s hs h
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
    have hA := congrFun hu edgeA
    have hB := congrFun hu edgeB
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h0] at hA hB
    exact hs (hA.symm.trans hB)

/-- The lattice of the figure-eight knot is the diagonal. -/
theorem mem_cuspLattice_figureEight (s : figureEight.Edge → ℤ) :
    s ∈ figureEight.cuspLattice ↔ s edgeA = s edgeB := by
  have hone : ∀ t a, figureEight.cuspAt t a = figureEight.cuspAt false 0 := fun t a =>
    figureEightCuspEquiv.injective (Subsingleton.elim _ _)
  rw [mem_cuspLattice_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hA := hu false 0 1 (by decide)
    have hB := hu false 0 2 (by decide)
    simp only [hone] at hA hB
    exact_mod_cast hA.trans hB.symm
  · intro h
    refine ⟨fun _ => (s edgeA : ℚ) / 2, fun t a b _ => ?_⟩
    rcases edge_cases (figureEight.joinEdge t a b) with e | e <;> rw [e] <;> simp [← h]

/-- In the oriented double the lattice is neither the diagonal nor everything. -/
theorem cuspLattice_orientedDouble :
    (fun e => if 0 ∈ (doubleEdgeEquiv e).1 then 1 else 0) ∈ orientedDouble.cuspLattice ∧
      (fun e => if (doubleEdgeEquiv e).1 = {0, 1} then 1 else 0) ∉ orientedDouble.cuspLattice := by
  classical
  refine ⟨(mem_cuspLattice_iff _).2
    ⟨fun c => if doubleCuspEquiv c = 0 then 1 else 0, fun t a b hab => ?_⟩, ?_⟩
  · have key : ∀ (t : Bool) (x : TetEdge), (if 0 ∈ (if t then x.1.image (Equiv.swap 0 1) else x.1)
        then (1 : ℚ) else 0) = ∑ a ∈ x.1, if doubleCusp (t, a) = 0 then 1 else 0 := by
      decide +kernel
    have he : ∀ x : TetEdge, (doubleEdgeEquiv (orientedDouble.edge t x)).1 =
        if t then x.1.image (Equiv.swap 0 1) else x.1 := by
      intro x
      cases t <;> rfl
    simp only [joinEdge, he]
    rw [apply_ite (Int.cast : ℤ → ℚ), Int.cast_one, Int.cast_zero, key t (TetEdge.join a b),
      show (TetEdge.join a b).1 = {a, b} by simp [TetEdge.join, hab, TetEdge.mk'], sum_pair hab]
    rfl
  · rw [mem_cuspLattice_iff]
    rintro ⟨u, hu⟩
    have h (a b : Fin 4) (hab : a ≠ b) :
        ((if ({a, b} : Finset (Fin 4)) = {0, 1} then 1 else 0 : ℤ) : ℚ) =
          u (orientedDouble.cuspAt false a) + u (orientedDouble.cuspAt false b) := by
      have e : TetEdge.join a b = ⟨{a, b}, card_pair hab⟩ :=
        Subtype.ext (by simp [TetEdge.join, hab, TetEdge.mk'])
      rw [← hu false a b hab, joinEdge, e]
      rfl
    have h1 := h 0 1 (by decide); have h2 := h 2 3 (by decide)
    have h3 := h 0 2 (by decide); have h4 := h 1 3 (by decide)
    simp +decide at h1 h2 h3 h4
    linarith

theorem indexSummand_add_lattice_figureEight (ω : Bool → Fin 3 → ℤ) :
    ∀ k, ∀ s ∈ figureEight.cuspLattice,
      figureEight.indexSummand ω (k + s) = figureEight.indexSummand ω k :=
  CuspTriangulationSanity.isTorusCusped_figureEight.indexSummand_add_of_mem_cuspLattice ω

/-- With spherical cusps the summand is not invariant under the cusp lattice. -/
theorem indexSummand_add_lattice_orientedDouble :
    ¬∀ k, ∀ s ∈ orientedDouble.cuspLattice,
      orientedDouble.indexSummand (fun _ _ => 0) (k + s) =
        orientedDouble.indexSummand (fun _ _ => 0) k := by
  classical
  intro h
  have hs : (fun _ => (2 : ℤ)) ∈ orientedDouble.cuspLattice :=
    (mem_cuspLattice_iff _).2 ⟨fun _ => 1, fun _ _ _ _ => by norm_num⟩
  have hcard : Fintype.card orientedDouble.Edge = 6 := by
    rw [Fintype.card_congr doubleEdgeEquiv]; rfl
  have h2 : ∀ t j, (∑ e, (orientedDouble.edgeCount e t j : ℤ)) = 2 := fun t j => by
    exact_mod_cast orientedDouble.sum_edgeCount t j
  have hval : ∀ c : ℤ, orientedDouble.indexSummand (fun _ _ => 0) (fun _ => c) =
      negVarPow (2 * (6 * c) + (-(2 * c) + -(2 * c))) *
        (symmetricIndex 0 0 0 * symmetricIndex 0 0 0) := fun c => by
    have hr : ∀ t j, orientedDouble.weightedRow (fun _ => c) (fun _ _ => 0) t j = 0 + 2 * c := by
      intro t j
      simp only [weightedRow, ← mul_sum, h2]
      ring
    have hsum : ∑ _e : orientedDouble.Edge, c = 6 * c := by
      rw [sum_const, card_univ, hcard, nsmul_eq_mul]
      norm_num
    rw [indexSummand, hsum]
    simp only [hr, symmetricIndex_add, Fintype.prod_bool, negVarPow_add]
    ring
  have hk := h (fun _ => 0) _ hs
  rw [show ((fun _ : orientedDouble.Edge => (0 : ℤ)) + fun _ => (2 : ℤ)) = fun _ => (2 : ℤ) from
    funext fun _ => by simp, hval, hval] at hk
  have hJ : symmetricIndex 0 0 0 ≠ 0 := fun e => by
    have := coeff_symmetricIndex_zero_low.1
    rw [e] at this
    simp at this
  have hp := congrArg (fun x : LaurentSeries ℤ => x.coeff 0)
    (mul_right_cancel₀ (mul_ne_zero hJ hJ) hk)
  simp [negVarPow] at hp

/-- On every triangulation with one cusp the sum over classes is the sum with one omitted edge: the
index of one-cusped triangulations is the case of one cusp of the index with any number of cusps. -/
theorem isIndexSum_iff_isThreeDIndex_of_isOneCusped {M : Type} [TopologicalSpace M]
    {T : GluedTetrahedra M} (hT : T.IsOneCusped) (ω : T.Tet → Fin 3 → ℤ) (I : LaurentSeries ℤ) :
    T.IsIndexSum ω I ↔ T.IsThreeDIndex ω I := by
  classical
  obtain ⟨v, hv⟩ := hT.2.1
  have hone : ∀ h : T.Cusp, h = Quot.mk _ v := fun h => by
    induction h using Quot.ind with | mk y => ?_
    exact (Quot.eqvGen_sound (hv y)).symm
  have : Subsingleton T.Cusp := ⟨fun a b => (hone a).trans (hone b).symm⟩
  let e₁ : T.Edge := T.edge v.1 ⟨{0, 1}, rfl⟩
  let h₀ : T.Cusp := Quot.mk _ v
  have hinc : ∀ h e, T.cuspIncidence h e = 2 := fun h e => by
    rw [← sum_cuspIncidence T e, Fintype.sum_subsingleton _ h]
  have mem : ∀ s : T.Edge → ℤ, s ∈ T.cuspLattice ↔ ∀ e, s e = s e₁ := by
    intro s
    change (fun e => (s e : ℝ)) ∈ T.cuspRelationSpan ↔ _
    rw [cuspRelationSpan, Submodule.mem_span_range_iff_exists_fun]
    simp only [hinc, Fintype.sum_subsingleton _ h₀]
    constructor
    · rintro ⟨u, hu⟩ e
      have h := (congrFun hu e).symm.trans ((congrFun hu e₁).trans rfl)
      exact_mod_cast h
    · intro h
      refine ⟨fun _ => (s e₁ : ℝ) / 2, funext fun e => ?_⟩
      simp [h e]
  rw [T.isThreeDIndex_iff hT e₁]
  let norm : (T.Edge → ℤ) → {k : T.Edge → ℤ // k e₁ = 0} :=
    fun k => ⟨fun x => k x + -k e₁, add_neg_cancel _⟩
  have hnorm : ∀ k, T.indexSummand ω (norm k).1 = T.indexSummand ω k :=
    fun k => T.indexSummand_add_const ω k _ hT.2.2.1
  let e : (T.Edge → ℤ) ⧸ T.cuspLattice ≃ {k : T.Edge → ℤ // k e₁ = 0} :=
    { toFun := Quotient.lift norm fun k l hkl => by
        have h := (mem _).1 (QuotientAddGroup.leftRel_apply.1 hkl)
        refine Subtype.ext (funext fun x => ?_)
        have hx := h x
        simp only [Pi.add_apply, Pi.neg_apply] at hx
        simp only [norm]
        linarith
      invFun := fun k => QuotientAddGroup.mk k.1
      left_inv := fun x => by
        obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact QuotientAddGroup.eq.2 ((mem _).2 fun x => by simp [norm])
      right_inv := fun k => Subtype.ext (funext fun x => by simp [norm, k.2]) }
  constructor
  · intro h
    obtain ⟨s, hs, hI⟩ := h (fun x => (e x).1) fun x => e.left_inv x
    refine ⟨SummableFamily.Equiv e s, fun k => ?_, by rw [SummableFamily.hsum_equiv, hI]⟩
    rw [SummableFamily.Equiv_toFun, hs, Equiv.apply_symm_apply]
  · rintro ⟨s, hs, hI⟩ r hr
    refine ⟨SummableFamily.Equiv e.symm s, fun x => ?_, by rw [SummableFamily.hsum_equiv, hI]⟩
    rw [SummableFamily.Equiv_toFun, hs, Equiv.symm_symm]
    conv_lhs => rw [← hr x]
    exact hnorm (r x)

/-- For the figure-eight knot the sum over classes is the sum with one omitted edge. -/
theorem isIndexSum_iff_isThreeDIndex (ω : Bool → Fin 3 → ℤ) (I : LaurentSeries ℤ) :
    figureEight.IsIndexSum ω I ↔ figureEight.IsThreeDIndex ω I :=
  isIndexSum_iff_isThreeDIndex_of_isOneCusped ThreeDIndexSanity.isOneCusped ω I

/-- The sum over the basic edge of the summands of a quad choice is the sum over classes. -/
theorem isIndexSum_basic (Q : Bool → Fin 3) (ω : Bool → Fin 3 → ℤ) (I : LaurentSeries ℤ)
    (h : figureEight.IsIndexSum ω I) :
    ∃ s : SummableFamily ℤ ℤ ({x // x ∈ ({edgeA} : Finset figureEight.Edge)} → ℤ),
      (∀ k, s k = figureEight.quadSummand Q ω (figureEight.extendWeights {edgeA} k)) ∧
        s.hsum = I := by
  classical
  obtain ⟨-, h⟩ := (isIndexSum_iff_isThreeDIndex ω I).1 h
  obtain ⟨s, hs, hI⟩ := h edgeB
  let e : {k : figureEight.Edge → ℤ // k edgeB = 0} ≃
      ({x // x ∈ ({edgeA} : Finset figureEight.Edge)} → ℤ) :=
    { toFun := fun k x => k.1 x.1
      invFun := fun k => ⟨figureEight.extendWeights {edgeA} k,
        dif_neg fun h => edges_figureEight_ne (Finset.mem_singleton.1 h).symm⟩
      left_inv := fun k => Subtype.ext (figureEight.extendWeights_restrict _ _ fun x hx => by
        rcases edge_cases x with rfl | rfl
        · exact absurd (Finset.mem_singleton_self _) hx
        · exact k.2)
      right_inv := fun k => funext fun x => dif_pos x.2 }
  refine ⟨SummableFamily.Equiv e s, fun k => ?_, by rw [SummableFamily.hsum_equiv, hI]⟩
  rw [SummableFamily.Equiv_toFun, hs, quadSummand_eq]
  rfl

theorem exists_isIndexSum_zero :
    ∃ I, figureEight.IsIndexSum (fun _ _ => 0) I ∧ I.coeff 0 = 1 ∧ I.coeff 2 = -2 := by
  obtain ⟨I, h, h'⟩ := ThreeDIndexSanity.threeDIndex_figureEight
  exact ⟨I, (isIndexSum_iff_isThreeDIndex _ I).2 h, h'⟩

/-- Adding the incidence numbers of an edge to the turning numbers multiplies the index by
`q⁻¹`: it moves the weights by one on that edge. -/
theorem isIndexSum_add_edgeCount {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (ω : T.Tet → Fin 3 → ℤ) (I : LaurentSeries ℤ) (e : T.Edge) (h : T.IsIndexSum ω I) :
    T.IsIndexSum (fun t j => ω t j + T.edgeCount e t j) (negVarPow (-2) * I) := by
  classical
  let δ : T.Edge → ℤ := Pi.single e 1
  have shift : ∀ k, T.indexSummand (fun t j => ω t j + T.edgeCount e t j) k =
      negVarPow (-2) * T.indexSummand ω (k + δ) := fun k => by
    have hw : ∀ t j, T.weightedRow k (fun t j => ω t j + T.edgeCount e t j) t j =
        T.weightedRow (k + δ) ω t j := fun t j => by
      simp only [weightedRow, δ, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul,
        one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      ring
    simp only [indexSummand, hw, ← mul_assoc, ← negVarPow_add, δ, Pi.add_apply, sum_add_distrib,
      Pi.single_apply, sum_ite_eq', mem_univ, if_true]
    ring_nf
  intro r hr
  let c : (T.Edge → ℤ) ⧸ T.cuspLattice := QuotientAddGroup.mk δ
  obtain ⟨s, hs, hI⟩ := h (fun x => r (x - c) + δ) fun x => by
    rw [QuotientAddGroup.mk_add, hr, sub_add_cancel]
  refine ⟨negVarPow (-2) • SummableFamily.Equiv (Equiv.subRight c) s, fun x => ?_, by
    rw [SummableFamily.hsum_smul, SummableFamily.hsum_equiv, hI]⟩
  rw [SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul, SummableFamily.Equiv_toFun,
    Equiv.subRight_symm_apply, hs, add_sub_cancel_right, shift]

/-- The loop around a vertex, at an end of an edge, has the index of no curve times `q⁻¹`: so
inessential curves are rightly left out of the index at a class. -/
theorem isIndexSum_vertexCircle (I : LaurentSeries ℤ)
    (h : figureEight.IsIndexSum (fun _ _ => 0) I) :
    figureEight.IsIndexSum (vertexCircle 0).turningNumber (negVarPow (-2) * I) := by
  have e : (vertexCircle 0).turningNumber =
      fun t j => (0 : ℤ) + figureEight.edgeCount (figureEight.edge false ⟨{0, 1}, rfl⟩) t j :=
    funext fun t => funext fun j => by
      rw [(NormalMulticurveSanity.turningNumber_vertexCircle t j).1, zero_add]
  rw [e]
  exact isIndexSum_add_edgeCount figureEight _ I _ h

/-! ### Meridians and longitudes -/

theorem isEssential_doubleMeridian : doubleMeridian.IsEssential := by
  intro t a c i hi hm
  rw [doubleMeridian.componentTurning_eq (fun x => if x.1 then decide (x.2.2.2 = 0)
      else decide (x.2.2.2 = 1))
    (fun {_ _ _ _} hi {_ _ _ _} hi' => doubleMeridian.sameComponent_iff_label
      (fun x => if x.1 then decide (x.2.2.2 = 0) else decide (x.2.2.2 = 1))
      (by unfold NormalMulticurve.crossingArcs; decide +kernel)
      (fun b => (false, 0, 1, if b then 1 else 0)) (fun x => if x.1 then 1 else 0)
      (by unfold NormalMulticurve.ArcLink NormalMulticurve.crossingArcs; decide +kernel) hi hi')
    hi] at hm
  have key : ∀ k, periods (figureEight.sideFlux (doubleMeridian.labelWeight (fun x =>
      if x.1 then decide (x.2.2.2 = 0) else decide (x.2.2.2 = 1)) k)) ≠ 0 := by
    unfold periods sideFlux
    decide +kernel
  exact key _ (periods_eq_zero_of_mem _ hm)

/-- The periods of a class. -/
def classPeriods : figureEight.PeripheralHomology →+ ℤ × ℤ :=
  QuotientAddGroup.lift _ CuspTriangulationSanity.periodsHom fun φ hφ =>
    periods_eq_zero_of_mem _ (AddSubgroup.mem_addSubgroupOf.1 hφ)

theorem classPeriods_injective : Function.Injective classPeriods := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (QuotientAddGroup.eq_zero_iff _).2 ((IndexExamples.mem_peripheralBoundaries_iff _ φ.2).2 hx)

theorem classPeriods_homologyClass (γ : figureEight.NormalMulticurve) :
    classPeriods γ.homologyClass = periods (figureEight.sideFlux γ.cornerTurning) := rfl

theorem classPeriods_sum (μ lam : figureEight.Cusp → figureEight.NormalMulticurve)
    (c : figureEight.Cusp → ℤ × ℤ) :
    classPeriods (∑ h, ((c h).1 • (μ h).homologyClass + (c h).2 • (lam h).homologyClass)) =
      (c (figureEightCuspEquiv.symm 0)).1 •
          periods (figureEight.sideFlux (μ (figureEightCuspEquiv.symm 0)).cornerTurning) +
        (c (figureEightCuspEquiv.symm 0)).2 •
          periods (figureEight.sideFlux (lam (figureEightCuspEquiv.symm 0)).cornerTurning) := by
  rw [Fintype.sum_eq_single (figureEightCuspEquiv.symm 0)
      fun h hne => absurd (figureEightCuspEquiv.injective (Subsingleton.elim _ _)) hne,
    map_add, map_zsmul, map_zsmul, classPeriods_homologyClass, classPeriods_homologyClass]

theorem isPeripheralBasis_figureEight :
    figureEight.IsPeripheralBasis (fun _ => meridian) (fun _ => longitude) ∧
      ¬figureEight.IsPeripheralBasis (fun _ => meridian) (fun _ => meridian) ∧
      ¬figureEight.IsPeripheralBasis (fun _ => doubleMeridian) (fun _ => longitude) ∧
      ¬figureEight.IsPeripheralBasis (fun _ => vertexCircle 0) (fun _ => longitude) := by
  obtain ⟨hm, hl, -⟩ := NormalMulticurveSanity.periods_homology
  have hd : periods (figureEight.sideFlux doubleMeridian.cornerTurning) = (2, 0) := by
    unfold periods sideFlux NormalMulticurve.cornerTurning signedCount
    decide +kernel
  have lies : ∀ (γ : figureEight.NormalMulticurve) h, γ.LiesOn h := fun γ h t a c _ =>
    figureEightCuspEquiv.injective (Subsingleton.elim _ _)
  refine ⟨⟨fun h => ⟨NormalMulticurveSanity.isEssential_meridian,
    NormalMulticurveSanity.isEssential_longitude, lies _ h, lies _ h⟩, fun c c' e => ?_,
    fun x => ?_⟩, fun h => ?_, fun h => ?_,
    fun h => NormalMulticurveSanity.not_isEssential_vertexCircle (h.1 (figureEight.cuspAt false 0)).1⟩
  · have e' := congrArg classPeriods e
    rw [classPeriods_sum, classPeriods_sum, hm, hl] at e'
    funext h
    rw [show h = figureEightCuspEquiv.symm 0 from figureEightCuspEquiv.injective (Subsingleton.elim _ _)]
    simpa [Prod.ext_iff] using e'
  · refine ⟨fun _ => classPeriods x, classPeriods_injective ?_⟩
    rw [classPeriods_sum, hm, hl]
    simp
  · have := h.2.1 (a₁ := fun _ => ((1 : ℤ), (0 : ℤ))) (a₂ := fun _ => ((0 : ℤ), (1 : ℤ)))
      (classPeriods_injective (by rw [classPeriods_sum, classPeriods_sum]; simp [hm]))
    exact absurd (congrFun this (figureEightCuspEquiv.symm 0)) (by decide)
  · obtain ⟨c, hc⟩ := h.2.2 meridian.homologyClass
    have e' := congrArg classPeriods hc
    rw [classPeriods_sum, classPeriods_homologyClass, hd, hl, hm] at e'
    simp [Prod.ext_iff] at e'
    omega

/-- A meridian twice over is no meridian. -/
theorem not_isPeripheralBasis_doubleMeridian :
    ¬figureEight.IsPeripheralBasis (fun _ => doubleMeridian) (fun _ => longitude) :=
  isPeripheralBasis_figureEight.2.2.1

/-- The tori are disjoint, so a multicurve on two of them has the class zero. -/
theorem homologyClass_eq_zero_of_liesOn {γ : twoCusped.NormalMulticurve} {h h' : twoCusped.Cusp}
    (hne : h ≠ h') (hh : γ.LiesOn h) (hh' : γ.LiesOn h') : γ.homologyClass = 0 := by
  have hturn : γ.cornerTurning = 0 := funext fun t => funext fun a => funext fun c => by
    by_cases e : γ.arcs t a c = []
    · simp [NormalMulticurve.cornerTurning, signedCount, e]
    · exact absurd ((hh t a c e).symm.trans (hh' t a c e)) hne
  refine (congrArg QuotientAddGroup.mk (Subtype.ext ?_)).trans (QuotientAddGroup.mk_zero _)
  show twoCusped.sideFlux γ.cornerTurning = 0
  rw [hturn]
  funext t a b
  simp [sideFlux]

open scoped Classical in
/-- The longitude of a cusp is no longitude of another one: after two longitudes alone change
places the system is no basis, though there is one on the triangulation with two cusps. -/
theorem isPeripheralBasis_longitudes :
    (∃ μ lam, twoCusped.IsPeripheralBasis μ lam) ∧
      ∀ μ lam, twoCusped.IsPeripheralBasis μ lam → ∀ h h', h ≠ h' →
        ¬twoCusped.IsPeripheralBasis μ (lam ∘ Equiv.swap h h') := by
  obtain ⟨-, hT, -⟩ := not_isBasicEdges_twoCusped
  refine ⟨hT.exists_isPeripheralBasis, fun μ lam hb h h' hne hs => ?_⟩
  have moved : (lam h).LiesOn h' := by
    simpa using (hs.1 h').2.2.2
  have zero := homologyClass_eq_zero_of_liesOn hne (hb.1 h).2.2.2 moved
  have same : (Pi.single h ((0 : ℤ), (1 : ℤ)) : twoCusped.Cusp → ℤ × ℤ) = 0 := by
    refine hb.2.1 (Finset.sum_congr rfl fun k _ => ?_)
    by_cases hk : k = h
    · subst hk
      simp [zero]
    · simp [hk]
  simpa using congrFun same h

/-- The charge `(0, 1)` turns as the meridian, `(1, 0)` as the longitude backwards. -/
theorem chargeTurning_figureEight (t : Bool) (j : Fin 3) :
    figureEight.chargeTurning (fun _ => meridian) (fun _ => longitude) 0 1 t j =
        -twoStepLoop.cornerCount t j ∧
      figureEight.chargeTurning (fun _ => meridian) (fun _ => longitude) 1 0 t j =
        -longitude.turningNumber t j := by
  have hs : ∀ f : figureEight.Cusp → ℤ, ∑ h, f h = f (figureEightCuspEquiv.symm 0) := fun f =>
    Fintype.sum_eq_single _ fun h hne =>
      absurd (figureEightCuspEquiv.injective (Subsingleton.elim _ _)) hne
  simp only [chargeTurning, hs, Pi.zero_apply, Pi.one_apply]
  rw [NormalMulticurveSanity.turningNumber_meridian, cornerCount_shortLoop, cornerCount_twoStepLoop]
  constructor <;> ring

/-- **The charge `(m, e)` is the class `∑ (e μ - m λ)`:** the index at its turning numbers is
the index at that class. -/
theorem isIndexSum_chargeTurning_iff {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsTorusCusped) {μ lam : T.Cusp → T.NormalMulticurve}
    (hb : T.IsPeripheralBasis μ lam) (m e : T.Cusp → ℤ) (I : LaurentSeries ℤ) :
    T.IsIndexSum (T.chargeTurning μ lam m e) I ↔ T.IsPeripheralIndex
      (∑ h, (e h • (μ h).homologyClass - m h • (lam h).homologyClass)) I :=
  hT.isIndexSum_chargeTurning_iff hb m e I

open Classical in
/-- On the figure-eight the turning numbers of a charge are those of every essential multicurve
of its class, up to rows of edges and constants in each tetrahedron. -/
theorem chargeTurning_congr_figureEight (m e : figureEight.Cusp → ℤ)
    (γ : figureEight.NormalMulticurve) (hγ : γ.IsEssential)
    (hx : γ.homologyClass = ∑ h, (e h • meridian.homologyClass - m h • longitude.homologyClass)) :
    ∃ (K : figureEight.Edge → ℤ) (c : Bool → ℤ), ∀ t j,
      figureEight.chargeTurning (fun _ => meridian) (fun _ => longitude) m e t j =
        γ.turningNumber t j + (∑ x, K x * (figureEight.edgeCount x t j : ℤ) + c t) := by
  have hT := CuspTriangulationSanity.isTorusCusped_figureEight
  obtain ⟨u, κ, hw, -⟩ :=
    hT.chargeCorners_sub_mem_balanced isPeripheralBasis_figureEight.1 m e hγ hx
  have hcorner : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 →
      ∑ h, (e h * meridian.cornerTurning t (π 0) (π 1) -
          m h * longitude.cornerTurning t (π 0) (π 1)) =
        γ.cornerTurning t (π 0) (π 1) +
          (figureEight.vertexWeight u t (π 0) (π 1) + κ (t, π 0)) :=
      fun t π hπ => by
    have := hw (t, ⟨π, hπ⟩)
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    change ∑ h, (e h * meridian.cornerTurning t (π 0) (π 1) -
        m h * longitude.cornerTurning t (π 0) (π 1)) - γ.cornerTurning t (π 0) (π 1) =
      u (figureEight.vertexAt (Wedge.corner figureEight (t, ⟨π, hπ⟩))) + κ (t, π 0) at this
    simp only [Wedge.corner] at this
    rw [vertexWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 1))]
    linarith
  refine ⟨fun x => ∑ v with CuspVertex.edge figureEight v = x, u v,
    fun t => ∑ a, κ (t, a), fun t j => ?_⟩
  rw [← sum_cornerWeight_eq hT.1 u κ]
  simp only [chargeTurning, NormalMulticurve.turningNumber, mul_sum, ← sum_sub_distrib]
  rw [sum_comm, ← sum_add_distrib]
  exact sum_congr rfl fun π hπ => hcorner t π (mem_filter.1 hπ).2.1

open Classical in
/-- The charge `(-1, 0)` is the class of the longitude. -/
theorem chargeTurning_congr_longitude :
    ∃ (K : figureEight.Edge → ℤ) (c : Bool → ℤ), ∀ t j,
      figureEight.chargeTurning (fun _ => meridian) (fun _ => longitude) (-1) 0 t j =
        longitude.turningNumber t j + (∑ x, K x * (figureEight.edgeCount x t j : ℤ) + c t) := by
  refine chargeTurning_congr_figureEight _ _ _ NormalMulticurveSanity.isEssential_longitude ?_
  rw [Fintype.sum_eq_single (figureEightCuspEquiv.symm 0) fun h hne =>
    absurd (figureEightCuspEquiv.injective (Subsingleton.elim _ _)) hne]
  simp

/-! ### The index at a class -/

/-- The index at an essential multicurve is the index at its class. -/
theorem isPeripheralIndex_of_isIndexSum (γ : figureEight.NormalMulticurve) (hγ : γ.IsEssential)
    {I : LaurentSeries ℤ} (h : figureEight.IsIndexSum γ.turningNumber I) :
    figureEight.IsPeripheralIndex γ.homologyClass I :=
  ⟨⟨γ, hγ, rfl⟩, fun _ hδ he =>
    CuspTriangulationSanity.isTorusCusped_figureEight.isIndexSum_of_homologyClass_eq hγ hδ he.symm h⟩

/-- Homology invariance, for all triangulations with torus cusps: the index at a class is the sum
at any one of its essential multicurves. -/
theorem isPeripheralIndex_iff {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsTorusCusped) (γ : T.NormalMulticurve) (hγ : γ.IsEssential) (I : LaurentSeries ℤ) :
    T.IsPeripheralIndex γ.homologyClass I ↔ T.IsIndexSum γ.turningNumber I :=
  ⟨fun h => h.2 γ hγ rfl,
    fun h => ⟨⟨γ, hγ, rfl⟩, fun _ hδ e => hT.isIndexSum_of_homologyClass_eq hγ hδ e.symm h⟩⟩

/-- Gluings that reverse the numberings carry no multicurves, so the double has the index at no
class whatever. -/
theorem not_exists_isPeripheralIndex_doubled :
    ¬∃ x I, doubled.IsPeripheralIndex x I := by
  rintro ⟨x, I, ⟨γ, -, -⟩, -⟩
  exact absurd (γ.sign_perm (0 : Fin 4)) (by decide)

/-- At the class zero the index begins `1 - 2q`, and the zero series is not the index there. -/
theorem isPeripheralIndex_zero :
    ∃ I, figureEight.IsPeripheralIndex 0 I ∧ I.coeff 0 = 1 ∧ I.coeff 2 = -2 ∧
      ¬figureEight.IsPeripheralIndex 0 0 := by
  obtain ⟨I, hI, h0, h2⟩ := exists_isIndexSum_zero
  have hw : emptyCurve.turningNumber = fun _ _ => 0 := by
    funext t j
    simp [NormalMulticurve.turningNumber, NormalMulticurve.cornerTurning, signedCount]
  have hp := isPeripheralIndex_of_isIndexSum emptyCurve NormalMulticurveSanity.isEssential_emptyCurve
    (hw.symm ▸ hI)
  rw [NormalMulticurveSanity.homologyClass_values.2.2.2.1] at hp
  refine ⟨I, hp, h0, h2, fun h => ?_⟩
  have := IsIndexSum.unique (hw ▸ h.2 emptyCurve NormalMulticurveSanity.isEssential_emptyCurve
    NormalMulticurveSanity.homologyClass_values.2.2.2.1) hI
  rw [← this] at h0
  simp at h0

/-- At the class of a meridian the index begins `-2q`. -/
theorem isPeripheralIndex_meridian :
    ∃ I, figureEight.IsPeripheralIndex meridian.homologyClass I ∧ I.coeff 0 = 0 ∧
      I.coeff 2 = -2 := by
  have h := ThreeDIndexSanity.isThreeDIndex_indexFamily (-1)
  have hrow : ThreeDIndexSanity.row (-1) = meridian.turningNumber := by
    funext t j
    rw [NormalMulticurveSanity.turningNumber_meridian, cornerCount_shortLoop, ← cornerCount_twoStepLoop]
    simp [ThreeDIndexSanity.row]
  rw [hrow] at h
  refine ⟨_, isPeripheralIndex_of_isIndexSum meridian NormalMulticurveSanity.isEssential_meridian
    ((isIndexSum_iff_isThreeDIndex _ _).2 h), ?_, ?_⟩
  · rw [ThreeDIndexSanity.coeff_index, FigureEight.finsum_coeff_zero]; decide
  · rw [ThreeDIndexSanity.coeff_index, FigureEight.finsum_coeff_two]; decide

end TuraevViro.GluedTetrahedra.IndexSanity

end
