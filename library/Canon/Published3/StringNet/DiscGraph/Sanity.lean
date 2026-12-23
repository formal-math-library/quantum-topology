/-
Tests for planar graphs in a disc.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath
import Canon.Lemmas.Links3.CombinatorialMap.CyclicAngle
import Canon.Lemmas.Links3.StringNet.CyclicList
import Canon.Lemmas.Links3.StringNet.DiscGraph
import Canon.Published3.StringNet.DiscGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.List.Cycle

/-!
# Tests for planar graphs in a disc

* The edges at a vertex have one cyclic order, and so have the legs.
* A single vertex with straight legs is a graph; the edges at the vertex and the legs are the same
  in the same order, and for three legs the opposite order is wrong.
* A diameter is a graph without interior vertices and has two legs; two diameters are not a graph.
* A loop at the only vertex is counted there with both ends, and there are no legs.
-/

namespace Published3.DiscGraph

open Filter Topology Set BordismPresentation BordismPresentation.StringNet
open BordismPresentation.StringNet.RimLoop
open scoped Manifold unitInterval Real

section Unique

variable {V E : Type*} [Finite V] [Finite E] (Γ : DiscGraph V E)

/-- **The edges at a vertex have one cyclic order**: for the graph `Γ` the right lists are those of
one cycle. -/
theorem exists_cycle_isEdgeOrder (v : V) :
    ∃ c : Cycle (E × Bool), ∀ l : List (E × Bool),
      Γ.IsEdgeOrder v l ↔ (l : Cycle (E × Bool)) = c := by
  obtain ⟨l, h⟩ := Γ.exists_isEdgeOrder v
  refine ⟨l, fun l' => ⟨fun h' => ?_, fun hr => ?_⟩⟩
  · have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    obtain ⟨t, ht, ht'⟩ := (h.2.2.and h'.2.2).exists
    exact Cycle.coe_eq_coe.2 (CyclicList.isRotated_of_triplewise h'.1 h.1
      (fun a => (h'.2.1 a).trans (h.2.1 a).symm) ht' ht)
  · have hr := (Cycle.coe_eq_coe.1 hr).symm
    exact ⟨hr.nodup_iff.1 h.1, fun a => hr.mem_iff.symm.trans (h.2.1 a),
      h.2.2.mono fun t ht => CyclicList.triplewise_of_isRotated ht hr⟩

/-- **The legs have one cyclic order**. -/
theorem exists_cycle_isLegOrder :
    ∃ c : Cycle (E × Bool), ∀ l : List (E × Bool), Γ.IsLegOrder l ↔ (l : Cycle (E × Bool)) = c := by
  obtain ⟨l, h⟩ := Γ.exists_isLegOrder
  refine ⟨l, fun l' => ⟨fun h' => ?_, fun hr => ?_⟩⟩
  · exact Cycle.coe_eq_coe.2 (CyclicList.isRotated_of_triplewise h'.1 h.1
      (fun a => (h'.2.1 a).trans (h.2.1 a).symm) h'.2.2 h.2.2)
  · have hr := (Cycle.coe_eq_coe.1 hr).symm
    exact ⟨hr.nodup_iff.1 h.1, fun a => hr.mem_iff.symm.trans (h.2.1 a),
      CyclicList.triplewise_of_isRotated h.2.2 hr⟩

end Unique

/-- A straight path is piecewise linear. -/
theorem isPLMap_straight (p u : ℂ) : PL.IsPLMap 𝓘(ℝ, ℂ) fun t : I => p + (t : ℝ) • u := by
  refine BordismPresentation.StringNet.RimLoop.isPLMap_plane (by fun_prop) fun t => ?_
  exact PL.isAffineSelectionAt_of_eventually_eq_affine
    (BordismPresentation.StringNet.RimLoop.lineMap p u) (Eventually.of_forall fun s => by
      simp [BordismPresentation.StringNet.RimLoop.lineMap, add_comm])

/-- The point of the boundary in the direction `θ`. -/
noncomputable def rimPoint (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem norm_rimPoint (θ : ℝ) : ‖rimPoint θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem rimPoint_ne_zero (θ : ℝ) : rimPoint θ ≠ 0 := Complex.exp_ne_zero _

theorem arg_smul_rimPoint {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ((r • rimPoint θ).arg : Real.Angle) = θ := by
  have h := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr θ
  rw [Real.Angle.cos_coe, Real.Angle.sin_coe] at h
  rw [rimPoint, Complex.exp_mul_I, Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h]

theorem injective_rimPoint {n : ℕ} {θ : Fin n → ℝ} (hθ : StrictMono θ)
    (h2 : ∀ i j, θ j < θ i + 2 * π) : Function.Injective fun k => rimPoint (θ k) := by
  intro i j hij
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hij
  have h3 : θ i = θ j + m * (2 * π) := by
    have h4 := congrArg Complex.im hm
    simpa using h4
  have hp := Real.two_pi_pos
  have h5 : (m : ℝ) < 1 := by
    by_contra h
    nlinarith [h2 j i]
  have h6 : (-1 : ℝ) < m := by
    by_contra h
    nlinarith [h2 i j]
  have h7 : m = 0 := by
    have h8 : m < 1 := by exact_mod_cast h5
    have h9 : -1 < m := by exact_mod_cast h6
    omega
  rw [h7, Int.cast_zero, zero_mul, add_zero] at h3
  exact hθ.injective h3

/-- **A single vertex** at the centre of the disc, with straight legs in the directions `θ k`, which
follow each other counterclockwise within one turn. -/
noncomputable def fan {n : ℕ} (θ : Fin n → ℝ) (hθ : StrictMono θ) (h2 : ∀ i j, θ j < θ i + 2 * π) :
    DiscGraph Unit (Fin n) where
  vertex _ := 0
  edge k := ⟨fun t => 0 + (t : ℝ) • rimPoint (θ k), by fun_prop⟩
  vertex_injective := Function.injective_of_subsingleton _
  norm_vertex_lt_one _ := by simp
  isPLMap_edge k := isPLMap_straight 0 _
  isSimplePath_edge k s t hlt hst := by
    have h1 := congrArg norm hst
    simp [norm_rimPoint, abs_of_nonneg s.2.1, abs_of_nonneg t.2.1] at h1
    exact absurd (Subtype.ext h1) hlt.ne
  norm_edge_lt_one k t h0 h1 := by
    simpa [norm_smul, norm_rimPoint, abs_of_nonneg t.2.1] using
      lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
  edge_ne_vertex k t h0 h1 _ := by
    simpa [rimPoint_ne_zero] using h0
  edge_ne_edge k t h0 h1 j hj s hst := by
    have h4 := congrArg norm hst
    simp [norm_rimPoint, abs_of_nonneg s.2.1, abs_of_nonneg t.2.1] at h4
    obtain rfl : t = s := Subtype.ext h4
    have h3 : (t : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
    simp [h3] at hst
    exact hj (injective_rimPoint hθ h2 hst.symm)
  edge_end := by
    rintro ⟨k, _ | _⟩
    · exact .inl ⟨(), by simp [orientedPath]⟩
    · refine .inr ⟨by simp [orientedPath, norm_rimPoint], ?_⟩
      rintro ⟨j, _ | _⟩ h
      · simp [orientedPath, (rimPoint_ne_zero _).symm] at h
      · have h1 : j = k := injective_rimPoint hθ h2 (by simpa [orientedPath] using h)
        rw [h1]

section Fan

variable {n : ℕ} {θ : Fin n → ℝ} (hθ : StrictMono θ) (h2 : ∀ i j, θ j < θ i + 2 * π)

include hθ h2 in
theorem triplewise_ofFn : (List.ofFn fun k => (θ k : Real.Angle)).Triplewise sbtw := by
  rw [List.triplewise_iff_getElem]
  intro i j k hij hjk hk
  simp only [List.getElem_ofFn]
  exact sbtw_coe_angle (hθ hij) (hθ hjk) (h2 _ _)

/-- At the vertex the legs of the fan are in the order of their directions. -/
theorem isEdgeOrder_fan : (fan θ hθ h2).IsEdgeOrder () (List.ofFn fun k => (k, true)) := by
  refine ⟨List.nodup_ofFn.2 fun i j h => congrArg Prod.fst h, ?_, ?_⟩
  · rintro ⟨k, _ | _⟩ <;> simp [fan, orientedPath, rimPoint_ne_zero]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    have h := triplewise_ofFn hθ h2
    simpa [List.map_ofFn, Function.comp_def, fan, orientedPath, arg_smul_rimPoint ht',
      -Complex.real_smul] using h

/-- The legs of the fan are in the order of their directions. -/
theorem isLegOrder_fan : (fan θ hθ h2).IsLegOrder (List.ofFn fun k => (k, true)) := by
  refine ⟨List.nodup_ofFn.2 fun i j h => congrArg Prod.fst h, ?_, ?_⟩
  · rintro ⟨k, _ | _⟩ <;> simp [fan, orientedPath, norm_rimPoint]
  · have h := triplewise_ofFn hθ h2
    have h3 (k : Fin n) : ((rimPoint (θ k)).arg : Real.Angle) = θ k := by
      simpa using arg_smul_rimPoint one_pos (θ k)
    simpa [List.map_ofFn, Function.comp_def, fan, orientedPath, h3] using h

include hθ h2 in
/-- **The graph with a single vertex**: there is a graph whose only vertex is the centre of the disc
and whose edges are the straight legs in the directions `θ k`. -/
theorem exists_fan : ∃ Γ : DiscGraph Unit (Fin n), Γ.vertex () = 0 ∧
    (∀ k (t : I), Γ.edge k t = (t : ℝ) • Complex.exp (θ k * Complex.I)) ∧
      Γ.IsEdgeOrder () (List.ofFn fun k => (k, true)) ∧
        Γ.IsLegOrder (List.ofFn fun k => (k, true)) :=
  ⟨fan θ hθ h2, rfl, fun _ _ => zero_add _, isEdgeOrder_fan hθ h2, isLegOrder_fan hθ h2⟩

/-- The opposite order of three legs is wrong. -/
theorem not_isEdgeOrder_reverse {θ : Fin 3 → ℝ} (hθ : StrictMono θ)
    (h2 : ∀ i j, θ j < θ i + 2 * π) :
    ¬ (fan θ hθ h2).IsEdgeOrder () (List.ofFn fun k => (k, true)).reverse := by
  obtain ⟨c, hc⟩ := (fan θ hθ h2).exists_cycle_isEdgeOrder ()
  rw [hc, ← (hc _).1 (isEdgeOrder_fan hθ h2), Cycle.coe_eq_coe]
  decide

end Fan

/-- **A diameter**: a graph without interior vertices, with one edge. -/
noncomputable def diameter : DiscGraph Empty Unit where
  vertex := Empty.elim
  edge _ := ⟨fun t => -1 + (t : ℝ) • 2, by fun_prop⟩
  vertex_injective := Function.injective_of_subsingleton _
  norm_vertex_lt_one := Empty.rec
  isPLMap_edge _ := isPLMap_straight _ _
  isSimplePath_edge _ s t hlt hst := by
    simp at hst
    exact absurd (Subtype.ext hst) hlt.ne
  norm_edge_lt_one _ t h0 h1 := by
    have h2 : (-1 : ℂ) + (t : ℝ) • 2 = ((2 * t - 1 : ℝ) : ℂ) := by
      rw [Complex.real_smul]
      push_cast
      ring
    have h3 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
    have h4 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
    rw [ContinuousMap.coe_mk, h2, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  edge_ne_vertex _ _ _ _ := Empty.rec
  edge_ne_edge e t _ _ e' he := absurd (Subsingleton.elim _ _) he
  edge_end := by
    rintro ⟨⟨⟩, _ | _⟩ <;> refine .inr ⟨by norm_num [orientedPath], ?_⟩ <;>
      rintro ⟨⟨⟩, _ | _⟩ h <;> first | rfl | norm_num [orientedPath] at h

/-- Both ends of the diameter are legs. -/
theorem isLegOrder_diameter : diameter.IsLegOrder [((), true), ((), false)] := by
  refine ⟨by simp, ?_, by simp⟩
  rintro ⟨⟨⟩, _ | _⟩ <;> norm_num [orientedPath, diameter]

/-- **A loop**: the only edge runs once round a square, and the only vertex is a corner of it. -/
noncomputable def squareLoop : DiscGraph Unit Unit where
  vertex _ := 0
  edge _ := ⟨fun t => (1 / 2 : ℝ) • rim t, by have := StringNets.continuous_rim; fun_prop⟩
  vertex_injective := Function.injective_of_subsingleton _
  norm_vertex_lt_one _ := by simp
  isPLMap_edge _ := by
    classical
    refine isPLMap_plane (ContinuousMap.continuous _) fun _ => ⟨univ, univ_mem,
      {lineMap 0 2, lineMap ⟨1 / 2, -1 / 2⟩ ⟨0, 2⟩, lineMap ⟨3 / 2, 1 / 2⟩ ⟨-2, 0⟩,
        lineMap ⟨0, 2⟩ ⟨0, -2⟩}, fun t _ => ?_⟩
    simp only [ContinuousMap.coe_mk, rim, Finset.exists_mem_insert, Finset.mem_singleton,
      exists_eq_left]
    split_ifs
    · refine .inl ?_
      apply Complex.ext <;> simp [lineMap]
      ring
    · refine .inr (.inl ?_)
      apply Complex.ext <;> simp [lineMap]
      ring
    · refine .inr (.inr (.inl ?_))
      apply Complex.ext <;> simp [lineMap]
      ring
    · refine .inr (.inr (.inr ?_))
      apply Complex.ext <;> simp [lineMap]
      ring
  isSimplePath_edge _ s t hlt hst := by
    have h : rim s = rim t := by simpa using hst
    have hs : (s : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨s.2.1, lt_of_lt_of_le hlt t.2.2⟩
    obtain ht | ht := t.2.2.lt_or_eq
    · exact absurd (StringNets.rim_injOn hs ⟨t.2.1, ht⟩ h) (Subtype.coe_lt_coe.2 hlt).ne
    · rw [ht, rim_one, ← rim_zero] at h
      exact ⟨Subtype.ext (StringNets.rim_injOn hs (by simp) h), Subtype.ext ht⟩
  norm_edge_lt_one _ t h0 h1 := by
    obtain ⟨⟨hr0, hr1⟩, hi0, hi1⟩ := (StringNets.rim_mem t.2).1
    have h2 : ‖rim t‖ ^ 2 = (rim t).re * (rim t).re + (rim t).im * (rim t).im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have h3 : ‖rim t‖ < 2 := by nlinarith [norm_nonneg (rim t)]
    rw [ContinuousMap.coe_mk, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  edge_ne_vertex _ t h0 h1 _ := by
    have h2 : rim t ≠ 0 := fun h => h0 <| Subtype.ext <| StringNets.rim_injOn
      ⟨t.2.1, lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)⟩ (by simp) (h.trans rim_zero.symm)
    simpa using h2
  edge_ne_edge e t _ _ e' he := absurd (Subsingleton.elim _ _) he
  edge_end := by
    rintro ⟨⟨⟩, _ | _⟩ <;> exact .inl ⟨(), by simp [orientedPath, rim_zero, rim_one]⟩

/-- Both ends of the loop are at the vertex. -/
theorem isEdgeOrder_squareLoop : squareLoop.IsEdgeOrder () [((), true), ((), false)] := by
  refine ⟨by simp, ?_, by simp⟩
  rintro ⟨⟨⟩, _ | _⟩ <;> simp [orientedPath, squareLoop, rim_zero, rim_one]

/-- The loop has no legs. -/
theorem isLegOrder_squareLoop : squareLoop.IsLegOrder [] := by
  refine ⟨by simp, ?_, by simp⟩
  rintro ⟨⟨⟩, _ | _⟩ <;> simp [orientedPath, squareLoop, rim_zero, rim_one]

/-- Two diameters cross, so they are not the edges of a graph. -/
theorem not_exists_two_diameters : ¬ ∃ Γ : DiscGraph Empty Bool,
    (∀ t : I, Γ.edge true t = -1 + (t : ℝ) • 2) ∧
      ∀ t : I, Γ.edge false t = (-1 + (t : ℝ) • 2) * Complex.I := by
  rintro ⟨Γ, h1, h2⟩
  let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine Γ.edge_ne_edge true t (fun h => ?_) (fun h => ?_) false (by simp) t ?_
  · have := congrArg Subtype.val h
    norm_num [t] at this
  · have := congrArg Subtype.val h
    norm_num [t] at this
  · rw [h1, h2]
    norm_num [t]

end Published3.DiscGraph
