import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.CurveContraction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Curves

/-!
# The code of the circles of triangles and edges

The circles of triangles and those of edges cross transversely at the crossings and nowhere else.
Read along the circle of a triangle the crossings are the sides opposite the vertices `0, 2, 1`,
along the circle of an edge they follow the wire, and the crossing of the middle side alone is
negative.

## Main results

* `isTransverse_circles`: the circles cross transversely;
* `exists_isCrossingCode_circles`: their code.
-/

noncomputable section

open Set Function Module
open scoped Manifold

namespace Canon.Kuperberg.TriangulationDiagram

open OrderedSimplicialComplex

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

theorem eq_of_curve_eq {γ : SimpleClosedCurve (𝓡 2) (Surface T)} {s t : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (h : γ s = γ t) : s = t :=
  γ.injOn_Ico 0 (by rwa [zero_add]) (by rwa [zero_add]) h

theorem isPositiveFrame_toPlane_iff (a b : ℂ) :
    IsPositiveFrame (euclideanOrientation 2)
      (![toPlane a, toPlane b] ∘ Fin.cast finrank_euclideanSpace_fin) ↔
        0 < a.re * b.im - b.re * a.im := by
  rw [euclideanOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex, comp_assoc,
    Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, toPlane, Complex.orthonormalBasisOneI_repr_apply]

theorem lowerLoop_apply (s : T.Simplex 2) (z : ℤ) :
    (lowerLoop s).curve ((z : ℝ) / 3) = crossingPoint (s, lowerPlace z) :=
  ((lowerLoop s).curve_apply_crossing z).trans (cornerPointOf_crossingFlag _ 1)

theorem upperLoop_apply (e : T.Simplex 1) (z : ℤ) :
    (upperLoop e).curve ((z : ℝ) / wireLength T e) = crossingPoint (wireCrossing T e z) :=
  ((upperLoop e).curve_apply_crossing z).trans (cornerPointOf_crossingFlag _ _)

/-- The velocities at a crossing, in the chart of the crossing. -/
theorem velocity_crossing (e : T.Simplex 1) {z w : ℤ} {s : T.Simplex 2}
    (h : wireCrossing T e w = (s, lowerPlace z)) :
    ∃ α : ℝ, α ≠ 0 ∧ (lowerLoop s).curve.velocity ((z : ℝ) / 3) = toPlane ((6 * α : ℝ) : ℂ) ∧
      (upperLoop e).curve.velocity ((w : ℝ) / wireLength T e) =
        toPlane (((-(tailSign (lowerPlace z) : ℤ) * (2 * wireLength T e) * α : ℝ) : ℂ) *
          Complex.I) := by
  obtain ⟨α, hα, -, hd, hv⟩ := (lowerLoop s).velocity_curve z
  obtain ⟨β, hβ, -, hd', hv'⟩ := (upperLoop e).velocity_curve w
  set ε := -tailSign (wireCrossing T e w).2
  have hP : cornerPointOf ((upperLoop e).fore w) .crossing =
      cornerPointOf ((lowerLoop s).fore z) .crossing := by
    show cornerPointOf (crossingFlag (wireCrossing T e w) ε) _ = _
    rw [cornerPointOf_crossingFlag, h]
    rfl
  have hχa : flagSign ((lowerLoop s).fore z) = -1 := flagSign_crossingFlag _ 1
  have hχb : flagSign ((upperLoop e).fore w) = tailSign (lowerPlace z) :=
    (flagSign_crossingFlag _ _).trans (by rw [neg_neg, h])
  -- the lower direction is read alike in both quarters
  have hαβ : β = α := by
    let q : box := ⟨((2⁻¹ : ℝ), 0), mk_mem_prod (by norm_num) (by norm_num)⟩
    have hq : q.1 = (2⁻¹ : ℝ) • ((1 : ℝ), (0 : ℝ)) := by simp [q]
    have hn : ‖foldPoint .crossing q.1‖ < 1 := by
      simp [q, foldPoint, Corner.point, Complex.norm_def, Complex.normSq_apply]
      norm_num
    have hpt : surfacePoint ((upperLoop e).fore w) q = surfacePoint ((lowerLoop s).fore z) q := by
      show surfacePoint (crossingFlag (wireCrossing T e w) ε) q = _
      rw [surfacePoint_crossingFlag _ _ rfl, h]
      rfl
    have e₁ := hd (1, 0) _ q hq hn
    have e₂ := hd' (1, 0) _ q hq hn
    rw [hP, hpt, e₁, hχa, hχb] at e₂
    rcases Int.units_eq_one_or (tailSign (lowerPlace z)) with e' | e' <;> rw [e'] at e₂ <;>
      simp [zCoord, Complex.ext_iff] at e₂ <;> exact Complex.ext e₂.1.symm e₂.2.symm
  subst hαβ
  refine ⟨β.re, by rcases hα with rfl | rfl <;> simp, ?_, ?_⟩
  · refine hv.trans (congrArg _ ?_)
    rw [hχa]
    rcases hα with rfl | rfl <;> simp [zCoord, Complex.ext_iff, Corner.point,
        lowerLoop] <;> norm_num
  · refine hv'.trans (congrArg _ ?_)
    rw [hχb]
    rcases hα with rfl | rfl <;>
      rcases Int.units_eq_one_or (tailSign (lowerPlace z)) with e' | e' <;>
      simp [e', zCoord, Complex.ext_iff, Corner.point, upperLoop]

/-- The common points of the circles of a triangle and of an edge are crossings. -/
theorem exists_crossing_times {s : T.Simplex 2} {e : T.Simplex 1} {t u : ℝ}
    (h : (upperLoop e).curve u = (lowerLoop s).curve t) :
    ∃ z w : ℤ, wireCrossing T e w = (s, lowerPlace z) ∧
      (upperLoop e).curve u = crossingPoint (s, lowerPlace z) := by
  obtain ⟨⟨s', m⟩, rfl, hside, hx⟩ := exists_crossing_of_mem (s := s) (e := e)
    (x := (upperLoop e).curve u)
    (h ▸ range_curve_lowerLoop s ▸ mem_range_self t)
    (range_curve_upperLoop e ▸ mem_range_self u)
  obtain ⟨w, hw⟩ := (exists_wireCrossing_eq T e _).1 hside
  obtain ⟨z, rfl⟩ := exists_lowerPlace_eq m
  exact ⟨z, w, hw, hx⟩

theorem isTransverse_circles (s : T.Simplex 2) (e : T.Simplex 1) :
    (lowerLoop s).curve.IsTransverse (upperLoop e).curve := by
  intro t u h
  obtain ⟨z, w, hw, hx⟩ := exists_crossing_times h.symm
  obtain ⟨n, hn⟩ := (lowerLoop s).curve.injective_mod ((z : ℝ) / 3) t
    (by rw [lowerLoop_apply, ← hx, h])
  obtain ⟨n', hn'⟩ := (upperLoop e).curve.injective_mod ((w : ℝ) / wireLength T e) u
    (by rw [upperLoop_apply, hw, hx])
  have hlen : (wireLength T e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (wireLength_pos T e).ne'
  have ht : t = ((z + 3 * n : ℤ) : ℝ) / 3 := by rw [hn]; push_cast; ring
  have hu : u = ((w + wireLength T e * n' : ℤ) : ℝ) / wireLength T e := by
    rw [hn']; push_cast; field_simp
  obtain ⟨α, hα, ha, hb⟩ := velocity_crossing e (z := z + 3 * n) (w := w + wireLength T e * n')
    (s := s) (by
      rw [show lowerPlace (z + 3 * n) = lowerPlace z from
          lowerPlace_eq_iff.2 ⟨-n, by ring⟩,
        show wireCrossing T e (w + wireLength T e * n') = wireCrossing T e w from by
          rw [mul_comm]; exact (periodic_wireCrossing T e).int_mul n' w, hw])
  rw [ht, hu, ha, hb, eq_top_iff]
  rintro x -
  obtain ⟨c, rfl⟩ := toPlane.surjective x
  set r : ℝ := -(tailSign (lowerPlace (z + 3 * n)) : ℤ) * (2 * wireLength T e) * α
  have hr : r ≠ 0 := by simp [r, hα, hlen]
  refine Submodule.mem_span_pair.2 ⟨c.re / (6 * α), c.im / r, ?_⟩
  rw [← toPlane.map_smul, ← toPlane.map_smul, ← toPlane.map_add]
  congr 1
  apply Complex.ext <;> simp [hα, hr]

/-- The code of the two families of circles. -/
theorem exists_isCrossingCode_circles {n g g' : ℕ} (point : Fin n ≃ T.Simplex 2 × Fin 3)
    (edgeNo : Fin g ≃ T.Simplex 1) (triNo : Fin g' ≃ T.Simplex 2) :
    ∃ lowerTime upperTime : Fin n → ℝ,
      IsCrossingCode (surfaceOrientation T) (fun j => (lowerLoop (triNo j)).curve)
        (fun i => (upperLoop (edgeNo i)).curve)
        (fun i => (wireList T (edgeNo i)).map point.symm)
        (fun j => [point.symm (triNo j, 0), point.symm (triNo j, 2), point.symm (triNo j, 1)])
        (fun p => decide ((point p).2 ≠ 1)) lowerTime upperTime := by
  classical
  have hwire : ∀ p, ∃ i : ℕ, i < wireLength T (triangleSide p) ∧
      (wireList T (triangleSide p))[i]? = some p ∧
      wireCrossing T (triangleSide p) i = p := fun p => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((mem_wireList T).2 (rfl : triangleSide p = _))
    refine ⟨i, by simpa [wireList] using hi, List.getElem?_eq_some_iff.2 ⟨hi, e⟩, ?_⟩
    simpa [wireList] using e
  choose idx hidx hget hcross using hwire
  have hidx_eq : ∀ (e : T.Simplex 1) p (i : ℕ) (hi : i < (wireList T e).length),
      (wireList T e)[i] = p → idx p = i := fun e p i hi h => by
    obtain rfl := (mem_wireList T).1 (show p ∈ wireList T e from h ▸ List.getElem_mem hi)
    obtain ⟨hj, e'⟩ := List.getElem?_eq_some_iff.1 (hget p)
    exact (nodup_wireList T _).getElem_inj_iff.1 (e'.trans h.symm)
  let L : Fin 3 → ℕ := fun m => (-m : Fin 3).val
  have hplace : ∀ m, lowerPlace (L m : ℤ) = m := by decide
  let tA : Fin n → ℝ := fun p => ((L (point p).2 : ℤ) : ℝ) / 3
  let tB : Fin n → ℝ := fun p =>
    ((idx (point p) : ℤ) : ℝ) / wireLength T (triangleSide (point p))
  have hA : ∀ p, (lowerLoop (point p).1).curve (tA p) = crossingPoint (point p) := fun p => by
    simp only [tA, lowerLoop_apply, hplace]
  have hB : ∀ p, (upperLoop (triangleSide (point p))).curve (tB p) = crossingPoint (point p) :=
    fun p => by simp only [tB, upperLoop_apply, hcross]
  have mem_upper : ∀ i p, p ∈ (wireList T (edgeNo i)).map point.symm ↔
      triangleSide (point p) = edgeNo i := fun i p => mem_map_wireList T point
  have mem_lower : ∀ j p, p ∈ [point.symm (triNo j, 0), point.symm (triNo j, 2),
      point.symm (triNo j, 1)] ↔ (point p).1 = triNo j := fun j p => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Equiv.eq_symm_apply, Prod.ext_iff]
    have : ∀ m : Fin 3, m = 0 ∨ m = 2 ∨ m = 1 := by decide
    have := this (point p).2
    tauto
  have hIco : ∀ p, tA p ∈ Ico (0 : ℝ) 1 ∧ tB p ∈ Ico (0 : ℝ) 1 := fun p => by
    have h1 : ((L (point p).2 : ℕ) : ℝ) < 3 := by exact_mod_cast (-(point p).2).isLt
    have h2 : ((idx (point p) : ℕ) : ℝ) < wireLength T (triangleSide (point p)) := by
      exact_mod_cast hidx _
    simp only [tA, tB, Int.cast_natCast]
    exact ⟨⟨by positivity, (div_lt_one (by norm_num)).2 h1⟩, by positivity,
      (div_lt_one ((Nat.cast_nonneg _).trans_lt h2)).2 h2⟩
  refine ⟨tA, tB, hIco, fun p => ⟨edgeNo.symm (triangleSide (point p)), ?_, fun i hi => ?_⟩,
    fun p => ⟨triNo.symm (point p).1, ?_, fun j hj => ?_⟩, fun i => ?_, fun j => ?_,
    fun i j p hi hj => ?_, fun i j u hu t ht h => ?_, fun i j p hi hj => ?_⟩
  · exact (mem_upper _ p).2 (edgeNo.apply_symm_apply _).symm
  · rw [(mem_upper i p).1 hi, edgeNo.symm_apply_apply]
  · exact (mem_lower _ p).2 (triNo.apply_symm_apply _).symm
  · rw [(mem_lower j p).1 hj, triNo.symm_apply_apply]
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro a b ha hb hab
    have h1 := (mem_wireList T).1 (List.getElem_mem ha)
    have h2 := (mem_wireList T).1 (List.getElem_mem hb)
    simp only [tB, Equiv.apply_symm_apply, h1, h2, hidx_eq _ _ a ha rfl, hidx_eq _ _ b hb rfl,
      Int.cast_natCast]
    exact div_lt_div_of_pos_right (by exact_mod_cast hab) (Nat.cast_pos.2 (wireLength_pos T _))
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
      and_true, forall_eq_or_imp, forall_eq, tA, Equiv.apply_symm_apply,
      show L 0 = 0 from rfl, show L 2 = 1 from rfl, show L 1 = 2 from rfl]
    norm_num
  · rw [mem_upper] at hi
    rw [mem_lower] at hj
    exact ((hi ▸ hB p :)).trans (hj ▸ hA p :).symm
  · obtain ⟨z, w, hw, hx⟩ := exists_crossing_times h
    set p := point.symm (triNo j, lowerPlace z) with hp
    have hpi : triangleSide (point p) = edgeNo i := by
      rw [hp, Equiv.apply_symm_apply]
      exact (exists_wireCrossing_eq T _ _).2 ⟨w, hw⟩
    have hpj : (point p).1 = triNo j := by simp [hp]
    have hpt : crossingPoint (point p) = crossingPoint (triNo j, lowerPlace z) := by simp [hp]
    refine ⟨p, ⟨(mem_upper i p).2 hpi, (mem_lower j p).2 hpj,
      eq_of_curve_eq (hIco p).2 hu ((hpi ▸ hB p :).trans (hpt.trans hx.symm)),
      eq_of_curve_eq (hIco p).1 ht ((hpj ▸ hA p :).trans (hpt.trans (hx.symm.trans h)))⟩, ?_⟩
    rintro p' ⟨-, hj', -, ht'⟩
    rw [mem_lower] at hj'
    apply point.injective
    refine Prod.ext (hj'.trans hpj.symm) ?_
    have h1 : tA p = t :=
      eq_of_curve_eq (hIco p).1 ht ((hpj ▸ hA p :).trans (hpt.trans (hx.symm.trans h)))
    have h2 : (L (point p').2 : ℝ) = L (point p).2 := by
      have := ht'.trans h1.symm
      simp only [tA, Int.cast_natCast] at this
      linarith
    have key : ∀ m m' : Fin 3, L m = L m' → m = m' := by decide
    exact key _ _ (by exact_mod_cast h2)
  · rw [mem_upper] at hi
    rw [mem_lower] at hj
    obtain ⟨α, hα, ha, hb⟩ := velocity_crossing (edgeNo i) (z := (L (point p).2 : ℤ))
      (w := (idx (point p) : ℤ)) (s := triNo j) (by
        rw [hplace, ← hi, hcross, ← hj])
    have htB : tB p = ((idx (point p) : ℤ) : ℝ) / wireLength T (edgeNo i) := by
      simp only [tB, hi]
    show _ ↔ IsPositiveFrame (euclideanOrientation 2) _
    rw [htB, show tA p = ((L (point p).2 : ℤ) : ℝ) / 3 from rfl, ha, hb,
      isPositiveFrame_toPlane_iff, hplace, decide_eq_true_eq]
    have hlen : (0 : ℝ) < wireLength T (edgeNo i) := Nat.cast_pos.2 (wireLength_pos T _)
    have hα2 : 0 < α * α := mul_self_pos.2 hα
    generalize (point p).2 = m
    fin_cases m <;> simp [tailSign] <;> nlinarith [mul_pos hlen hα2]

end Canon.Kuperberg.TriangulationDiagram

end
