import Canon.Published5.FlatManifold
import Canon.Published5.ManifoldSpectrum
import Canon.Published5.ScanningExponential.Sanity
import Canon.Published5.ScanningMap

/-!
# Tests of scanning maps

* A point sees the zero vector when it lies in the manifold. From the boundary nothing is seen.
* For `e(m, v) = m + v` the view from the origin is the manifold itself, with its structure. For
  `e(m, v) = m + v / 2` the frames of space are seen at half their length.
* In a half space, which is scanned by zooming in, a point is seen from itself, as the zero vector,
  but not from places much closer to the boundary.
-/

namespace Published5.ScanningMapSanity

open Bundle HigherBord Manifold ScanningExponentialSanity Set

section

variable {X F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}

/-- From an interior point `m` one sees the vectors `v` with `e(m, v)` in the manifold. -/
theorem mem_scan (e : ScanningExponential I H)
    (W : {W : ManifoldSpace F E d V // W.manifold.1 ⊆ interior (range I)}) {m : H}
    (hm : m ∈ I.interior H) (v : V) :
    v ∈ (scan e (W, m)).manifold.1 ↔ I (e.toFun ⟨m, v⟩) ∈ W.1.manifold.1 := by
  rw [show scan e (W, m) = W.1.preimage _ (e.bijective_fderiv_view hm) from dif_pos hm]
  rfl

/-- From the boundary nothing is seen. -/
theorem scan_boundary (e : ScanningExponential I H)
    (W : {W : ManifoldSpace F E d V // W.manifold.1 ⊆ interior (range I)}) {m : H}
    (hm : m ∈ I.boundary H) : scan e (W, m) = .empty :=
  dif_neg ((I.isBoundaryPoint_iff_not_isInteriorPoint m).1 hm)

/-- A point sees the zero vector when it lies in the manifold. -/
theorem zero_mem_scan (e : ScanningExponential I H)
    (W : {W : ManifoldSpace F E d V // W.manifold.1 ⊆ interior (range I)}) (m : H) :
    0 ∈ (scan e (W, m)).manifold.1 ↔ I m ∈ W.1.manifold.1 := by
  by_cases hm : m ∈ I.interior H
  · exact (mem_scan e W hm 0).trans (iff_of_eq (congrArg (I · ∈ _) (e.toFun_zero m)))
  · rw [scan_boundary e W ((I.isBoundaryPoint_iff_not_isInteriorPoint m).2 hm)]
    exact iff_of_false id fun h => hm (W.2 h)

/-- For `e(m, v) = m + v` the view from the origin is the manifold itself, with its structure. -/
theorem scan_translation_zero
    (W : {W : ManifoldSpace F E d V // W.manifold.1 ⊆ interior (range 𝓘(ℝ, V))}) :
    scan (.translation V) (W, 0) = W.1 := by
  have hm : (0 : V) ∈ 𝓘(ℝ, V).interior V := by simp [ModelWithCorners.interior_eq_univ]
  refine ManifoldSpace.ext (Set.ext fun v => (mem_scan _ W hm v).trans ?_) fun q hq hq' => ?_
  · exact iff_of_eq (congrArg (· ∈ _) (zero_add v))
  · obtain ⟨h, h'⟩ := ManifoldSpace.exists_toFun_eq_of_preimage (dif_pos hm) hq
    refine h'.trans (congrArg W.1.toFun (Subtype.ext (Prod.ext (zero_add q.1) ?_)))
    change fderiv ℝ (fun v : V => 0 + v) q.1 q.2 = q.2
    rw [fderiv_const_add, fderiv_fun_id]
    rfl

end

/-- For `e(m, v) = m + v / 2` the space `ℝ^n`, framed by the identity, is seen from each point as
`ℝ^n` with the frame `v ↦ v / 2`: the structure comes along the derivative of `e`. -/
theorem exists_scan_flat (n : ℕ) :
    ∃ e : ScanningExponential 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      (∀ m v, e.view m v = m + (2 : ℝ)⁻¹ • v) ∧
        ∀ (h : (ManifoldSpace.flat n).manifold.1 ⊆
            interior (range 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))) m q,
          (scan e (⟨.flat n, h⟩, m)).toFun q = ⟨(), (2 : ℝ)⁻¹ • q.1.2⟩ := by
  let V := EuclideanSpace ℝ (Fin n)
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have key (m : V) : _ := isSmoothEmbedding_of_model (I := 𝓘(ℝ, V))
    (f := fun v => m + (2 : ℝ)⁻¹ • v) (g := fun v => (2 : ℝ) • (v - m)) isOpen_univ
      (contDiff_const.add (contDiff_id.const_smul _))
      ((contDiff_id.sub contDiff_const).const_smul _).contDiffOn (fun _ => mem_univ _)
        (fun v => (congrArg _ (add_sub_cancel_left m _)).trans (smul_inv_smul₀ h2 v))
        fun v _ => (congrArg (m + ·) (inv_smul_smul₀ h2 _)).trans (add_sub_cancel m v)
  let e : ScanningExponential 𝓘(ℝ, V) V :=
    { toFun := fun z => z.proj + (2 : ℝ)⁻¹ • (show V from z.2)
      contMDiff_toFun :=
        contMDiff_of_model (contDiff_fst.add (contDiff_snd.const_smul _)) fun _ => rfl
      toFun_zero := fun m => by
        change m + (2 : ℝ)⁻¹ • (0 : V) = m
        rw [smul_zero, add_zero]
      isSmoothEmbedding := fun m _ => (key m).1
      isOpen_range := fun m _ => (key m).2
      exists_isOpen := fun U _ _ => ⟨∅, isOpen_empty,
        ModelWithCorners.Boundaryless.boundary_eq_empty.subset, empty_subset U, fun _ h => h.elim⟩ }
  refine ⟨e, fun _ _ => rfl, fun h m q => ?_⟩
  have hm : m ∈ 𝓘(ℝ, V).interior V := by simp [ModelWithCorners.interior_eq_univ]
  obtain ⟨h', h''⟩ := ManifoldSpace.exists_toFun_eq_of_preimage (dif_pos hm) q.2
  refine h''.trans (congrArg (TotalSpace.mk ()) ?_)
  exact congrArg (fun L : V →L[ℝ] V => L q.1.2)
    (((hasFDerivAt_id q.1.1).const_smul (2 : ℝ)⁻¹).const_add m).fderiv

/-- A half space has a scanning exponential for which a point `w` of the interior is seen from
itself as the zero vector, but from no point with less than half its distance to the boundary. -/
theorem exists_scan_halfSpace (n : ℕ) [NeZero n] :
    ∃ e : ScanningExponential (𝓡∂ n) (EuclideanHalfSpace n), ∀ (w : EuclideanHalfSpace n)
      (hw : (ManifoldSpace.point w.1).manifold.1 ⊆ interior (range (𝓡∂ n))),
        scan e (⟨.point w.1, hw⟩, w) = .point 0 ∧ ∀ x : EuclideanHalfSpace n,
          x.1 0 < w.1 0 / 2 → scan e (⟨.point w.1, hw⟩, x) = .empty := by
  obtain ⟨e, he⟩ := exists_halfSpace n
  refine ⟨e, fun w hw => ⟨ManifoldSpace.ext (Set.ext fun v => ?_) fun _ _ _ => rfl, fun x hx => ?_⟩⟩
  · have hm : w ∈ (𝓡∂ n).interior (EuclideanHalfSpace n) := hw rfl
    refine (mem_scan e _ hm v).trans ⟨fun h => e.injective_view hm (Eq.trans h ?_), ?_⟩
    · exact (congrArg (𝓡∂ n) (e.toFun_zero w)).symm
    · rintro rfl
      exact congrArg (𝓡∂ n) (e.toFun_zero w)
  · rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x with hm | hm
    · refine ManifoldSpace.eq_empty (Set.eq_empty_of_forall_notMem fun v hv => ?_)
      have h : x.1 + (x.1 0 / 2) • (√(1 + ‖v‖ ^ 2))⁻¹ • v = w.1 :=
        (he x v).symm.trans ((mem_scan e _ hm v).1 hv)
      have h0 : x.1 0 + x.1 0 / 2 * ((√(1 + ‖v‖ ^ 2))⁻¹ * v 0) = w.1 0 :=
        congrArg (fun y : EuclideanSpace ℝ (Fin n) => y 0) h
      have h1 : (√(1 + ‖v‖ ^ 2))⁻¹ * v 0 ≤ 1 := by
        rw [inv_mul_le_one₀ (by positivity)]
        exact (le_abs_self _).trans ((PiLp.norm_apply_le v 0).trans
          (Real.le_sqrt_of_sq_le (by linarith)))
      have hx0 : 0 ≤ x.1 0 := x.2
      nlinarith
    · exact scan_boundary e _ hm

end Published5.ScanningMapSanity
