import Canon.Lemmas.HandleCalculus.Collapse.Handles
import Canon.Lemmas.StatementNotions.PLManifold.Boundary
import Canon.Lemmas.StatementNotions.PLManifold.CubeManifold
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.NhdsChart
import Canon.StatementNotions.PLCompactManifold
import Canon.StatementNotions.PLHomeo.Sanity

/-!
# Tests for compact piecewise-linear manifolds

* Compact piecewise-linear manifolds are topological manifolds and spaces of finite simplicial
  complexes, each time of the same dimension.
* The cubes, with their boundary, and their surfaces are manifolds, and so is the empty set.  The
  manifolds of dimension `0` are the finite sets.
* The line, an arc of a parabola and two crossing segments are no compact manifolds.
-/

noncomputable section

namespace PLBlob.PLManifoldSanity

open Set Filter Topology Geometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-! ### Comparison with topological manifolds -/

/-- The cube is a topological manifold. -/
theorem isTopologicalManifold_cube : ∀ k : ℕ, TopManifold.IsTopologicalManifold k (cube k)
  | 0 => TopManifold.isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩
  | k + 1 => by
    let L := EuclideanSpace.equiv (Fin (k + 1)) ℝ
    let S : Set (EuclideanSpace ℝ (Fin (k + 1))) := L ⁻¹' cube (k + 1)
    have hc : Convex ℝ S := (convex_Icc _ _).linear_preimage L.toLinearMap
    have hs : IsCompact S := L.toHomeomorph.isCompact_preimage.2 isCompact_Icc
    have hne : (interior S).Nonempty := by
      rw [show interior S = L ⁻¹' interior (cube (k + 1)) from
        (L.toHomeomorph.preimage_interior _).symm, interior_Icc_pi]
      exact ⟨L.symm fun _ => 1 / 2, fun i => by norm_num⟩
    obtain ⟨h, -, h₂, -⟩ :=
      exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hs.isBounded
    rw [hs.isClosed.closure_eq] at h₂
    exact (TopManifold.isTopologicalManifold_closedBall.of_homeomorph
      ((h.image S).trans (Homeomorph.setCongr h₂)).symm).of_homeomorph
      ((L.toHomeomorph.image S).trans
        (Homeomorph.setCongr (image_preimage_eq _ L.toHomeomorph.surjective)))

/-- A compact piecewise-linear manifold is a topological manifold of the same dimension. -/
theorem isTopologicalManifold (X : Manifold k) : TopManifold.IsTopologicalManifold k X := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨B, hB, hBx, ⟨e⟩⟩ := X.isLocallyCube x x.2
  let f : ↥(Subtype.val ⁻¹' B : Set X) ≃ₜ B :=
    { toFun := fun a => ⟨a.1.1, a.2⟩
      invFun := fun b => ⟨⟨b, hB b.2⟩, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨Φ, hΦ, -, -⟩ := TopManifold.exists_chart_of_nhds_homeomorph
    (preimage_coe_mem_nhds_subtype.2 hBx) isOpen_univ
    ((f.trans e.toHomeomorph).trans (Homeomorph.Set.univ _).symm)
  rcases (isTopologicalManifold_cube k).2.2 (Φ x) with ⟨Ψ, hΨ⟩ | ⟨h, Ψ, hΨ, h0⟩
  · exact Or.inl ⟨Φ.trans Ψ, by simpa using ⟨hΦ, hΨ⟩⟩
  · exact Or.inr ⟨h, Φ.trans Ψ, by simpa using ⟨hΦ, hΨ⟩, h0⟩

/-- Homeomorphic non-empty manifolds have one dimension. -/
theorem dim_unique {l : ℕ} (X : Manifold k) (Y : Manifold l) (e : X ≃ₜ Y) [Nonempty X] : k = l :=
  (isTopologicalManifold X).dim_unique ((isTopologicalManifold Y).of_homeomorph e.symm)

/-! ### Triangulations -/

/-- A compact piecewise-linear manifold is the space of a finite simplicial complex of the same
dimension. -/
theorem exists_triangulation (X : Manifold k) :
    ∃ K : SimplicialComplex ℝ (Fin X.ambientDim → ℝ),
      K.faces.Finite ∧ K.space = X.carrier ∧ ∀ s ∈ K.faces, s.card ≤ k + 1 := by
  classical
  choose! B hB hBx e using X.isLocallyCube
  obtain ⟨t, htX, ht⟩ := X.isCompact.elim_nhdsWithin_subcover B hBx
  obtain ⟨T, hT, hTc, hcard⟩ :=
    HandleCalculus.exists_box_triangulation (0 : Fin k → ℝ) 1 Finset.univ 0 (by simp)
  have key (x) (hx : x ∈ t) : ∃ K : SimplicialComplex ℝ (Fin X.ambientDim → ℝ),
      K.faces.Finite ∧ K.space = B x ∧ ∀ s ∈ K.faces, s.card ≤ k + 1 := by
    obtain ⟨e⟩ : Nonempty (PLHomeo T.space (B x)) := hTc ▸ (e x (htX x hx)).map PLHomeo.symm
    obtain ⟨L, hL, hLT, -, haff⟩ :=
      (PLHomeoSanity.exists_plHomeo_iff hT e.toHomeomorph).1 ⟨e, rfl⟩
    let f : (Fin k → ℝ) → Fin X.ambientDim → ℝ := fun v => if h : v ∈ T.space then e ⟨v, h⟩ else 0
    have hf (v : T.space) : f v = e v := dif_pos v.2
    have hinj : InjOn f T.space := fun v hv w hw h =>
      congrArg Subtype.val (EquivLike.injective e
        (Subtype.ext ((hf ⟨v, hv⟩).symm.trans (h.trans (hf ⟨w, hw⟩)))))
    obtain ⟨K, hK, hKB, hc⟩ := HandleCalculus.exists_image_triangulation (X := T.space) (f := f)
      ⟨hinj, T, rfl, hT, L, hL, hLT, fun s hs => (haff s hs).imp fun a ha x hx =>
        (hf x).trans (ha x hx)⟩ T hT subset_rfl hcard
    refine ⟨K, hK, hKB.trans (subset_antisymm ?_ fun y hy => ?_), by simpa using hc⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact hf ⟨v, hv⟩ ▸ (e ⟨v, hv⟩).2
    · exact ⟨_, (e.symm ⟨y, hy⟩).2, (hf _).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  obtain ⟨K, hK, hKX, hc⟩ := HandleCalculus.exists_biUnion_triangulation_card_le t B key
  exact ⟨K, hK, hKX.trans (subset_antisymm (iUnion₂_subset fun x hx => hB x (htX x hx)) ht), hc⟩

/-! ### Examples -/

/-- The cube is a manifold. -/
theorem carrier_cubeManifold (k : ℕ) : (cubeManifold k).carrier = cube k := rfl

/-- Manifolds may have a boundary: the cube `[0, 1]ᵏ` is one. -/
theorem exists_cube (k : ℕ) :
    ∃ (X : Manifold k) (e : (Fin X.ambientDim → ℝ) ≃L[ℝ] (Fin k → ℝ)), e '' X.carrier = cube k :=
  ⟨cubeManifold k, .refl ℝ _, image_id _⟩

/-- The empty set is a manifold of every dimension. -/
theorem exists_isEmpty (k : ℕ) : ∃ X : Manifold k, IsEmpty X :=
  ⟨⟨0, ∅, isCompact_empty, fun _ h => h.elim⟩, isEmpty_coe_sort.2 rfl⟩

/-- The surface of the cube `[0, 1]ᵏ⁺¹` is a `k`-dimensional manifold. -/
theorem exists_sphere (k : ℕ) :
    ∃ (X : Manifold k) (e : (Fin X.ambientDim → ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ)),
      e '' X.carrier = frontier (cube (k + 1)) := by
  have h : boundarySet (k + 1) (cube (k + 1)) = frontier (cube (k + 1)) := by
    ext x
    rw [isClosed_Icc.frontier_eq, interior_Icc_pi]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h0 := boundarySet_subset _ hx
      obtain ⟨i, hi⟩ := (mem_boundarySet_Icc_iff (by simp) h0).1 hx
      exact ⟨h0, fun h => hi.elim (h i).1.ne' (h i).2.ne⟩
    · refine (mem_boundarySet_Icc_iff (by simp) hx.1).2 ?_
      by_contra! h
      exact hx.2 fun i => ⟨(hx.1.1 i).lt_of_ne (h i).1.symm, (hx.1.2 i).lt_of_ne (h i).2⟩
  exact ⟨⟨k + 1, _, isCompact_boundarySet isCompact_Icc fun _ _ => isLocallyCube_cube,
    fun _ hx => isLocallyCube_boundarySet isLocallyCube_cube hx⟩, .refl ℝ _, by simpa using h⟩

/-- The manifolds of dimension `0` are finite. -/
theorem finite_zero (X : Manifold 0) : Finite X := by
  have := (isTopologicalManifold X).discreteTopology
  exact finite_of_compact_of_discrete

/-- Finite sets are manifolds of dimension `0`. -/
def ofFinite {N : ℕ} (P : Set (Fin N → ℝ)) (hP : P.Finite) : Manifold 0 where
  ambientDim := N
  carrier := P
  isCompact := hP.isCompact
  isLocallyCube x hx := by
    refine ⟨{x}, singleton_subset_iff.2 hx, ?_, ⟨.ofAffine (AffineMap.const ℝ _ 0)
      (AffineMap.const ℝ _ x) continuous_const continuous_const (fun _ _ => ⟨le_rfl, zero_le_one⟩)
      (fun _ _ => rfl) (fun y hy => hy.symm) fun y _ => Subsingleton.elim _ _⟩⟩
    have h : (P \ {x})ᶜ ∈ 𝓝 x := (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with y hy hyP
    by_contra hne
    exact hy ⟨hyP, hne⟩

/-- The line is no compact manifold. -/
theorem isEmpty_homeomorph_real (X : Manifold k) : IsEmpty (X ≃ₜ ℝ) :=
  ⟨fun e => not_compactSpace_iff.2 inferInstance e.compactSpace⟩

/-! ### Sets that are no manifolds -/

/-- A set is locally a cube if it is piecewise linearly homeomorphic to a manifold. -/
theorem isLocallyCube_of_plHomeo {X : Manifold k} {P : Set V} (e : PLHomeo P X.carrier) {x : V}
    (hx : x ∈ P) : IsLocallyCube k P x :=
  .of_germ subset_rfl self_mem_nhdsWithin e hx subset_rfl self_mem_nhdsWithin
    (X.isLocallyCube _ (e ⟨x, hx⟩).2)

/-- The interval in coordinates. -/
def intervalToCube : PLHomeo (Icc (0 : ℝ) 1) (cube 1) :=
  .ofAffine (AffineMap.pi fun _ => AffineMap.id ℝ ℝ) (AffineMap.proj 0)
    (AffineMap.continuous_of_finiteDimensional _) (AffineMap.continuous_of_finiteDimensional _)
    (fun _ ht => ⟨fun _ => ht.1, fun _ => ht.2⟩) (fun _ hz => ⟨hz.1 0, hz.2 0⟩) (fun _ _ => rfl)
    fun _ _ => funext fun i => by rw [Subsingleton.elim i 0]; rfl

/-- An arc of a parabola is no piecewise-linear manifold. -/
theorem isEmpty_plHomeo_parabola (X : Manifold 1) :
    IsEmpty (PLHomeo {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = p.1 ^ 2} X.carrier) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨B, hB, -, ⟨e⟩⟩ := isLocallyCube_of_plHomeo (P := PLHomeoSanity.parabola) e (x := 0)
    ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
  exact PLHomeoSanity.not_injective_parabola
    ((isPL_inclusion hB).comp (e.symm.isPL.comp intervalToCube.isPL))
    ((inclusion_injective hB).comp
      ((EquivLike.injective e.symm).comp (EquivLike.injective intervalToCube)))

/-- Two coordinate axes. -/
def cross : Set (ℝ × ℝ) := {p | p.1 = 0 ∨ p.2 = 0}

/-- Two paths on the line that leave a point to the same side meet again. -/
theorem exists_meet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PreconnectedSpace X]
    [PreconnectedSpace Y] {f : X → ℝ} {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x x' : X} {y y' : Y} (h : f x = g y) (hx : f x < f x') (hy : g y < g y') :
    ∃ s t, f s = g t ∧ f s ≠ f x := by
  obtain ⟨s, hs⟩ := intermediate_value_univ x x' hf ⟨le_min hx.le (h ▸ hy.le), min_le_left _ (g y')⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ y y' hg
    ⟨le_min (h ▸ hx.le) hy.le, min_le_right (f x') _⟩
  exact ⟨s, t, hs.trans ht.symm, hs ▸ (lt_min hx (h ▸ hy)).ne'⟩

theorem not_isLocallyCube_cross : ¬IsLocallyCube 1 cross 0 := by
  rintro ⟨B, hB, hB0, ⟨e⟩⟩
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhdsWithin_iff.1 hB0
  have : PreconnectedSpace (Icc 0 (ε / 2)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  let D : Set (ℝ × ℝ) := {d | ‖d‖ = 1 ∧ ∀ t : ℝ, t • d ∈ cross}
  have hD (d : D) (t : Icc 0 (ε / 2)) : t.1 • d.1 ∈ B := hεB ⟨by
    rw [mem_ball_zero_iff, norm_smul, d.2.1, mul_one, Real.norm_of_nonneg t.2.1]
    linarith [t.2.2], d.2.2 t⟩
  let f (d : D) (t : Icc 0 (ε / 2)) : ℝ := (e ⟨t.1 • d.1, hD d t⟩).1 0
  have hf (d : D) : Continuous (f d) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp ((map_continuous e).comp
      ((continuous_subtype_val.smul continuous_const).subtype_mk (hD d))))
  have hinj {d d' : D} {s t : Icc 0 (ε / 2)} (h : f d s = f d' t) : s.1 • d.1 = t.1 • d'.1 :=
    congrArg Subtype.val (EquivLike.injective e (Subtype.ext (funext (Fin.forall_fin_one.2 h))))
  let o : Icc 0 (ε / 2) := ⟨0, le_rfl, by linarith⟩
  let r : Icc 0 (ε / 2) := ⟨ε / 2, by linarith, le_rfl⟩
  have ho (d d' : D) : f d o = f d' o := by simp [f, o]
  have hr (d : D) : f d o ≠ f d r := fun h => by
    have h1 : (0 : ℝ) • d.1 = (ε / 2) • d.1 := hinj h
    have h2 := congrArg norm h1
    rw [zero_smul, norm_zero, norm_smul, d.2.1, mul_one, Real.norm_of_nonneg (by linarith)] at h2
    linarith
  have key {d d' : D} (hdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s • d.1 = t • d'.1 → s = 0) :
      ¬(f d o < f d r ∧ f d' o < f d' r) ∧ ¬(f d r < f d o ∧ f d' r < f d' o) := by
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨s, t, hst, hs⟩ := exists_meet (hf d) (hf d') (ho d d') h h'
      exact hs (congrArg (f d) (Subtype.ext (hdd s t s.2.1 t.2.1 (hinj hst))))
    · rintro ⟨h, h'⟩
      obtain ⟨s, t, hst, hs⟩ := exists_meet (hf d).neg (hf d').neg (congrArg Neg.neg (ho d d'))
        (neg_lt_neg h) (neg_lt_neg h')
      exact hs (congrArg (fun x => -f d x)
        (Subtype.ext (hdd s t s.2.1 t.2.1 (hinj (neg_injective hst)))))
  let a : D := ⟨(1, 0), by simp, fun t => Or.inr (by simp)⟩
  let b : D := ⟨(0, 1), by simp, fun t => Or.inl (by simp)⟩
  let c : D := ⟨(-1, 0), by simp, fun t => Or.inr (by simp)⟩
  have hab := key (d := a) (d' := b) fun s t _ _ h => by simpa [a, b] using congrArg Prod.fst h
  have hbc := key (d := b) (d' := c) fun s t _ _ h => by simpa [b, c] using congrArg Prod.snd h
  have hac := key (d := a) (d' := c) fun s t hs ht h => by
    have : s = -t := by simpa [a, c] using h
    linarith
  rcases lt_or_gt_of_ne (hr a) with h1 | h1 <;> rcases lt_or_gt_of_ne (hr b) with h2 | h2 <;>
    rcases lt_or_gt_of_ne (hr c) with h3 | h3 <;> tauto

/-- Two crossing segments are no manifold. -/
theorem isEmpty_plHomeo_cross (X : Manifold 1) :
    IsEmpty (PLHomeo (cross ∩ Metric.closedBall 0 1) X.carrier) :=
  ⟨fun e => not_isLocallyCube_cross (.of_germ inter_subset_left
    (inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds 0 one_pos)) (.refl _)
    ⟨Or.inl rfl, by simp⟩ subset_rfl self_mem_nhdsWithin
    (isLocallyCube_of_plHomeo e ⟨Or.inl rfl, by simp⟩))⟩

end PLBlob.PLManifoldSanity

end
