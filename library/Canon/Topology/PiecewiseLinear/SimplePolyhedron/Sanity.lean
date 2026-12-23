import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Polyhedron
import Canon.Lemmas.Topology.PiecewiseLinear.CrossedOctahedron
import Canon.Topology.PiecewiseLinear.SimplePolyhedron

/-!
# Tests for simple polyhedra

The square and the product of a triod with an interval are simple polyhedra with boundary, and
need the boundary models; the octahedron is one without boundary, and a simple spine in the
topological sense, and so is the 2-skeleton of the 4-simplex, which has vertices; a point, the empty
set and the plane are not, nor is the octahedron with two crossing sections, whose axis is a quadruple
line, although each of its points lies in an embedded square. The square is none without boundary.
Disjoint unions show that simple polyhedra need not be connected.
-/

namespace SimplePolyhedronSanity

open Set Topology Geometry.SimplicialComplex SpineModel

/-- The square is a simple polyhedron with boundary. -/
theorem isPLSimplePolyhedron_disc : IsPLSimplePolyhedron disc :=
  ⟨⟨0, by simp [disc]⟩, isCompactPolyhedron_disc, fun x hx =>
    (kind_square hx).elim (fun h => .inl h.1) fun h => .inr (.inr (.inr (.inl h)))⟩

/-- The product of a triod with an interval is a simple polyhedron with boundary, with the ends of
its triple line of the fifth kind. -/
theorem isPLSimplePolyhedron_tripleLine : IsPLSimplePolyhedron tripleLine := by
  classical
  refine ⟨⟨0, mem_tripleLine_iff.2 ⟨by simp, by simp⟩⟩, isCompactPolyhedron_wings.1, fun x hx => ?_⟩
  obtain ⟨t, k, s, ht, hs0, hs1, rfl⟩ := hx
  rcases hs0.lt_or_eq with hs | hs
  · -- a point on one wing
    let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      (LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight ![1, 0, 0] +
        (LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight ((1 / 2 : ℝ) • wingEnd k)
    let A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
      L.toAffineMap + AffineMap.const ℝ _ ((1 / 2 : ℝ) • wingEnd k)
    have hA : ∀ y, A y = y 0 • ![1, 0, 0] + ((1 + y 1) / 2) • wingEnd k := fun y => by
      simp only [A, L, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
        LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        AffineMap.const_apply]
      module
    have hsub : A '' disc ⊆ tripleLine := by
      rintro _ ⟨y, ⟨-, h0, h1⟩, rfl⟩
      rw [abs_le] at h1
      exact ⟨y 0, k, (1 + y 1) / 2, h0, by linarith, by linarith, hA y⟩
    have hinj : InjOn A disc := by
      intro y hy z hz h
      rw [hA, hA] at h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      ext i
      fin_cases k <;> fin_cases i <;> simp [wingEnd] at e0 e1 e2 ⊢ <;>
        first | linarith | exact hy.1.trans hz.1.symm
    let x₀ : Fin 3 → ℝ := ![t, 2 * s - 1, 0]
    have hx₀ : x₀ ∈ disc := ⟨by simp [x₀], by simpa [x₀] using ht,
      by simp [x₀, abs_le]; constructor <;> linarith⟩
    have hAx : A x₀ = t • ![1, 0, 0] + s • wingEnd k := by
      rw [hA]; simp [x₀]
    have hn : A '' disc ∈ 𝓝[tripleLine] A x₀ := by
      refine mem_nhdsWithin_box (ε := s) hs fun z hz hzx => ?_
      obtain ⟨t', k', s', ht', hs0', hs1', rfl⟩ := hz
      have h1 := abs_lt.1 (hzx 1)
      have h2 := abs_lt.1 (hzx 2)
      rw [hAx] at h1 h2
      have : k' = k := by
        fin_cases k <;> fin_cases k' <;> simp [wingEnd] at h1 h2 ⊢ <;> linarith
      subst this
      exact ⟨![t', 2 * s' - 1, 0], ⟨by simp, by simpa using ht',
        by simp [abs_le]; constructor <;> linarith⟩, by rw [hA]; simp⟩
    have hc : IsCompact disc := disc_eq_Icc ▸ isCompact_Icc
    rw [← hAx]
    rcases kind_square hx₀ with ⟨h, -⟩ | h
    · exact .inl (h.affine (by simp [disc]) A hinj A.continuous_of_finiteDimensional hsub hc hn)
    · exact .inr (.inr (.inr (.inl
        (h.affine zero_mem_halfDisc A hinj A.continuous_of_finiteDimensional hsub hc hn))))
  · subst hs
    simp only [zero_smul, add_zero]
    rcases ht.lt_or_eq with ht' | ht'
    · -- an inner point of the triple line
      refine .inr (.inl ?_)
      let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := (1 - |t|) • LinearMap.id
      let A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
        L.toAffineMap + AffineMap.const ℝ _ (t • ![1, 0, 0])
      have hA : ∀ y, A y = t • ![1, 0, 0] + (1 - |t|) • y := fun y => by simp [A, L]; abel
      have hε : 0 < 1 - |t| := by linarith
      refine ⟨A, isPLEmbeddingOn_affine isCompactPolyhedron_wings.1 A ?_, by simp [hA], ?_, ?_⟩
      · intro y _ z _ h
        rw [hA, hA] at h
        exact smul_right_injective _ hε.ne' (add_left_cancel h)
      · rintro _ ⟨_, ⟨a, j, b, ha, hb0, hb1, rfl⟩, rfl⟩
        refine ⟨t + (1 - |t|) * a, j, (1 - |t|) * b, ?_, mul_nonneg hε.le hb0,
          by nlinarith [abs_nonneg t], ?_⟩
        · refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos hε]
          nlinarith
        · rw [hA, smul_add, smul_smul, smul_smul, add_smul]
          abel
      · refine mem_nhdsWithin_box hε fun z hz hzx => ?_
        obtain ⟨a, j, b, ha, hb0, hb1, rfl⟩ := hz
        have h0 := abs_lt.1 (hzx 0)
        have h1 := abs_lt.1 (hzx 1)
        have h2 := abs_lt.1 (hzx 2)
        have hb : b ≤ 1 - |t| ∧ |a - t| ≤ 1 - |t| := by
          fin_cases j <;> simp [wingEnd] at h0 h1 h2 <;>
            exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
        refine ⟨((a - t) / (1 - |t|)) • ![1, 0, 0] + (b / (1 - |t|)) • wingEnd j,
          ⟨_, j, _, ?_, div_nonneg hb0 hε.le, (div_le_one hε).2 hb.1, rfl⟩, ?_⟩
        · rw [abs_div, abs_of_pos hε, div_le_one hε]
          exact hb.2
        · rw [hA, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hε.ne',
            mul_div_cancel₀ _ hε.ne', sub_smul]
          abel
    · -- an end of the triple line
      refine .inr (.inr (.inr (.inr ?_)))
      let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi
        ![(-t) • LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2]
      let A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
        L.toAffineMap + AffineMap.const ℝ _ (t • ![1, 0, 0])
      have hA : ∀ (a : ℝ) (j : Fin 3) (b : ℝ), A (a • ![1, 0, 0] + b • wingEnd j) =
          (t * (1 - a)) • ![1, 0, 0] + b • wingEnd j := fun a j b => by
        ext i
        fin_cases i <;> fin_cases j <;> simp [A, L, wingEnd, Pi.smul_apply] <;> ring
      have ht0 : t ≠ 0 := fun h => by simp [h] at ht'
      have ht2 : t * t = 1 := by rw [← abs_mul_abs_self, ht', one_mul]
      refine ⟨A, isPLEmbeddingOn_affine isCompactPolyhedron_wings.2 A ?_, ?_, ?_, ?_⟩
      · intro y _ z _ h
        ext i
        have e := congrFun h i
        fin_cases i <;> simp [A, L, ht0] at e ⊢ <;> linarith
      · simp [A, L]
      · rintro _ ⟨_, ⟨⟨a, j, b, ha, hb0, hb1, rfl⟩, ha'⟩, rfl⟩
        have ha0 : 0 ≤ a := by fin_cases j <;> simpa [wingEnd] using ha'
        refine ⟨t * (1 - a), j, b, ?_, hb0, hb1, hA a j b⟩
        rw [abs_mul, ht', one_mul, abs_le]
        constructor <;> linarith [(abs_le.1 ha).2]
      · refine mem_nhdsWithin_box one_pos fun z hz hzx => ?_
        obtain ⟨a, j, b, ha, hb0, hb1, rfl⟩ := hz
        have h0 := abs_lt.1 (hzx 0)
        have ha' : 0 ≤ 1 - t * a ∧ 1 - t * a ≤ 1 := by
          rw [abs_le] at ha
          rcases (abs_eq zero_le_one).1 ht' with h | h <;> subst h <;>
            fin_cases j <;> simp [wingEnd] at h0 ⊢ <;> constructor <;> linarith
        refine ⟨(1 - t * a) • ![1, 0, 0] + b • wingEnd j,
          ⟨⟨_, j, b, abs_le.2 ⟨by linarith, ha'.2⟩, hb0, hb1, rfl⟩,
            by fin_cases j <;> simpa [wingEnd] using ha'.1⟩, ?_⟩
        rw [hA, show t * (1 - (1 - t * a)) = t * t * a by ring, ht2, one_mul]

/-- The octahedron is a simple polyhedron without boundary. -/
theorem isClosedPLSimplePolyhedron_octahedron : IsClosedPLSimplePolyhedron octahedron :=
  ⟨⟨![1, 0, 0], ⟨⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp⟩,
    by simp⟩⟩, isCompactPolyhedron_octahedron, fun _ hx => .inl (kind_octahedron hx)⟩

/-- A simple polyhedron without boundary is one with boundary allowed. -/
theorem IsClosedPLSimplePolyhedron.isPLSimplePolyhedron {X : Set (Fin 3 → ℝ)}
    (h : IsClosedPLSimplePolyhedron X) : IsPLSimplePolyhedron X :=
  ⟨h.1, h.2.1, fun x hx => (h.2.2 x hx).elim .inl fun h => h.elim (fun h => .inr (.inl h))
    fun h => .inr (.inr (.inl h))⟩

/-- The square has boundary, so it is no simple polyhedron without boundary. -/
theorem not_isClosedPLSimplePolyhedron_disc : ¬IsClosedPLSimplePolyhedron disc := fun h =>
  (h.2.2 ![1, 0, 0] ⟨by simp, by simp, by simp⟩).elim not_kind_edge.1 fun h =>
    h.elim not_kind_edge.2.1 not_kind_edge.2.2.1

/-- The 2-skeleton of the 4-simplex is a simple polyhedron without boundary, with five
vertices. -/
theorem isClosedPLSimplePolyhedron_skeleton :
    IsClosedPLSimplePolyhedron SimplexSkeleton.skeleton :=
  ⟨⟨Pi.single 0 1, fun m => by fin_cases m <;> simp, by simp,
    0, 0, 0, fun m h _ _ => by simp [h]⟩,
    SimplexSkeleton.isCompactPolyhedron_skeleton, fun _ hx => SimplexSkeleton.kind_skeleton hx⟩

/-- With boundary allowed this skeleton is a simple polyhedron too, and its vertices need the cone on
the edges of a tetrahedron. -/
theorem isPLSimplePolyhedron_skeleton : IsPLSimplePolyhedron SimplexSkeleton.skeleton :=
  let h := isClosedPLSimplePolyhedron_skeleton
  ⟨h.1, h.2.1, fun x hx => (h.2.2 x hx).elim .inl fun h => h.elim (fun h => .inr (.inl h))
    fun h => .inr (.inr (.inl h))⟩

/-- A simple polyhedron without boundary is a simple spine in the topological sense. -/
theorem isSimpleSpine_of_isClosedPLSimplePolyhedron {X : Set (Fin 5 → ℝ)}
    (h : IsClosedPLSimplePolyhedron X) : IsSimpleSpine X := by
  obtain ⟨T, hT, hTX⟩ := h.2.1
  have hc : CompactSpace X :=
    isCompact_iff_compactSpace.1 (hTX ▸ isCompact_space_of_finite_faces hT)
  refine ⟨h.1.to_subtype, hc, inferInstance, fun x => ?_⟩
  have h3 : (0 : Fin 3 → ℝ) ∈ tripleLine := mem_tripleLine_iff.2 ⟨by simp, by simp⟩
  have h4 : (0 : Fin 3 → ℝ) ∈ vertexCone := by
    simp only [vertexCone, mem_iUnion]
    exact ⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert _ _)⟩
  exact (h.2.2 x x.2).elim
    (fun h => .inl (isSpinePointOfKind_of_isPLPointOfKind (by simp [disc]) x.2 h)) fun h =>
    h.elim (fun h => .inr (.inl (isSpinePointOfKind_of_isPLPointOfKind h3 x.2 h)))
      fun h => .inr (.inr (isSpinePointOfKind_of_isPLPointOfKind h4 x.2 h))

/-- Points of a compact polyhedron keep their kind when a disjoint one is added. -/
theorem kind_union {A B : Set (Fin 3 → ℝ)} (hB : IsCompactPolyhedron B) (hd : Disjoint A B)
    {x : Fin 3 → ℝ} (hx : x ∈ A) {m : Set (Fin 3 → ℝ)} (hk : IsPLPointOfKind A m x) :
    IsPLPointOfKind (A ∪ B) m x ∧ IsPLPointOfKind (B ∪ A) m x := by
  obtain ⟨f, hf, h0, hsub, hn⟩ := hk
  obtain ⟨T, hT, rfl⟩ := hB
  have hB := (isCompact_space_of_finite_faces hT).isClosed.closure_eq
  rw [union_comm T.space, and_self]
  refine ⟨f, hf, h0, hsub.trans subset_union_left, ?_⟩
  rw [nhdsWithin_union, notMem_closure_iff_nhdsWithin_eq_bot.1
    (hB.symm ▸ disjoint_left.1 hd hx : x ∉ closure T.space), sup_bot_eq]
  exact hn

/-- A simple polyhedron need not be connected: a disjoint union of two is one. -/
theorem isPLSimplePolyhedron_union {X Y : Set (Fin 3 → ℝ)} (hX : IsPLSimplePolyhedron X)
    (hY : IsPLSimplePolyhedron Y) (h : Disjoint X Y) : IsPLSimplePolyhedron (X ∪ Y) := by
  refine ⟨hX.1.inl, FurtherTheory.SmoothTriangulation.isCompactPolyhedron_union hX.2.1 hY.2.1, ?_⟩
  rintro x (hx | hx)
  · have key := fun m => (kind_union (m := m) hY.2.1 h hx · |>.1)
    have := hX.2.2 x hx
    tauto
  · have key := fun m => (kind_union (m := m) hX.2.1 h.symm hx · |>.2)
    have := hY.2.2 x hx
    tauto

/-- The same holds without boundary. -/
theorem isClosedPLSimplePolyhedron_union {X Y : Set (Fin 3 → ℝ)}
    (hX : IsClosedPLSimplePolyhedron X) (hY : IsClosedPLSimplePolyhedron Y) (h : Disjoint X Y) :
    IsClosedPLSimplePolyhedron (X ∪ Y) := by
  refine ⟨hX.1.inl, FurtherTheory.SmoothTriangulation.isCompactPolyhedron_union hX.2.1 hY.2.1, ?_⟩
  rintro x (hx | hx)
  · have key := fun m => (kind_union (m := m) hY.2.1 h hx · |>.1)
    have := hX.2.2 x hx
    tauto
  · have key := fun m => (kind_union (m := m) hX.2.1 h.symm hx · |>.2)
    have := hY.2.2 x hx
    tauto

/-- The empty set is no simple polyhedron. -/
theorem not_isPLSimplePolyhedron_empty : ¬IsPLSimplePolyhedron (∅ : Set (Fin 3 → ℝ)) :=
  fun h => h.1.ne_empty rfl

/-- The empty set is no simple polyhedron without boundary. -/
theorem not_isClosedPLSimplePolyhedron_empty :
    ¬IsClosedPLSimplePolyhedron (∅ : Set (Fin 3 → ℝ)) :=
  fun h => h.1.ne_empty rfl

/-- The plane is not compact, so it is no simple polyhedron. -/
theorem not_isPLSimplePolyhedron_plane :
    ¬IsPLSimplePolyhedron {x : Fin 3 → ℝ | x 2 = 0} := by
  intro h
  obtain ⟨T, hT, hs⟩ := h.2.1
  have hc := (isCompact_space_of_finite_faces hT).isBounded
  rw [hs, isBounded_iff_forall_norm_le] at hc
  obtain ⟨C, hC⟩ := hc
  have := hC ![|C| + 1, 0, 0] (by simp)
  have h0 := (norm_le_pi_norm (![|C| + 1, 0, 0] : Fin 3 → ℝ) 0).trans this
  simp [abs_of_pos (by positivity : (0 : ℝ) < |C| + 1)] at h0
  linarith [le_abs_self C]

/-- The plane is no simple polyhedron without boundary. -/
theorem not_isClosedPLSimplePolyhedron_plane :
    ¬IsClosedPLSimplePolyhedron {x : Fin 3 → ℝ | x 2 = 0} := fun h =>
  not_isPLSimplePolyhedron_plane (IsClosedPLSimplePolyhedron.isPLSimplePolyhedron h)

/-- A point is no simple polyhedron. -/
theorem not_isPLSimplePolyhedron_point : ¬IsPLSimplePolyhedron ({0} : Set (Fin 3 → ℝ)) := by
  rintro ⟨-, -, h⟩
  have key : ∀ m : Set (Fin 3 → ℝ), (∃ y ∈ m, y ≠ 0) → (0 : Fin 3 → ℝ) ∈ m →
      ¬IsPLPointOfKind ({0} : Set (Fin 3 → ℝ)) m 0 := by
    rintro m ⟨y, hy, hne⟩ h0 ⟨f, ⟨hinj, -⟩, -, hsub, -⟩
    exact hne (hinj hy h0 ((hsub ⟨y, hy, rfl⟩).trans (hsub ⟨0, h0, rfl⟩).symm))
  have hd : (![1, 0, 0] : Fin 3 → ℝ) ∈ halfDisc := ⟨⟨by simp, by simp, by simp⟩, by simp⟩
  have ht : (![1, 0, 0] : Fin 3 → ℝ) ∈ tripleLineEnd :=
    ⟨⟨1, 0, 0, by simp, le_rfl, zero_le_one, by simp⟩, by simp⟩
  have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun e => by simpa using congrFun e 0
  have h4 : (0 : Fin 3 → ℝ) ∈ vertexCone ∧ tetrahedronCorner 0 ∈ vertexCone := by
    simp only [vertexCone, mem_iUnion]
    exact ⟨⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert _ _)⟩,
      ⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _))⟩⟩
  rcases h 0 rfl with h | h | h | h | h
  · exact key disc ⟨_, hd.1, hne⟩ (by simp [disc]) h
  · exact key tripleLine ⟨_, ht.1, hne⟩ (mem_tripleLine_iff.2 ⟨by simp, by simp⟩) h
  · exact key vertexCone ⟨_, h4.2, fun e => by simpa [tetrahedronCorner] using congrFun e 0⟩ h4.1 h
  · exact key halfDisc ⟨_, hd, hne⟩ zero_mem_halfDisc h
  · exact key tripleLineEnd ⟨_, ht, hne⟩ zero_mem_tripleLineEnd h

/-- The octahedron with two crossing sections has a quadruple line, so it is no simple
polyhedron. -/
theorem not_isPLSimplePolyhedron_crossedOctahedron :
    ¬IsPLSimplePolyhedron crossedOctahedron := by
  intro h
  rcases h.2.2 0 ⟨by simp, Or.inr (Or.inl rfl)⟩ with h | h | h | h | h <;>
    exact not_kind_crossedOctahedron (by simp) h

/-- It is no simple polyhedron without boundary, although every point is the centre of a square
embedded in it. -/
theorem not_isClosedPLSimplePolyhedron_crossedOctahedron :
    ¬IsClosedPLSimplePolyhedron crossedOctahedron ∧ IsCompactPolyhedron crossedOctahedron ∧
      ∀ x ∈ crossedOctahedron, ∃ f : (Fin 3 → ℝ) → Fin 3 → ℝ, IsPLEmbeddingOn disc f ∧ f 0 = x ∧
        f '' disc ⊆ crossedOctahedron :=
  ⟨fun h => not_isPLSimplePolyhedron_crossedOctahedron
    (IsClosedPLSimplePolyhedron.isPLSimplePolyhedron h), isCompactPolyhedron_crossedOctahedron,
    fun _ hx => exists_disc_through hx⟩

end SimplePolyhedronSanity
