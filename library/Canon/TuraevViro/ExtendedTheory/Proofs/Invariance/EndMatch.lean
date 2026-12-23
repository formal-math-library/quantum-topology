/-
The common boundary of two triangulations of one cobordism with corners.
-/
import Canon.DefectTQFT.Proofs.PL.BoundaryFan
import Canon.Triangulation.TwistedBoundary
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.CollapsedManifold

/-!
# The ends of a triangulated cobordism with corners

The boundary of the collapsed cobordism consists of the images of the simplices of the two
surfaces.  Two triangulations between the same triangulated surfaces have there the same
vertices, with the same order along every simplex, and the same points.

## Main definitions

* `ShortProofs.TVInvariance.endFaces K`: the images of the simplices of the two surfaces.

## Main results

* `ShortProofs.TVInvariance.isBoundarySet_endFaces`: they make up the boundary.
* `ShortProofs.TVInvariance.source_eq_target_iff`: the common vertices of the two surfaces.
* `ShortProofs.TVInvariance.exists_endMatch`: the matching of two triangulations.
-/

open Set Function AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TVInvariance

variable {N : BordismB.ClosedOrientedManifold 1}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier} {W : BordismB.TwoBordism S S'}
  {T : TuraevViro.SurfaceTriangulation reversed S p}
  {T' : TuraevViro.SurfaceTriangulation reversed S' p}
  (K K' : TuraevViro.CobordismTriangulation W T T')

/-- The images of the simplices of the two surfaces. -/
def endFaces : Set (Finset (Fin K.triangulation.numVertices)) :=
  {s | (∃ a ∈ T.triangulation.faces, a.image K.relative.source = s) ∨
    ∃ a ∈ T'.triangulation.faces, a.image K.relative.target = s}

/-- They are faces of the triangulation. -/
theorem endFaces_subset : endFaces K ⊆ K.triangulation.faces := by
  rintro s (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  exacts [K.relative.image_source_mem a ha, K.relative.image_target_mem a ha]

open Classical in
/-- **They make up the boundary.** -/
theorem isBoundarySet_endFaces [ChartedSpace (EuclideanHalfSpace (2 + 1)) W.Collapsed] :
    DefectTQFT.IsBoundarySet (m := 2) K.triangulation (endFaces K) := by
  intro y
  show K.triangulation.toHomeomorph y ∈ (𝓡∂ 3).boundary W.Collapsed ↔ _
  rw [boundary_collapsed_eq]
  obtain ⟨u, -, hy⟩ := mem_iUnion₂.1 y.2
  set s := Finset.univ.filter fun i => (y : Fin K.triangulation.numVertices → ℝ) i ≠ 0
  have hs : ∀ i, (y : Fin K.triangulation.numVertices → ℝ) i ≠ 0 ↔ i ∈ s := fun i => by simp [s]
  have hne : s.Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy.1.2.trans_ne one_ne_zero)
    exact ⟨i, (hs i).1 hi⟩
  have key : ∀ {n : ℕ} (A : AbstractSimplicialComplex (Fin n))
      (f : Fin n → Fin K.triangulation.numVertices),
      (∃ a ∈ A.faces, ∀ i, (y : Fin K.triangulation.numVertices → ℝ) i ≠ 0 → i ∈ a.image f) ↔
        ∃ a ∈ A.faces, a.image f = s := by
    intro n A f
    refine ⟨fun ⟨a, ha, hsupp⟩ => ?_, fun ⟨a, ha, e⟩ => ⟨a, ha, fun i hi => e ▸ (hs i).1 hi⟩⟩
    have he : (a.filter fun p => f p ∈ s).image f = s := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨p, hp, e⟩ => e ▸ hp.2, fun hi => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (hsupp i ((hs i).2 hi))
      exact ⟨p, ⟨hp, hi⟩, rfl⟩
    exact ⟨_, (A.isRelLowerSet_faces ha).2 (Finset.filter_subset _ _)
      (Finset.image_nonempty.1 (he.symm ▸ hne)), he⟩
  show _ ∨ _ ↔ (∃ _, _) ∨ _
  refine or_congr ((mem_range_source_iff K y).trans ?_) ((mem_range_target_iff K y).trans ?_)
  exacts [key T.triangulation.complex _, key T'.triangulation.complex _]

/-- The point with given coordinates along the source. -/
theorem toHomeomorph_eq_source {y : K.triangulation.complex.stdRealization}
    {x : stdSimplex ℝ (Fin T.triangulation.numVertices)}
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈
      T.triangulation.complex.stdRealization)
    (h : (y : Fin K.triangulation.numVertices → ℝ) = stdSimplex.map K.relative.source x) :
    K.triangulation.toHomeomorph y =
      Quot.mk W.SameSegment (W.sourceCollar (start, T.triangulation.toHomeomorph ⟨_, hx⟩)) := by
  obtain ⟨y, hy⟩ := y
  obtain rfl : y = _ := h
  exact K.source_point x hx hy

/-- The point with given coordinates along the target. -/
theorem toHomeomorph_eq_target {y : K.triangulation.complex.stdRealization}
    {x : stdSimplex ℝ (Fin T'.triangulation.numVertices)}
    (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈
      T'.triangulation.complex.stdRealization)
    (h : (y : Fin K.triangulation.numVertices → ℝ) = stdSimplex.map K.relative.target x) :
    K.triangulation.toHomeomorph y =
      Quot.mk W.SameSegment (W.targetCollar (start, T'.triangulation.toHomeomorph ⟨_, hx⟩)) := by
  obtain ⟨y, hy⟩ := y
  obtain rfl : y = _ := h
  exact K.target_point x hx hy

/-- A vertex of the source is at the image of that vertex. -/
theorem vertex_source (a : Fin T.triangulation.numVertices) :
    K.triangulation.vertex (K.relative.source a) =
      Quot.mk W.SameSegment (W.sourceCollar (start, T.triangulation.vertex a)) := by
  classical
  have hv : ∀ {n : ℕ} (A : AbstractSimplicialComplex (Fin n)) (i : Fin n),
      (A.vertex i : Fin n → ℝ) = (stdSimplex.vertex i : stdSimplex ℝ (Fin n)) := fun A i =>
    funext fun j => by simp [AbstractSimplicialComplex.vertex_apply, Pi.single_apply]
  refine (toHomeomorph_eq_source K (x := stdSimplex.vertex a)
    (hv _ a ▸ (T.triangulation.complex.vertex a).2)
    ((hv _ _).trans (congrArg Subtype.val (stdSimplex.map_vertex _ _)).symm)).trans ?_
  exact congrArg (fun z => Quot.mk W.SameSegment (W.sourceCollar (start, z)))
    (congrArg T.triangulation.toHomeomorph (Subtype.ext (hv _ a).symm))

/-- A vertex of the target is at the image of that vertex. -/
theorem vertex_target (a : Fin T'.triangulation.numVertices) :
    K.triangulation.vertex (K.relative.target a) =
      Quot.mk W.SameSegment (W.targetCollar (start, T'.triangulation.vertex a)) := by
  classical
  have hv : ∀ {n : ℕ} (A : AbstractSimplicialComplex (Fin n)) (i : Fin n),
      (A.vertex i : Fin n → ℝ) = (stdSimplex.vertex i : stdSimplex ℝ (Fin n)) := fun A i =>
    funext fun j => by simp [AbstractSimplicialComplex.vertex_apply, Pi.single_apply]
  refine (toHomeomorph_eq_target K (x := stdSimplex.vertex a)
    (hv _ a ▸ (T'.triangulation.complex.vertex a).2)
    ((hv _ _).trans (congrArg Subtype.val (stdSimplex.map_vertex _ _)).symm)).trans ?_
  exact congrArg (fun z => Quot.mk W.SameSegment (W.targetCollar (start, z)))
    (congrArg T'.triangulation.toHomeomorph (Subtype.ext (hv _ a).symm))

/-- Distinct vertices are distinct points. -/
theorem vertex_injective : Injective K.triangulation.vertex := fun i j h => by
  classical
  have h' := congrArg (fun z : K.triangulation.complex.stdRealization =>
    (z : Fin K.triangulation.numVertices → ℝ) i) (K.triangulation.toHomeomorph.injective h)
  by_contra hne
  simp [AbstractSimplicialComplex.vertex, hne] at h'

/-- **The two surfaces have the same common vertices in all triangulations.** -/
theorem source_eq_target_iff (a : Fin T.triangulation.numVertices)
    (b : Fin T'.triangulation.numVertices) :
    K.relative.source a = K.relative.target b ↔ K'.relative.source a = K'.relative.target b := by
  rw [← (vertex_injective K).eq_iff, ← (vertex_injective K').eq_iff, vertex_source, vertex_target,
    vertex_source, vertex_target]

open Classical in
/-- **Two triangulations of one cobordism have the same boundary.**  Their boundary vertices are
matched, with the same boundary faces, the same order along them and the same points. -/
theorem exists_endMatch :
    ∃ (n : ℕ) (left : Fin n ↪ Fin K.triangulation.numVertices)
      (right : Fin n ↪ Fin K'.triangulation.numVertices),
      range left = {i | {i} ∈ endFaces K} ∧ range right = {i | {i} ∈ endFaces K'} ∧
      (∀ s : Finset (Fin n), s.image left ∈ endFaces K ↔ s.image right ∈ endFaces K') ∧
      (∀ u w, {left u, left w} ∈ endFaces K → left u < left w → right u < right w) ∧
      ∀ (y : K.triangulation.complex.stdRealization) (z : K'.triangulation.complex.stdRealization),
        Finset.univ.filter (fun i => (y : Fin K.triangulation.numVertices → ℝ) i ≠ 0) ∈
          endFaces K →
        Finset.univ.filter (fun i => (z : Fin K'.triangulation.numVertices → ℝ) i ≠ 0) ∈
          endFaces K' →
        (∀ u, (y : Fin K.triangulation.numVertices → ℝ) (left u) =
          (z : Fin K'.triangulation.numVertices → ℝ) (right u)) →
        K.triangulation.toHomeomorph y = K'.triangulation.toHomeomorph z := by
  let V : Finset (Fin K.triangulation.numVertices) :=
    Finset.univ.image K.relative.source ∪ Finset.univ.image K.relative.target
  let left : Fin V.card ↪ Fin K.triangulation.numVertices := (V.orderEmbOfFin rfl).toEmbedding
  have hV : range left = V := Finset.range_orderEmbOfFin V rfl
  -- the matching, from the images of the vertices of the surfaces
  have hmatch : ∀ u, ∃ i, (∃ a, left u = K.relative.source a ∧ i = K'.relative.source a) ∨
      ∃ b, left u = K.relative.target b ∧ i = K'.relative.target b := fun u => by
    have hu : left u ∈ V := Finset.mem_coe.1 (hV ▸ mem_range_self u)
    rcases Finset.mem_union.1 hu with h | h <;> obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
    exacts [⟨_, Or.inl ⟨a, ha.symm, rfl⟩⟩, ⟨_, Or.inr ⟨a, ha.symm, rfl⟩⟩]
  choose rgt hrgt using hmatch
  have hsrc : ∀ u a, left u = K.relative.source a → rgt u = K'.relative.source a := by
    intro u a ha
    rcases hrgt u with ⟨a', ha', h⟩ | ⟨b, hb, h⟩
    · rw [h, K.relative.source_strictMono.injective (ha'.symm.trans ha)]
    · rw [h, eq_comm, ← source_eq_target_iff K K' a b, ← ha, hb]
  have htgt : ∀ u b, left u = K.relative.target b → rgt u = K'.relative.target b := by
    intro u b hb
    rcases hrgt u with ⟨a, ha, h⟩ | ⟨b', hb', h⟩
    · rw [h, ← source_eq_target_iff K K' a b, ← ha, hb]
    · rw [h, K.relative.target_strictMono.injective (hb'.symm.trans hb)]
  have hexs : ∀ a, ∃ u, left u = K.relative.source a := fun a => hV.ge (Finset.mem_coe.2
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  have hext : ∀ b, ∃ u, left u = K.relative.target b := fun b => hV.ge (Finset.mem_coe.2
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))))
  have hinj : Injective rgt := fun u w h => left.injective (by
    rcases hrgt u with ⟨a, ha, hu⟩ | ⟨b, hb, hu⟩ <;>
      rcases hrgt w with ⟨a', ha', hw⟩ | ⟨b', hb', hw⟩
    · rw [ha, ha', K'.relative.source_strictMono.injective (hu.symm.trans (h.trans hw))]
    · rw [ha, hb', source_eq_target_iff K K', ← hu, h, hw]
    · rw [hb, ha', eq_comm, source_eq_target_iff K K', ← hw, ← h, hu]
    · rw [hb, hb', K'.relative.target_strictMono.injective (hu.symm.trans (h.trans hw))])
  let right : Fin V.card ↪ Fin K'.triangulation.numVertices := ⟨rgt, hinj⟩
  have himg : ∀ {n : ℕ} (f : Fin n → Fin K.triangulation.numVertices)
      (f' : Fin n → Fin K'.triangulation.numVertices),
      (∀ a, ∃ u, left u = f a) → (∀ u a, left u = f a → rgt u = f' a) → ∀ a : Finset (Fin n),
      ∃ s : Finset (Fin V.card), s.image left = a.image f ∧ s.image right = a.image f' := by
    intro n f f' hex hval a
    choose g hg using hex
    refine ⟨a.image g, ?_, ?_⟩
    · rw [Finset.image_image]
      exact Finset.image_congr fun x _ => hg x
    · rw [Finset.image_image]
      exact Finset.image_congr fun x _ => hval _ x (hg x)
  have hiff : ∀ s : Finset (Fin V.card), s.image left ∈ endFaces K ↔
      s.image right ∈ endFaces K' := by
    intro s
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
      · obtain ⟨s', hl, hr⟩ := himg _ _ hexs hsrc a
        obtain rfl := Finset.image_injective left.injective (hl.trans h)
        exact Or.inl ⟨a, ha, hr.symm⟩
      · obtain ⟨s', hl, hr⟩ := himg _ _ hext htgt a
        obtain rfl := Finset.image_injective left.injective (hl.trans h)
        exact Or.inr ⟨a, ha, hr.symm⟩
    · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
      · obtain ⟨s', hl, hr⟩ := himg _ _ hexs hsrc a
        obtain rfl := Finset.image_injective right.injective (hr.trans h)
        exact Or.inl ⟨a, ha, hl.symm⟩
      · obtain ⟨s', hl, hr⟩ := himg _ _ hext htgt a
        obtain rfl := Finset.image_injective right.injective (hr.trans h)
        exact Or.inr ⟨a, ha, hl.symm⟩
  have hvert : ∀ (K : TuraevViro.CobordismTriangulation W T T')
      (i : Fin K.triangulation.numVertices), {i} ∈ endFaces K ↔
        (∃ a, K.relative.source a = i) ∨ ∃ b, K.relative.target b = i := by
    intro K i
    refine or_congr ⟨fun ⟨a, _, h⟩ => ?_, fun ⟨a, h⟩ => ?_⟩ ⟨fun ⟨a, _, h⟩ => ?_, fun ⟨a, h⟩ => ?_⟩
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (h.ge (Finset.mem_singleton_self i))
      exact ⟨x, hx⟩
    · exact ⟨{a}, T.triangulation.singleton_mem a, by rw [Finset.image_singleton, h]⟩
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (h.ge (Finset.mem_singleton_self i))
      exact ⟨x, hx⟩
    · exact ⟨{a}, T'.triangulation.singleton_mem a, by rw [Finset.image_singleton, h]⟩
  refine ⟨V.card, left, right, ?_, ?_, hiff, ?_, ?_⟩
  · ext i
    simp [hV, V, hvert]
  · ext i
    rw [mem_range, mem_ofPred_eq, hvert]
    constructor
    · rintro ⟨u, rfl⟩
      rcases hrgt u with ⟨a, -, h⟩ | ⟨b, -, h⟩
      exacts [Or.inl ⟨a, h.symm⟩, Or.inr ⟨b, h.symm⟩]
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · obtain ⟨u, hu⟩ := hexs a
        exact ⟨u, hsrc u a hu⟩
      · obtain ⟨u, hu⟩ := hext b
        exact ⟨u, htgt u b hu⟩
  · intro u w huw hlt
    show rgt u < rgt w
    rcases huw with ⟨a, -, h⟩ | ⟨a, -, h⟩
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (h.ge (Finset.mem_insert_self _ _))
      obtain ⟨x', -, hx'⟩ := Finset.mem_image.1
        (h.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rw [hsrc u x hx.symm, hsrc w x' hx'.symm]
      exact K'.relative.source_strictMono
        (K.relative.source_strictMono.lt_iff_lt.1 (hx.symm ▸ hx'.symm ▸ hlt))
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (h.ge (Finset.mem_insert_self _ _))
      obtain ⟨x', -, hx'⟩ := Finset.mem_image.1
        (h.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rw [htgt u x hx.symm, htgt w x' hx'.symm]
      exact K'.relative.target_strictMono
        (K.relative.target_strictMono.lt_iff_lt.1 (hx.symm ▸ hx'.symm ▸ hlt))
  · intro y z hy hz he
    have hcase : ∀ {n : ℕ} (A : AbstractSimplicialComplex (Fin n))
        (f : Fin n → Fin K.triangulation.numVertices)
        (f' : Fin n → Fin K'.triangulation.numVertices), Injective f → Injective f' →
        (∀ a, ∃ u, left u = f a) → (∀ u a, left u = f a → rgt u = f' a) →
        (∃ a ∈ A.faces, a.image f = Finset.univ.filter
          fun i => (y : Fin K.triangulation.numVertices → ℝ) i ≠ 0) →
        ∃ x : stdSimplex ℝ (Fin n), (x : Fin n → ℝ) ∈ A.stdRealization ∧
          (y : Fin K.triangulation.numVertices → ℝ) = stdSimplex.map f x ∧
          (z : Fin K'.triangulation.numVertices → ℝ) = stdSimplex.map f' x := by
      intro n A f f' hf hf' hex hval h
      obtain ⟨a, ha, e⟩ := h
      obtain ⟨x, hx, hxy⟩ := (exists_map_eq_iff hf (A := A) y).2
        ⟨a, ha, fun i hi => by
          rw [e]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
      refine ⟨x, hx, hxy.symm, ?_⟩
      have heq : ∀ b, (z : Fin K'.triangulation.numVertices → ℝ) (f' b) = x b := fun b => by
        obtain ⟨u, hu⟩ := hex b
        rw [← hval u b hu]
        show (z : Fin K'.triangulation.numVertices → ℝ) (right u) = _
        rw [← he u, hu, ← congrFun hxy (f b)]
        exact CobordismProgram.Realization.map_apply_of_injective hf x b
      -- the coordinates along the image have sum one, so the others vanish
      obtain ⟨t, -, hzt⟩ := mem_iUnion₂.1 z.2
      funext i
      by_cases hi : i ∈ range f'
      · obtain ⟨b, rfl⟩ := hi
        rw [heq, CobordismProgram.Realization.map_apply_of_injective hf']
      · rw [show (stdSimplex.map f' x : Fin _ → ℝ) i = 0 from
          CobordismProgram.Realization.map_apply_eq_zero f' x fun b hb => absurd ⟨b, hb⟩ hi]
        have hle := Finset.sum_le_univ_sum_of_nonneg (s := insert i (Finset.univ.image f'))
          (fun j => hzt.1.1 j)
        rw [Finset.sum_insert (fun h => hi (by
            obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
            exact ⟨b, hb⟩)), Finset.sum_image fun b _ c _ e => hf' e, hzt.1.2] at hle
        simp only [heq, show ∑ b, x b = 1 from x.2.2] at hle
        linarith [hzt.1.1 i]
    rcases hy with h | h
    · obtain ⟨x, hx, hy', hz'⟩ := hcase T.triangulation.complex _ _
        K.relative.source_strictMono.injective K'.relative.source_strictMono.injective hexs hsrc h
      rw [toHomeomorph_eq_source K hx hy', toHomeomorph_eq_source K' hx hz']
    · obtain ⟨x, hx, hy', hz'⟩ := hcase T'.triangulation.complex _ _
        K.relative.target_strictMono.injective K'.relative.target_strictMono.injective hext htgt h
      rw [toHomeomorph_eq_target K hx hy', toHomeomorph_eq_target K' hx hz']

end ShortProofs.TVInvariance
