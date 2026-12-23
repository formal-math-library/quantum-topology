import Canon.Lemmas.FurtherNotions.BoundaryParts
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Existence
import Canon.Lemmas.StatementNotions.PLCollar.Balls
import Canon.Lemmas.StatementNotions.PLCollar.Examples
import Canon.StatementNotions.PLManifold.Sanity

/-!
# Tests for cylinders and collars

* The cylinder is the product with the interval.  Its boundary consists of the ends and the side.
  The cylinder on a ball is a ball, and the one on a closed manifold of positive dimension is not.
* The end of a cylinder and the rest of a part of the boundary are parts of the boundary.  The rest
  is unique.  A closed part of a connected boundary is everything.
* A manifold with a collar consists of the manifold and of the cylinder, which meet in the part of
  the boundary.  A cylinder with a collar on its end is a longer cylinder.
-/

noncomputable section

namespace PLBlob.PLCollarSanity

open Set Topology PLTopology PLManifoldSanity Function

variable {k : ℕ} {J : OneBall}

/-! ### Cylinders -/

/-- The cylinder is the product with the interval. -/
theorem exists_homeo_prod (Y : Manifold k) (J : OneBall) :
    ∃ e : PLHomeo (Y.cylinder J).carrier
      (J.carrier ×ˢ Y.carrier : Set (ℝ × (Fin Y.ambientDim → ℝ))),
      ∀ q, (e q).1 = ((Y.cylinderHeight J q).1, (Y.cylinderProj J q).1) := by
  let L := Fin.consEquivL ℝ (fun _ : Fin (Y.ambientDim + 1) => ℝ)
  exact ⟨.ofAffine L.symm.toLinearMap.toAffineMap L.toLinearMap.toAffineMap L.symm.continuous
    L.continuous (fun q hq => ⟨hq.1, hq.2⟩) (fun q hq => ⟨hq.1, hq.2⟩)
    (fun q _ => L.apply_symm_apply q) fun q _ => L.symm_apply_apply q, fun q => rfl⟩

/-- The projection of a cylinder is that of a product. -/
theorem isProduct_cylinderProj (Y : Manifold k) (J : OneBall) : IsProduct (Y.cylinderProj J) :=
  (Y.isProduct_cylinderProj J).isProduct (.inl rfl)

/-- The boundary of a manifold of positive dimension. -/
theorem exists_homeo_bdry (Y : Manifold (k + 1)) :
    ∃ e : Y.bdry.Homeo Y.boundary, Y.incl ∘ e = Y.bdryIncl :=
  ⟨.ofEq (Set.ext fun _ => Y.mem_bdry_carrier), rfl⟩

theorem isEmpty_bdry (Y : Manifold 0) : IsEmpty Y.bdry := ⟨fun y => y.2.elim fun _ h => h.1⟩

/-- The boundary of a cylinder. -/
theorem mem_range_incl_cylinder {Y : Manifold k} (q : Y.cylinder J) :
    q ∈ range (Y.cylinder J).incl ↔ (Y.cylinderHeight J q).1 = J.1.fst ∨
      (Y.cylinderHeight J q).1 = J.1.snd ∨ Y.cylinderProj J q ∈ Y.rim := by
  refine Y.mem_range_cylinder_incl.trans (or_congr ⟨?_, fun h => ?_⟩ (or_congr ⟨?_, fun h => ?_⟩
    ⟨?_, fun h => ?_⟩))
  · rintro ⟨y, rfl⟩
    rfl
  · exact ⟨Y.cylinderProj J q, Subtype.ext (cons_tail_eq h)⟩
  · rintro ⟨y, rfl⟩
    rfl
  · exact ⟨Y.cylinderProj J q, Subtype.ext (cons_tail_eq h)⟩
  · rintro ⟨y, rfl⟩
    exact Y.bdryIncl_mem_rim (Y.bdry.cylinderProj J y)
  · exact ⟨⟨q.1, q.2.1, _, h, rfl⟩, rfl⟩

/-- The cylinder on a ball is a ball. -/
theorem isBall_cylinder {Y : Manifold k} (h : Y.IsBall) (J : OneBall) : (Y.cylinder J).IsBall :=
  h.cylinder J

/-- The boundary of a cube of dimension at least `2` is connected. -/
theorem preconnectedSpace_boundary (k : ℕ) : PreconnectedSpace (cubeManifold (k + 2)).boundary := by
  have h : Metric.sphere (fun _ => 2⁻¹) 2⁻¹ = boundarySet (k + 2) (cube (k + 2)) := by
    ext y
    have hle (i) : dist (y i) 2⁻¹ ≤ 2⁻¹ ↔ 0 ≤ y i ∧ y i ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hlt (i) : dist (y i) 2⁻¹ < 2⁻¹ ↔ ¬(y i ≤ 0 ∨ 1 ≤ y i) := by
      rw [Real.dist_eq, abs_lt, not_or, not_le, not_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hc : dist y (fun _ => 2⁻¹) ≤ 2⁻¹ ↔ y ∈ cube (k + 2) := by
      simp only [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2⁻¹), hle, forall_and]
      rfl
    rw [mem_sphere_iff_norm, ← dist_eq_norm, eq_iff_le_not_lt, hc, dist_pi_lt_iff (by norm_num)]
    simp only [hlt, not_forall, not_not]
    refine ⟨fun ⟨hy, i, hi⟩ => (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) hy).2 ⟨i, ?_⟩,
      fun hy => ?_⟩
    · exact hi.imp (fun h => le_antisymm h (hy.1 i)) fun h => le_antisymm (hy.2 i) h
    · have hy' := boundarySet_subset _ hy
      obtain ⟨i, hi⟩ := (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) hy').1 hy
      exact ⟨hy', i, hi.imp Eq.le Eq.ge⟩
  have hs : IsPreconnected (boundarySet (k + 2) (cube (k + 2))) :=
    h ▸ isPreconnected_sphere (by rw [rank_fin_fun]; norm_cast; lia) _ _
  exact Subtype.preconnectedSpace hs

/-- The boundary of the cylinder on a closed manifold consists of two copies of the manifold. -/
theorem not_preconnectedSpace_boundary (Y : Manifold (k + 1)) [Nonempty Y] [IsEmpty Y.boundary]
    (J : OneBall) : ¬PreconnectedSpace (Y.cylinder J).boundary := by
  intro
  let h (b : (Y.cylinder J).boundary) : ℝ := (Y.cylinderHeight J ((Y.cylinder J).incl b)).1
  have hc : Continuous h := continuous_subtype_val.comp
    ((Y.isPL_cylinderHeight J).comp (Y.cylinder J).isPL_incl).continuous
  have hh (b) : h b = J.1.fst ∨ h b = J.1.snd := by
    refine ((mem_range_incl_cylinder _).1 ⟨b, rfl⟩).imp id (Or.resolve_right · ?_)
    rintro ⟨y, -⟩
    exact isEmptyElim y
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨b, hb⟩ := (mem_range_incl_cylinder (Y.cylinderStart J y)).2 (.inl rfl)
  obtain ⟨c, hc'⟩ := (mem_range_incl_cylinder (Y.cylinderEnd J y)).2 (.inr (.inl rfl))
  have hb0 : h b = J.1.fst := congrArg (fun q => (Y.cylinderHeight J q).1) hb
  have hc0 : h c = J.1.snd := congrArg (fun q => (Y.cylinderHeight J q).1) hc'
  have hclopen : IsClopen (h ⁻¹' {J.1.fst}) := by
    refine ⟨isClosed_singleton.preimage hc, ?_⟩
    have : h ⁻¹' {J.1.fst} = (h ⁻¹' {J.1.snd})ᶜ := by
      ext d
      exact ⟨fun hd hd' => J.2.ne (hd.symm.trans hd'), fun hd => (hh d).resolve_right hd⟩
    exact this ▸ (isClosed_singleton.preimage hc).isOpen_compl
  rcases isClopen_iff.1 hclopen with h' | h'
  · exact (h' ▸ hb0 : b ∈ (∅ : Set _))
  · exact J.2.ne ((h'.superset trivial : h c = J.1.fst).symm.trans hc0)

/-- The cylinder on a closed manifold of positive dimension is no ball. -/
theorem not_isBall_cylinder (Y : Manifold (k + 1)) [Nonempty Y] [IsEmpty Y.boundary] (J : OneBall) :
    ¬(Y.cylinder J).IsBall := by
  rintro ⟨e : (Y.cylinder J).Homeo (cubeManifold (k + 2))⟩
  have := preconnectedSpace_boundary k
  exact not_preconnectedSpace_boundary Y J
    ((EquivLike.surjective e.boundary.symm).denseRange.preconnectedSpace
      e.boundary.symm.isPL.continuous)

/-! ### Parts of the boundary -/

/-- The points outside the boundary are dense. -/
theorem dense_compl_rim (Y : Manifold k) : Dense (Y.rimᶜ : Set Y) := fun y => by
  have h := frequently_notMem_rimSet y.2 (Y.isLocallyCube y y.2)
  rw [nhdsWithin_eq_map_subtype_coe y.2, Filter.frequently_map] at h
  exact mem_closure_iff_frequently.2
    (h.mono fun z hz hz' => hz (Y.mem_bdry_carrier.1 ⟨z, hz', rfl⟩))

variable {M : Manifold (k + 1)} {Y R : Manifold k}

/-- A manifold is a part of the boundary if another manifold covers the rest of the boundary and
meets it in boundary points. -/
theorem exists_boundaryPart {i : Y → M} {j : R → M} (hi : IsPL i) (hj : IsPL j) (hi' : Injective i)
    (hj' : Injective j) (h : ∀ q, q ∈ range M.incl ↔ q ∈ range i ∨ q ∈ range j)
    (h' : ∀ x y, i x = j y → y ∈ R.rim) :
    ∃ p : BoundaryPart M Y, M.incl ∘ p.incl = i ∧ range (M.incl ∘ p.restIncl) = range j := by
  obtain ⟨i, hi, rfl⟩ := SystemOfFields.exists_incl_comp_eq hi fun x => (h _).2 (.inl ⟨x, rfl⟩)
  obtain ⟨j, hjc, rfl⟩ := SystemOfFields.exists_incl_comp_eq hj fun x => (h _).2 (.inr ⟨x, rfl⟩)
  have hij : range j = closure (range i)ᶜ := subset_antisymm ?_ ?_
  · refine ⟨⟨i, hi, hi'.of_comp, R, j, hjc, hj'.of_comp, hij⟩, rfl, ?_⟩
    rw [range_comp, range_comp, BoundaryPart.range_restIncl, ← hij]
  · rintro _ ⟨y, rfl⟩
    refine map_mem_closure hjc.continuous (dense_compl_rim R y) fun y hy => ?_
    rintro ⟨x, hx⟩
    exact hy (h' x y (congrArg M.incl hx))
  · refine closure_minimal (fun q hq => ?_) (isCompact_range hjc.continuous).isClosed
    obtain ⟨x, hx⟩ | ⟨x, hx⟩ := (h _).1 ⟨q, rfl⟩
    · exact (hq ⟨x, M.incl_injective hx⟩).elim
    · exact ⟨x, M.incl_injective hx⟩

variable (p : BoundaryPart M Y)

theorem mem_range_or (b : M.boundary) : b ∈ range p.incl ∨ b ∈ range p.restIncl :=
  or_iff_not_imp_left.2 fun h => p.range_restIncl ▸ subset_closure h

/-- A part of the boundary and the rest meet in their boundaries. -/
theorem mem_rim {y : Y} {x : p.rest} (h : p.incl y = p.restIncl x) :
    y ∈ Y.rim ∧ x ∈ p.rest.rim := by
  obtain ⟨ι, -, hι, hιp⟩ := p.exists_corner
  obtain ⟨z, rfl, rfl⟩ := (hιp x y).1 h.symm
  exact ⟨Y.bdryIncl_mem_rim z, hι z⟩

/-- The rest of the boundary is a part of the boundary, too, with `Y` as the rest. -/
theorem exists_boundaryPart_rest : ∃ p' : BoundaryPart M p.rest, p'.incl = p.restIncl ∧
    range p'.restIncl = range p.incl := by
  have h (q : M) : q ∈ range M.incl ↔
      q ∈ range (M.incl ∘ p.restIncl) ∨ q ∈ range (M.incl ∘ p.incl) := by
    have hu : range p.incl ∪ range p.restIncl = univ := eq_univ_of_forall (mem_range_or p)
    rw [range_comp, range_comp, ← mem_union, ← image_union, union_comm, hu, image_univ]
  obtain ⟨p', h, h'⟩ := exists_boundaryPart (M.isPL_incl.comp p.isPL_restIncl)
    (M.isPL_incl.comp p.isPL_incl) (M.incl_injective.comp p.restIncl_injective)
    (M.incl_injective.comp p.incl_injective) h fun x y h => (mem_rim p (M.incl_injective h.symm)).1
  refine ⟨p', M.incl_injective.comp_left h, ?_⟩
  rw [range_comp, range_comp] at h'
  exact M.incl_injective.image_injective h'

/-- A part of the boundary is determined by its inclusion. -/
theorem eq_of_incl_eq {p p' : BoundaryPart M Y} (h : p.incl = p'.incl) : p = p' := by
  cases p
  cases h
  rfl

/-- The rest of the boundary is determined by the part. -/
theorem exists_homeo_rest {r : R → M.boundary} (hr : IsPL r) (hr' : Injective r)
    (h : range r = closure (range p.incl)ᶜ) : ∃ e : R.Homeo p.rest, p.restIncl ∘ e = r :=
  (FurtherNotions.BoundaryParts.exists_homeo_rest p hr hr' h).imp fun _ => funext

/-- A closed part of a connected boundary is everything. -/
theorem surjective_incl [Nonempty Y] [PreconnectedSpace M.boundary] (hY : Y.rim = ∅) :
    Surjective p.incl := by
  have h : range p.incl = (range p.restIncl)ᶜ := by
    ext b
    refine ⟨?_, (mem_range_or p b).resolve_right⟩
    rintro ⟨y, rfl⟩ ⟨x, hx⟩
    exact (hY ▸ (mem_rim p hx.symm).1 : y ∈ (∅ : Set Y))
  have hc : IsClopen (range p.incl) := ⟨(isCompact_range p.isPL_incl.continuous).isClosed,
    h ▸ (isCompact_range p.isPL_restIncl.continuous).isClosed.isOpen_compl⟩
  exact range_eq_univ.1 (hc.eq_univ (range_nonempty _))

/-- The two circles that bound an annulus are no part of the boundary of a disc. -/
theorem isEmpty_boundaryPart (Y : Manifold (k + 1)) [Nonempty Y] [IsEmpty Y.boundary]
    (J : OneBall) : IsEmpty (BoundaryPart (cubeManifold (k + 2)) (Y.cylinder J).boundary) := by
  refine ⟨fun p => not_preconnectedSpace_boundary Y J ?_⟩
  have := preconnectedSpace_boundary k
  have := PLManifoldSanity.isEmpty_boundary_boundary (Y.cylinder J)
  have : Nonempty (Y.cylinder J).boundary := ‹Nonempty Y›.elim fun y =>
    ((mem_range_incl_cylinder (Y.cylinderStart J y)).2 (.inl rfl)).nonempty
  obtain ⟨e, -⟩ := exists_homeo_of_bijective p.isPL_incl
    ⟨p.incl_injective, surjective_incl p (range_eq_empty _)⟩
  exact (EquivLike.surjective e.symm).denseRange.preconnectedSpace e.symm.isPL.continuous

/-- The end of a cylinder is a part of its boundary. -/
theorem exists_boundaryPart_cylinder (Y : Manifold k) (J : OneBall) :
    ∃ p : BoundaryPart (Y.cylinder J) Y, Manifold.incl _ ∘ p.incl = Y.cylinderEnd J :=
  Y.exists_endPart J (m := ⟨J.1.snd, right_mem_Icc.2 J.2.le⟩) (.inr rfl)

/-! ### Collars -/

variable {m : ℝ} (hm : m = J.1.fst ∨ m = J.1.snd)

/-- The inclusion of `M` in `M` with a collar. -/
def base (x : M) : p.collar J m hm := ⟨Fin.cons m x.1, .inl ⟨rfl, x.2⟩⟩

theorem isPL_base : IsPL (base p hm) :=
  isPL_cons (isPL_const (⟨m, trivial⟩ : (univ : Set ℝ))) isPL_id fun _ => rfl

theorem base_injective : Injective (base p hm) := fun _ _ h =>
  Subtype.ext (congrArg (fun z : p.collar J m hm => Fin.tail z.1) h)

/-- The cylinder is embedded in `M` with a collar. -/
theorem isPL_collarCylinder :
    IsPL (p.collarCylinder J hm) ∧ Injective (p.collarCylinder J hm) :=
  ⟨p.isPL_collarCylinder J hm, p.collarCylinder_injective J hm⟩

/-- A manifold with a collar consists of the manifold and of the cylinder. -/
theorem mem_range_base_or (z : p.collar J m hm) :
    z ∈ range (base p hm) ∨ z ∈ range (p.collarCylinder J hm) := by
  rcases z.2 with h | h
  · exact .inl ⟨⟨_, h.2⟩, Subtype.ext (cons_tail_eq h.1)⟩
  · obtain ⟨r, hr, -⟩ := p.exists_collarCylinder_eq h.2
    exact .inr ⟨r, hr⟩

/-- The manifold and the cylinder meet in the part `Y` of the boundary. -/
theorem base_eq_iff (x : M) (q : Y.cylinder J) : base p hm x = p.collarCylinder J hm q ↔
    x = M.incl (p.incl (Y.cylinderProj J q)) ∧ (Y.cylinderHeight J q).1 = m := by
  constructor
  · intro h
    have h := congrArg (fun z : p.collar J m hm => z.1) h
    exact ⟨Subtype.ext (congrArg (fun z => Fin.tail z) h),
      (congrFun h (0 : Fin (M.ambientDim + 1))).symm⟩
  · rintro ⟨rfl, h⟩
    exact Subtype.ext (congrArg (fun t => (Fin.cons t _ : Fin (M.ambientDim + 1) → ℝ)) h.symm)

/-- The points of `M` on the boundary of `M` with a collar are those of the rest of the boundary. -/
theorem base_mem_range_incl_iff (x : M) :
    base p hm x ∈ range (p.collar J m hm).incl ↔ x ∈ range (M.incl ∘ p.restIncl) := by
  refine p.mem_range_collar_incl.trans ⟨?_, fun ⟨y, hy⟩ => .inl ⟨y, hy ▸ rfl⟩⟩
  rintro (⟨y, hy⟩ | ⟨r, hr, h⟩ | ⟨r, hr⟩)
  · exact ⟨y, base_injective p hm hy⟩
  · have h' := h.symm.trans ((base_eq_iff p hm x r).1 hr.symm).2
    rcases hm with rfl | rfl
    · exact (J.2.ne' ((add_sub_cancel_left _ _).symm.trans h')).elim
    · exact (J.2.ne ((add_sub_cancel_right _ _).symm.trans h')).elim
  · obtain ⟨ι, -, -, hι⟩ := p.exists_corner
    rw [((base_eq_iff p hm x _).1 hr.symm).1]
    exact ⟨_, congrArg M.incl ((hι _ _).2 ⟨Y.bdry.cylinderProj J r, rfl, rfl⟩)⟩

/-- The points of the cylinder on the boundary of `M` with a collar are those of the other end and
those of the side. -/
theorem mem_range_incl_collar (q : Y.cylinder J) :
    p.collarCylinder J hm q ∈ range (p.collar J m hm).incl ↔
      (Y.cylinderHeight J q).1 = J.1.fst + J.1.snd - m ∨ Y.cylinderProj J q ∈ Y.rim := by
  refine p.mem_range_collar_incl.trans ⟨?_, ?_⟩
  · rintro (⟨x, hx⟩ | ⟨r, hr, h⟩ | ⟨r, hr⟩)
    · have h1 := congrArg (fun z : p.collar J m hm => Fin.tail z.1) hx
      exact .inr (mem_rim p (M.incl_injective (Subtype.ext h1.symm))).1
    · exact .inl (p.collarCylinder_injective J hm hr ▸ h)
    · exact .inr (p.collarCylinder_injective J hm hr ▸ Y.bdryIncl_mem_rim (Y.bdry.cylinderProj J r))
  · rintro (h | h)
    · exact .inr (.inl ⟨q, rfl, h⟩)
    · exact .inr (.inr ⟨⟨q.1, q.2.1, _, h, rfl⟩, rfl⟩)

/-- The manifold with a collar on an empty part of the boundary is the manifold. -/
theorem nonempty_homeo_collar [IsEmpty Y] : Nonempty (M.Homeo (p.collar J m hm)) := by
  have hs : Surjective (base p hm) := fun z =>
    (mem_range_base_or p hm z).resolve_right fun ⟨q, _⟩ => isEmptyElim (Y.cylinderProj J q)
  exact (exists_homeo_of_bijective (isPL_base p hm) ⟨base_injective p hm, hs⟩).nonempty

/-- A cylinder with a collar on its end is a longer cylinder. -/
theorem exists_homeo_cylinder {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (p : BoundaryPart (Y.cylinder (.mk hab)) Y)
    (hp : ∀ y, Manifold.incl _ (p.incl y) = Y.cylinderEnd (.mk hab) y) :
    ∃ e : (p.collar (.mk hbc) b (.inl rfl)).Homeo (Y.cylinder (.mk (hab.trans hbc))),
      (∀ x, e (base p _ x) = Y.cylinderIncl (OneBall.subset_left hab hbc) x) ∧
        ∀ q, e (p.collarCylinder _ _ q) = Y.cylinderIncl (OneBall.subset_right hab hbc) q := by
  let X := p.collar (.mk hbc) b (.inl rfl)
  have hX {z : Fin (Y.ambientDim + 2) → ℝ} : z ∈ X.carrier ↔ (z 0 ∈ Icc b c ∧ z 1 ∈ Icc a b ∧
      (z 0 = b ∨ z 1 = b)) ∧ Fin.tail (Fin.tail z) ∈ Y.carrier := by
    constructor
    · rintro (⟨h, h1, hy⟩ | ⟨h, y, hy⟩)
      · exact ⟨⟨⟨h.ge, h.le.trans hbc.le⟩, h1, .inl h⟩, hy⟩
      · have hy' : Fin.cons b y.1 = Fin.tail z := (congrArg Subtype.val (hp y)).symm.trans hy
        have h1 : b = z 1 := congrFun hy' 0
        exact ⟨⟨h, h1 ▸ right_mem_Icc.2 hab.le, .inr h1.symm⟩, hy' ▸ y.2⟩
    · rintro ⟨⟨h0, h1, h | h⟩, hy⟩
      · exact .inl ⟨h, h1, hy⟩
      · exact .inr ⟨h0, ⟨_, hy⟩, (congrArg Subtype.val (hp ⟨_, hy⟩)).trans
          (cons_tail_eq (q := Fin.tail z) h)⟩
  let F (z : Fin (Y.ambientDim + 2) → ℝ) : Fin (Y.ambientDim + 1) → ℝ :=
    Fin.cons (z 0 + z 1 - b) (Fin.tail (Fin.tail z))
  have hF {z : Fin (Y.ambientDim + 2) → ℝ} (hz : z ∈ X.carrier) :
      F z ∈ (Y.cylinder (.mk (hab.trans hbc))).carrier := by
    obtain ⟨⟨h0, h1, h⟩, hy⟩ := hX.1 hz
    have : z 0 + z 1 - b ∈ Icc a c := by
      rcases h with h | h <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
    exact ⟨this, hy⟩
  have hinj {z w : Fin (Y.ambientDim + 2) → ℝ} (hz : z ∈ X.carrier) (hw : w ∈ X.carrier)
      (h : F z = F w) : z = w := by
    have h0 : z 0 + z 1 - b = w 0 + w 1 - b := congrFun h 0
    have h1 : z 0 = w 0 ∧ z 1 = w 1 := by
      obtain ⟨⟨hz0, hz1, hz⟩, -⟩ := hX.1 hz
      obtain ⟨⟨hw0, hw1, hw⟩, -⟩ := hX.1 hw
      rcases hz with hz | hz <;> rcases hw with hw | hw <;> constructor <;>
        linarith [hz0.1, hz1.2, hw0.1, hw1.2]
    exact funext (Fin.cases h1.1 (Fin.cases h1.2 fun i => congrFun h i.succ))
  have hcons {q : Fin (Y.ambientDim + 1) → ℝ} {t : ℝ} (h : t = q 0) :
      (Fin.cons t (Fin.tail q) : Fin (Y.ambientDim + 1) → ℝ) = q := cons_tail_eq h.symm
  have hsurj {q : Fin (Y.ambientDim + 1) → ℝ} (h : q 0 ∈ Icc a c) (hq : Fin.tail q ∈ Y.carrier) :
      ∃ z ∈ X.carrier, F z = q := by
    refine ⟨Fin.cons (max b (q 0)) (Fin.cons (min b (q 0)) (Fin.tail q)),
      hX.2 ⟨⟨?_, ?_, ?_⟩, hq⟩, hcons (sub_eq_of_eq_add' (max_add_min b (q 0)))⟩
    · exact ⟨le_max_left _ _, max_le hbc.le h.2⟩
    · exact ⟨le_min hab.le h.1, min_le_left _ _⟩
    · exact (le_total b (q 0)).symm.imp max_eq_left min_eq_left
  have hPL : IsPL fun z : X => (⟨F z.1, hF z.2⟩ : Y.cylinder (.mk (hab.trans hbc))) := by
    refine (isPL_iff_isPLOn (f' := F) fun _ => rfl).2 fun _ _ => ⟨univ, Filter.univ_mem,
      isPLOn_pi (Fin.cases ?_ fun i => isPLOn_apply i.succ.succ _)⟩
    exact ((isPLOn_apply 0 univ).add (isPLOn_apply 1 univ)).sub (isPLOn_const b univ)
  refine (exists_homeo_of_bijective hPL ⟨fun z w h => ?_, fun q => ?_⟩).imp fun e he =>
    ⟨fun x => ?_, fun q => ?_⟩
  · exact Subtype.ext (hinj z.2 w.2 (congrArg Subtype.val h))
  · obtain ⟨z, hz, h⟩ := hsurj q.2.1 q.2.2
    exact ⟨⟨z, hz⟩, Subtype.ext h⟩
  · exact (congrFun he _).trans (Subtype.ext (hcons (q := x.1) (add_sub_cancel_left _ _)))
  · refine (congrFun he _).trans (Subtype.ext ?_)
    exact (congrArg (fun y : Y.cylinder (.mk hab) => F (Fin.cons (Y.cylinderHeight _ q).1 y.1))
      (hp (Y.cylinderProj _ q))).trans (hcons (q := q.1) (add_sub_cancel_right _ _))

end PLBlob.PLCollarSanity

end
