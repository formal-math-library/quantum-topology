/-
Tests for the product structure of glued tetrahedra.
-/
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Lemmas.Links2.CornerProduct
import Canon.Lemmas.Links2.DualSpine.Centre
import Canon.Published2.CornerProduct

/-!
# Tests for the product structure

The points of height zero are the vertices, and the points of height one form the dual spine.  Off
the vertices the product with the identifications is homeomorphic to the glued space.  Below the
height one there are no identifications.  For the complement of the figure-eight knot the product
with the identifications is the library's model of this manifold as the product of a torus and an
interval with identifications at one end.
-/

namespace Published2.CornerProduct.Sanity

open Set TetrahedralGluing Topology

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- Property. A point of the glued space has only one height. -/
theorem height_unique {p q : Surface g} {s s' : unitInterval}
    (h : productMap g (Quot.mk _ (p, s)) = productMap g (Quot.mk _ (q, s'))) : s = s' := by
  by_cases hs : s = 0
  · by_contra hne
    exact hne (congrArg height (CornerProduct.eq_of_productMap_eq (x := Quot.mk _ (q, s'))
      (fun hs' => hne (hs.trans hs'.symm)) h.symm)).symm
  · exact congrArg height (CornerProduct.eq_of_productMap_eq (x := Quot.mk _ (p, s)) hs h)

/-- Property. Off the vertices a point of the glued space comes from one point of the product with
the identifications only. -/
theorem eq_of_productMap_eq {p q : Surface g} {s : unitInterval} (hs : s ≠ 0)
    (h : productMap g (Quot.mk _ (p, s)) = productMap g (Quot.mk _ (q, s))) :
    (Quot.mk _ (p, s) : Product g) = Quot.mk _ (q, s) :=
  CornerProduct.eq_of_productMap_eq (x := Quot.mk _ (p, s)) hs h

/-- Property. The points of height zero are the vertices. -/
theorem productMap_zero (t : τ) (a : Fin 4) (y : {y : stdSimplex ℝ (Fin 4) // y a = 0}) :
    productMap g (Quot.mk _ (Quot.mk _ ⟨(t, a), y⟩, 0)) = g.vertex t a :=
  congrArg (fun x => Quot.mk g.Glued ⟨t, x⟩) (cornerPoint_zero y)

/-- Property. The points of height one are the points of the dual spine. -/
theorem productMap_mem_dualSpine_iff (p : Surface g) (s : unitInterval) :
    productMap g (Quot.mk _ (p, s)) ∈ DualSpine.dualSpine g ↔ s = 1 := by
  obtain ⟨⟨⟨t, a⟩, y⟩⟩ := p
  refine (DualSpine.mk_mem_dualSpine_iff g t (cornerPoint a y s)).trans
    (coordGap_eq_zero_iff.symm.trans ?_)
  rw [coordGap_cornerPoint, sub_eq_zero, eq_comm, Set.Icc.coe_eq_one]

/-- Property. Below the height one nothing is identified. -/
theorem eq_of_mk_eq {p q : Surface g} {s s' : unitInterval} (hs : s ≠ 1)
    (h : (Quot.mk _ (p, s) : Product g) = Quot.mk _ (q, s')) : p = q ∧ s = s' := by
  obtain rfl : s = s' := congrArg height h
  have h' := congrArg (Quot.lift (fun p : Surface g × unitInterval => {x | p.2 ≠ 1 ∧ x = p.1})
    fun p q hpq => by simp [hpq.1, hpq.2.1]) h
  exact ⟨(h'.subset ⟨hs, rfl⟩).2, rfl⟩

/-- The product with its identifications has the quotient topology of the corners times the
interval. -/
private theorem continuous_lift {Z : Type*} [TopologicalSpace Z] {f : Product g → Z}
    (hf : ∀ v : τ × Fin 4, Continuous fun p : Face v.2 × unitInterval =>
      f (overCorner g v.1 v.2 p.1 p.2)) : Continuous f := by
  refine isQuotientMap_quot_mk.continuous_iff.2 (isQuotientMap_quot_mk.continuous_lift_prod_left ?_)
  exact Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.2 (continuous_sigma hf)

/-- Property. Off the vertices the glued space is the product with the identifications. -/
theorem isHomeomorph_restrictPreimage : IsHomeomorph
    ((range fun v : τ × Fin 4 => g.vertex v.1 v.2)ᶜ.restrictPreimage (productMap g)) := by
  have hover (t : τ) (a : Fin 4) :
      Continuous fun p : Face a × unitInterval => overCorner g t a p.1 p.2 :=
    continuous_quot_mk.comp ((continuous_quot_mk.comp ((continuous_sigmaMk
      (σ := fun v : τ × Fin 4 => Face v.2) (i := (t, a))).comp continuous_fst)).prodMk
        continuous_snd)
  have hcont : Continuous (productMap g) := continuous_lift g fun v => continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := v.1)).comp
      (continuous_cornerPoint v.2))
  have hsurj : Function.Surjective (productMap g) := by
    rintro ⟨t, x⟩
    obtain ⟨a, y, s, rfl⟩ := exists_cornerPoint_eq x
    exact ⟨overCorner g t a y s, rfl⟩
  have hquot : IsQuotientMap (productMap g) := by
    refine isQuotientMap_iff_isClosed.2 ⟨hsurj, fun C => ⟨fun h => h.preimage hcont, fun h => ?_⟩⟩
    rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sigma_iff]
    intro t
    have heq : Sigma.mk t ⁻¹' (Quot.mk g.Glued ⁻¹' C) = ⋃ a, (fun p => cornerPoint a p.1 p.2) ''
        {p : Face a × unitInterval | productMap g (overCorner g t a p.1 p.2) ∈ C} := by
      ext x
      simp only [mem_preimage, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨a, y, s, rfl⟩ := exists_cornerPoint_eq x
        exact ⟨a, (y, s), hx, rfl⟩
      · rintro ⟨a, p, hp, rfl⟩
        exact hp
    rw [heq]
    refine isClosed_iUnion_of_finite fun a => ?_
    have : CompactSpace (Face a) := isCompact_iff_compactSpace.1
      (isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const).isCompact
    exact ((h.preimage (hover t a)).isCompact.image (continuous_cornerPoint a)).isClosed
  have hzero : productMap g ⁻¹' range (fun v : τ × Fin 4 => g.vertex v.1 v.2) =
      height ⁻¹' {0} := by
    ext ⟨⟨⟨⟨t, a⟩, y⟩⟩, s⟩
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨b, hb⟩ := exists_ne v.2
      exact (height_unique g ((productMap_zero g v.1 v.2 ⟨⟨Pi.single b 1,
        single_mem_stdSimplex ℝ b⟩, Pi.single_eq_of_ne hb.symm 1⟩).trans hv)).symm
    · intro hs
      obtain rfl : s = 0 := hs
      exact ⟨(t, a), (productMap_zero g t a y).symm⟩
  have hheight : Continuous (height (g := g)) := continuous_quot_lift _ continuous_snd
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨hquot.restrictPreimage_isOpen
    (hquot.isClosed_preimage.1 (hzero ▸ isClosed_singleton.preimage hheight)).isOpen_compl, ?_⟩
  rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
  exact Subtype.ext (CornerProduct.eq_of_productMap_eq (fun h0 => hx (hzero.ge h0))
    (congrArg Subtype.val h))

/-- Example. Half-way on the segment from a vertex to the centre of the tetrahedron. -/
theorem productMap_centre (t : τ) : productMap g (Quot.mk _ (Quot.mk _ ⟨(t, 0),
    ⟨![0, 1 / 3, 1 / 3, 1 / 3], by
      simp [stdSimplex, Fin.forall_fin_succ, Fin.sum_univ_succ]; norm_num⟩, rfl⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩)) =
    Quot.mk g.Glued ⟨t, ![5 / 8, 1 / 8, 1 / 8, 1 / 8], by
      simp [stdSimplex, Fin.forall_fin_succ, Fin.sum_univ_succ]; norm_num⟩ := by
  refine congrArg (fun x => Quot.mk g.Glued ⟨t, x⟩) (Subtype.ext ?_)
  have hsup : ⨆ i, (![0, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ) i = 1 / 3 :=
    le_antisymm (ciSup_le fun i => by fin_cases i <;> norm_num)
      (le_ciSup (f := ![0, 1 / 3, 1 / 3, 1 / 3]) (Set.finite_range _).bddAbove 1)
  change AffineMap.lineMap (Pi.single 0 1) (![0, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ)
    (1 / 2 / (1 + ⨆ i, (![0, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ) i)) = _
  rw [hsup, AffineMap.lineMap_apply_module]
  ext i
  fin_cases i <;> norm_num

/-- Link. For the complement of the figure-eight knot the product with the identifications is the
library's model of this manifold as the product of a torus with an interval, with identifications at
one end. -/
theorem exists_homeomorph_torusProductModel :
    ∃ e : Product FigureEightKnot.gluing ≃ₜ FigureEightKnot.TorusProductModel,
      ∀ (c : FigureEightKnot.CornerTriangle) (s : unitInterval), e (Quot.mk _ (Quot.mk _
        ⟨(c.1.1, c.1.2.1), ⟨⟨c.1.2.2, c.2.1, c.2.2.1⟩, c.2.2.2⟩⟩, s)) = Quot.mk _ (c, s) := by
  open FigureEightKnot in
  let toTriangle (c : Corners (Fin 2)) : CornerTriangle :=
    ⟨(c.1.1, c.1.2, c.2.1), c.2.1.2.1, c.2.1.2.2, c.2.2⟩
  let ofTriangle (c : CornerTriangle) : Corners (Fin 2) :=
    ⟨(c.1.1, c.1.2.1), ⟨⟨c.1.2.2, c.2.1, c.2.2.1⟩, c.2.2.2⟩⟩
  have hval (t : Fin 2) (a : Fin 4) : Continuous fun y : Face a => (t, a, (y.1 : Fin 4 → ℝ)) :=
    continuous_const.prodMk (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_subtype_val))
  have hto : Continuous toTriangle :=
    continuous_sigma fun v => continuous_induced_rng.2 (hval v.1 v.2)
  have (a : Fin 4) : CompactSpace (Face a) := isCompact_iff_compactSpace.1
    (isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const).isCompact
  have hof : Continuous ofTriangle := (Continuous.homeoOfEquivCompactToT2
    (f := ⟨toTriangle, ofTriangle, fun _ => rfl, fun _ => rfl⟩) hto).symm.continuous
  have hside {c d} (h : SideGlued gluing c d) (hc : c.1.1 = 0) (s : unitInterval) :
      (Quot.mk _ (toTriangle c, s) : TorusProductModel) = Quot.mk _ (toTriangle d, s) := by
    obtain ⟨j, hja, hj, h1, h2, hz⟩ := h
    refine Quot.sound (Or.inl ⟨⟨hc, j, hja, hj, ?_⟩, rfl⟩)
    refine Prod.ext h1.symm (Prod.ext h2.symm (funext fun i => ?_))
    obtain ⟨i, rfl⟩ := (gluing.vertexMap (c.1.1, j)).surjective i
    exact (hz i).trans (congrArg c.2.1 (Equiv.symm_apply_apply _ i).symm)
  have hside' {c d} (h : SideGlued gluing c d) (s : unitInterval) :
      (Quot.mk _ (toTriangle c, s) : TorusProductModel) = Quot.mk _ (toTriangle d, s) := by
    by_cases hc : c.1.1 = 0
    · exact hside h hc s
    · refine (hside h.symm ?_ s).symm
      obtain ⟨j, -, -, h, -⟩ := h
      exact h.symm.trans ((by decide : ∀ t : Fin 2, t ≠ 0 → t + 1 = 0) _ hc)
  let F : Product gluing → TorusProductModel :=
    Quot.lift (fun p => Quot.lift (fun c => Quot.mk _ (toTriangle c, p.2))
      (fun _ _ h => hside' h p.2) p.1) <| by
    rintro ⟨-, -⟩ ⟨-, -⟩ ⟨rfl, rfl, c, d, rfl, rfl, h1, h2, h3, h4⟩
    exact Quot.sound (Or.inr ⟨⟨d.1.2, h2.symm, h3, Prod.ext h1.symm (Prod.ext rfl (funext h4))⟩,
      rfl, rfl⟩)
  let B : TorusProductModel → Product gluing :=
    Quot.lift (fun p => Quot.mk _ (Quot.mk _ (ofTriangle p.1), p.2)) <| by
    rintro ⟨⟨⟨t, a, y⟩, hy⟩, s⟩ ⟨⟨⟨t', b, z⟩, hz⟩, s'⟩
      (⟨⟨-, j, hja, hj, hd⟩, hs⟩ | ⟨⟨j, hja, hj, hd⟩, hs, hs'⟩)
    · obtain rfl : s = s' := hs
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hd
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
      exact congrArg (fun p : Surface gluing => (Quot.mk _ (p, s) : Product gluing))
        (Quot.sound ⟨j, hja, hj, h1.symm, h2.symm, fun i =>
          (congrFun h3 _).trans (congrArg y (Equiv.symm_apply_apply _ i))⟩)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hd
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
      obtain rfl : j = b := h2.symm
      exact Quot.sound ⟨hs, hs', _, _, rfl, rfl, h1.symm, hja.symm, hj, congrFun h3⟩
  have hF : Continuous F := continuous_lift _ fun v => continuous_quot_mk.comp
    ((hto.comp ((continuous_sigmaMk (σ := fun v : Fin 2 × Fin 4 => Face v.2) (i := v)).comp
      continuous_fst)).prodMk continuous_snd)
  have hB : Continuous B := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_quot_mk.comp (hof.comp continuous_fst)).prodMk continuous_snd))
  exact ⟨⟨⟨F, B, by rintro ⟨⟨⟨c⟩, s⟩⟩; rfl, by rintro ⟨c, s⟩; rfl⟩, hF, hB⟩, fun _ _ => rfl⟩

end Published2.CornerProduct.Sanity
