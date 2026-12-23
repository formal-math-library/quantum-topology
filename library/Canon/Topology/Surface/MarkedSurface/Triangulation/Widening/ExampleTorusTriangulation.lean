import Canon.Topology.Surface.MarkedSurface.Triangulation.Widening.TorusGluingMap

noncomputable section

namespace PuncturedTorusExample

open Set CombinatorialTriangulation Topology

/-- The gluing map on the closed faces, vertices included: `(f, x) ↦ e^{2π i (planar f x)}`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def closedGluing (x : Σ _ : Fin 2, stdSimplex ℝ (Fin 3)) : Torus :=
  torusPoint (planar x.1 x.2.1)

/-- The gluing map on the closed faces is continuous.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem continuous_closedGluing : Continuous closedGluing := by
  refine continuous_sigma fun f => ?_
  have hc (j : Fin 3) : Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
    (continuous_apply j).comp continuous_subtype_val
  have he : Continuous fun r : ℝ => Circle.exp (2 * Real.pi * r) :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  fin_cases f
  · exact (he.comp ((hc 1).add (hc 2))).prodMk (he.comp (hc 2))
  · exact (he.comp (hc 0)).prodMk (he.comp ((hc 0).add (hc 1)))

/-- If one barycentric coordinate of a point of `Δ²` is `1`, every coordinate is `0` or `1`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem eq_zero_or_one_of_eq_one {s : stdSimplex ℝ (Fin 3)} {j : Fin 3} (hj : s.1 j = 1)
    (k : Fin 3) : s.1 k = 0 ∨ s.1 k = 1 := by
  by_cases hkj : k = j
  · subst hkj; exact Or.inr hj
  · left
    have hle : ∑ i ∈ {k, j}, s.1 i ≤ ∑ i, s.1 i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => s.2.1 i
    rw [Finset.sum_pair hkj, s.2.2, hj] at hle
    linarith [s.2.1 k]

/-- `e^{2π i u} = 1` when `u` is `0` or `1`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem exp_eq_one_of_zero_or_one {u : ℝ} (h : u = 0 ∨ u = 1) :
    Circle.exp (2 * Real.pi * u) = 1 := by
  rcases h with rfl | rfl
  · simp
  · rw [mul_one, Circle.exp_two_pi]

/-- The vertices of both faces go to the puncture `(1, 1)`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem closedGluing_of_eq_one (x : Σ _ : Fin 2, stdSimplex ℝ (Fin 3)) {j : Fin 3}
    (hj : x.2.1 j = 1) : closedGluing x = (1, 1) := by
  obtain ⟨f, s⟩ := x
  have h0 := eq_zero_or_one_of_eq_one hj 0
  have h1 := eq_zero_or_one_of_eq_one hj 1
  have h2 := eq_zero_or_one_of_eq_one hj 2
  have hs : s.1 0 + s.1 1 + s.1 2 = 1 := by simpa [Fin.sum_univ_three] using s.2.2
  have p0 := s.2.1 0
  have p1 := s.2.1 1
  have p2 := s.2.1 2
  fin_cases f
  · refine Prod.ext ?_ ?_
    · change Circle.exp (2 * Real.pi * (s.1 1 + s.1 2)) = 1
      apply exp_eq_one_of_zero_or_one
      rcases h0 with h0 | h0
      · right; linarith
      · left; linarith
    · change Circle.exp (2 * Real.pi * s.1 2) = 1
      exact exp_eq_one_of_zero_or_one h2
  · refine Prod.ext ?_ ?_
    · change Circle.exp (2 * Real.pi * s.1 0) = 1
      exact exp_eq_one_of_zero_or_one h0
    · change Circle.exp (2 * Real.pi * (s.1 0 + s.1 1)) = 1
      apply exp_eq_one_of_zero_or_one
      rcases h2 with h2 | h2
      · right; linarith
      · left; linarith

/-- The gluing map on the closed faces is onto the torus.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem surjective_closedGluing : Function.Surjective closedGluing := by
  intro p
  by_cases hp : p = (1, 1)
  · subst hp
    exact ⟨⟨0, ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩,
      closedGluing_of_eq_one _ (j := 0) (by simp)⟩
  · obtain ⟨x, hx⟩ := surjective_gluingMap ⟨p, (mem_carrier p).2 hp⟩
    exact ⟨⟨x.1, x.2.1⟩, congrArg Subtype.val hx⟩

/-- The gluing map on the closed faces is a quotient map: compact onto Hausdorff.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem isQuotientMap_closedGluing : IsQuotientMap closedGluing :=
  IsQuotientMap.of_surjective_continuous surjective_closedGluing continuous_closedGluing

/-- The gluing map of the once-punctured torus is a quotient map onto the punctured torus.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem isQuotientMap_gluingMap : IsQuotientMap gluingMap := by
  refine (isQuotientMap_iff _).2 ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun U =>
    ⟨fun hU => ?_, fun hU => hU.preimage continuous_gluingMap⟩, surjective_gluingMap⟩
  have hV : IsOpen (closedGluing ⁻¹' (Subtype.val '' U)) := by
    rw [isOpen_sigma_iff]
    intro f
    have hW : IsOpen {s : stdSimplex ℝ (Fin 3) | ∀ j, s.1 j ≠ 1} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_ne_fun ((continuous_apply j).comp continuous_subtype_val) continuous_const
    have hU' : IsOpen (Sigma.mk f ⁻¹' (gluingMap ⁻¹' U)) := isOpen_sigma_iff.1 hU f
    convert hW.isOpenMap_subtype_val _ hU' using 1
    ext s
    constructor
    · rintro ⟨z, hz, hzs⟩
      have hne : ∀ j, s.1 j ≠ 1 := fun j hj =>
        (mem_carrier _).1 z.2 (hzs.trans (closedGluing_of_eq_one ⟨f, s⟩ hj))
      refine ⟨⟨s, hne⟩, ?_, rfl⟩
      change gluingMap ⟨f, ⟨s, hne⟩⟩ ∈ U
      convert hz using 1
      exact Subtype.ext hzs.symm
    · rintro ⟨p, hp, rfl⟩
      exact ⟨gluingMap ⟨f, p⟩, hp, rfl⟩
  have hVo : IsOpen (Subtype.val '' U) :=
    ((isQuotientMap_iff _).1 isQuotientMap_closedGluing).1.isOpen_preimage.1 hV
  have hU2 : IsOpen ((Subtype.val : puncturedTorus.carrier → Torus) ⁻¹' (Subtype.val '' U)) :=
    hVo.preimage continuous_subtype_val
  rwa [Subtype.val_injective.preimage_image] at hU2

/-- Two points of the plane over one point of the torus differ by a point of `ℤ²`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem exists_int_of_torusPoint_eq {p q : ℝ × ℝ} (h : torusPoint p = torusPoint q) :
    ∃ m n : ℤ, p.1 = q.1 + m ∧ p.2 = q.2 + n := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
  have hpi := Real.pi_pos
  refine ⟨m, n, ?_, ?_⟩
  · have h3 : (p.1 - q.1 - m) * (2 * Real.pi) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h' | h' <;> linarith
  · have h3 : (p.2 - q.2 - n) * (2 * Real.pi) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h' | h' <;> linarith

/-- Points of the faces that the gluing map sends to one point are related by the equivalence
generated by the gluing of sides: the other half of the exact description of its fibres.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem eqvGen_of_gluingMap_eq (x y : torusTri.CutSurface) (h : gluingMap x = gluingMap y) :
    Relation.EqvGen (fun x y : torusTri.CutSurface => ∃ f g i j t, (f, i) ≠ (g, j) ∧
      torusTri.side f i = torusTri.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧ y.1 = g ∧
        y.2.1 = triangleEdge j (unitInterval.symm t)) x y := by
  obtain ⟨f, ⟨⟨a, ha⟩, hna⟩⟩ := x
  obtain ⟨g, ⟨⟨b, hb⟩, hnb⟩⟩ := y
  have h' : torusPoint (planar f a) = torusPoint (planar g b) := congrArg Subtype.val h
  obtain ⟨m, n, hm, hn⟩ := exists_int_of_torusPoint_eq h'
  have hsa : a 0 + a 1 + a 2 = 1 := by simpa [Fin.sum_univ_three] using ha.2
  have hsb : b 0 + b 1 + b 2 = 1 := by simpa [Fin.sum_univ_three] using hb.2
  have a0 := ha.1 0
  have a1 := ha.1 1
  have a2 := ha.1 2
  have b0 := hb.1 0
  have b1 := hb.1 1
  have b2 := hb.1 2
  have na0 : a 0 ≠ 1 := hna 0
  have na1 : a 1 ≠ 1 := hna 1
  have na2 : a 2 ≠ 1 := hna 2
  have nb0 : b 0 ≠ 1 := hnb 0
  have nb1 : b 1 ≠ 1 := hnb 1
  have nb2 : b 2 ≠ 1 := hnb 2
  fin_cases f <;> fin_cases g
  · change a 1 + a 2 = b 1 + b 2 + m at hm
    change a 2 = b 2 + n at hn
    have hm1 : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    have hm2 : -1 ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith)
    have hn1 : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
    have hn2 : -1 ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
    interval_cases m <;> interval_cases n <;> push_cast at hm hn
    all_goals first
      | exact (na0 (by linarith)).elim
      | exact (na1 (by linarith)).elim
      | exact (na2 (by linarith)).elim
      | exact (nb0 (by linarith)).elim
      | exact (nb1 (by linarith)).elim
      | exact (nb2 (by linarith)).elim
      | (have e0 : a 0 = b 0 := by linarith
         have e1 : a 1 = b 1 := by linarith
         have e2 : a 2 = b 2 := by linarith
         obtain rfl : a = b := funext fun k => by fin_cases k <;> assumption
         exact Relation.EqvGen.refl _)
  · change a 1 + a 2 = b 0 + m at hm
    change a 2 = b 0 + b 1 + n at hn
    have hm1 : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    have hm2 : -1 ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith)
    have hn1 : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
    have hn2 : -1 ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
    interval_cases m <;> interval_cases n <;> push_cast at hm hn
    all_goals first
      | exact (na0 (by linarith)).elim
      | exact (na1 (by linarith)).elim
      | exact (na2 (by linarith)).elim
      | exact (nb0 (by linarith)).elim
      | exact (nb1 (by linarith)).elim
      | exact (nb2 (by linarith)).elim
      | (refine Relation.EqvGen.rel _ _
           ⟨0, 1, 2, 2, ⟨a 0, a0, ?_⟩, by decide, rfl, rfl, ?_, rfl, ?_⟩
         · linarith
         all_goals
           apply Subtype.ext
           funext k
           fin_cases k <;> simp [triangleEdge_val, unitInterval.coe_symm_eq] <;> linarith)
      | (refine Relation.EqvGen.rel _ _
           ⟨0, 1, 0, 0, ⟨a 1, a1, ?_⟩, by decide, rfl, rfl, ?_, rfl, ?_⟩
         · linarith
         all_goals
           apply Subtype.ext
           funext k
           fin_cases k <;> simp [triangleEdge_val, unitInterval.coe_symm_eq] <;> linarith)
      | (refine Relation.EqvGen.rel _ _
           ⟨0, 1, 1, 1, ⟨a 2, a2, ?_⟩, by decide, rfl, rfl, ?_, rfl, ?_⟩
         · linarith
         all_goals
           apply Subtype.ext
           funext k
           fin_cases k <;> simp [triangleEdge_val, unitInterval.coe_symm_eq] <;> linarith)
  · change a 0 = b 1 + b 2 + m at hm
    change a 0 + a 1 = b 2 + n at hn
    have hm1 : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    have hm2 : -1 ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith)
    have hn1 : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
    have hn2 : -1 ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
    interval_cases m <;> interval_cases n <;> push_cast at hm hn
    all_goals first
      | exact (na0 (by linarith)).elim
      | exact (na1 (by linarith)).elim
      | exact (na2 (by linarith)).elim
      | exact (nb0 (by linarith)).elim
      | exact (nb1 (by linarith)).elim
      | exact (nb2 (by linarith)).elim
      | (refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
           ⟨0, 1, 2, 2, ⟨b 0, b0, ?_⟩, by decide, rfl, rfl, ?_, rfl, ?_⟩)
         · linarith
         all_goals
           apply Subtype.ext
           funext k
           fin_cases k <;> simp [triangleEdge_val, unitInterval.coe_symm_eq] <;> linarith)
      | (refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
           ⟨0, 1, 0, 0, ⟨b 1, b1, ?_⟩, by decide, rfl, rfl, ?_, rfl, ?_⟩)
         · linarith
         all_goals
           apply Subtype.ext
           funext k
           fin_cases k <;> simp [triangleEdge_val, unitInterval.coe_symm_eq] <;> linarith)
      | (refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
           ⟨0, 1, 1, 1, ⟨b 2, b2, ?_⟩, by decide, rfl, rfl, ?_, rfl, ?_⟩)
         · linarith
         all_goals
           apply Subtype.ext
           funext k
           fin_cases k <;> simp [triangleEdge_val, unitInterval.coe_symm_eq] <;> linarith)
  · change a 0 = b 0 + m at hm
    change a 0 + a 1 = b 0 + b 1 + n at hn
    have hm1 : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    have hm2 : -1 ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith)
    have hn1 : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
    have hn2 : -1 ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
    interval_cases m <;> interval_cases n <;> push_cast at hm hn
    all_goals first
      | exact (na0 (by linarith)).elim
      | exact (na1 (by linarith)).elim
      | exact (na2 (by linarith)).elim
      | exact (nb0 (by linarith)).elim
      | exact (nb1 (by linarith)).elim
      | exact (nb2 (by linarith)).elim
      | (have e0 : a 0 = b 0 := by linarith
         have e1 : a 1 = b 1 := by linarith
         have e2 : a 2 = b 2 := by linarith
         obtain rfl : a = b := funext fun k => by fin_cases k <;> assumption
         exact Relation.EqvGen.refl _)

/-- The ideal triangulation of the once-punctured torus by the two triangles of the square.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def torusRealization : torusTri.IdealRealization puncturedTorus.carrier where
  toFun := ⟨gluingMap, continuous_gluingMap⟩
  isQuotientMap := isQuotientMap_gluingMap
  apply_eq_iff x y := ⟨eqvGen_of_gluingMap_eq x y, gluingMap_eq_of_eqvGen x y⟩

/-- The same triangulation moved by the shear at time `1`: its gluing map is the shear after
the gluing map of `torusIndexed`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def shearedRealization : torusTri.IdealRealization puncturedTorus.carrier where
  toFun := ⟨shearCarrier 1 ∘ gluingMap, (shearCarrier 1).continuous.comp continuous_gluingMap⟩
  isQuotientMap := (shearCarrier 1).isQuotientMap.comp isQuotientMap_gluingMap
  apply_eq_iff x y := by
    change shearCarrier 1 (gluingMap x) = shearCarrier 1 (gluingMap y) ↔ _
    rw [(shearCarrier 1).injective.eq_iff]
    exact ⟨eqvGen_of_gluingMap_eq x y, gluingMap_eq_of_eqvGen x y⟩

/-- The `i`-th edge of the sheared triangulation is the image by the shear of the `i`-th edge.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem shear_image_edge (i : torusTri.Edge) :
    shearCarrier 1 '' torusRealization.edge i = shearedRealization.edge i := by
  ext z
  constructor
  · rintro ⟨w, ⟨x, rfl, hside⟩, rfl⟩
    exact ⟨x, rfl, hside⟩
  · rintro ⟨x, hx, hside⟩
    exact ⟨gluingMap x, ⟨x, rfl, hside⟩, hx⟩

/-- The point `(1, i)` lies on the edge `1` of the two-triangle triangulation: it is the
image of the point `(1, 1/4)` of the right side of the first face.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem pointI_mem_edge_one : pointI ∈ torusRealization.edge 1 := by
  have hq : (1 / 4 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  refine ⟨⟨0, ⟨triangleEdge 1 ⟨1 / 4, hq⟩, fun j => ?_⟩⟩, ?_, 1, ⟨1 / 4, hq⟩, rfl, rfl⟩
  · fin_cases j <;> simp +decide [triangleEdge_val]
  · apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change Circle.exp (2 * Real.pi * ((triangleEdge 1 ⟨1 / 4, hq⟩).1 1 +
        (triangleEdge 1 ⟨1 / 4, hq⟩).1 2)) = 1
      simp +decide [triangleEdge_val]
    · change Circle.exp (2 * Real.pi * (triangleEdge 1 ⟨1 / 4, hq⟩).1 2) =
        Circle.exp (Real.pi / 2)
      congr 1
      simp +decide [triangleEdge_val]
      ring

/-- Every point of the edge `1` of the two-triangle triangulation has first coordinate `1`:
the edge is the circle `{1} × S¹` minus the puncture.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem fst_of_mem_edge_one (z : puncturedTorus.carrier) (hz : z ∈ torusRealization.edge 1) :
    z.1.1 = 1 := by
  obtain ⟨⟨f, x⟩, rfl, i, t, hi, hx⟩ := hz
  change i = 1 at hi
  subst hi
  have hx' : x.1 = triangleEdge 1 t := hx
  fin_cases f
  · change Circle.exp (2 * Real.pi * (x.1.1 1 + x.1.1 2)) = 1
    rw [hx']
    simp [triangleEdge_val]
  · change Circle.exp (2 * Real.pi * x.1.1 0) = 1
    rw [hx']
    simp [triangleEdge_val]

/-- The two isotopic triangulations differ: `(1, i)` lies on the edge `1` of the first and not
on the edge `1` of the sheared one, whose points over `(1, i)` come from `(-1, i)`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem edge_one_ne :
    torusRealization.edge 1 ≠ shearedRealization.edge 1 := by
  intro h
  have hI : pointI ∈ shearedRealization.edge 1 := by
    rw [← h]
    exact pointI_mem_edge_one
  have himg : shearCarrier 1 '' torusRealization.edge 1 = shearedRealization.edge 1 :=
    shear_image_edge 1
  rw [← himg] at hI
  obtain ⟨w, hw, hwI⟩ := hI
  have h1 := fst_of_mem_edge_one w hw
  have h2 : (shearCarrier 1 w).1.1 = w.1.1 * Circle.exp (Real.pi * 1 * ((w.1.2 : ℂ).im) ^ 2) :=
    rfl
  have h3 : (shearCarrier 1 w).1.2 = w.1.2 := rfl
  rw [hwI] at h2 h3
  change (1 : Circle) = _ at h2
  change Circle.exp (Real.pi / 2) = _ at h3
  rw [h1, ← h3, im_exp_pi_div_two] at h2
  simp only [one_mul, one_pow, mul_one] at h2
  exact Circle.exp_pi_ne_one h2.symm

end PuncturedTorusExample
