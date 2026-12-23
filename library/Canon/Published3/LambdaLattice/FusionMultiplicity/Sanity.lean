import Canon.Lemmas.Links3.LambdaLattice.Corner
import Canon.Lemmas.Links3.LambdaLattice.IndexTwo
import Canon.Published3.LambdaLattice.FusionMultiplicity
import Canon.Published3.LambdaLattice.VertexWeight

/-!
# Tests for `Published3.TracialLattice.fusionMultiplicity`

* The multiplicity does not depend on the representatives of the vertices.
* The base vertex is a unit on both sides.
* The product with the vertex of depth `1` of an irreducible subfactor is given by the edges of the
  principal graph.
* The weights of the vertices are multiplicative.
* For the λ-lattice of index two the vertices of even depth form a group of order two.
-/

namespace Published3.TracialLattice.FusionMultiplicitySanity

open LambdaLattice Module

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The multiplicity for a first factor of the depth `2 * m`. -/
private theorem eq_finrank {v x w : L.PrincipalVertex} {m t : ℕ} (hv : v.1 = 2 * m)
    (hw : w.1 + 2 * t = v.1 + x.1) : fusionMultiplicity L v x w =
      finrank ℂ (L.corner (v.1 + x.1) (v.2.out.1 * (twoShift L)^[m] x.2.out.1)
        (L.levelRep w t)) := by
  refine (if_pos ⟨hv ▸ even_two_mul m, t, hw⟩).trans ?_
  rw [L.repAt_eq hw, show v.1 / 2 = m by omega]

/-- The multiplicity may be read off any minimal projections `p` and `q` in the classes of the two
factors. -/
theorem fusionMultiplicity_mk (hL : L.IsStandard) {m n : ℕ}
    (p : {p : 𝔄 // IsMinimalProjection (L.alg 0 (2 * m)) p ∧ p ∉ L.basicIdeal (2 * m)})
    (q : {q : 𝔄 // IsMinimalProjection (L.alg 0 n) q ∧ q ∉ L.basicIdeal n})
    {w : L.PrincipalVertex} {t : ℕ} (hw : w.1 + 2 * t = 2 * m + n) :
    fusionMultiplicity L ⟨2 * m, Quot.mk _ p⟩ ⟨n, Quot.mk _ q⟩ w =
      finrank ℂ (L.corner (2 * m + n) (p.1 * (twoShift L)^[m] q.1) (L.levelRep w t)) := by
  have hr := L.isMinimalProjection_levelRep' w hw
  have hp := (L.projectionEquiv_out _ p).symm
  have hq := (L.projectionEquiv_out _ q).symm
  refine (eq_finrank rfl hw).trans ?_
  dsimp only
  generalize Quot.out _ = p' at hp ⊢
  generalize Quot.out _ = q' at hq ⊢
  exact Links.finrank_corner_congr L _
    (Links.isStarProjection_mul_iterate_twoShift hL p'.2.1.1 q'.2.1.1 p'.2.1.2.1 q'.2.1.2.1)
    (Links.isStarProjection_mul_iterate_twoShift hL p.2.1.1 q.2.1.1 p.2.1.2.1 q.2.1.2.1)
    hr.2.1 hr.2.1 (Links.projectionEquiv_mul_iterate_twoShift hL hp hq) (.refl _ hr.1 hr.2.1)

/-- The multiplicity of a vertex that is not on the level of the product. -/
private theorem eq_zero {v x w : L.PrincipalVertex} (hw : ¬ ∃ t, w.1 + 2 * t = v.1 + x.1) :
    fusionMultiplicity L v x w = 0 :=
  if_neg fun h => hw h.2

open Classical in
/-- The base vertex is a unit on the left. -/
theorem fusionMultiplicity_base_left (x w : L.PrincipalVertex) :
    fusionMultiplicity L L.principalGraph.base x w = if x = w then 1 else 0 := by
  have hb : L.principalGraph.base.1 = 0 := rfl
  generalize L.principalGraph.base = b at hb ⊢
  have h1 : b.2.out.1 = 1 := Links.eq_one_of_isMinimalProjection (L.alg_eq_bot 0 0 le_rfl)
    (L.isMinimalProjection_out b hb).1
  by_cases hw : ∃ t, w.1 + 2 * t = b.1 + x.1
  · obtain ⟨t, hw⟩ := hw
    rw [eq_finrank (m := 0) hb hw, h1, one_mul]
    exact Links.finrank_corner_levelRep L (s := 0) (by omega) hw
  · rw [eq_zero hw, if_neg]
    rintro rfl
    exact hw ⟨0, by omega⟩

open Classical in
/-- The base vertex is a unit on the right of the vertices of even depth. -/
theorem fusionMultiplicity_base_right {v : L.PrincipalVertex} (hv : Even v.1)
    (w : L.PrincipalVertex) :
    fusionMultiplicity L v L.principalGraph.base w = if v = w then 1 else 0 := by
  have hb : L.principalGraph.base.1 = 0 := rfl
  generalize L.principalGraph.base = b at hb ⊢
  obtain ⟨m, hm⟩ := even_iff_two_dvd.1 hv
  have h1 : b.2.out.1 = 1 := Links.eq_one_of_isMinimalProjection (L.alg_eq_bot 0 0 le_rfl)
    (L.isMinimalProjection_out b hb).1
  by_cases hw : ∃ t, w.1 + 2 * t = v.1 + b.1
  · obtain ⟨t, hw⟩ := hw
    rw [eq_finrank hm hw, h1, iterate_map_one, mul_one]
    exact Links.finrank_corner_levelRep L (s := 0) (by omega) hw
  · rw [eq_zero hw, if_neg]
    rintro rfl
    exact hw ⟨0, by omega⟩

/-- A vertex of odd depth is not the first factor of a product. -/
theorem fusionMultiplicity_of_odd {v : L.PrincipalVertex} (hv : Odd v.1) (x w : L.PrincipalVertex) :
    fusionMultiplicity L v x w = 0 :=
  if_neg fun h => Nat.not_even_iff_odd.2 hv h.1

/-- If `A 0 1` is the scalars, its unit is the only vertex of depth `1`, and the product of a vertex
`v` of even depth with it is given by the edges at `v`. -/
theorem fusionMultiplicity_generator (h : L.alg 0 1 = ⊥) {v x : L.PrincipalVertex} (hv : Even v.1)
    (hx : x.1 = 1) (w : L.PrincipalVertex) :
    fusionMultiplicity L v x w = L.principalGraph.adj v w := by
  obtain ⟨m, hm⟩ := even_iff_two_dvd.1 hv
  have h1 : x.2.out.1 = 1 :=
    Links.eq_one_of_isMinimalProjection h (L.isMinimalProjection_out x hx).1
  by_cases hw : ∃ t, w.1 + 2 * t = v.1 + x.1
  · obtain ⟨t, hw⟩ := hw
    rw [eq_finrank hm hw, h1, iterate_map_one, mul_one, hx]
    exact L.finrank_corner_levelRep (t := 0) rfl (hw.trans (by rw [hx]))
  · rw [eq_zero hw]
    refine (L.adj_eq_zero_of_fst (fun h => hw ⟨0, ?_⟩) fun h => hw ⟨1, ?_⟩).symm <;> omega

/-- The weight of a vertex, read off its representative on a level. -/
private theorem vertexWeight_eq (w : L.PrincipalVertex) {t k : ℕ} (h : w.1 + 2 * t = k) :
    vertexWeight L w = L.modulus ^ k * (L.tr (L.levelRep w t)).re := by
  subst h
  induction t with
  | zero => rfl
  | succ t ih =>
    have hd := L.modulus_pos.ne'
    have h1 : L.tr (L.levelRep w (t + 1)) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr (L.levelRep w t) :=
      L.tr_mul_e (by omega) (L.alg_mono _ _ _ _ le_rfl (by omega)
        (L.isMinimalProjection_levelRep w t).1)
    rw [ih, h1, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    field_simp
    ring

/-- The weight of a product is the product of the weights. -/
theorem sum_fusionMultiplicity_mul_vertexWeight (hL : L.IsStandard) {v : L.PrincipalVertex}
    (hv : Even v.1) (x : L.PrincipalVertex) :
    ∑ᶠ w, (fusionMultiplicity L v x w : ℝ) * vertexWeight L w =
      vertexWeight L v * vertexWeight L x := by
  obtain ⟨m, hm⟩ := even_iff_two_dvd.1 hv
  obtain ⟨⟨hp, hpp, -, -⟩, -⟩ := L.isMinimalProjection_out v hm
  obtain ⟨⟨hq, hqq, -, -⟩, -⟩ := L.isMinimalProjection_out x rfl
  have hP := Links.isStarProjection_mul_iterate_twoShift hL hp hq hpp hqq
  have hPm : v.2.out.1 * (twoShift L)^[m] x.2.out.1 ∈ L.alg 0 (v.1 + x.1) :=
    mul_mem (L.alg_mono _ _ _ _ le_rfl (by omega) hp)
      (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (Links.iterate_twoShift_mem L m hq))
  have hsum := (L.sum_finrank_corner_mul_tr (v.1 + x.1) (L.levelVertices (v.1 + x.1))
    (L.repAt (v.1 + x.1))
    (fun w hw => by
      obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hw
      exact L.repAt_eq ht ▸ L.isMinimalProjection_levelRep' w ht)
    (fun w hw w' hw' h => by
      obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hw
      obtain ⟨t', ht'⟩ := L.mem_levelVertices.1 hw'
      rw [L.repAt_eq ht, L.repAt_eq ht'] at h
      exact L.eq_of_levelRep_projectionEquiv ht ht' h) hPm hP).2 fun r hr _ => by
      obtain ⟨w, t, ht, he⟩ := L.exists_levelRep_projectionEquiv hr
      exact ⟨w, L.mem_levelVertices.2 ⟨t, ht⟩, (L.repAt_eq ht).symm ▸ he⟩
  rw [finsum_eq_sum_of_support_subset (s := L.levelVertices (v.1 + x.1)) _ fun w hw => by
    by_contra h
    exact hw (by
      simp only [eq_zero fun h' => h (L.mem_levelVertices.2 h'), Nat.cast_zero, zero_mul])]
  rw [Finset.sum_congr rfl fun w hw => by
    obtain ⟨t, ht⟩ := L.mem_levelVertices.1 hw
    rw [eq_finrank hm ht, vertexWeight_eq w ht, ← L.repAt_eq ht, mul_left_comm], ← Finset.mul_sum,
    hsum, Links.tr_mul_iterate_twoShift L hp hq]
  obtain ⟨r, -, hr⟩ := L.exists_tr_eq_of_isStarProjection hpp
  rw [hr, Complex.re_ofReal_mul, vertexWeight, vertexWeight, hr, Complex.ofReal_re, pow_add]
  ring

open Classical in
/-- For the λ-lattice of index two the product of the vertex of depth `2` with itself is the base
vertex. -/
theorem fusionMultiplicity_indexTwo (w : indexTwo.PrincipalVertex) :
    fusionMultiplicity indexTwo ⟨2 * 1, Quot.mk _ Links.signProjection⟩
      ⟨2 * 1, Quot.mk _ Links.signProjection⟩ w =
        if indexTwo.principalGraph.base = w then 1 else 0 := by
  have h1 : indexTwo.principalGraph.base.2.out.1 = 1 :=
    Links.eq_one_of_isMinimalProjection (indexTwo.alg_eq_bot 0 0 le_rfl)
      (indexTwo.isMinimalProjection_out indexTwo.principalGraph.base rfl).1
  have hl : indexTwo.levelRep indexTwo.principalGraph.base 2 = indexTwo.e 1 * indexTwo.e 3 := by
    show indexTwo.principalGraph.base.2.out.1 * indexTwo.e 1 * indexTwo.e 3 = _
    rw [h1, one_mul]
  by_cases hw : ∃ t, w.1 + 2 * t = 4
  · obtain ⟨t, hw⟩ := hw
    have hb := indexTwo.isMinimalProjection_levelRep' indexTwo.principalGraph.base
      (t := 2) (k := 4) rfl
    have hr := indexTwo.isMinimalProjection_levelRep' w hw
    have hs := Links.signProjection.2.1
    refine (fusionMultiplicity_mk indexTwo_isStandard _ _ hw).trans ?_
    refine Eq.trans (Links.finrank_corner_congr indexTwo 4
      (Links.isStarProjection_mul_iterate_twoShift indexTwo_isStandard hs.1 hs.1 hs.2.1 hs.2.1)
      hb.2.1 hr.2.1 hr.2.1 (hl ▸ Links.projectionEquiv_signProjection_mul.symm)
      (.refl _ hr.1 hr.2.1)) ?_
    exact Links.finrank_corner_levelRep indexTwo rfl hw
  · refine (eq_zero hw).trans (if_neg ?_).symm
    rintro rfl
    exact hw ⟨2, rfl⟩

end Published3.TracialLattice.FusionMultiplicitySanity
