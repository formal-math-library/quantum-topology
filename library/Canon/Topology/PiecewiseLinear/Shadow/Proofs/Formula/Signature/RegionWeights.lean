/-
Weights with flux zero are functions of the regions.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurface
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# Weights on the regions

On a triangulated simple polyhedron with oriented regions a weight of the triangles with flux
zero takes one value on the two triangles at an edge that is not singular, so one on each region.

## Main results

* `ShadowSignature.exists_regionValue`: the function on the regions.
* `ShadowSignature.finite_regions`: there are finitely many regions.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus.LineField

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {ε : T.RegionOrientation} {m : Finset E → ℝ}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- A triangle listed at one of its edges. -/
theorem exists_apex {t : Finset E} {u w : E} (h3 : t.card = 3) (huw : u ≠ w)
    (h : ({u, w} : Finset E) ⊆ t) :
    ∃ z, Function.Injective ![z, u, w] ∧ Finset.univ.image ![z, u, w] = t ∧
      ({z, u, w} : Finset E) = t := by
  obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({u, w} : Finset E).card < t.card by rw [Finset.card_pair huw, h3]; norm_num)
  have hzz : z ≠ u ∧ z ≠ w := by simpa using hzn
  have ht : ({z, u, w} : Finset E) = t := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hz h)
    (by rw [h3, Finset.card_insert_of_notMem hzn, Finset.card_pair huw])
  refine ⟨z, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [eq_comm], ?_, ht⟩
  rw [← ht]
  ext; simp [Fin.exists_fin_succ, eq_comm]

variable (hS : IsSpineComplex T)
  (hm : ∀ u w : E, ∑ᶠ z, (ε.toFun ![z, u, w] : ℝ) * m {z, u, w} = 0)
include hS hm

/-- Triangles beside each other weigh the same. -/
theorem weight_eq_of_beside {t t' : Finset E} (h : Beside hS t t') : m t = m t' := by
  classical
  obtain ⟨e, he, hec, hd, ht, ht'⟩ := h
  rcases eq_or_ne t t' with rfl | hne
  · rfl
  obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.1 hec
  obtain ⟨⟨htf, ht3⟩, hts⟩ := (mem_trianglesAt hS.finite).1 ht
  obtain ⟨⟨htf', ht3'⟩, hts'⟩ := (mem_trianglesAt hS.finite).1 ht'
  obtain ⟨a, hai, hae, hat⟩ := exists_apex ht3 huw hts
  obtain ⟨b, hbi, hbe, hbt⟩ := exists_apex ht3' huw hts'
  have hpair : trianglesAt hS.finite ({u, w} : Finset E) = {t, t'} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ht (Finset.singleton_subset_iff.2 ht'))
      (by rw [hd, Finset.card_pair hne])).symm
  have hns : ¬T.IsSingularEdge u w := fun ⟨_, h3⟩ => by
    have hset : {r | r ∈ T.faces ∧ r.card = 3 ∧ u ∈ r ∧ w ∈ r} =
        (↑(trianglesAt hS.finite ({u, w} : Finset E)) : Set (Finset E)) := Set.ext fun r => by
      rw [Finset.mem_coe, mem_trianglesAt, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact and_assoc.symm
    rw [hset, encard_coe_eq_coe_finsetCard, hd] at h3
    norm_num at h3
  have hab : a ≠ b := fun e => hne (by rw [← hat, ← hbt, e])
  have hopp := ε.opposite a b u w hab hns ⟨hai, hae ▸ htf⟩ ⟨hbi, hbe ▸ htf'⟩
  have hflux := hm u w
  rw [finsum_eq_sum_of_support_subset _ (s := {a, b}) fun z hz => ?_, Finset.sum_pair hab, hat,
    hbt, hopp] at hflux
  · rcases ε.toFun_eq_one_or _ (show T.IsOrderedFace ![b, u, w] from ⟨hbi, hbe ▸ htf'⟩) with
      e | e <;> rw [e] at hflux <;> push_cast at hflux <;> linarith
  · by_contra hzn
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      not_or] at hzn
    have hzf : T.IsOrderedFace ![z, u, w] := by_contra fun h => hz (by
      simp [ε.toFun_eq_zero _ h])
    have hmem : Finset.univ.image ![z, u, w] ∈ trianglesAt hS.finite ({u, w} : Finset E) :=
      (mem_trianglesAt hS.finite).2 ⟨⟨hzf.2, by rw [Finset.card_image_of_injective _ hzf.1]; simp⟩,
        fun y hy => by
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact Finset.mem_image.2 ⟨1, by simp⟩
          · exact Finset.mem_image.2 ⟨2, by simp [Finset.mem_singleton.1 hy]⟩⟩
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
    have hz0 : ∀ c, Function.Injective ![c, u, w] →
        Finset.univ.image ![z, u, w] = Finset.univ.image ![c, u, w] → z = c := fun c _ h => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
      fin_cases i
      · exact hi.symm
      · exact absurd (hzf.1 (show ![z, u, w] 0 = ![z, u, w] 1 from hi.symm)) (by decide)
      · exact absurd (hzf.1 (show ![z, u, w] 0 = ![z, u, w] 2 from hi.symm)) (by decide)
    rcases hmem with h | h
    · exact hzn.1 (hz0 a hai (h.trans hae.symm))
    · exact hzn.2 (hz0 b hbi (h.trans hbe.symm))

omit [DecidableEq E] hm hS in
/-- The centre of a triangle is inside it. -/
theorem centre_mem_openFace {t : Finset E} (h3 : t.card = 3) :
    (3 : ℝ)⁻¹ • ∑ y ∈ t, y ∈ openFace t :=
  ⟨fun _ => (3 : ℝ)⁻¹, fun _ _ => by norm_num, by simp [h3], by rw [Finset.smul_sum]⟩

omit hm hS in
/-- **The function on the regions.** -/
theorem exists_regionValue [FiniteDimensional ℝ E] (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space)
    (hm : ∀ u w : E, ∑ᶠ z, (ε.toFun ![z, u, w] : ℝ) * m {z, u, w} = 0)
    (region : Finset E → Regions T.space)
    (hreg : ∀ t ∈ T.faces, t.card = 3 →
      (region t).1 = regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ t, y)) :
    ∃ n : Regions T.space → ℝ, ∀ t ∈ T.faces, t.card = 3 → n (region t) = m t := by
  classical
  have hS := isSpineComplex hT hX
  refine ⟨fun Y => if h : ∃ t ∈ T.faces, t.card = 3 ∧ region t = Y then m h.choose else 0,
    fun t ht h3 => ?_⟩
  have h : ∃ r ∈ T.faces, r.card = 3 ∧ region r = region t := ⟨t, ht, h3, rfl⟩
  simp only [dif_pos h]
  obtain ⟨hrf, hr3, hrt⟩ := h.choose_spec
  set r := h.choose
  have hzr := centre_mem_openFace hr3
  have hzt := centre_mem_openFace h3
  have hnr : (3 : ℝ)⁻¹ • ∑ y ∈ r, y ∉ singularSet hS.finite :=
    notMem_singularSet_of_mem_triangle hS hrf hr3 hzr
  have hnt : (3 : ℝ)⁻¹ • ∑ y ∈ t, y ∉ singularSet hS.finite :=
    notMem_singularSet_of_mem_triangle hS ht h3 hzt
  have hin : (3 : ℝ)⁻¹ • ∑ y ∈ t, y ∈ regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ r, y) := by
    rw [← hreg r hrf hr3, hrt, hreg t ht h3, regionAt, discPoints_eq hT hX]
    exact mem_connectedComponentIn ⟨openFace_subset_space (K := T) ht hzt, hnt⟩
  rw [regionAt, discPoints_eq hT hX, connectedComponentIn_diff_singularSet hS hrf hr3
    ⟨openFace_subset_convexHull r hzr, hnr⟩] at hin
  obtain ⟨u, hu, hzu, -⟩ := mem_iUnion₂.1 hin
  obtain ⟨⟨huf, hu3⟩, hlink⟩ := mem_sheet.1 hu
  have hall : Linked hS r t := hlink.trans
    (linked_of_mem hS huf hu3 ht h3 hzu (openFace_subset_convexHull t hzt) hnt)
  have key : ∀ p q, Linked hS p q → m p = m q := fun p q hpq => by
    induction hpq with
    | refl => rfl
    | tail _ h ih => exact ih.trans (weight_eq_of_beside hS hm h)
  exact key r t hall

omit hm hS in
/-- **Finitely many regions.** -/
theorem finite_regions [FiniteDimensional ℝ E] (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space) : Finite (Regions T.space) := by
  classical
  have hS := isSpineComplex hT hX
  have hfin : {t | t ∈ T.faces ∧ t.card = 3}.Finite := hT.subset fun _ ht => ht.1
  refine Set.finite_coe_iff.2 ((hfin.image fun t =>
    regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ t, y)).subset ?_)
  rintro D ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx.1
  obtain ⟨t, ht, hst, h3⟩ := hS.exists_triangle s hs
  have hz := centre_mem_openFace h3
  have hxn : x ∉ singularSet hS.finite := ((discPoints_eq hT hX).subset hx).2
  refine ⟨t, ⟨ht, h3⟩, ?_⟩
  simp only [regionAt, discPoints_eq hT hX]
  rw [connectedComponentIn_diff_singularSet hS ht h3
      ⟨openFace_subset_convexHull t hz, notMem_singularSet_of_mem_triangle hS ht h3 hz⟩,
    connectedComponentIn_diff_singularSet hS ht h3
      ⟨convexHull_mono (Finset.coe_subset.2 hst) hxs, hxn⟩]

end ShadowSignature
