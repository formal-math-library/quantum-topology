import Canon.BordismPresentation.StringNet.Witnesses.Plane
import Canon.Lemmas.Published5.StringNet.CollarExamples
import Canon.Lemmas.Published5.StringNet.CollarMap
import Canon.Lemmas.Published5.StringNet.CollarSide
import Canon.Lemmas.Published5.StringNet.DiscMove
import Canon.Published5.StringNet.Collars

/-!
# Tests for surfaces with parametrised boundary circles

* Embeddings of oriented surfaces are the injective maps that carry discs to discs
  (`isSurfaceEmbedding_iff_disc`). An affine map of the plane is one if and only if its determinant
  is positive (`isSurfaceEmbedding_affine_iff`). A reflection and a covering of the cylinder are not
  (`not_isSurfaceEmbedding_reflection`, `not_isSurfaceEmbedding_covering`).
* The upper half of the cylinder is a surface with one boundary circle and the annulus is one with
  two (`exists_upper`, `exists_annulus`). The surface lies on the left of its boundary circles
  (`interior_eq`).
* The boundary consists of the boundary circles (`frontier_interior`), and they are parametrised
  (`existsUnique_parameter`).
-/

namespace Published5.StringNet.CollarsSanity

universe s t

open Set Topology Filter Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

section Embedding

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {τ : SurfaceOrientation T} {σ : SurfaceOrientation S} {φ : T → S}

/-- **Embeddings of oriented surfaces** are the injective maps that carry discs to discs. -/
theorem isSurfaceEmbedding_iff_disc : IsSurfaceEmbedding τ σ φ ↔
    Injective φ ∧ ∀ h, IsEmbeddedDisc τ univ h → IsEmbeddedDisc σ univ (φ ∘ h) := by
  classical
  refine ⟨fun hφ => ⟨hφ.injective, fun h hh => (hφ.disc hh).mono (subset_univ _)⟩,
    fun ⟨hi, hd⟩ => ?_⟩
  have key : ∀ e ∈ τ.charts, ∀ x ∈ e.source, ∃ a b : ℂ →ᵃ[ℝ] ℂ, (∀ z, a (b z) = z) ∧
      0 < LinearMap.det b.linear ∧ b (e x) ∈ openUnitSquare ∧
        IsEmbeddedDisc σ univ (φ ∘ e.symm ∘ a) := fun e he x hx => by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hx))
    obtain ⟨B, hB, hsq⟩ := exists_affineEquiv_box (e x) (show 0 < δ / 4 by linarith)
    obtain ⟨b, hb, hdet⟩ := exists_affine_inverse (a := (B : ℂ →ᵃ[ℝ] ℂ)) hB
    have hb' : ∀ z, b z = B.symm z := fun z => by
      rw [← hb (B.symm z)]
      exact congrArg b (B.apply_symm_apply z).symm
    refine ⟨B, b, fun z => (congrArg B (hb' z)).trans (B.apply_symm_apply z), hdet, ?_,
      hd _ (isEmbeddedDisc_symm_comp he _ hB (mapsTo_iff_image_subset.2
        (hsq.subset.trans fun z hz => hball ?_)) (mapsTo_univ _ _))⟩
    · rw [hb', ← interior_unitSquare]
      refine mem_interior.2 ⟨B ⁻¹' interior (B '' unitSquare), fun z hz => ?_,
        isOpen_interior.preimage (B : ℂ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional, ?_⟩
      · exact B.injective.mem_set_image.1 (interior_subset hz)
      · rw [mem_preimage, B.apply_symm_apply, hsq]
        exact mem_interior_centredBox (by linarith)
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
      rw [Metric.mem_ball, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h5 : |(z - e x).re| ≤ δ / 4 := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      have h6 : |(z - e x).im| ≤ δ / 4 := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      linarith
  have near : ∀ {e : OpenPartialHomeomorph T ℂ} {x : T} {a b : ℂ →ᵃ[ℝ] ℂ}, x ∈ e.source →
      (∀ z, a (b z) = z) → φ =ᶠ[𝓝 x] fun y => (φ ∘ e.symm ∘ a) (b (e y)) :=
    fun {e x a b} hx hab => by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      rw [Function.comp_apply, Function.comp_apply, hab, e.left_inv hy]
  have hc : ∀ {e : OpenPartialHomeomorph T ℂ} {x : T} (b : ℂ →ᵃ[ℝ] ℂ), x ∈ e.source →
      ContinuousAt (fun y => b (e y)) x := fun {e x} b hx =>
    b.continuous_of_finiteDimensional.continuousAt.comp (e.continuousAt hx)
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, hi, fun e he e' he' x hx hx' => ?_⟩
  · obtain ⟨e, he, hx⟩ := τ.exists_chart x
    obtain ⟨a, b, hab, -, hbx, hdisc⟩ := key e he x hx
    refine ContinuousAt.congr ?_ (near hx hab).symm
    refine ContinuousAt.comp (f := fun y => b (e y)) (g := φ ∘ e.symm ∘ a) ?_ (hc b hx)
    exact (continuousOn_disc hdisc).continuousAt
      (mem_of_superset (isOpen_openUnitSquare.mem_nhds hbx) openUnitSquare_subset)
  · obtain ⟨a, b, hab, hb, hbx, hdisc⟩ := key e he x hx
    obtain ⟨u, hu, A, hA, hs⟩ := hdisc.positive _ hbx e' he' (by
      rwa [Function.comp_apply, Function.comp_apply, hab, e.left_inv hx])
    refine ⟨_, inter_mem (hc b hx hu) (near hx hab), A.image fun a => a.comp b, fun c hc => ?_,
      fun y hy => ?_⟩
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hc
      simpa [LinearMap.det_comp] using mul_pos (by simpa using hA a' ha') hb
    · obtain ⟨a', ha', h⟩ := hs _ hy.1
      exact ⟨_, Finset.mem_image_of_mem _ ha', (congrArg e' hy.2).trans h⟩

/-- **An affine map of the plane is an embedding of oriented surfaces** if and only if its
determinant is positive. -/
theorem isSurfaceEmbedding_affine_iff (a : ℂ →ᵃ[ℝ] ℂ) :
    IsSurfaceEmbedding planeOrientation planeOrientation a ↔ 0 < LinearMap.det a.linear := by
  refine ⟨fun h => det_pos_of_isPositiveAt a (z := 0) (fun e' he' hx => ?_) .rfl, fun h => ?_⟩
  · exact h.positive _ rfl _ he' 0 (mem_univ _) hx
  · refine ⟨a.continuous_of_finiteDimensional, ?_, ?_⟩
    · rw [← AffineMap.linear_injective_iff a]
      exact (LinearMap.equivOfDetNeZero a.linear h.ne').injective
    · rintro e rfl e' he' x - hx
      exact isPositiveAt_affine a h x e' he' hx

/-- The reflection of the cylinder in the circle at the height zero is not an embedding. -/
theorem not_isSurfaceEmbedding_reflection :
    ¬ IsSurfaceEmbedding orientation orientation fun x => (x.1, -x.2) := fun h => by
  obtain ⟨y, hy, hy'⟩ := exists_height_neg h fun x => Prod.ext rfl neg_zero
  exact lt_asymm hy (neg_neg_iff_pos.1 hy')

/-- The double covering of the cylinder by itself is not an embedding. -/
theorem not_isSurfaceEmbedding_covering :
    ¬ IsSurfaceEmbedding orientation orientation fun x => (x.1 + x.1, x.2) := fun h => by
  have h1 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + (1 / 2 : ℝ) = 0 + 0 := by
    rw [← AddCircle.coe_add, add_halves, AddCircle.coe_period, add_zero]
  have h2 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    congrArg Prod.fst (h.injective (a₁ := ((1 / 2 : ℝ), 0)) (a₂ := (0, 0)) (Prod.ext h1 rfl))
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num)] at h2
  norm_num at h2

end Embedding

section Examples

/-- The upper half of the cylinder is a surface whose boundary is the circle at the height zero. -/
theorem exists_upper : ∃ c : Collars orientation Unit, c.interior = {x | 0 < x.2} ∧
    ∀ x, c.map () (x, 0) = (x, 0) :=
  ⟨upperHalf, interior_upperHalf, fun _ => rfl⟩

/-- The annulus is a surface with two boundary circles. The upper one runs backwards. -/
theorem exists_annulus : ∃ c : Collars orientation Bool, c.interior = {x | x.2 ∈ Ioo 0 1} ∧
    (∀ x, c.map false (x, 0) = (x, 0)) ∧ ∀ x, c.map true (x, 0) = (-x, 1) := by
  have h : ∀ x : AddCircle (1 : ℝ), squashMap (x, 0) = (x, 0) := fun x =>
    Prod.ext rfl (squash_of_nonpos le_rfl)
  refine ⟨annulusCollars, interior_annulusCollars, h, fun x => ?_⟩
  exact (congrArg halfTurn (h x)).trans (Prod.ext rfl (sub_zero 1))

/-- **The surface lies on the left of its boundary circle**: a surface in the cylinder whose only
boundary circle is the circle at the height zero in its usual direction is the upper half. -/
theorem interior_eq (c : Collars orientation Unit) (h : ∀ x, c.map () (x, 0) = (x, 0)) :
    c.interior = {x | 0 < x.2} := by
  have hc := c.isSurfaceEmbedding ()
  have h0 : ∀ y : Cylinder, (c.map () y).2 = 0 → y.2 = 0 := fun y hy => by
    have h1 : c.map () y = c.map () ((c.map () y).1, 0) := by
      rw [h]
      exact Prod.ext rfl hy
    exact congrArg Prod.snd (hc.injective h1)
  have hneg : ∀ y : Cylinder, y.2 < 0 → (c.map () y).2 < 0 := fun y hy => by
    obtain ⟨x, hx, hx'⟩ := exists_height_neg hc h
    by_contra hge
    obtain ⟨w, hw, hw'⟩ := isPreconnected_lower.intermediate_value hx hy
      (continuous_snd.comp hc.continuous).continuousOn ⟨hx'.le, not_lt.1 hge⟩
    exact (show w.2 < 0 from hw).ne (h0 w hw')
  have hU : ⋃ a, c.map a '' {x | x.2 ≤ 0} = c.map () '' {x | x.2 ≤ 0} := iSup_unique _
  have hsub : {x : Cylinder | x.2 < 0} ⊆ {x | x.2 ≤ 0} := fun y hy => le_of_lt (a := y.2) hy
  have himage : {x : Cylinder | x.2 < 0} ⊆ c.map () '' {x | x.2 < 0} := by
    refine isPreconnected_lower.subset_of_closure_inter_subset
      (hc.isOpenMap _ (isOpen_lt continuous_snd continuous_const)) ?_ ?_
    · have hx : ((0, -1) : Cylinder).2 < 0 := neg_one_lt_zero
      exact ⟨c.map () (0, -1), hneg _ hx, mem_image_of_mem _ hx⟩
    · rintro x ⟨hx, hx₀⟩
      obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono hsub) (hU ▸ c.isClosed) hx
      refine mem_image_of_mem _ (show y.2 < 0 from lt_of_le_of_ne hy fun h1 => ?_)
      have h2 : y = (y.1, 0) := Prod.ext rfl h1
      rw [h2, h] at hx₀
      exact lt_irrefl (0 : ℝ) hx₀
  refine (congrArg _ (hU.trans (subset_antisymm (image_subset_iff.2 fun y hy => ?_)
    fun x hx => ?_))).trans (?_ : {x : Cylinder | x.2 ≤ 0}ᶜ = _)
  · rcases (show y.2 ≤ 0 from hy).lt_or_eq with hy | hy
    · exact le_of_lt (a := (c.map () y).2) (hneg y hy)
    · have h2 : y = (y.1, 0) := Prod.ext rfl hy
      rw [mem_preimage, h2, h]
      exact le_refl (0 : ℝ)
  · rcases (show x.2 ≤ 0 from hx).lt_or_eq with hx | hx
    · exact image_mono hsub (himage hx)
    · exact ⟨(x.1, 0), le_refl (0 : ℝ), (h _).trans (Prod.ext rfl hx.symm)⟩
  · ext x
    exact not_le (a := x.2)

end Examples

section General

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} (c : Collars σ A)

/-- **The boundary of the surface consists of the boundary circles.** -/
theorem frontier_interior : frontier c.interior = ⋃ a, c.map a '' {x | x.2 = 0} := by
  rw [Collars.interior, frontier_compl, c.isClosed.frontier_eq]
  refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun a => image_subset_iff.2 fun y hy => ?_)
  · obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.1 hx.1
    have hy : y.2 ≤ 0 := hy
    refine mem_iUnion.2 ⟨a, mem_image_of_mem _
      (show y.2 = 0 from le_antisymm hy (not_lt.1 fun h => hx.2 ?_))⟩
    refine mem_interior.2 ⟨c.map a '' {x | x.2 < 0}, ?_, (c.isSurfaceEmbedding a).isOpenMap _
      (isOpen_lt continuous_snd continuous_const), mem_image_of_mem _ h⟩
    exact (image_mono fun z hz => le_of_lt (a := z.2) hz).trans
      (subset_iUnion (fun a => c.map a '' {x | x.2 ≤ 0}) a)
  · refine ⟨mem_iUnion.2 ⟨a, mem_image_of_mem _ (le_of_eq (a := y.2) hy)⟩, fun h => ?_⟩
    have h1 : y ∈ interior (Prod.snd ⁻¹' Iic 0) := by
      refine mem_interior.2 ⟨c.map a ⁻¹' _, fun z hz => ?_,
        isOpen_interior.preimage (c.isSurfaceEmbedding a).continuous, h⟩
      exact not_lt.1 fun h => (c.map_mem_interior a z).2 h (interior_subset hz)
    have h2 := isOpenMap_snd.interior_preimage_subset_preimage_interior h1
    rw [interior_Iic] at h2
    exact (show y.2 < 0 from h2).ne hy

/-- **The boundary is parametrised**: each of its points is on one circle and has one parameter. -/
theorem existsUnique_parameter {x : S} (hx : x ∈ frontier c.interior) :
    ∃! p : A × AddCircle (1 : ℝ), c.map p.1 (p.2, 0) = x := by
  rw [frontier_interior] at hx
  obtain ⟨a, ⟨y, r⟩, hr, rfl⟩ := mem_iUnion.1 hx
  obtain rfl : r = 0 := hr
  refine ⟨(a, y), rfl, fun ⟨b, z⟩ h => ?_⟩
  obtain rfl : b = a := by_contra fun hba =>
    disjoint_left.1 (c.disjoint hba) (mem_range_self (z, 0)) (h ▸ mem_range_self (y, 0))
  exact Prod.ext rfl (congrArg Prod.fst ((c.isSurfaceEmbedding b).injective h))

end General

end Published5.StringNet.CollarsSanity
