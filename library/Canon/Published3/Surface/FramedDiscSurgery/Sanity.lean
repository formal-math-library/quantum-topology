import Canon.Lemmas.Knot.AlexanderOne.CompressModel
import Canon.Published3.Surface.DiscSurgery
import Canon.Published3.Surface.FramedDiscSurgery
import Canon.TopManifold.Submanifold
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Tests for surgery on a surface along discs

Surgery on an annulus along the disc that fills it gives two discs, and surgery on a round sphere
along the disc of its equator gives two spheres, so a connected surface can become disconnected.
Surgery changes a surface in the neighbourhoods of the discs only, and a surface that is properly
embedded stays so. A disc that lies in the surface is not a framed disc for it. For a surface in a
3-manifold, surgery along a disc is surgery in the product of the 3-manifold with a line.
-/

namespace Published3.FramedDiscSurgerySanity

open Set
open Published3.Surface

section General

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  {e : ι → OpenPartialHomeomorph DiscCoordinates M} {F : Set M}

/-- Property. The neighbourhoods of framed discs are the tubes of `TopManifold.Compression`. -/
theorem isFramedDisc_iff (f : OpenPartialHomeomorph DiscCoordinates M) (F : Set M) :
    IsFramedDisc f F ↔ TopManifold.Compression.IsTube f F := by
  have hs : {p : DiscCoordinates | ‖p.1‖ < 2} = TopManifold.Compression.tubeDomain := by
    ext p
    exact TopManifold.Compression.mem_tubeDomain_iff.symm
  exact ⟨fun h => ⟨h.source_eq.trans hs, fun p hp => h.mem_iff p.1 p.2.1 p.2.2 (hs.superset hp)⟩,
    fun h => ⟨h.source_eq.trans hs.symm, fun z s t hz => h.mem_iff (z, s, t) (hs.subset hz)⟩⟩

/-- Property. Surgery on a surface is its compression in `TopManifold.Compression`. -/
theorem surgery_eq (e : ι → OpenPartialHomeomorph DiscCoordinates M) (F : Set M) :
    surgery e F = TopManifold.Compression.compressed e F := by
  have h1 : {p : DiscCoordinates | ‖p.1‖ = 1 ∧ |p.2.1| < 1 ∧ p.2.2 = 0} =
      TopManifold.Compression.modelBand := by
    ext p
    simp [TopManifold.Compression.modelBand, abs_lt]
  have h2 : {p : DiscCoordinates | ‖p.1‖ ≤ 1 ∧ |p.2.1| = 1 ∧ p.2.2 = 0} =
      TopManifold.Compression.modelCaps := by
    ext p
    simp [TopManifold.Compression.modelCaps, abs_eq]
  rw [surgery, h1, h2, TopManifold.Compression.compressed]

/-- Property. Surgery changes the surface in the neighbourhoods of the discs only. -/
theorem mem_surgery_iff_of_notMem (he : ∀ i, IsFramedDisc (e i) F) {x : M}
    (hx : ∀ i, x ∉ (e i).target) : x ∈ surgery e F ↔ x ∈ F := by
  have key : ∀ {i p}, ‖p.1‖ ≤ 1 → e i p = x → False := fun {i p} hp h =>
    hx i (h ▸ (e i).map_source ((he i).source_eq ▸ lt_of_le_of_lt hp one_lt_two))
  constructor
  · rintro (h | h)
    · exact h.1
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      exact (key hp.1 rfl).elim
  · intro h
    refine Or.inl ⟨h, fun h' => ?_⟩
    obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 h'
    exact key hp.1.le hpx

/-- Property. A properly embedded surface in a 4-manifold is properly embedded after surgery along
finitely many disjoint framed discs. -/
theorem isProperSubmanifold_surgery [T2Space M] [Finite ι] (he : ∀ i, IsFramedDisc (e i) F)
    (hd : Pairwise fun i j => Disjoint (e i).target (e j).target)
    (hF : TopManifold.IsProperSubmanifold 4 2 F) :
    TopManifold.IsProperSubmanifold 4 2 (surgery e F) :=
  surgery_eq e F ▸
    TopManifold.Compression.isProperSubmanifold_compressed
      (fun i => (isFramedDisc_iff _ _).1 (he i)) hd hF

/-- Non-example. The interior of a framed disc does not meet the surface. -/
theorem notMem_of_isFramedDisc {f : OpenPartialHomeomorph DiscCoordinates M} (h : IsFramedDisc f F)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ < 1) : f (z, 0, 0) ∉ F :=
  fun hf => hz.ne ((h.mem_iff z 0 0 (hz.trans one_lt_two)).1 hf).1

end General

section ThreeManifold

variable {M : Type*} [TopologicalSpace M] {S D S' : Set M}

/-- Property. Surgery of a surface in a 3-manifold along a disc is the case of the product of the
3-manifold with a line. -/
theorem exists_isFramedDisc_of_isSurgeryAlongDisc (h : IsSurgeryAlongDisc S D S') :
    ∃ e : OpenPartialHomeomorph DiscCoordinates (M × ℝ), IsFramedDisc e (S ×ˢ {0}) ∧
      e '' {p | ‖p.1‖ ≤ 1 ∧ p.2 = 0} = D ×ˢ {0} ∧
      surgery (fun _ : Unit => e) (S ×ˢ {0}) = S' ×ˢ {0} := by
  obtain ⟨e, he, hS, rfl, rfl⟩ := h
  have hj : Topology.IsOpenEmbedding fun p : DiscCoordinates => (e (p.1, p.2.1), p.2.2) :=
    (he.prodMap .id).comp (Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding
  have key : ∀ P : EuclideanSpace ℝ (Fin 2) × ℝ → Prop,
      (fun p : DiscCoordinates => (e (p.1, p.2.1), p.2.2)) '' {p | P (p.1, p.2.1) ∧ p.2.2 = 0} =
        (e '' {q | P q}) ×ˢ {0} := fun P => by
    ext ⟨x, t⟩
    simp only [mem_image, mem_prod, mem_singleton_iff, mem_ofPred_eq, Prod.ext_iff, Prod.exists]
    constructor
    · rintro ⟨z, s, t', ⟨h, rfl⟩, h', rfl⟩
      exact ⟨⟨z, s, h, h'⟩, rfl⟩
    · rintro ⟨⟨z, s, h, h'⟩, rfl⟩
      exact ⟨z, s, 0, ⟨h, rfl⟩, h', rfl⟩
  refine ⟨(hj.toOpenPartialHomeomorph _).restrOpen {p | ‖p.1‖ < 2}
    (isOpen_lt (by fun_prop) continuous_const), ⟨by simp, fun z s t _ => ?_⟩, ?_, ?_⟩
  · simp [hS]
  · simpa [Prod.ext_iff, and_assoc] using key fun q => ‖q.1‖ ≤ 1 ∧ q.2 = 0
  · have h1 := key fun q => ‖q.1‖ = 1 ∧ |q.2| < 1
    have h2 := key fun q => ‖q.1‖ ≤ 1 ∧ |q.2| = 1
    simp only [and_assoc] at h1 h2
    simp only [surgery, iUnion_const]
    refine (congrArg₂ (fun A B => S ×ˢ {0} \ A ∪ B) h1 h2).trans ?_
    ext ⟨x, t⟩
    have h3 : x ∈ S → (x ∈ e '' {q | ‖q.1‖ = 1 ∧ |q.2| < 1} ↔ x ∈ e '' {q | |q.2| < 1}) := by
      refine fun hx => ⟨fun ⟨q, h, h'⟩ => ⟨q, h.2, h'⟩, fun ⟨q, h, h'⟩ => ⟨q, ⟨?_, h⟩, h'⟩⟩
      rwa [← hS, h']
    simp only [mem_union, mem_sdiff, mem_prod, mem_singleton_iff]
    tauto

end ThreeManifold

section Annulus

/-- Example. The disc `‖z‖ ≤ 1` is a framed disc for the standard annulus `‖z‖ = 1` in 4-space. -/
theorem isFramedDisc_annulus (h : IsOpen {p : DiscCoordinates | ‖p.1‖ < 2}) :
    IsFramedDisc (.ofSet _ h) {p : DiscCoordinates | ‖p.1‖ = 1 ∧ p.2.2 = 0} :=
  ⟨rfl, fun _ _ _ _ => Iff.rfl⟩

/-- Example. Surgery on the standard annulus gives two discs. -/
theorem surgery_annulus (h : IsOpen {p : DiscCoordinates | ‖p.1‖ < 2}) :
    surgery (fun _ : Unit => .ofSet _ h) {p : DiscCoordinates | ‖p.1‖ = 1 ∧ p.2.2 = 0} =
      {p | (‖p.1‖ = 1 ∧ 1 ≤ p.2.1 ∨ ‖p.1‖ ≤ 1 ∧ p.2.1 = 1) ∧ p.2.2 = 0} ∪
        {p | (‖p.1‖ = 1 ∧ p.2.1 ≤ -1 ∨ ‖p.1‖ ≤ 1 ∧ p.2.1 = -1) ∧ p.2.2 = 0} := by
  ext p
  have h1 : |p.2.1| < 1 ↔ ¬(1 ≤ p.2.1 ∨ p.2.1 ≤ -1) := by
    rw [abs_lt, not_or, not_le, not_le, and_comm]
  have h2 : |p.2.1| = 1 ↔ p.2.1 = 1 ∨ p.2.1 = -1 := abs_eq zero_le_one
  simp only [surgery, iUnion_const, OpenPartialHomeomorph.ofSet_apply, image_id, mem_union,
    mem_sdiff, mem_ofPred_eq, h1, h2]
  tauto

end Annulus

section Sphere

/-- The height `u = s / √(1 + s²)` satisfies `√(1 - u²) = 1 / √(1 + s²)`. -/
private theorem sqrt_one_sub (s : ℝ) :
    √(1 - ((√(1 + s ^ 2))⁻¹ * s) ^ 2) = (√(1 + s ^ 2))⁻¹ := by
  have h : 0 < 1 + s ^ 2 := by positivity
  have h1 : 1 - ((√(1 + s ^ 2))⁻¹ * s) ^ 2 = ((√(1 + s ^ 2))⁻¹) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  rw [h1, Real.sqrt_sq (by positivity)]

/-- The number `s = u / √(1 - u²)` satisfies `√(1 + s²) = 1 / √(1 - u²)`. -/
private theorem sqrt_one_add {u : ℝ} (hu : 0 < 1 - u ^ 2) :
    √(1 + ((√(1 - u ^ 2))⁻¹ * u) ^ 2) = (√(1 - u ^ 2))⁻¹ := by
  have h1 : 1 + ((√(1 - u ^ 2))⁻¹ * u) ^ 2 = ((√(1 - u ^ 2))⁻¹) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hu.le]
    field_simp
    ring
  rw [h1, Real.sqrt_sq (by positivity)]

/-- The coordinates `(z, s, t)` around the disc of the equator of the unit sphere of 3-space, with
the points of constant `s` at the height `s / √(1 + s²)`. -/
private noncomputable def sphereDisc : OpenPartialHomeomorph DiscCoordinates DiscCoordinates where
  toFun p := ((√(1 + p.2.1 ^ 2))⁻¹ • p.1, (√(1 + p.2.1 ^ 2))⁻¹ * p.2.1, p.2.2)
  invFun p := ((√(1 - p.2.1 ^ 2))⁻¹ • p.1, (√(1 - p.2.1 ^ 2))⁻¹ * p.2.1, p.2.2)
  source := {p | ‖p.1‖ < 2}
  target := {p | 0 < 1 - p.2.1 ^ 2 ∧ ‖p.1‖ < 2 * √(1 - p.2.1 ^ 2)}
  map_source' p hp := by
    have h : 0 < (√(1 + p.2.1 ^ 2))⁻¹ := by positivity
    constructor
    · refine Real.sqrt_pos.1 ?_
      rwa [sqrt_one_sub]
    · change ‖(√(1 + p.2.1 ^ 2))⁻¹ • p.1‖ < 2 * √(1 - ((√(1 + p.2.1 ^ 2))⁻¹ * p.2.1) ^ 2)
      rw [sqrt_one_sub, norm_smul, Real.norm_of_nonneg h.le, mul_comm]
      exact mul_lt_mul_of_pos_right hp h
  map_target' p hp := by
    have h : 0 < √(1 - p.2.1 ^ 2) := Real.sqrt_pos.2 hp.1
    change ‖(√(1 - p.2.1 ^ 2))⁻¹ • p.1‖ < 2
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_lt_iff₀ h, mul_comm]
    exact hp.2
  left_inv' p _ := by
    have h : (√(1 + p.2.1 ^ 2))⁻¹ ≠ 0 := by positivity
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (√(1 - ((√(1 + p.2.1 ^ 2))⁻¹ * p.2.1) ^ 2))⁻¹ • (√(1 + p.2.1 ^ 2))⁻¹ • p.1 = p.1
      rw [sqrt_one_sub, inv_smul_smul₀ h]
    · change (√(1 - ((√(1 + p.2.1 ^ 2))⁻¹ * p.2.1) ^ 2))⁻¹ * ((√(1 + p.2.1 ^ 2))⁻¹ * p.2.1) = p.2.1
      rw [sqrt_one_sub, inv_mul_cancel_left₀ h]
  right_inv' p hp := by
    have h : (√(1 - p.2.1 ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hp.1).ne'
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (√(1 + ((√(1 - p.2.1 ^ 2))⁻¹ * p.2.1) ^ 2))⁻¹ • (√(1 - p.2.1 ^ 2))⁻¹ • p.1 = p.1
      rw [sqrt_one_add hp.1, inv_smul_smul₀ h]
    · change (√(1 + ((√(1 - p.2.1 ^ 2))⁻¹ * p.2.1) ^ 2))⁻¹ * ((√(1 - p.2.1 ^ 2))⁻¹ * p.2.1) = p.2.1
      rw [sqrt_one_add hp.1, inv_mul_cancel_left₀ h]
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target :=
    IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
  continuousOn_toFun := by
    have h : ∀ p : DiscCoordinates, √(1 + p.2.1 ^ 2) ≠ 0 := fun p => by positivity
    exact Continuous.continuousOn (by fun_prop (disch := exact h _))
  continuousOn_invFun := by
    have h : ContinuousOn (fun p : DiscCoordinates => (√(1 - p.2.1 ^ 2))⁻¹)
        {p | 0 < 1 - p.2.1 ^ 2 ∧ ‖p.1‖ < 2 * √(1 - p.2.1 ^ 2)} :=
      ContinuousOn.inv₀ (by fun_prop) fun p hp => (Real.sqrt_pos.2 hp.1).ne'
    exact (h.smul continuousOn_fst).prodMk ((h.mul (by fun_prop)).prodMk (by fun_prop))

/-- The image of the band, as a part of the sphere. -/
private theorem mem_image_band (q : DiscCoordinates) :
    q ∈ sphereDisc '' {p | ‖p.1‖ = 1 ∧ |p.2.1| < 1 ∧ p.2.2 = 0} ↔
      ‖q.1‖ ^ 2 + q.2.1 ^ 2 = 1 ∧ q.2.1 ^ 2 < 1 / 2 ∧ q.2.2 = 0 := by
  rw [sphereDisc.image_eq_target_inter_inv_preimage fun p hp => hp.1.trans_lt one_lt_two]
  change (0 < 1 - q.2.1 ^ 2 ∧ ‖q.1‖ < 2 * √(1 - q.2.1 ^ 2)) ∧ ‖(√(1 - q.2.1 ^ 2))⁻¹ • q.1‖ = 1 ∧
    |(√(1 - q.2.1 ^ 2))⁻¹ * q.2.1| < 1 ∧ q.2.2 = 0 ↔ _
  have key : 0 < 1 - q.2.1 ^ 2 → (‖(√(1 - q.2.1 ^ 2))⁻¹ • q.1‖ = 1 ↔ ‖q.1‖ ^ 2 + q.2.1 ^ 2 = 1) ∧
      (|(√(1 - q.2.1 ^ 2))⁻¹ * q.2.1| < 1 ↔ q.2.1 ^ 2 < 1 / 2) := fun h => by
    have h1 := Real.sqrt_pos.2 h
    have h2 := Real.sq_sqrt h.le
    constructor
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_eq_one₀ h1.ne',
        ← sq_eq_sq₀ h1.le (norm_nonneg _), h2]
      constructor <;> intro h3 <;> linarith
    · rw [← sq_lt_one_iff_abs_lt_one, mul_pow, inv_pow, h2, inv_mul_lt_iff₀ h]
      constructor <;> intro h3 <;> linarith
  constructor
  · rintro ⟨⟨h, -⟩, h1, h2, h3⟩
    exact ⟨(key h).1.1 h1, (key h).2.1 h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h : 0 < 1 - q.2.1 ^ 2 := by linarith
    refine ⟨⟨h, ?_⟩, (key h).1.2 h1, (key h).2.2 h2, h3⟩
    have h4 : ‖q.1‖ = √(1 - q.2.1 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg q.1)]
      congr 1
      linarith
    have := Real.sqrt_pos.2 h
    linarith

/-- The image of the two copies of the disc. -/
private theorem mem_image_caps (q : DiscCoordinates) :
    q ∈ sphereDisc '' {p | ‖p.1‖ ≤ 1 ∧ |p.2.1| = 1 ∧ p.2.2 = 0} ↔
      ‖q.1‖ ^ 2 ≤ 1 / 2 ∧ q.2.1 ^ 2 = 1 / 2 ∧ q.2.2 = 0 := by
  rw [sphereDisc.image_eq_target_inter_inv_preimage fun p hp => hp.1.trans_lt one_lt_two]
  change (0 < 1 - q.2.1 ^ 2 ∧ ‖q.1‖ < 2 * √(1 - q.2.1 ^ 2)) ∧ ‖(√(1 - q.2.1 ^ 2))⁻¹ • q.1‖ ≤ 1 ∧
    |(√(1 - q.2.1 ^ 2))⁻¹ * q.2.1| = 1 ∧ q.2.2 = 0 ↔ _
  have key : 0 < 1 - q.2.1 ^ 2 → (‖(√(1 - q.2.1 ^ 2))⁻¹ • q.1‖ ≤ 1 ↔ ‖q.1‖ ^ 2 + q.2.1 ^ 2 ≤ 1) ∧
      (|(√(1 - q.2.1 ^ 2))⁻¹ * q.2.1| = 1 ↔ q.2.1 ^ 2 = 1 / 2) := fun h => by
    have h1 := Real.sqrt_pos.2 h
    have h2 := Real.sq_sqrt h.le
    constructor
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_le_iff₀ h1, mul_one,
        ← sq_le_sq₀ (norm_nonneg _) h1.le, h2]
      constructor <;> intro h3 <;> linarith
    · rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs, mul_pow, inv_pow, h2,
        inv_mul_eq_one₀ h.ne']
      constructor <;> intro h3 <;> linarith
  constructor
  · rintro ⟨⟨h, -⟩, h1, h2, h3⟩
    have h4 := (key h).2.1 h2
    exact ⟨by linarith [(key h).1.1 h1], h4, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h : 0 < 1 - q.2.1 ^ 2 := by linarith
    refine ⟨⟨h, ?_⟩, (key h).1.2 (by linarith), (key h).2.2 h2, h3⟩
    have h4 : ‖q.1‖ ≤ √(1 - q.2.1 ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have := Real.sqrt_pos.2 h
    linarith

/-- Example. Surgery on the unit sphere along a framed disc that fills its equator gives two
spheres, one on each side of the disc. Each consists of a cap of the sphere and a flat disc. -/
theorem exists_surgery_sphere :
    ∃ e : OpenPartialHomeomorph DiscCoordinates DiscCoordinates,
      IsFramedDisc e {p | ‖p.1‖ ^ 2 + p.2.1 ^ 2 = 1 ∧ p.2.2 = 0} ∧ (∀ z, e (z, 0, 0) = (z, 0, 0)) ∧
      ∃ a : ℝ, 0 < a ∧
        surgery (fun _ : Unit => e) {p | ‖p.1‖ ^ 2 + p.2.1 ^ 2 = 1 ∧ p.2.2 = 0} =
          {p | (‖p.1‖ ^ 2 + p.2.1 ^ 2 = 1 ∧ a ≤ p.2.1 ∨ ‖p.1‖ ^ 2 + a ^ 2 ≤ 1 ∧ p.2.1 = a) ∧
            p.2.2 = 0} ∪
          {p | (‖p.1‖ ^ 2 + p.2.1 ^ 2 = 1 ∧ p.2.1 ≤ -a ∨ ‖p.1‖ ^ 2 + a ^ 2 ≤ 1 ∧ p.2.1 = -a) ∧
            p.2.2 = 0} := by
  refine ⟨sphereDisc, ⟨rfl, fun z s t _ => ?_⟩, fun z => ?_, √(1 / 2), by positivity, ?_⟩
  · change ‖(√(1 + s ^ 2))⁻¹ • z‖ ^ 2 + ((√(1 + s ^ 2))⁻¹ * s) ^ 2 = 1 ∧ t = 0 ↔ _
    have h : 0 < 1 + s ^ 2 := by positivity
    refine and_congr_left fun _ => ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, ← mul_add,
      inv_pow, Real.sq_sqrt h.le, inv_mul_eq_one₀ h.ne',
      ← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
    constructor <;> intro h3 <;> linarith
  · change ((√(1 + 0 ^ 2))⁻¹ • z, (√(1 + 0 ^ 2))⁻¹ * 0, 0) = (z, 0, 0)
    simp
  · have ha : (√(1 / 2) : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have ha0 : (0 : ℝ) < √(1 / 2) := by positivity
    ext q
    rw [surgery, iUnion_const, iUnion_const, mem_union, mem_sdiff, mem_image_band, mem_image_caps]
    have h1 : q.2.1 ^ 2 < 1 / 2 ↔ ¬(√(1 / 2) ≤ q.2.1 ∨ q.2.1 ≤ -√(1 / 2)) := by
      rw [not_or, not_le, not_le, and_comm, ← abs_lt, ← abs_of_pos ha0, ← sq_lt_sq, ha]
    have h2 : q.2.1 ^ 2 = 1 / 2 ↔ q.2.1 = √(1 / 2) ∨ q.2.1 = -√(1 / 2) := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ha]
    have h3 : ‖q.1‖ ^ 2 ≤ 1 / 2 ↔ ‖q.1‖ ^ 2 + √(1 / 2) ^ 2 ≤ 1 := by
      rw [ha]
      constructor <;> intro h <;> linarith
    rw [h1, h2, h3]
    simp only [mem_union, mem_ofPred_eq]
    tauto

end Sphere

end Published3.FramedDiscSurgerySanity
