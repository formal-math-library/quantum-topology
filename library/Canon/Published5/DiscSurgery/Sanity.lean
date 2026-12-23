/-
Tests and examples for surgery along a disc.
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.HoledTorus
import Canon.Models.InvarianceOfDomain.Dimension
import Canon.Models.Published5.SurgeryUnique
import Canon.Published5.CompressingDisc
import Canon.Published5.DiscSurgery

/-!
# Tests: surgery along a disc

* The disc is embedded and meets the surface exactly in its boundary circle; it is a compressing
  disc if the circle bounds no disc in the surface.
* Surgery takes out an open annulus and puts in two open discs.  It turns properly embedded surfaces
  into properly embedded surfaces, and the result is unique up to homeomorphisms of the space.
* Surgery along a meridian disc turns a torus into a sphere, and surgery on a sphere gives two
  spheres.
* There is no surgery in a space of dimension four, and none along a disc that crosses the surface.
  Two nested spheres do not come from a sphere by surgery.
-/

namespace Published5.DiscSurgerySanity

open Set Metric Topology TopManifold

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S D S' : Set M}

/-! ### The disc -/

/-- Link. The disc is embedded and meets the surface exactly in its boundary circle. -/
theorem exists_isEmbedding (h : IsDiscSurgery S D S') :
    ∃ d : closedBall (0 : ℂ) 1 → M, IsEmbedding d ∧ range d = D ∧
      d ⁻¹' S = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  obtain ⟨e, he, -⟩ := h
  refine ⟨fun z => e (z, 0), he.1.isEmbedding.comp ((isEmbedding_prodMkLeft 0).comp .subtypeVal),
    ?_, ext fun z => he.mem_iff _⟩
  rw [← he.2.1]
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨mem_closedBall_zero_iff.1 z.2, rfl⟩, rfl⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, rfl⟩

/-- Link. If surgery along a disc is possible, then it is a compressing disc exactly when its
boundary circle does not bound a disc in the surface. -/
theorem isCompressingDisc_iff (h : IsDiscSurgery S D S') :
    IsCompressingDisc S D ↔ ¬ Surface.BoundsDisk (X := S) (Subtype.val ⁻¹' D) := by
  obtain ⟨d, h1, h2, h3⟩ := exists_isEmbedding h
  exact ⟨fun ⟨_, _, _, _, hb⟩ => hb, fun hb => ⟨d, h1, h2, h3, hb⟩⟩

/-- The new surface does not meet the disc. -/
theorem disjoint (h : IsDiscSurgery S D S') : Disjoint D S' := by
  obtain ⟨e, he, rfl⟩ := h
  rw [Set.disjoint_left, ← he.2.1]
  rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ hp'
  rcases (mem_surgered_iff he p).1 hp' with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hp, abs_zero] at h <;> linarith

/-! ### The new surface -/

theorem sdiff_surgered {e : ℂ × ℝ → M} (he : IsDiscChart S D e) :
    S \ surgered S e = e '' (sphere 0 1 ×ˢ Ioo (-1) 1) := by
  ext w
  constructor
  · rintro ⟨hw, hw'⟩
    by_contra hwe
    refine hw' (Or.inl ⟨hw, ?_⟩)
    rintro ⟨p, hp, rfl⟩
    exact hwe ⟨p, ⟨mem_sphere_zero_iff_norm.2 ((he.mem_iff p).1 hw), abs_lt.1 hp⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
    refine ⟨(he.mem_iff p).2 (mem_sphere_zero_iff_norm.1 hp), fun h => ?_⟩
    have := abs_lt.2 hp'
    rcases (mem_surgered_iff he p).1 h with h | h <;> linarith [h.2]

theorem surgered_sdiff {e : ℂ × ℝ → M} (he : IsDiscChart S D e) :
    surgered S e \ S = e '' (ball 0 1 ×ˢ {-1, 1}) := by
  ext w
  constructor
  · rintro ⟨hw | ⟨p, ⟨hp, hp'⟩, rfl⟩, hw'⟩
    · exact (hw' hw.1).elim
    · refine ⟨p, ⟨mem_ball_zero_iff.2 (hp.lt_of_ne fun h => hw' ((he.mem_iff p).2 h)), ?_⟩, rfl⟩
      exact (eq_or_eq_neg_of_abs_eq hp').symm
  · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
    have hp := mem_ball_zero_iff.1 hp
    refine ⟨Or.inr ⟨p, ⟨hp.le, ?_⟩, rfl⟩, fun h => hp.ne ((he.mem_iff p).1 h)⟩
    rcases hp' with h | h <;> rw [h] <;> simp

/-- Surgery takes an open annulus out of the surface and puts in two open discs. -/
theorem nonempty_homeomorph (h : IsDiscSurgery S D S') :
    Nonempty (↥(S \ S') ≃ₜ sphere (0 : ℂ) 1 × Ioo (-1 : ℝ) 1) ∧
      Nonempty (↥(S' \ S) ≃ₜ ball (0 : ℂ) 1 × ({-1, 1} : Set ℝ)) := by
  obtain ⟨e, he, rfl⟩ := h
  change Nonempty (↥(S \ surgered S e) ≃ₜ _) ∧ Nonempty (↥(surgered S e \ S) ≃ₜ _)
  rw [sdiff_surgered he, surgered_sdiff he]
  exact ⟨⟨(he.1.isEmbedding.homeomorphImage _).symm.trans (Homeomorph.Set.prod _ _)⟩,
    ⟨(he.1.isEmbedding.homeomorphImage _).symm.trans (Homeomorph.Set.prod _ _)⟩⟩

theorem closure_image [T2Space M] {e : ℂ × ℝ → M} (he : IsOpenEmbedding e) {A : Set (ℂ × ℝ)}
    (hA : IsCompact (closure A)) : closure (e '' A) = e '' closure A :=
  (closure_minimal (image_mono subset_closure) (hA.image he.continuous).isClosed).antisymm
    (image_closure_subset_closure_image he.continuous)

/-- The discs are put in along the two boundary circles of the annulus that is taken out. -/
theorem closure_inter [T2Space M] (h : IsDiscSurgery S D S') :
    closure (S' \ S) ∩ S = closure (S \ S') ∩ S' := by
  obtain ⟨e, he, rfl⟩ := h
  change closure (surgered S e \ S) ∩ S = closure (S \ surgered S e) ∩ surgered S e
  have h1 : closure (ball (0 : ℂ) 1 ×ˢ ({-1, 1} : Set ℝ)) = closedBall 0 1 ×ˢ {-1, 1} := by
    rw [closure_prod_eq, closure_ball _ one_ne_zero, (Set.toFinite _).isClosed.closure_eq]
  have h2 : closure (sphere (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1) = sphere 0 1 ×ˢ Icc (-1) 1 := by
    rw [closure_prod_eq, isClosed_sphere.closure_eq, closure_Ioo (by norm_num)]
  rw [sdiff_surgered he, surgered_sdiff he, closure_image he.1 (h1 ▸
    (isCompact_closedBall _ _).prod (Set.toFinite _).isCompact), closure_image he.1 (h2 ▸
    (isCompact_sphere _ _).prod isCompact_Icc), h1, h2]
  ext w
  constructor
  · rintro ⟨⟨p, ⟨-, hp⟩, rfl⟩, hw⟩
    have hp1 := (he.mem_iff p).1 hw
    have hp2 : |p.2| = 1 := by rcases hp with h | h <;> rw [h] <;> simp
    exact ⟨⟨p, ⟨mem_sphere_zero_iff_norm.2 hp1, abs_le.1 hp2.le⟩, rfl⟩,
      (mem_surgered_iff he p).2 (Or.inr ⟨hp1.le, hp2⟩)⟩
  · rintro ⟨⟨p, ⟨hp, hp'⟩, rfl⟩, hw⟩
    have hp1 := mem_sphere_zero_iff_norm.1 hp
    have hp2 : |p.2| = 1 := ((mem_surgered_iff he p).1 hw).elim
      (fun h => (abs_le.2 hp').antisymm h.2) And.right
    exact ⟨⟨p, ⟨mem_closedBall_zero_iff.2 hp1.le, (eq_or_eq_neg_of_abs_eq hp2).symm⟩, rfl⟩,
      (he.mem_iff p).2 hp1⟩

/-- The two new discs are parallel to the old one: they and the band that is taken out bound a
compact set that contains it. -/
theorem exists_isCompact [T2Space M] (h : IsDiscSurgery S D S') :
    ∃ B : Set M, IsCompact B ∧ D ⊆ B ∧ frontier B ⊆ closure (S \ S') ∪ closure (S' \ S) := by
  obtain ⟨e, he, rfl⟩ := h
  have hA : IsCompact (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hB := hA.image he.1.continuous
  refine ⟨_, hB, ?_, ?_⟩
  · rw [← he.2.1]
    rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    exact ⟨p, ⟨mem_closedBall_zero_iff.2 hp, by simp [hp']⟩, rfl⟩
  · change _ ⊆ closure (S \ surgered S e) ∪ closure (surgered S e \ S)
    rw [sdiff_surgered he, surgered_sdiff he, hB.isClosed.frontier_eq]
    rintro _ ⟨⟨p, hp, rfl⟩, hp'⟩
    have hpf : p ∈ frontier (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      ⟨subset_closure hp, fun hi => hp' (he.1.isOpenMap.image_interior_subset _ ⟨p, hi, rfl⟩)⟩
    rcases (mem_frontier_iff (by norm_num) p).1 hpf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl (image_closure_subset_closure_image he.1.continuous ⟨p, ?_, rfl⟩)
      rw [closure_prod_eq, isClosed_sphere.closure_eq, closure_Ioo (by norm_num)]
      exact ⟨mem_sphere_zero_iff_norm.2 h1, h2⟩
    · refine Or.inr (image_closure_subset_closure_image he.1.continuous ⟨p, ?_, rfl⟩)
      rw [closure_prod_eq, closure_ball _ one_ne_zero, (Set.toFinite _).isClosed.closure_eq]
      exact ⟨mem_closedBall_zero_iff.2 h1, h2⟩

/-- Surgery turns closed sets into closed sets. -/
theorem isClosed [T2Space M] (hS : IsClosed S) (h : IsDiscSurgery S D S') : IsClosed S' :=
  isClosed_surgery hS h

/-- Surgery turns a properly embedded surface into a properly embedded surface. -/
theorem isProperSubmanifold [T2Space M] (hS : IsProperSubmanifold 3 2 S)
    (h : IsDiscSurgery S D S') : IsProperSubmanifold 3 2 S' :=
  isProperSubmanifold_surgery hS h

/-- The choice of the coordinates near the disc does not matter: a homeomorphism of the whole space,
which carries the old surface and the disc to themselves, carries one result of surgery to the
other. -/
theorem exists_homeomorph [T2Space M] {S₁ S₂ : Set M} (h₁ : IsDiscSurgery S D S₁)
    (h₂ : IsDiscSurgery S D S₂) : ∃ H : M ≃ₜ M, H '' S = S ∧ H '' D = D ∧ H '' S₁ = S₂ :=
  exists_homeomorph_of_isDiscSurgery h₁ h₂

/-- Surgery is compatible with open embeddings into larger spaces. -/
theorem image {i : M → N} (hi : IsOpenEmbedding i) (h : IsDiscSurgery S D S') :
    IsDiscSurgery (i '' S) (i '' D) (i '' S') := by
  obtain ⟨e, he, rfl⟩ := h
  refine ⟨i ∘ e, ⟨hi.comp he.1, ?_, ?_⟩, ?_⟩
  · rw [← he.2.1, image_comp]
  · rw [preimage_comp, hi.injective.preimage_image, he.2.2]
  · rw [image_union, image_sdiff hi.injective, image_comp, image_comp]

/-! ### Examples -/

/-- The boundary of a solid cylinder is a sphere. -/
theorem isOfType_frontier {a b : ℝ} (hab : a < b) :
    Surface.IsOfType (frontier (closedBall (0 : ℂ) 1 ×ˢ Icc a b)) 0 0 0 := by
  obtain ⟨g, hg⟩ := exists_homeomorph_frontier hab
  exact isOfType_sphere.of_homeomorph ((g.image _).trans (Homeomorph.setCongr hg)).symm

theorem re_ofTan_pos_iff (t : ℝ) : 0 < (Circle.ofTan t : ℂ).re ↔ |t| < 1 := by
  rw [Circle.re_ofTan, div_pos_iff_of_pos_right (by positivity), sub_pos, sq_lt_one_iff_abs_lt_one]

theorem re_ofTan_eq_zero_iff (t : ℝ) : (Circle.ofTan t : ℂ).re = 0 ↔ |t| = 1 := by
  rw [Circle.re_ofTan, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero, eq_comm,
    ← sq_eq_sq₀ (abs_nonneg t) zero_le_one, sq_abs, one_pow]

/-- Example. Surgery on the torus `|z| = 1` of `ℂ × S¹` along the disc `|z| ≤ 1`, `w = 1`. -/
theorem isDiscSurgery_torus :
    IsDiscSurgery {p : ℂ × Circle | ‖p.1‖ = 1} {p | ‖p.1‖ ≤ 1 ∧ p.2 = 1}
      {p | ‖p.1‖ = 1 ∧ (p.2 : ℂ).re ≤ 0 ∨ ‖p.1‖ ≤ 1 ∧ (p.2 : ℂ).re = 0} := by
  have hc : ∀ w : Circle, 0 ≤ (w : ℂ).re → ∃ t, Circle.ofTan t = w := fun w hw =>
    ⟨_, Circle.ofTan_tanHalf (by linarith)⟩
  refine ⟨Prod.map id Circle.ofTan,
    ⟨IsOpenEmbedding.id.prodMap FurtherTheory.RhoInvariant.isOpenEmbedding_ofTan, ?_, rfl⟩, ?_⟩
  · have h0 : Circle.ofTan 0 = 1 := by
      apply Circle.ext
      apply Complex.ext <;> simp [Circle.re_ofTan, Circle.im_ofTan]
    ext ⟨z, w⟩
    constructor
    · rintro ⟨p, ⟨hp, hp0⟩, hpe⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
      exact ⟨hp, by rw [hp0, h0]⟩
    · rintro ⟨hz, hw⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, Prod.ext rfl (h0.trans hw.symm)⟩
  · ext ⟨z, w⟩
    constructor
    · rintro (⟨hz, hw⟩ | ⟨hz, hw⟩)
      · refine Or.inl ⟨hz, fun ⟨p, hp, hpe⟩ => ?_⟩
        obtain ⟨-, rfl⟩ := Prod.mk.inj hpe
        exact ((re_ofTan_pos_iff _).2 hp).not_ge hw
      · obtain ⟨t, rfl⟩ := hc w hw.ge
        exact Or.inr ⟨(z, t), ⟨hz, (re_ofTan_eq_zero_iff t).1 hw⟩, rfl⟩
    · rintro (⟨hz, hw⟩ | ⟨p, ⟨hp, hp'⟩, hpe⟩)
      · refine Or.inl ⟨hz, not_lt.1 fun hw0 => hw ?_⟩
        obtain ⟨t, rfl⟩ := hc w hw0.le
        exact ⟨(z, t), (re_ofTan_pos_iff t).1 hw0, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
        exact Or.inr ⟨hp, (re_ofTan_eq_zero_iff _).2 hp'⟩

/-- Example. Every surgery on a torus along a meridian disc gives a sphere. -/
theorem isOfType_of_torus {S' : Set (ℂ × Circle)}
    (h : IsDiscSurgery {p : ℂ × Circle | ‖p.1‖ = 1} {p | ‖p.1‖ ≤ 1 ∧ p.2 = 1} S') :
    Surface.IsOfType {p : ℂ × Circle | ‖p.1‖ = 1} 1 0 0 ∧ Surface.IsOfType S' 0 0 0 := by
  constructor
  · exact Surface.isOfType_torus.of_homeomorph
      { toFun := fun q => ⟨(q.1, q.2), Circle.norm_coe q.1⟩
        invFun := fun p => (⟨p.1.1, mem_sphere_zero_iff_norm.2 p.2⟩, p.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  obtain ⟨H, -, -, hH⟩ := exists_homeomorph h isDiscSurgery_torus
  let c : Circle := Circle.exp Real.pi
  have hc : c * c = 1 := by rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hcre : ∀ w : Circle, ((c * w : Circle) : ℂ).re = -(w : ℂ).re := fun w => by
    simp [c, Circle.coe_exp]
  have he := (IsOpenEmbedding.id (X := ℂ)).prodMap
    ((Homeomorph.mulLeft c).isOpenEmbedding.comp FurtherTheory.RhoInvariant.isOpenEmbedding_ofTan)
  have hle : ∀ t, ((c * Circle.ofTan t : Circle) : ℂ).re ≤ 0 ↔ |t| ≤ 1 := fun t => by
    rw [hcre, neg_nonpos, le_iff_lt_or_eq, re_ofTan_pos_iff, eq_comm, re_ofTan_eq_zero_iff,
      le_iff_lt_or_eq]
  have heq : ∀ t, ((c * Circle.ofTan t : Circle) : ℂ).re = 0 ↔ |t| = 1 := fun t => by
    rw [hcre, neg_eq_zero, re_ofTan_eq_zero_iff]
  have hex : ∀ w : Circle, (w : ℂ).re ≤ 0 → ∃ t, c * Circle.ofTan t = w := fun w hw =>
    ⟨_, by rw [Circle.ofTan_tanHalf (a := c * w) (by rw [hcre]; linarith), ← mul_assoc, hc,
      one_mul]⟩
  have hS : {p : ℂ × Circle | ‖p.1‖ = 1 ∧ (p.2 : ℂ).re ≤ 0 ∨ ‖p.1‖ ≤ 1 ∧ (p.2 : ℂ).re = 0} =
      Prod.map id (Homeomorph.mulLeft c ∘ Circle.ofTan) ''
        frontier (closedBall (0 : ℂ) 1 ×ˢ Icc (-1) 1) := by
    ext ⟨z, w⟩
    constructor
    · intro hw
      obtain ⟨t, rfl⟩ := hex w (hw.elim And.right fun h => h.2.le)
      refine ⟨(z, t), (mem_frontier_iff (by norm_num) _).2 (hw.imp (fun h => ⟨h.1, ?_⟩)
        fun h => ⟨h.1, ?_⟩), rfl⟩
      · exact abs_le.1 ((hle t).1 h.2)
      · exact (eq_or_eq_neg_of_abs_eq ((heq t).1 h.2)).symm
    · rintro ⟨⟨z', t⟩, ht, hte⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hte
      refine ((mem_frontier_iff (by norm_num) _).1 ht).imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩
      · exact (hle t).2 (abs_le.2 h.2)
      · exact (heq t).2 (by rcases h.2 with h | h <;> simp [show t = _ from h])
  exact (isOfType_frontier (by norm_num)).of_homeomorph ((he.isEmbedding.homeomorphImage _).trans
    ((Homeomorph.setCongr (hH.trans hS).symm).trans (H.image S').symm))

/-- Example. Surgery on a sphere along a disc gives two spheres. -/
theorem isDiscSurgery_sphere :
    IsDiscSurgery (frontier (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2)) {p | ‖p.1‖ ≤ 1 ∧ p.2 = 0}
      (frontier (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) (-1)) ∪
        frontier (closedBall (0 : ℂ) 1 ×ˢ Icc (1 : ℝ) 2)) := by
  let k : ℝ → ℝ := fun t => 4 / Real.pi * Real.arctan t
  have hk : IsOpenEmbedding k :=
    (Homeomorph.mulLeft₀ (4 / Real.pi) (by positivity)).isOpenEmbedding.comp
      (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl)
  have hmono : StrictMono k := fun s t hst =>
    mul_lt_mul_of_pos_left (Real.arctan_strictMono hst) (by positivity)
  have h0 : k 0 = 0 := by simp [k]
  have h1 : k 1 = 1 := by
    simp only [k, Real.arctan_one]
    field_simp
  have hneg : ∀ t, k (-t) = -k t := fun t => by simp [k]
  have habs : ∀ t, |k t| = k |t| := fun t => by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (h0 ▸ hmono.monotone h)]
    · rw [abs_of_nonpos h, hneg, abs_of_nonpos (h0 ▸ hmono.monotone h)]
  have hlt : ∀ t, |k t| < 1 ↔ |t| < 1 := fun t => by
    rw [habs, ← hmono.lt_iff_lt (a := |t|), h1]
  have heq : ∀ t, |k t| = 1 ↔ |t| = 1 := fun t => by
    rw [habs, ← hmono.injective.eq_iff (a := |t|), h1]
  have h2 : ∀ t, |k t| < 2 := fun t => by
    rw [habs]
    have := Real.arctan_lt_pi_div_two |t|
    calc 4 / Real.pi * Real.arctan |t| < 4 / Real.pi * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left this (by positivity)
      _ = 2 := by
          field_simp
          norm_num
  have hsurj : ∀ s, |s| < 1 → ∃ t, k t = s := fun s hs => by
    refine ⟨Real.tan (Real.pi / 4 * s), ?_⟩
    have := Real.pi_pos
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
    simp only [k]
    rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
    field_simp
  refine ⟨Prod.map id k, ⟨IsOpenEmbedding.id.prodMap hk, ?_, ?_⟩, ?_⟩
  · ext ⟨z, s⟩
    constructor
    · rintro ⟨p, ⟨hp, hp0⟩, hpe⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
      exact ⟨hp, by rw [hp0, h0]⟩
    · rintro ⟨hz, hs⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, Prod.ext rfl (h0.trans hs.symm)⟩
  · ext p
    have := abs_lt.1 (h2 p.2)
    change (p.1, k p.2) ∈ frontier _ ↔ ‖p.1‖ = 1
    rw [mem_frontier_iff (by norm_num)]
    constructor
    · rintro (h | ⟨-, h | h⟩)
      · exact h.1
      · exact (this.1.ne' h).elim
      · exact (this.2.ne h).elim
    · exact fun h => Or.inl ⟨h, this.1.le, this.2.le⟩
  · ext ⟨z, s⟩
    have hA : (z, s) ∈ Prod.map id k '' {p : ℂ × ℝ | |p.2| < 1} ↔ |s| < 1 := by
      constructor
      · rintro ⟨p, hp, hpe⟩
        obtain ⟨-, rfl⟩ := Prod.mk.inj hpe
        exact (hlt _).2 hp
      · intro hs
        obtain ⟨t, rfl⟩ := hsurj s hs
        exact ⟨(z, t), (hlt t).1 hs, rfl⟩
    have hB : (z, s) ∈ Prod.map id k '' {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| = 1} ↔
        ‖z‖ ≤ 1 ∧ |s| = 1 := by
      constructor
      · rintro ⟨p, hp, hpe⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
        exact ⟨hp.1, (heq _).2 hp.2⟩
      · rintro ⟨hz, hs⟩
        refine ⟨(z, s), ⟨hz, hs⟩, Prod.ext rfl ?_⟩
        rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
        · exact h1
        · exact (hneg 1).trans (congrArg _ h1)
    rw [mem_union, mem_union, mem_sdiff, hA, hB, mem_frontier_iff (by norm_num),
      mem_frontier_iff (by norm_num), mem_frontier_iff (by norm_num), not_lt, le_abs,
      abs_eq zero_le_one]
    clear * -
    grind

/-- Non-example. There is no surgery along a disc in a space of dimension four. -/
theorem not_isDiscSurgery_four (S D S' : Set (ℂ × ℂ)) : ¬ IsDiscSurgery S D S' := by
  rintro ⟨e, he, -⟩
  have h := InvarianceOfDomain.finrank_eq_of_homeomorph isOpen_univ he.1.isOpen_range
    (univ_nonempty (α := ℂ × ℝ)) ((Homeomorph.Set.univ _).trans he.1.isEmbedding.toHomeomorph)
  simp [Complex.finrank_real_complex] at h

/-- Non-example. The disc `|z| ≤ 2`, `t = 0` crosses the cylinder `|z| = 1`, so there is no surgery
along it on the union of the cylinders `|z| = 1` and `|z| = 2`. -/
theorem not_isDiscSurgery_of_crossing (S' : Set (ℂ × ℝ)) :
    ¬ IsDiscSurgery {p : ℂ × ℝ | ‖p.1‖ = 1 ∨ ‖p.1‖ = 2} {p | ‖p.1‖ ≤ 2 ∧ p.2 = 0} S' := by
  intro h
  obtain ⟨d, hd, hr, hS⟩ := exists_isEmbedding h
  have hpre : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = Subtype.val ⁻¹' sphere (0 : ℂ) 1 :=
    ext fun z => mem_sphere_zero_iff_norm.symm
  have hc : IsPreconnected (d ⁻¹' {p : ℂ × ℝ | ‖p.1‖ = 1 ∨ ‖p.1‖ = 2}) := by
    rw [hS, hpre]
    exact (isPreconnected_sphere (by simp) 0 1).preimage_of_isClosedMap
      Subtype.val_injective isClosed_closedBall.isClosedEmbedding_subtypeVal.isClosedMap
      (by rw [Subtype.range_coe]; exact sphere_subset_closedBall)
  have h1 : ∀ r : ℝ, r = 1 ∨ r = 2 → ∃ z ∈ d ⁻¹' {p : ℂ × ℝ | ‖p.1‖ = 1 ∨ ‖p.1‖ = 2},
      ‖(d z).1‖ = r := fun r hr' => by
    have hr0 : ‖((r : ℂ), (0 : ℝ)).1‖ = r := by
      rcases hr' with rfl | rfl <;> simp
    obtain ⟨z, hz⟩ := hr.ge (show ((r : ℂ), (0 : ℝ)) ∈ {p : ℂ × ℝ | ‖p.1‖ ≤ 2 ∧ p.2 = 0} from
      ⟨by rw [hr0]; rcases hr' with rfl | rfl <;> norm_num, rfl⟩)
    exact ⟨z, by rw [mem_preimage, hz, mem_ofPred_eq, hr0]; exact hr', by rw [hz, hr0]⟩
  have hc' := hc.image (fun z => ‖(d z).1‖) (hd.continuous.fst.norm.continuousOn)
  obtain ⟨z, hz, hz'⟩ := hc'.Icc_subset (h1 1 (Or.inl rfl)) (h1 2 (Or.inr rfl))
    (show (3 / 2 : ℝ) ∈ Icc 1 2 by norm_num)
  change ‖(d z).1‖ = 3 / 2 at hz'
  rcases hz with h | h <;> rw [h] at hz' <;> norm_num at hz'

/-- Non-example. The new discs are parallel to `D`: if the upper half of a sphere is closed by a
disc that runs around the lower half, this gives two nested spheres and is no surgery. -/
theorem not_isDiscSurgery_nested :
    ¬ IsDiscSurgery (frontier (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2)) {p | ‖p.1‖ ≤ 1 ∧ p.2 = 0}
      (frontier (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2) \ {p | |p.2| < 1} ∪
        ({p | ‖p.1‖ ≤ 1 ∧ p.2 = -1} ∪ {p | 1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 3 ∧ p.2 = 1 ∨
          ‖p.1‖ = 3 ∧ -3 ≤ p.2 ∧ p.2 ≤ 1 ∨ ‖p.1‖ ≤ 3 ∧ p.2 = -3})) := by
  intro h
  obtain ⟨B, hB, hD, hf⟩ := exists_isCompact h
  have hC : IsClosed {p : ℂ × ℝ | 1 ≤ ‖p.1‖ ∨ p.2 ≤ -1} :=
    (isClosed_le continuous_const continuous_fst.norm).union
      (isClosed_le continuous_snd continuous_const)
  have hfC : frontier B ⊆ {p : ℂ × ℝ | 1 ≤ ‖p.1‖ ∨ p.2 ≤ -1} := by
    refine hf.trans (union_subset (closure_minimal ?_ hC) (closure_minimal ?_ hC))
    · rintro p ⟨hp, hp'⟩
      have hlt : |p.2| < 1 := by_contra fun hlt => hp' (Or.inl ⟨hp, hlt⟩)
      rcases (mem_frontier_iff (by norm_num) p).1 hp with h | ⟨-, h | h⟩
      · exact Or.inl h.1.ge
      · exact Or.inr (by linarith)
      · exact absurd hlt (by rw [h]; norm_num)
    · rintro p ⟨hp | hp | hp | hp | hp, hp'⟩
      · exact (hp' hp.1).elim
      · exact Or.inr hp.2.le
      · exact Or.inl hp.1
      · exact Or.inl (by linarith [hp.1])
      · exact Or.inr (by linarith [hp.2])
  have hr : ({0} ×ˢ Ici 0 : Set (ℂ × ℝ)) ⊆ interior B := by
    have h0 : ∀ p ∈ ({0} ×ˢ Ici 0 : Set (ℂ × ℝ)), p ∉ frontier B := by
      rintro ⟨_, t⟩ ⟨rfl, ht⟩ hp
      have ht : 0 ≤ t := ht
      rcases hfC hp with h | h
      · norm_num at h
      · exact absurd (show t ≤ -1 from h) (by linarith)
    have hi : ∀ p ∈ ({0} ×ˢ Ici 0 : Set (ℂ × ℝ)), p ∈ B → p ∈ interior B := fun p hp hpB =>
      by_contra fun hpi => h0 p hp ⟨subset_closure hpB, hpi⟩
    refine (isPreconnected_singleton.prod isPreconnected_Ici).subset_of_closure_inter_subset
      isOpen_interior ⟨(0, 0), ⟨rfl, self_mem_Ici⟩, hi _ ⟨rfl, self_mem_Ici⟩ (hD (by simp))⟩ ?_
    exact fun p hp => hi p hp.2 (hB.isClosed.closure_interior_subset hp.1)
  obtain ⟨c, hc⟩ := (hB.image continuous_snd).bddAbove
  have := hc ⟨((0 : ℂ), |c| + 1),
    interior_subset (hr ⟨rfl, show (0 : ℝ) ≤ |c| + 1 by positivity⟩), rfl⟩
  exact absurd this (by simpa using (le_abs_self c).trans_lt (lt_add_one _))

end Published5.DiscSurgerySanity
