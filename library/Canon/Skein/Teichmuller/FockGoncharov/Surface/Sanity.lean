import Canon.Skein.Teichmuller.FockGoncharov.Surface
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open Set Topology Filter
open scoped Manifold MatrixGroups UpperHalfPlane ContDiff

namespace FockGoncharovSurfaceSanity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The square `[0,1]²`. -/
abbrev Sq : Type := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1

/-- The point `1/2` of `[0,1]`. -/
def half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

lemma half_ne_bot : half ≠ ⊥ := fun h => by
  have := congrArg Subtype.val h; change (1 / 2 : ℝ) = 0 at this; norm_num at this

lemma half_ne_top : half ≠ ⊤ := fun h => by
  have := congrArg Subtype.val h; change (1 / 2 : ℝ) = 1 at this; norm_num at this

lemma mem_boundary_square (p : Sq) :
    p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary Sq ↔ (p.1 = ⊥ ∨ p.1 = ⊤) ∨ (p.2 = ⊥ ∨ p.2 = ⊤) := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  change (p.1 ∈ univ ∧ p.2 ∈ ({⊥, ⊤} : Set _)) ∨ (p.1 ∈ ({⊥, ⊤} : Set _) ∧ p.2 ∈ univ) ↔ _
  simp only [mem_univ, true_and, and_true, mem_insert_iff, mem_singleton_iff]
  tauto

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceAdd]⟩

/-- A space split by a clopen set into two preconnected nonempty pieces has two components. -/
theorem card_connectedComponents_eq_two {Y : Type*} [TopologicalSpace Y] {u : Set Y}
    (hu : IsClopen u) (h₁ : IsPreconnected u) (h₂ : IsPreconnected uᶜ) {x y : Y} (hx : x ∈ u)
    (hy : y ∉ u) : Nat.card (ConnectedComponents Y) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨ConnectedComponents.mk x, ConnectedComponents.mk y, fun h => ?_, ?_⟩
  · rw [eq_comm, ConnectedComponents.coe_eq_coe'] at h
    exact hy (hu.connectedComponent_subset hx h)
  · ext c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [mem_insert_iff, mem_singleton_iff, mem_univ, iff_true,
      ConnectedComponents.coe_eq_coe']
    by_cases hz : z ∈ u
    exacts [Or.inl (h₁.subset_connectedComponent hx hz),
      Or.inr (h₂.subset_connectedComponent hy hz)]

/-- The two marked points `(0, 0)` and `(1/2, 0)` of the marked disc `Σ₂`. -/
def twoMarkedPoints : Finset Sq := {(⊥, ⊥), (half, ⊥)}

theorem mem_twoMarkedPoints {p : Sq} : p ∈ twoMarkedPoints ↔ p = (⊥, ⊥) ∨ p = (half, ⊥) := by
  simp [twoMarkedPoints]

/-- The bottom edge of the square between the two marked points of `Σ₂`. -/
def bottomArc : Set Sq := Ioo ⊥ half ×ˢ {⊥}

theorem icc_cases (a : Icc (0 : ℝ) 1) : a = ⊥ ∨ ⊥ < a := eq_bot_or_bot_lt a

/-- Only boundary points can lie on a cuspidal boundary component. -/
theorem isCuspidal_mem_boundary {μ : GXStructure SL(2, ℝ) ℍ (𝓜.interior S)} {x : S}
    (h : μ.IsCuspidal x) : x ∈ 𝓜.boundary S := by
  by_contra hx
  obtain ⟨c, q, -, -, -, -, -, ht⟩ := h
  rw [connectedComponentIn_eq_empty hx, nhdsSet_empty] at ht
  have hne : (comap (fun z : {z : ℍ // c < z.im} => (z : ℍ).im) atTop).NeBot := by
    rw [comap_neBot_iff]
    intro t ht'
    obtain ⟨N, hN⟩ := mem_atTop_sets.mp ht'
    have h0 := le_max_right (max N c) 0
    have h1 := le_max_left (max N c) 0
    refine ⟨⟨UpperHalfPlane.mk ((max (max N c) 0 + 1 : ℝ) * Complex.I) (by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
      linarith), ?_⟩, hN _ ?_⟩
    · simp only [UpperHalfPlane.mk_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re]
      linarith [le_max_right N c]
    · simp only [UpperHalfPlane.mk_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re]
      linarith [le_max_left N c]
  exact hne.ne (map_eq_bot_iff.mp (le_bot_iff.mp ht))

/-- Cuspidality depends only on the boundary component. -/
theorem isCuspidal_congr {μ : GXStructure SL(2, ℝ) ℍ (𝓜.interior S)} {x y : S}
    (hy : y ∈ connectedComponentIn (𝓜.boundary S) x) : μ.IsCuspidal x ↔ μ.IsCuspidal y := by
  unfold GXStructure.IsCuspidal
  rw [connectedComponentIn_eq hy]

/-- The identity is an isometry of any hyperbolic metric. -/
theorem isIsometry_refl (μ : GXStructure SL(2, ℝ) ℍ (𝓜.interior S)) :
    μ.IsIsometry μ (Homeomorph.refl _) :=
  fun φ hφ ψ hψ x hx hx' => μ.transition φ hφ ψ hψ x ⟨hx, hx'⟩

/-- The identity chart `ℍ° = ℍ → ℍ`. -/
def planeChart : PartialHomeomorph (𝓘(ℝ, ℂ).interior ℍ) ℍ :=
  ((Homeomorph.setCongr (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℂ)) (M := ℍ))).trans
    (Homeomorph.Set.univ ℍ)).toPartialHomeomorph

theorem planeChart_apply (x : 𝓘(ℝ, ℂ).interior ℍ) : planeChart x = x := rfl

/-- The hyperbolic plane `ℍ` with its one-chart `(SL(2, ℝ), ℍ)`-structure. -/
def planeStructure : GXStructure SL(2, ℝ) ℍ (𝓘(ℝ, ℂ).interior ℍ) where
  atlas := {planeChart}
  isOpen_source := by rintro _ rfl; exact isOpen_univ
  target_subset_closure_interior := by
    rintro _ rfl
    simp only [planeChart, Homeomorph.toPartialHomeomorph_target, interior_univ, closure_univ,
      subset_univ]
  exists_mem_source := fun _ => ⟨_, rfl, trivial⟩
  transition := by
    rintro _ rfl _ rfl x -
    exact ⟨1, Eventually.of_forall fun y => (one_smul _ _).symm⟩

/-- `ℍ` as its own interior. -/
def toInterior (z : ℍ) : 𝓘(ℝ, ℂ).interior ℍ :=
  ⟨z, by rw [ModelWithCorners.interior_eq_univ]; trivial⟩

theorem continuous_toInterior : Continuous toInterior :=
  continuous_id.subtype_mk _

/-- A homeomorphism of `ℍ` as a homeomorphism of its interior `ℍ° = ℍ`. -/
def onInterior (h : ℍ ≃ₜ ℍ) : 𝓘(ℝ, ℂ).interior ℍ ≃ₜ 𝓘(ℝ, ℂ).interior ℍ where
  toFun z := toInterior (h z)
  invFun z := toInterior (h.symm z)
  left_inv z := Subtype.ext (h.symm_apply_apply z)
  right_inv z := Subtype.ext (h.apply_symm_apply z)
  continuous_toFun := continuous_toInterior.comp (h.continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_toInterior.comp (h.symm.continuous.comp continuous_subtype_val)

/-- An isometry of the one-chart structure of `ℍ` is near each point an element of `SL(2, ℝ)`. -/
theorem exists_smul_of_isIsometry {h : ℍ ≃ₜ ℍ}
    (hh : planeStructure.IsIsometry planeStructure (onInterior h))
    (z : ℍ) : ∃ g : SL(2, ℝ), ∀ᶠ w in 𝓝 z, h w = g • w := by
  obtain ⟨g, hg⟩ := hh _ rfl _ rfl (toInterior z) trivial trivial
  refine ⟨g, ?_⟩
  filter_upwards [(continuous_toInterior.tendsto z).eventually hg] with w hw
  exact hw

/-- A point of `ℍ` near which `P` holds is approached by points of a curve where `P` holds. -/
theorem exists_ne_zero_of_eventually {f : ℝ → ℍ} (hf : Continuous f) {P : ℍ → Prop} {z : ℍ}
    (h0 : f 0 = z) (h : ∀ᶠ w in 𝓝 z, P w) : ∃ t ≠ (0 : ℝ), P (f t) := by
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), P (f t) :=
    nhdsWithin_le_nhds ((h0 ▸ hf.tendsto 0 : Tendsto f (𝓝 0) (𝓝 z)).eventually h)
  obtain ⟨t, ht, ht'⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨t, ht', ht⟩

/-- A Möbius transformation, cleared of its denominator. -/
theorem moebius_mul {g : SL(2, ℝ)} {w : ℍ} {u : ℂ} (hu : u = ((g • w : ℍ) : ℂ)) :
    u * ((g 1 0 : ℂ) * w + g 1 1) = (g 0 0 : ℂ) * w + g 0 1 := by
  have hu' := hu
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hu'
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hu'
  have hd : (g 1 0 : ℂ) * w + g 1 1 ≠ 0 := fun h0 => by
    rw [h0, div_zero] at hu'
    have := (g • w).coe_im_pos
    rw [← hu, hu'] at this
    simp only [Complex.zero_im, lt_self_iff_false] at this
  rw [hu', div_mul_cancel₀ _ hd]

/-- The determinant of an element of `SL(2, ℝ)`. -/
theorem det_SL (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

theorem ofReal_sq_re (x : ℝ) : ((x : ℂ) ^ 2).re = x ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem ofReal_sq_im (x : ℝ) : ((x : ℂ) ^ 2).im = 0 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

/-- The point `(1 + t²) i` of the imaginary axis. -/
def vertPt (t : ℝ) : ℍ :=
  UpperHalfPlane.mk ((1 + t ^ 2 : ℝ) * Complex.I) (by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    positivity)

/-- The point `s + i` of the horizontal line through `i`. -/
def horizPt (s : ℝ) : ℍ := UpperHalfPlane.mk (s + Complex.I) (by
  simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, zero_lt_one])

theorem continuous_vertPt : Continuous vertPt := by unfold vertPt; fun_prop

theorem continuous_horizPt : Continuous horizPt := by unfold horizPt; fun_prop

theorem vertPt_zero : vertPt 0 = UpperHalfPlane.I := by
  ext; simp only [vertPt, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Complex.ofReal_one, one_mul, UpperHalfPlane.I]

theorem horizPt_zero : horizPt 0 = UpperHalfPlane.I := by
  ext; simp only [horizPt, Complex.ofReal_zero, zero_add, UpperHalfPlane.I]

/-- The reflection `z ↦ -z̄` of `ℍ` in the imaginary axis, orientation-reversing. -/
def reflect : ℍ ≃ₜ ℍ where
  toFun z := UpperHalfPlane.mk (-(starRingEnd ℂ) z) (by
    simpa only [Complex.neg_im, Complex.conj_im, UpperHalfPlane.coe_im, neg_neg] using z.coe_im_pos)
  invFun z := UpperHalfPlane.mk (-(starRingEnd ℂ) z) (by
    simpa only [Complex.neg_im, Complex.conj_im, UpperHalfPlane.coe_im, neg_neg] using z.coe_im_pos)
  left_inv z := by
    ext; simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, neg_neg]
  right_inv z := by
    ext; simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, neg_neg]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The homeomorphism `x + iy ↦ x + iy²` of `ℍ`, not a Möbius map. -/
def squash : ℍ ≃ₜ ℍ where
  toFun z := UpperHalfPlane.mk ((z : ℂ).re + (z : ℂ).im ^ 2 * Complex.I)
    (by simpa only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, ofReal_sq_re, Complex.I_im, mul_one, ofReal_sq_im, Complex.I_re, mul_zero,
      add_zero, zero_add] using pow_pos z.coe_im_pos 2)
  invFun z := UpperHalfPlane.mk ((z : ℂ).re + √(z : ℂ).im * Complex.I)
    (by simpa only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add, Real.sqrt_pos] using Real.sqrt_pos.2 z.coe_im_pos)
  left_inv z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;>
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, ofReal_sq_re, Complex.I_re, mul_zero, ofReal_sq_im, Complex.I_im, mul_one,
        sub_self, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add,
        Real.sqrt_sq z.im_pos.le]
  right_inv z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;>
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
        add_zero, Complex.add_im, Complex.mul_im, zero_add, ofReal_sq_re, Real.sq_sqrt z.im_pos.le,
        ofReal_sq_im]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The reflection `z ↦ -z̄` is not an isometry of `ℍ`: isometries preserve the orientation. -/
theorem not_isIsometry_reflect :
    ¬planeStructure.IsIsometry planeStructure (onInterior reflect) := by
  intro hh
  obtain ⟨g, hg⟩ := exists_smul_of_isIsometry hh UpperHalfPlane.I
  have hdet := det_SL g
  obtain ⟨t, ht, hgt⟩ := exists_ne_zero_of_eventually continuous_vertPt vertPt_zero hg
  obtain ⟨s, hs, hgs⟩ := exists_ne_zero_of_eventually continuous_horizPt horizPt_zero hg
  have e0 := moebius_mul (congrArg UpperHalfPlane.coe hg.self_of_nhds)
  have e1 := moebius_mul (congrArg UpperHalfPlane.coe hgt)
  have e2 := moebius_mul (congrArg UpperHalfPlane.coe hgs)
  simp only [reflect, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, UpperHalfPlane.coe_mk, vertPt,
    horizPt, UpperHalfPlane.I] at e0 e1 e2
  have r0 := congrArg Complex.re e0
  have i0 := congrArg Complex.im e0
  have r1 := congrArg Complex.re e1
  have r2 := congrArg Complex.re e2
  simp only [Complex.conj_I, neg_neg, Fin.isValue, Complex.mul_re, Complex.I_re, Complex.add_re,
    Complex.ofReal_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add,
    zero_mul, Complex.add_im, Complex.mul_im, add_zero, one_mul, zero_sub, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_pow, map_mul, map_add, map_one, map_pow,
    Complex.conj_ofReal, mul_neg, Complex.one_re, ofReal_sq_re, Complex.one_im, ofReal_sq_im,
    neg_add_rev, Complex.neg_re, sub_zero, neg_mul, Complex.neg_im, neg_zero] at r0 i0 r1 r2
  have ht2 : 0 < t ^ 2 := by positivity
  have hc : g 1 0 = 0 := by
    have : g 1 0 * ((1 + t ^ 2) ^ 2 - 1) = 0 := by linear_combination r0 - r1
    exact (mul_eq_zero.1 this).resolve_right (by nlinarith)
  rw [hc] at r0 r2 hdet
  have ha : g 0 0 = 0 := by
    have : s * (2 * g 0 0) = 0 := by linear_combination (-1) * r2 - s * i0 + r0
    have := (mul_eq_zero.1 this).resolve_left hs
    linarith
  rw [ha] at hdet
  norm_num at hdet

/-- The homeomorphism `x + iy ↦ x + iy²` is not an isometry of `ℍ`. -/
theorem not_isIsometry_squash :
    ¬planeStructure.IsIsometry planeStructure (onInterior squash) := by
  intro hh
  obtain ⟨g, hg⟩ := exists_smul_of_isIsometry hh UpperHalfPlane.I
  have hdet := det_SL g
  obtain ⟨t, ht, hgt⟩ := exists_ne_zero_of_eventually continuous_vertPt vertPt_zero hg
  obtain ⟨s, hs, hgs⟩ := exists_ne_zero_of_eventually continuous_horizPt horizPt_zero hg
  have e0 := moebius_mul (congrArg UpperHalfPlane.coe hg.self_of_nhds)
  have e1 := moebius_mul (congrArg UpperHalfPlane.coe hgt)
  have e2 := moebius_mul (congrArg UpperHalfPlane.coe hgs)
  simp only [squash, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, UpperHalfPlane.coe_mk, vertPt,
    horizPt, UpperHalfPlane.I] at e0 e1 e2
  have r0 := congrArg Complex.re e0
  have i0 := congrArg Complex.im e0
  have i1 := congrArg Complex.im e1
  have r2 := congrArg Complex.re e2
  simp only [Complex.I_re, Complex.ofReal_zero, Complex.I_im, Complex.ofReal_one, one_pow, one_mul,
    zero_add, Fin.isValue, Complex.mul_re, Complex.add_re, Complex.ofReal_re, mul_zero,
    Complex.ofReal_im, mul_one, sub_self, zero_mul, Complex.add_im, Complex.mul_im, add_zero,
    zero_sub, ofReal_sq_re, ofReal_sq_im, sub_zero] at r0 i0 i1 r2
  have hc : g 1 0 = 0 := by
    have : s ^ 2 * g 1 0 = 0 := by linear_combination r2 - s * i0 - r0
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hs)
  rw [hc] at hdet
  have ht2 : 0 < t ^ 2 := by positivity
  have : g 0 0 * (1 + t ^ 2) * t ^ 2 = 0 := by linear_combination i1 - (1 + t ^ 2) ^ 2 * i0
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [h] at hdet; norm_num at hdet
    · nlinarith
  · exact ht2.ne' h

/-- A self-folded triangle (a virus): sides `a, a, b`. -/
def virusΔ : CombinatorialTriangulation where
  Edge := Fin 2
  Face := Fin 1
  side _ := ![0, 0, 1]
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The once-punctured digon (an eye): faces `(a, b, c₀)` and `(b, a, c₁)`. -/
def eyeΔ : CombinatorialTriangulation where
  Edge := Fin 4
  Face := Fin 2
  side := ![![0, 1, 2], ![1, 0, 3]]
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The once-punctured torus: two faces `(a, b, c)`, `(a, b, c)`. -/
def torusΔ : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- A self-folded triangle is special (a virus). -/
theorem virusΔ_isSpecial : virusΔ.IsSpecial :=
  Or.inl ⟨(0 : Fin 1), (0 : Fin 3), (1 : Fin 3), by decide, rfl⟩

/-- The once-punctured digon is special (an eye). -/
theorem eyeΔ_isSpecial : eyeΔ.IsSpecial := by
  refine Or.inr ⟨(0 : Fin 2), (1 : Fin 2), (0 : Fin 3), (0 : Fin 3), ?_, rfl, rfl⟩
  show (0 : Fin 2) ≠ 1
  decide

/-- The once-punctured torus (theta dual graph) is not special. -/
theorem torusΔ_not_isSpecial : ¬torusΔ.IsSpecial := by
  show ¬((∃ f : Fin 2, ∃ i j : Fin 3, i ≠ j ∧ i = j) ∨
    ∃ (f g : Fin 2) (i j : Fin 3), f ≠ g ∧ i = j + 1 ∧ i + 1 = j)
  decide

/-- A surface with no ideal triangulation is regular. -/
theorem isRegular_of_isEmpty (P : PuncturedSurface 𝓜 S) [IsEmpty P.IdealTriangulation] :
    P.IsRegular :=
  fun ⟨T, _⟩ => isEmptyElim T

/-- On a regular surface no ideal triangulation is special. -/
theorem IsRegular.not_isSpecial {P : PuncturedSurface 𝓜 S} (h : P.IsRegular)
    (T : P.IdealTriangulation) : ¬T.1.IsSpecial :=
  fun hT => h ⟨T, hT⟩

/-- The cut map is injective off the two new boundary circles. -/
theorem IsCutAlongLoop.eq_of_notMem {S' : Type*} [TopologicalSpace S'] {o : DiscOrientation S}
    {γ : C(Circle, S)} {c : C(S', S)} {γp γm : C(Circle, S')}
    (h : Topology.IsCutAlongLoop o γ c γp γm) {p q : S'}
    (hpq : c p = c q) (hp : p ∉ range γp ∪ range γm) : p = q := by
  obtain ⟨-, -, -, -, -, -, -, hiff, -⟩ := h
  rcases (hiff p q).1 hpq with h | ⟨z, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
  · exact h
  · exact (hp (Or.inl ⟨z, rfl⟩)).elim
  · exact (hp (Or.inr ⟨z⁻¹, rfl⟩)).elim

/-- The cut map glues the two sides: it is not injective. -/
theorem IsCutAlongLoop.not_injective {S' : Type*} [TopologicalSpace S'] {o : DiscOrientation S}
    {γ : C(Circle, S)} {c : C(S', S)} {γp γm : C(Circle, S')}
    (h : Topology.IsCutAlongLoop o γ c γp γm) :
    ¬Function.Injective c := by
  obtain ⟨-, -, -, -, hd, hcp, hcm, -⟩ := h
  intro hinj
  have h1 : c (γp 1) = c (γm 1) := by
    have e1 := DFunLike.congr_fun hcp 1
    have e2 := hcm 1
    simp only [ContinuousMap.comp_apply] at e1
    rw [e1, e2, inv_one]
  exact disjoint_left.mp hd (mem_range_self 1) (hinj h1 ▸ mem_range_self 1)

/-- The imaginary axis is a Farey edge. -/
theorem imaginaryAxis_mem_fareyEdges : {z : ℍ | z.re = 0} ∈ UpperHalfPlane.fareyEdges :=
  ⟨1, by ext w; simp only [one_smul, image_id', mem_ofPred_eq]⟩

/-- The line `Re z = 1`, the geodesic from `1` to `∞`, is a Farey edge. -/
theorem re_one_mem_fareyEdges : {z : ℍ | z.re = 1} ∈ UpperHalfPlane.fareyEdges := by
  refine ⟨ModularGroup.T, ?_⟩
  ext w
  simp only [mem_image, mem_ofPred_eq, UpperHalfPlane.modular_T_smul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [UpperHalfPlane.vadd_re, hz]; norm_num
  · intro hw
    refine ⟨(-1 : ℝ) +ᵥ w, by rw [UpperHalfPlane.vadd_re, hw]; norm_num, ?_⟩
    rw [vadd_vadd]; norm_num

/-- The image of the imaginary axis is an edge of the triangulation of `S_Δ`. -/
theorem imaginaryAxis_mem_quotientFareyEdges (Δ : Subgroup SL(2, ℤ)) :
    (Quotient.mk _ : ℍ → MulAction.orbitRel.Quotient Δ ℍ) '' {z : ℍ | z.re = 0} ∈
      UpperHalfPlane.quotientFareyEdges Δ :=
  ⟨_, imaginaryAxis_mem_fareyEdges, rfl⟩

/-- The image of the line `Re z = 1` is an edge of the triangulation of `S_Δ`. -/
theorem re_one_mem_quotientFareyEdges (Δ : Subgroup SL(2, ℤ)) :
    (Quotient.mk _ : ℍ → MulAction.orbitRel.Quotient Δ ℍ) '' {z : ℍ | z.re = 1} ∈
      UpperHalfPlane.quotientFareyEdges Δ :=
  ⟨_, re_one_mem_fareyEdges, rfl⟩

/-- `S_{SL(2, ℤ)}` has a single edge: `SL(2, ℤ)` acts transitively on the Farey edges. -/
theorem quotientFareyEdges_top_subsingleton :
    (UpperHalfPlane.quotientFareyEdges ⊤).Subsingleton := by
  have key : ∀ γ : SL(2, ℤ),
      (Quotient.mk _ : ℍ → MulAction.orbitRel.Quotient (⊤ : Subgroup SL(2, ℤ)) ℍ) ''
        ((γ • ·) '' {z : ℍ | z.re = 0}) = Quotient.mk _ '' {z : ℍ | z.re = 0} := by
    intro γ
    rw [image_image]
    exact image_congr fun z _ => Quotient.sound ⟨⟨γ, Subgroup.mem_top γ⟩, rfl⟩
  rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩ _ ⟨_, ⟨γ', rfl⟩, rfl⟩
  exact (key γ).trans (key γ').symm

section OrientedDisc

open unitInterval Real

/-- `Circle.exp : ℝ → S¹` is a covering map. -/
theorem isCoveringMap_circleExp : IsCoveringMap Circle.exp := by
  have := (AddCircle.isCoveringMap_coe (2 * π)).homeomorph_comp AddCircle.homeomorphCircle'
  convert this using 1
  funext x
  exact (AddCircle.homeomorphCircle'_apply_mk x).symm

/-- A continuous function `I → ℝ` with values in `2πℤ` is constant. -/
theorem eq_of_forall_mem_zmul {f : I → ℝ} (hf : Continuous f)
    (h : ∀ t, ∃ m : ℤ, f t = m * (2 * π)) : f 0 = f 1 := by
  have key : ∀ a b : I, ∀ m₀ m₁ : ℤ, f a = m₀ * (2 * π) → f b = m₁ * (2 * π) → ¬m₀ < m₁ := by
    intro a b m₀ m₁ ha hb hlt
    have hπ := pi_pos
    have hm : (m₀ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hlt
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hf
      (show ((m₀ : ℝ) + 1 / 2) * (2 * π) ∈ Icc (f a) (f b) from
        ⟨by rw [ha]; nlinarith, by rw [hb]; nlinarith⟩)
    obtain ⟨m, hm'⟩ := h t
    have h2 : ((m₀ : ℝ) + 1 / 2) = m :=
      mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) (ht.symm.trans hm')
    have h3 : (2 * m₀ + 1 : ℤ) = 2 * m := by
      have : (2 * m₀ + 1 : ℝ) = 2 * m := by linarith
      exact_mod_cast this
    omega
  obtain ⟨m₀, h₀⟩ := h 0
  obtain ⟨m₁, h₁⟩ := h 1
  rcases lt_trichotomy m₀ m₁ with hlt | rfl | hlt
  · exact (key 0 1 m₀ m₁ h₀ h₁ hlt).elim
  · rw [h₀, h₁]
  · exact (key 1 0 m₁ m₀ h₁ h₀ hlt).elim

/-- Two points of the circle which scale the same nonzero `z` to itself are equal. -/
theorem circle_eq_of_mul_norm {a b : Circle} {z : ℂ} (hz : z ≠ 0) (ha : (a : ℂ) * ‖z‖ = z)
    (hb : (b : ℂ) * ‖z‖ = z) : a = b :=
  Circle.ext (mul_right_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hz) (ha.trans hb.symm))

/-- Lifts along `Circle.exp` of the same point differ by a multiple of `2π`. -/
theorem exists_sub_eq_zmul {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    ∃ m : ℤ, a - b = m * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨m, by rw [hm]; ring⟩

/-- The direction `z / ‖z‖` of a nowhere-zero continuous map to `ℂ`. -/
def normC {Y : Type*} [TopologicalSpace Y] (F : C(Y, ℂ)) (hF : ∀ y, F y ≠ 0) : C(Y, Circle) where
  toFun y := ⟨F y / ‖F y‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hF y))])⟩
  continuous_toFun := continuous_induced_rng.2 <|
    F.continuous.div (Complex.continuous_ofReal.comp F.continuous.norm) fun y => by
      exact_mod_cast norm_ne_zero_iff.2 (hF y)

theorem normC_mul {Y : Type*} [TopologicalSpace Y] (F : C(Y, ℂ)) (hF : ∀ y, F y ≠ 0) (y : Y) :
    (normC F hF y : ℂ) * ‖F y‖ = F y :=
  div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hF y))

/-- The square `[0,1]²` inside `ℂ`. -/
def toC (p : Sq) : ℂ := (p.1 : ℝ) + (p.2 : ℝ) * Complex.I

theorem continuous_toC : Continuous toC := by unfold toC; fun_prop

theorem toC_injective : Function.Injective toC := by
  intro p q h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [toC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hre him
  exact Prod.ext (Subtype.ext hre) (Subtype.ext him)

/-- The angle `2πt + π/4`. -/
def circAngle (t : ℝ) : ℝ := 2 * π * t + π / 4

/-- The circle of radius `1/4` around the centre of the square, starting at angle `π/4`. -/
def circPt (t : I) : Sq :=
  (⟨1 / 2 + cos (circAngle t) / 4, by
      constructor <;> linarith [neg_one_le_cos (circAngle t), cos_le_one (circAngle t)]⟩,
    ⟨1 / 2 + sin (circAngle t) / 4, by
      constructor <;> linarith [neg_one_le_sin (circAngle t), sin_le_one (circAngle t)]⟩)

/-- The centre of the square. -/
def sqCenter : Sq := (half, half)

theorem continuous_circPt : Continuous circPt := by
  unfold circPt circAngle
  fun_prop

theorem circPt_ne_center (t : I) : circPt t ≠ sqCenter := by
  intro h
  have h1 := congrArg (fun p : Sq => (p.1 : ℝ)) h
  have h2 := congrArg (fun p : Sq => (p.2 : ℝ)) h
  simp only [circPt, sqCenter, half] at h1 h2
  have hc : cos (circAngle t) = 0 := by linarith
  have hs : sin (circAngle t) = 0 := by linarith
  have := sin_sq_add_cos_sq (circAngle t)
  rw [hc, hs] at this
  norm_num at this

theorem circPt_one : circPt 1 = circPt 0 := by
  have h : circAngle ((1 : I) : ℝ) = circAngle ((0 : I) : ℝ) + 2 * π := by
    simp only [circAngle, Icc.coe_one, Icc.coe_zero]; ring
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [circPt, h, cos_add_two_pi]
  · simp only [circPt, h, sin_add_two_pi]

theorem circPt_symm (t : I) : circPt (σ t) = (circPt t).swap := by
  have h : circAngle ((σ t : I) : ℝ) = (π / 2 - circAngle t) + 2 * π := by
    simp only [circAngle, coe_symm_eq]; ring
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [circPt, Prod.swap, h, cos_add_two_pi, cos_pi_div_two_sub]
  · simp only [circPt, Prod.swap, h, sin_add_two_pi, sin_pi_div_two_sub]

/-- The vector from the image of the centre to the image of the small circle. -/
def discDir (φ : C(I × I, Sq)) (t : I) : ℂ := toC (φ (circPt t)) - toC (φ sqCenter)

theorem discDir_ne_zero {φ : C(I × I, Sq)} (hφ : Function.Injective φ) (t : I) : discDir φ t ≠ 0 :=
  sub_ne_zero.2 fun h => circPt_ne_center t (hφ (toC_injective h))

/-- `φ` is a positive disc: an embedding along which the small circle winds positively. -/
def IsPositiveDisc (φ : C(I × I, Sq)) : Prop :=
  IsEmbedding φ ∧
    ∃ G : C(I, ℝ), (∀ t, (Circle.exp (G t) : ℂ) * ‖discDir φ t‖ = discDir φ t) ∧ G 0 < G 1

/-- Positivity is preserved along isotopies through embeddings. -/
theorem isPositiveDisc_isotopy (H : C(I × (I × I), Sq)) (hH : ∀ t, IsEmbedding (H.curry t))
    (h0 : IsPositiveDisc (H.curry 0)) : IsPositiveDisc (H.curry 1) := by
  obtain ⟨-, G, hG, hlt⟩ := h0
  let F : C(I × I, ℂ) :=
    ⟨fun x => toC (H (x.1, circPt x.2)) - toC (H (x.1, sqCenter)),
      (continuous_toC.comp (H.continuous.comp
        (continuous_fst.prodMk (continuous_circPt.comp continuous_snd)))).sub
        (continuous_toC.comp (H.continuous.comp (continuous_fst.prodMk continuous_const)))⟩
  have hF : ∀ x, F x ≠ 0 := fun x => discDir_ne_zero (φ := H.curry x.1) (hH x.1).injective x.2
  let K := normC F hF
  have H_0 : ∀ a, K (0, a) = Circle.exp (G a) := fun a =>
    circle_eq_of_mul_norm (hF (0, a)) (normC_mul F hF (0, a)) (hG a)
  let L := isCoveringMap_circleExp.liftHomotopy K G H_0
  have hL : ∀ x, Circle.exp (L x) = K x := fun x =>
    congr_fun (isCoveringMap_circleExp.liftHomotopy_lifts K G H_0) x
  have hF1 : ∀ s : I, F (s, 1) = F (s, 0) := fun s => by
    show toC (H (s, circPt 1)) - _ = toC (H (s, circPt 0)) - _
    rw [circPt_one]
  have hK : ∀ s : I, K (s, 1) = K (s, 0) := fun s => Circle.ext (by
    show F (s, 1) / (‖F (s, 1)‖ : ℂ) = F (s, 0) / ‖F (s, 0)‖
    rw [hF1])
  let d : I → ℝ := fun s => L (s, 1) - L (s, 0)
  have hd : d 0 = d 1 := eq_of_forall_mem_zmul
    ((L.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (L.continuous.comp (continuous_id.prodMk continuous_const)))
    fun s => exists_sub_eq_zmul (by rw [hL, hL, hK])
  have hd0 : d 0 = G 1 - G 0 := by
    simp only [d, L, isCoveringMap_circleExp.liftHomotopy_zero]
  refine ⟨hH 1, L.comp ⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩,
    fun t => ?_, ?_⟩
  · show (Circle.exp (L (1, t)) : ℂ) * _ = _
    rw [hL]
    exact normC_mul F hF (1, t)
  · change L (1, 0) < L (1, 1)
    have : L (1, 1) - L (1, 0) = G 1 - G 0 := hd.symm.trans hd0
    linarith

/-- The mirror of a positive disc is not positive. -/
theorem not_isPositiveDisc_swap {φ : C(I × I, Sq)} (h : IsPositiveDisc φ) :
    ¬IsPositiveDisc (φ.comp ⟨Prod.swap, continuous_swap⟩) := by
  rintro ⟨-, G', hG', hlt'⟩
  obtain ⟨hφ, G, hG, hlt⟩ := h
  have hdir : ∀ t, discDir (φ.comp ⟨Prod.swap, continuous_swap⟩) t = discDir φ (σ t) := fun t => by
    simp only [discDir, ContinuousMap.comp_apply, ContinuousMap.coe_mk, circPt_symm]
    rfl
  have hm : ∀ t, ∃ m : ℤ, G' t - G (σ t) = m * (2 * π) := fun t =>
    exists_sub_eq_zmul (circle_eq_of_mul_norm (discDir_ne_zero hφ.injective (σ t))
      (by rw [← hdir]; exact hG' t) (hG (σ t)))
  have := eq_of_forall_mem_zmul (f := fun t => G' t - G (σ t))
    (G'.continuous.sub (G.continuous.comp continuous_symm)) hm
  simp only [symm_zero, symm_one] at this
  linarith

/-- The identity of the square is a positive disc. -/
theorem isPositiveDisc_id : IsPositiveDisc (ContinuousMap.id Sq) := by
  refine ⟨IsEmbedding.id, ⟨fun t => circAngle t, by unfold circAngle; fun_prop⟩, fun t => ?_, ?_⟩
  · have hd : discDir (ContinuousMap.id Sq) t = ((1 / 4 : ℝ) : ℂ) * Circle.exp (circAngle t) := by
      apply Complex.ext <;>
        simp only [discDir, toC, circPt, one_div, ContinuousMap.id_apply, Complex.ofReal_add,
          Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_cos,
          Complex.ofReal_sin, sqCenter, half, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.normSq_ofNat, div_self_mul_self', Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
          Complex.sin_ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
          neg_zero, zero_div, add_zero, zero_add, sub_self, sub_zero, add_sub_cancel_left,
          Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
    rw [hd, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (by norm_num)]
    simp only [ContinuousMap.coe_mk]
    ring
  · show circAngle ((0 : I) : ℝ) < circAngle ((1 : I) : ℝ)
    simp only [circAngle, Icc.coe_zero, Icc.coe_one]
    linarith [pi_pos]

instance : PathConnectedSpace (Icc (0 : ℝ) 1) :=
  isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc 0 1).isPathConnected
    (nonempty_Icc.2 zero_le_one))

/-- The counter-clockwise orientation of the square `[0,1]²`: its positive discs. -/
def squareOrientation : DiscOrientation Sq where
  discs := {φ | IsPositiveDisc φ}
  isEmbedding _ h := h.1
  isotopy_mem H hH h0 := isPositiveDisc_isotopy H hH h0
  covers _ := ⟨_, isPositiveDisc_id, PathConnectedSpace.joined _ _⟩
  swap_notMem _ h := not_isPositiveDisc_swap h

end OrientedDisc

section Annulus

open unitInterval Real

/-- The direction `F(c_t) - F(c)` of `F : I × I → ℂ` along the small circle around the centre. -/
def windDir (F : I × I → ℂ) (t : I) : ℂ := F (circPt t) - F sqCenter

/-- `F` winds positively: its direction along the small circle has an increasing lift. -/
def WindsPos (F : I × I → ℂ) : Prop :=
  ∃ G : C(I, ℝ), (∀ t, (Circle.exp (G t) : ℂ) * ‖windDir F t‖ = windDir F t) ∧ G 0 < G 1

theorem windDir_ne_zero {F : I × I → ℂ} (hF : Function.Injective F) (t : I) : windDir F t ≠ 0 :=
  sub_ne_zero.2 fun h => circPt_ne_center t (hF h)

theorem windsPos_add_const (F : I × I → ℂ) (k : ℂ) : WindsPos (fun p => F p + k) ↔ WindsPos F := by
  have : windDir (fun p => F p + k) = windDir F := funext fun t => add_sub_add_right_eq_sub _ _ _
  rw [WindsPos, WindsPos, this]

/-- Positive winding is preserved along isotopies through injective maps. -/
theorem windsPos_isotopy (H : C(I × (I × I), ℂ)) (hH : ∀ t, Function.Injective (H.curry t))
    (h0 : WindsPos (H.curry 0)) : WindsPos (H.curry 1) := by
  obtain ⟨G, hG, hlt⟩ := h0
  let F : C(I × I, ℂ) :=
    ⟨fun x => H (x.1, circPt x.2) - H (x.1, sqCenter),
      (H.continuous.comp (continuous_fst.prodMk (continuous_circPt.comp continuous_snd))).sub
        (H.continuous.comp (continuous_fst.prodMk continuous_const))⟩
  have hF : ∀ x, F x ≠ 0 := fun x => windDir_ne_zero (F := H.curry x.1) (hH x.1) x.2
  let K := normC F hF
  have H_0 : ∀ a, K (0, a) = Circle.exp (G a) := fun a =>
    circle_eq_of_mul_norm (hF (0, a)) (normC_mul F hF (0, a)) (hG a)
  let L := isCoveringMap_circleExp.liftHomotopy K G H_0
  have hL : ∀ x, Circle.exp (L x) = K x := fun x =>
    congr_fun (isCoveringMap_circleExp.liftHomotopy_lifts K G H_0) x
  have hF1 : ∀ s : I, F (s, 1) = F (s, 0) := fun s => by
    show H (s, circPt 1) - _ = H (s, circPt 0) - _
    rw [circPt_one]
  have hK : ∀ s : I, K (s, 1) = K (s, 0) := fun s => Circle.ext (by
    show F (s, 1) / (‖F (s, 1)‖ : ℂ) = F (s, 0) / ‖F (s, 0)‖
    rw [hF1])
  let d : I → ℝ := fun s => L (s, 1) - L (s, 0)
  have hd : d 0 = d 1 := eq_of_forall_mem_zmul
    ((L.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (L.continuous.comp (continuous_id.prodMk continuous_const)))
    fun s => exists_sub_eq_zmul (by rw [hL, hL, hK])
  have hd0 : d 0 = G 1 - G 0 := by
    simp only [d, L, isCoveringMap_circleExp.liftHomotopy_zero]
  refine ⟨L.comp ⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, fun t => ?_, ?_⟩
  · show (Circle.exp (L (1, t)) : ℂ) * _ = _
    rw [hL]
    exact normC_mul F hF (1, t)
  · change L (1, 0) < L (1, 1)
    have : L (1, 1) - L (1, 0) = G 1 - G 0 := hd.symm.trans hd0
    linarith

/-- The mirror of an injective positively winding map does not wind positively. -/
theorem not_windsPos_swap {F : I × I → ℂ} (hF : Function.Injective F) (h : WindsPos F) :
    ¬WindsPos (F ∘ Prod.swap) := by
  rintro ⟨G', hG', hlt'⟩
  obtain ⟨G, hG, hlt⟩ := h
  have hdir : ∀ t, windDir (F ∘ Prod.swap) t = windDir F (σ t) := fun t => by
    simp only [windDir, Function.comp_apply, circPt_symm]
    rfl
  have hm : ∀ t, ∃ m : ℤ, G' t - G (σ t) = m * (2 * π) := fun t =>
    exists_sub_eq_zmul (circle_eq_of_mul_norm (windDir_ne_zero hF (σ t))
      (by rw [← hdir]; exact hG' t) (hG (σ t)))
  have := eq_of_forall_mem_zmul (f := fun t => G' t - G (σ t))
    (G'.continuous.sub (G.continuous.comp continuous_symm)) hm
  simp only [symm_zero, symm_one] at this
  linarith

/-- An orientation-preserving similarity `p ↦ a + w (p₁ + p₂ i)` winds positively. -/
theorem windsPos_affine (a w : ℂ) :
    WindsPos fun p : I × I => a + w * ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I) := by
  obtain ⟨-, G, hG, hlt⟩ := isPositiveDisc_id
  have hd : ∀ t, windDir (fun p : I × I => a + w * ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I)) t =
      w * discDir (ContinuousMap.id Sq) t := fun t => by
    simp only [windDir, discDir, toC, ContinuousMap.id_apply]
    ring
  have hw' : (Circle.exp (Complex.arg w) : ℂ) * ‖w‖ = w := by
    rw [Circle.coe_exp, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I w
  refine ⟨⟨fun t => G t + Complex.arg w, G.continuous.add continuous_const⟩, fun t => ?_, ?_⟩
  · show (Circle.exp (G t + Complex.arg w) : ℂ) * _ = _
    rw [hd, Circle.exp_add, Circle.coe_mul, norm_mul, Complex.ofReal_mul]
    calc _ = ((Circle.exp (Complex.arg w) : ℂ) * ‖w‖) *
          ((Circle.exp (G t) : ℂ) * ‖discDir (ContinuousMap.id Sq) t‖) := by ring
      _ = _ := by rw [hw', hG t]
  · show G 0 + _ < G 1 + _
    linarith

/-- A continuous function on a preconnected space with values in `2πℤ` is constant. -/
theorem eq_of_forall_mem_zmul' {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, ∃ m : ℤ, f x = m * (2 * π)) (a b : X) :
    f a = f b := by
  have key : ∀ a b : X, ∀ m₀ m₁ : ℤ, f a = m₀ * (2 * π) → f b = m₁ * (2 * π) → ¬m₀ < m₁ := by
    intro a b m₀ m₁ ha hb hlt
    have hπ := pi_pos
    have hm : (m₀ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hlt
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hf
      (show ((m₀ : ℝ) + 1 / 2) * (2 * π) ∈ Icc (f a) (f b) from
        ⟨by rw [ha]; nlinarith, by rw [hb]; nlinarith⟩)
    obtain ⟨m, hm'⟩ := h t
    have h2 : ((m₀ : ℝ) + 1 / 2) = m :=
      mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) (ht.symm.trans hm')
    have h3 : (2 * m₀ + 1 : ℤ) = 2 * m := by
      have : (2 * m₀ + 1 : ℝ) = 2 * m := by linarith
      exact_mod_cast this
    omega
  obtain ⟨m₀, h₀⟩ := h a
  obtain ⟨m₁, h₁⟩ := h b
  rcases lt_trichotomy m₀ m₁ with hlt | rfl | hlt
  · exact (key a b m₀ m₁ h₀ h₁ hlt).elim
  · rw [h₀, h₁]
  · exact (key b a m₁ m₀ h₁ h₀ hlt).elim

/-- The annulus `S¹ × (-1, 1)`. -/
abbrev Ann : Type := Circle × Ioo (-1 : ℝ) 1

/-- A disc of the annulus read in its universal cover `ℝ × (-1, 1) ⊂ ℂ` through a lift `Θ` of the
angle: `p ↦ Θ p + i r(p)`. -/
def annLift (φ : I × I → Ann) (Θ : I × I → ℝ) (p : I × I) : ℂ :=
  Θ p + ((φ p).2 : ℝ) * Complex.I

/-- A positive disc of the annulus: an embedding with a lift to `ℝ × (-1, 1)` winding positively. -/
def IsPositiveAnnDisc (φ : C(I × I, Ann)) : Prop :=
  IsEmbedding φ ∧ ∃ Θ : C(I × I, ℝ), (∀ p, Circle.exp (Θ p) = (φ p).1) ∧ WindsPos (annLift φ Θ)

theorem annLift_injective {φ : I × I → Ann} (hφ : Function.Injective φ) {Θ : I × I → ℝ}
    (hΘ : ∀ p, Circle.exp (Θ p) = (φ p).1) : Function.Injective (annLift φ Θ) := by
  intro p q h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [annLift, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at hre him
  exact hφ (Prod.ext (by rw [← hΘ p, ← hΘ q, hre]) (Subtype.ext him))

theorem isPositiveAnnDisc_isotopy (H : C(I × (I × I), Ann)) (hH : ∀ t, IsEmbedding (H.curry t))
    (h0 : IsPositiveAnnDisc (H.curry 0)) : IsPositiveAnnDisc (H.curry 1) := by
  obtain ⟨-, Θ, hΘ, hw⟩ := h0
  let K : C(I × (I × I), Circle) := ⟨fun x => (H x).1, continuous_fst.comp H.continuous⟩
  have K_0 : ∀ p, K (0, p) = Circle.exp (Θ p) := fun p => (hΘ p).symm
  let L := isCoveringMap_circleExp.liftHomotopy K Θ K_0
  have hL : ∀ x, Circle.exp (L x) = K x := fun x =>
    congr_fun (isCoveringMap_circleExp.liftHomotopy_lifts K Θ K_0) x
  let F : C(I × (I × I), ℂ) := ⟨fun x => L x + ((H x).2 : ℝ) * Complex.I,
    (Complex.continuous_ofReal.comp L.continuous).add ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp (continuous_snd.comp H.continuous))).mul continuous_const)⟩
  have hF : ∀ t, Function.Injective (F.curry t) := fun t =>
    annLift_injective (φ := H.curry t) (Θ := fun p => L (t, p)) (hH t).injective fun p => hL (t, p)
  have hF0 : (F.curry 0 : I × I → ℂ) = annLift (H.curry 0) Θ := funext fun p => by
    simp only [ContinuousMap.curry_apply, ContinuousMap.coe_mk, F, annLift, L,
      isCoveringMap_circleExp.liftHomotopy_zero]
  exact ⟨hH 1, L.comp ⟨fun p => (1, p), continuous_const.prodMk continuous_id⟩, fun p => hL (1, p),
    windsPos_isotopy F hF (hF0 ▸ hw)⟩

theorem not_isPositiveAnnDisc_swap {φ : C(I × I, Ann)} (h : IsPositiveAnnDisc φ) :
    ¬IsPositiveAnnDisc (φ.comp ⟨Prod.swap, continuous_swap⟩) := by
  rintro ⟨-, Θ', hΘ', hw'⟩
  obtain ⟨hφ, Θ, hΘ, hw⟩ := h
  have hm : ∀ p, ∃ m : ℤ, Θ' p - Θ p.swap = m * (2 * π) := fun p =>
    exists_sub_eq_zmul ((hΘ' p).trans (hΘ p.swap).symm)
  obtain ⟨m, hm0⟩ := hm sqCenter
  have hc : ∀ p, Θ' p = Θ p.swap + m * (2 * π) := fun p => by
    have := eq_of_forall_mem_zmul' (Θ'.continuous.sub (Θ.continuous.comp continuous_swap)) hm p
      sqCenter
    simp only [Pi.sub_apply, Function.comp_apply] at this
    linarith
  have he : annLift (φ.comp ⟨Prod.swap, continuous_swap⟩) Θ' =
      fun p => (annLift φ Θ ∘ Prod.swap) p + ((m * (2 * π) : ℝ) : ℂ) := funext fun p => by
    simp only [annLift, hc, Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Complex.ofReal_add]
    ring
  rw [he, windsPos_add_const] at hw'
  exact not_windsPos_swap (annLift_injective hφ.injective hΘ) hw hw'

/-- The disc `(s, t) ↦ (z e^{ies}, r + et)` of the annulus. -/
def annDisc (z : Circle) (r e : ℝ) (h : ∀ t ∈ Icc (0 : ℝ) 1, r + e * t ∈ Ioo (-1 : ℝ) 1) :
    C(I × I, Ann) :=
  ⟨fun p => (z * Circle.exp (e * p.1), ⟨r + e * p.2, h _ p.2.2⟩),
    (continuous_const.mul ((map_continuous Circle.exp).comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).prodMk
      ((continuous_const.add (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩

theorem isPositiveAnnDisc_annDisc (z : Circle) (r e : ℝ) (h) (he : e ≠ 0) (he' : |e| < 1) :
    IsPositiveAnnDisc (annDisc z r e h) := by
  refine ⟨((annDisc z r e h).continuous.isClosedEmbedding fun p q hpq => ?_).isEmbedding,
    ⟨fun p => Complex.arg z + e * p.1,
      continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))⟩,
    fun p => ?_, ?_⟩
  · have h1 := congrArg Prod.fst hpq
    have h2 := congrArg (fun x : Ann => (x.2 : ℝ)) hpq
    simp only [annDisc, ContinuousMap.coe_mk, mul_right_inj, add_right_inj] at h1 h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hp1 := p.1.2
    have hq1 := q.1.2
    have hm0 : m = 0 := by
      by_contra hm0
      have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have hpi := two_le_pi
      have hb : |(m : ℝ) * (2 * π)| ≤ |e| := by
        rw [show (m : ℝ) * (2 * π) = e * (p.1 - q.1) by linarith, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg e)
          (abs_le.2 ⟨by linarith [hp1.1, hq1.2], by linarith [hp1.2, hq1.1]⟩)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hb
      nlinarith
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ he hm))
      (Subtype.ext (mul_left_cancel₀ he h2))
  · simp only [annDisc, ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_arg]
  · have : annLift (annDisc z r e h) (fun p => Complex.arg z + e * p.1) =
        fun p : I × I => ((Complex.arg z : ℂ) + r * Complex.I) +
          (e : ℂ) * ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I) := funext fun p => by
      simp only [annLift, annDisc, ContinuousMap.coe_mk, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    exact this ▸ windsPos_affine _ _

/-- The orientation of the annulus lifted from `ℝ × (-1, 1) ⊂ ℂ`. -/
def annOrientation : DiscOrientation Ann where
  discs := {φ | IsPositiveAnnDisc φ}
  isEmbedding _ h := h.1
  isotopy_mem H hH h0 := isPositiveAnnDisc_isotopy H hH h0
  covers x := by
    have h : ∀ t ∈ Icc (0 : ℝ) 1, (x.2 : ℝ) + (1 - x.2) / 2 * t ∈ Ioo (-1 : ℝ) 1 := fun t ht =>
      ⟨by nlinarith [x.2.2.1, x.2.2.2, ht.1], by nlinarith [x.2.2.2, ht.2]⟩
    have he : 0 < (1 - (x.2 : ℝ)) / 2 := by linarith [x.2.2.2]
    refine ⟨annDisc x.1 x.2 _ h, isPositiveAnnDisc_annDisc _ _ _ h he.ne'
      (by rw [abs_of_pos he]; linarith [x.2.2.1]), ?_⟩
    have : annDisc x.1 x.2 _ h (0, 0) = x :=
      Prod.ext (by simp only [annDisc, ContinuousMap.coe_mk, Icc.coe_zero, mul_zero,
        Circle.exp_zero, mul_one, add_zero, Subtype.coe_eta, Prod.mk.eta])
      (Subtype.ext (by simp only [annDisc, ContinuousMap.coe_mk, Icc.coe_zero, mul_zero,
        Circle.exp_zero, mul_one, add_zero, Subtype.coe_eta, Prod.mk.eta]))
    rw [this]
  swap_notMem _ h := not_isPositiveAnnDisc_swap h

theorem continuous_circle_inv : Continuous fun z : Circle => z⁻¹ := by fun_prop

/-- The lower closed half `S¹ × (-1, 0]` of the annulus. -/
def annLower : Set Ann := {p | (p.2 : ℝ) ≤ 0}

/-- The upper closed half `S¹ × [0, 1)` of the annulus. -/
def annUpper : Set Ann := {p | 0 ≤ (p.2 : ℝ)}

/-- The point `0` of `(-1, 1)`. -/
def annZero : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- The core circle `S¹ × {0}`. -/
def annCore : C(Circle, Ann) := ⟨fun z => (z, annZero), continuous_id.prodMk continuous_const⟩

/-- The fold map from the two halves to the annulus. -/
def annCut : C(annLower ⊕ annUpper, Ann) :=
  ⟨Sum.elim Subtype.val Subtype.val, continuous_subtype_val.sumElim continuous_subtype_val⟩

/-- `γ₊`: the core circle in the upper half, parallel to `γ`. -/
def annPlus : C(Circle, annLower ⊕ annUpper) :=
  ⟨fun z => Sum.inr ⟨(z, annZero), le_refl (0 : ℝ)⟩,
    continuous_inr.comp ((continuous_id.prodMk continuous_const).subtype_mk _)⟩

/-- `γ₋`: the core circle in the lower half, reversed. -/
def annMinus : C(Circle, annLower ⊕ annUpper) :=
  ⟨fun z => Sum.inl ⟨(z⁻¹, annZero), le_refl (0 : ℝ)⟩,
    continuous_inl.comp ((continuous_circle_inv.prodMk continuous_const).subtype_mk _)⟩

/-- The collar `S¹ × [0, 1)` of `γ₊`. -/
def annUpperHomeo : Circle × Ico (0 : ℝ) 1 ≃ₜ annUpper where
  toFun p := ⟨(p.1, ⟨p.2, by linarith [p.2.2.1], p.2.2.2⟩), p.2.2.1⟩
  invFun q := (q.1.1, ⟨q.1.2, q.2, q.1.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)

/-- The collar `(z, t) ↦ (z⁻¹, -t)` of `γ₋`. -/
def annLowerHomeo : Circle × Ico (0 : ℝ) 1 ≃ₜ annLower where
  toFun p := ⟨(p.1⁻¹, ⟨-p.2, by linarith [p.2.2.2], by linarith [p.2.2.1]⟩),
    neg_nonpos.2 p.2.2.1⟩
  invFun q := (q.1.1⁻¹, ⟨-q.1.2, neg_nonneg.2 q.2, by linarith [q.1.2.2.1]⟩)
  left_inv p := Prod.ext (inv_inv _) (Subtype.ext (neg_neg _))
  right_inv q := Subtype.ext (Prod.ext (inv_inv _) (Subtype.ext (neg_neg _)))
  continuous_toFun := ((continuous_circle_inv.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)).subtype_mk _
  continuous_invFun :=
    (continuous_circle_inv.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).neg.subtype_mk _)

theorem annCut_eq_iff (p : annLower) (q : annUpper) :
    (p : Ann) = q ↔ ∃ z, p = ⟨(z, annZero), le_refl (0 : ℝ)⟩ ∧
      q = ⟨(z, annZero), le_refl (0 : ℝ)⟩ := by
  constructor
  · intro h
    have hq : ((q : Ann).2 : ℝ) ≤ 0 := h ▸ p.2
    have h0 : ((q : Ann).2 : ℝ) = 0 := le_antisymm hq q.2
    refine ⟨(q : Ann).1, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [h]; exact Prod.ext rfl (Subtype.ext h0)
    · exact Prod.ext rfl (Subtype.ext h0)
  · rintro ⟨z, rfl, rfl⟩
    rfl

/-- The annulus `S¹ × (-1, 1)` cut along its core circle `S¹ × {0}` into its closed halves, `γ₊`
on the upper side (on the left of the core for the orientation), `γ₋` on the lower side reversed. -/
theorem isCutAlongLoop_annulus :
    Topology.IsCutAlongLoop annOrientation annCore annCut annPlus annMinus := by
  have hI : ∀ e : ℝ, |e| = 1 / 2 → ∀ t ∈ Icc (0 : ℝ) 1, 0 + e * t ∈ Ioo (-1 : ℝ) 1 :=
    fun e he t ht => by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 he with rfl | rfl <;>
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  refine ⟨(annCore.continuous.isClosedEmbedding fun a b h => congrArg Prod.fst h).isEmbedding,
    ?_, annPlus.continuous.isClosedEmbedding fun a b h => ?_,
    annMinus.continuous.isClosedEmbedding fun a b h => ?_, ?_, ContinuousMap.ext fun _ => rfl,
    fun _ => rfl, ?_, fun p => Sum.inr (annUpperHomeo p), fun p => Sum.inl (annLowerHomeo p),
    IsOpenEmbedding.inr.comp annUpperHomeo.isOpenEmbedding,
    IsOpenEmbedding.inl.comp annLowerHomeo.isOpenEmbedding, fun _ => rfl,
    fun _ => congrArg Sum.inl (Subtype.ext (Prod.ext rfl (Subtype.ext neg_zero))), ?_, ?_⟩
  · refine IsClosedMap.isQuotientMap ?_ annCut.continuous fun p => ?_
    · exact (isClosed_le (continuous_subtype_val.comp continuous_snd)
        continuous_const).isClosedEmbedding_subtypeVal.isClosedMap.sumElim
        (isClosed_le continuous_const
          (continuous_subtype_val.comp continuous_snd)).isClosedEmbedding_subtypeVal.isClosedMap
    · rcases le_total ((p.2 : ℝ)) 0 with h | h
      exacts [⟨Sum.inl ⟨p, h⟩, rfl⟩, ⟨Sum.inr ⟨p, h⟩, rfl⟩]
  · exact congrArg Prod.fst (congrArg Subtype.val (Sum.inr_injective h))
  · exact inv_injective (congrArg Prod.fst (congrArg Subtype.val (Sum.inl_injective h)))
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inl_ne_inr hb
  · rintro (p | p) (q | q)
    · simp only [annCut, ContinuousMap.coe_mk, Sum.elim_inl, annPlus, annMinus, Sum.inl.injEq,
        reduceCtorEq, false_and, and_false, or_false, exists_false, Subtype.ext_iff]
    · simp only [annCut, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr, annPlus, annMinus,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, false_or, inv_inv, annCut_eq_iff]
    · simp only [annCut, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr, annPlus, annMinus,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_or, and_false, or_false, inv_inv,
        eq_comm (a := (p : Ann)), annCut_eq_iff]
      exact exists_congr fun _ => and_comm
    · simp only [annCut, ContinuousMap.coe_mk, Sum.elim_inr, annPlus, annMinus, Sum.inr.injEq,
        reduceCtorEq, false_and, and_false, or_false, exists_false, Subtype.ext_iff]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inl_ne_inr hb
  · rintro κ (rfl | rfl)
    · refine ⟨annDisc 1 0 (1 / 2) (hI _ (by norm_num)), isPositiveAnnDisc_annDisc _ _ _ _
        (by norm_num) (by rw [abs_lt]; constructor <;> norm_num), 1, 1 / 2,
        ⟨by norm_num, by norm_num⟩, fun p => Prod.ext rfl (Subtype.ext (zero_add _))⟩
    · refine ⟨annDisc 1 0 (-(1 / 2)) (hI _ (by norm_num)), isPositiveAnnDisc_annDisc _ _ _ _
        (by norm_num) (by rw [abs_lt]; constructor <;> norm_num), 1, 1 / 2,
        ⟨by norm_num, by norm_num⟩, fun p => Prod.ext ?_ (Subtype.ext ?_)⟩
      · show 1 * Circle.exp (-(1 / 2) * p.1) = (1 * Circle.exp (1 / 2 * p.1))⁻¹
        rw [one_mul, one_mul, neg_mul, Circle.exp_neg]
      · show 0 + -(1 / 2) * (p.2 : ℝ) = -(1 / 2 * p.2)
        ring

end Annulus

/-- The interval `[0, 1]`, to carry the topology in which `0` is also approached from the left
of `1`. -/
def HairCircle : Type := unitInterval

/-- The identity `[0, 1] → HairCircle`. -/
def HairCircle.of : unitInterval → HairCircle := id

instance : TopologicalSpace HairCircle where
  IsOpen U := IsOpen (HairCircle.of ⁻¹' U) ∧
    (HairCircle.of 0 ∈ U → HairCircle.of ⁻¹' U ∈ 𝓝[<] (1 : unitInterval))
  isOpen_univ := ⟨isOpen_univ, fun _ => univ_mem⟩
  isOpen_inter := fun s t hs ht =>
    ⟨hs.1.inter ht.1, fun h => inter_mem (hs.2 h.1) (ht.2 h.2)⟩
  isOpen_sUnion := fun s hs =>
    ⟨by
      rw [preimage_sUnion]
      exact isOpen_biUnion fun t ht => (hs t ht).1,
     fun ⟨t, ht, h0⟩ => mem_of_superset ((hs t ht).2 h0)
      (preimage_mono (subset_sUnion_of_mem ht))⟩

/-- The points `0` and `1` of `HairCircle` cannot be separated: it is not Hausdorff. -/
theorem not_t2Space_hairCircle : ¬ T2Space HairCircle := fun _ => by
  have hne : HairCircle.of 0 ≠ HairCircle.of 1 := fun e =>
    absurd (congrArg Subtype.val (show (0 : unitInterval) = 1 from e)) (by simp)
  obtain ⟨U, V, hU, hV, h0, h1, hUV⟩ := t2_separation hne
  have hU' : HairCircle.of ⁻¹' U ∈ 𝓝[<] (1 : unitInterval) := hU.2 h0
  have hV' : HairCircle.of ⁻¹' V ∈ 𝓝[<] (1 : unitInterval) :=
    nhdsWithin_le_nhds (hV.1.mem_nhds h1)
  have hbot : (∅ : Set unitInterval) ∈ 𝓝[<] (1 : unitInterval) := by
    have h := inter_mem hU' hV'
    rwa [← preimage_inter, hUV.inter_eq, preimage_empty] at h
  have hlt : (0 : unitInterval) < 1 := by
    first
      | exact zero_lt_one
      | exact (show (0 : ℝ) < 1 from zero_lt_one)
      | simp
  have hnb : (𝓝[<] (1 : unitInterval)).NeBot := by
    first
      | exact nhdsLT_neBot_of_exists_lt ⟨0, hlt⟩
      | exact nhdsWithin_Iio_neBot' ⟨0, hlt⟩ le_rfl
  exact hnb.ne (empty_mem_iff_bot.1 hbot)

/-- The annulus `HairCircle × [0, 1]` is not Hausdorff. -/
theorem not_t2Space_hairAnnulus : ¬ T2Space (HairCircle × unitInterval) := fun _ =>
  not_t2Space_hairCircle ⟨fun x y hxy => by
    have hne : ((x, 0) : HairCircle × unitInterval) ≠ (y, 0) := fun e =>
      hxy (congrArg Prod.fst e)
    obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hne
    have hc : Continuous fun z : HairCircle => ((z, 0) : HairCircle × unitInterval) :=
      continuous_id.prodMk continuous_const
    exact ⟨_, _, hU.preimage hc, hV.preimage hc, hx, hy, hUV.preimage _⟩⟩

end FockGoncharovSurfaceSanity
