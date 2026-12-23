/-
Tests for the 2-cells of the canonical decomposition.
-/
import Canon.Hyperbolic.CanonicalDecomposition.Sanity
import Canon.Lemmas.Links2.CanonicalDecomposition.CellOrbits
import Canon.Published2.CanonicalDecomposition.TwoCell

/-!
# Tests for the 2-cells of the canonical decomposition

* The 2-cells are the faces of the 3-cells.
* The vertices of a 2-cell span a plane of the Klein model, so no 3-cell is one.
* An ideal triangle on the boundary of an ideal octahedron is a 2-cell; one that cuts the octahedron
  in two is none.
* The group of the manifold permutes the 2-cells.
-/

namespace Published2.CanonicalDecomposition.TwoCellSanity

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells
open Hyperbolic.CanonicalDecompositionSanity SpineCalculus.EpsteinPenner
open Complex Matrix MatrixGroups Set
open scoped OnePoint

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {F P : Set (OnePoint ℂ)}

/-- A face of a 3-cell, cut out by a plane of the Klein model that has the 3-cell on one side, is
the set of common vertices with another 3-cell. -/
private theorem exists_inter_eq_face (hS : S.Γ ≤ orientationPreserving)
    (hP : S.IsCanonicalCell g P) {f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (h₁ : ∀ p ∈ P, 0 ≤ f (kleinPoint p))
    (h₂ : ∃ p ∈ P, f (kleinPoint p) ≠ 0) (h₃ : 3 ≤ {p ∈ P | f (kleinPoint p) = 0}.ncard) :
    ∃ P', S.IsCanonicalCell g P' ∧ P ≠ P' ∧ {p ∈ P | f (kleinPoint p) = 0} = P ∩ P' := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hP.1
  have hk := pos_of_isCanonicalCell hP
  obtain ⟨x, hx, rfl⟩ := exists_eq_cellPoints hS hP h hk
  obtain ⟨d, hd⟩ := exists_polar_eq (f.linear ∘ₗ kleinMap + f 0 • height)
  set T := cuspSites (hΓ := hS) hk h
  -- the value at the site of a cusp is a positive multiple of that of `f`
  have hval : ∀ v, T.value v d = height v.vec * f (kleinPoint (cuspPoint hS g v)) := fun v => by
    have e : kleinMap v.vec = height v.vec • kleinPoint (cuspPoint hS g v) := by
      rw [← klein_vec, klein, smul_inv_smul₀ (height_smul_ofKlein_kleinPoint v).1.ne']
    change polar v.vec d = _
    rw [polar_comm, hd, LinearMap.add_apply, LinearMap.comp_apply, e, map_smul,
      AffineMap.decomp' f]
    simp
    ring
  have hzero : ∀ v, T.value v d = 0 ↔ f (kleinPoint (cuspPoint hS g v)) = 0 := fun v => by
    rw [hval, mul_eq_zero, or_iff_right (height_smul_ofKlein_kleinPoint v).1.ne']
  have hF : {p ∈ cellPoints (hΓ := hS) h hk x | f (kleinPoint p) = 0} =
      cuspPoint hS g '' {v ∈ contact T x | T.value v d = 0} := by
    ext p
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hp⟩
      exact ⟨v, ⟨hv, (hzero v).2 hp⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hp⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, (hzero v).1 hp⟩
  rw [hF, ncard_image_of_injective _ (cuspPoint_injective h)] at h₃
  obtain ⟨_, ⟨v, hv, rfl⟩, h₂⟩ := h₂
  obtain ⟨t, -, hx', hneg, hinter⟩ := hx.exists_neighbour (d := d)
    (fun u => (vec_cuspSite_mem u).2.2) (fun e => h₂ ((hzero v).1 (e ▸ map_zero _)))
    (fun u hu => (hval u).symm ▸
      mul_nonneg (height_smul_ofKlein_kleinPoint u).1.le (h₁ _ ⟨u, hu, rfl⟩)) h₃
  refine ⟨_, (isCanonicalCell_iff_exists_isVertex (hΓ := hS) h hk hP.1 _).2 ⟨_, hx', rfl⟩,
    fun e => ?_, ?_⟩
  · have hmem : cuspPoint hS g v ∈ cellPoints (hΓ := hS) h hk (x + t • d) := e ▸ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, huv⟩ := hmem
    obtain rfl := cuspPoint_injective h huv
    exact h₂ (le_antisymm (nonpos_of_mul_nonpos_right ((hval u).symm.trans_le (hneg u hu))
      (height_smul_ofKlein_kleinPoint u).1) (h₁ _ ⟨u, hv, rfl⟩))
  · rw [hF, ← hinter, cellPoints, cellPoints, image_inter (cuspPoint_injective h)]

/-- **The 2-cells are the faces of the 3-cells**: the sets of at least three vertices of a 3-cell on
a plane of the Klein model that has the 3-cell on one side. -/
theorem isTwoCell_iff_face (hS : S.Γ ≤ orientationPreserving) : IsTwoCell S g F ↔
    3 ≤ F.ncard ∧ ∃ P, S.IsCanonicalCell g P ∧ ∃ f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ,
      (∀ p ∈ P, 0 ≤ f (kleinPoint p)) ∧ (∃ p ∈ P, f (kleinPoint p) ≠ 0) ∧
        F = {p ∈ P | f (kleinPoint p) = 0} := by
  refine and_congr_right fun hF => ⟨?_, ?_⟩
  · rintro ⟨P, P', hP, hP', hne, rfl⟩
    obtain ⟨f, h₁, -, h₂, p, hp, h₃⟩ := exists_separating_canonicalCell hS hP hP' hne
    exact ⟨P, hP, f, h₁, ⟨p, hp, h₃.ne'⟩, h₂.symm⟩
  · rintro ⟨P, hP, f, h₁, h₂, rfl⟩
    obtain ⟨P', hP', h⟩ := exists_inter_eq_face hS hP h₁ h₂ hF
    exact ⟨P, P', hP, hP', h⟩

/-- Points at infinity are determined by their points of the Klein model. -/
private theorem kleinPoint_injective : Function.Injective kleinPoint := fun p q h => by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have hpos : ∀ x : ℂ, 0 < normSq x + 1 := fun x => by nlinarith [normSq_nonneg x]
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe y =>
      simp [kleinPoint_infty, kleinPoint_coe, eq_div_iff (hpos y).ne'] at h₂
      linarith
  | coe x =>
    induction q using OnePoint.rec with
    | infty =>
      simp [kleinPoint_infty, kleinPoint_coe, div_eq_iff (hpos x).ne'] at h₂
      linarith
    | coe y =>
      simp only [kleinPoint_coe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        div_eq_div_iff (hpos x).ne' (hpos y).ne'] at h₀ h₁ h₂
      have e : normSq x = normSq y := by linarith
      rw [e] at h₀ h₁
      exact congrArg _ (Complex.ext (by linarith [mul_right_cancel₀ (hpos y).ne' h₀])
        (by linarith [mul_right_cancel₀ (hpos y).ne' h₁]))

/-- Three points of the unit sphere are not on a line. -/
private theorem linearIndependent_sub {p q r : OnePoint ℂ} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    LinearIndependent ℝ ![kleinPoint q - kleinPoint p, kleinPoint r - kleinPoint p] := by
  refine (LinearIndependent.pair_iff' (sub_ne_zero.2 (kleinPoint_injective.ne hpq.symm))).2
    fun t ht => ?_
  have hp := kleinPoint_mem_sphere p
  have hq := kleinPoint_mem_sphere q
  have hr := kleinPoint_mem_sphere r
  have h : ∀ j, kleinPoint r j = kleinPoint p j + t * (kleinPoint q j - kleinPoint p j) :=
    fun j => by
      have := congrFun ht j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      linarith
  have h0 : (kleinPoint q 0 - kleinPoint p 0) ^ 2 + (kleinPoint q 1 - kleinPoint p 1) ^ 2 +
      (kleinPoint q 2 - kleinPoint p 2) ^ 2 ≠ 0 := fun e => hpq (kleinPoint_injective (by
    ext j
    fin_cases j <;> simp <;> nlinarith [sq_nonneg (kleinPoint q 0 - kleinPoint p 0),
      sq_nonneg (kleinPoint q 1 - kleinPoint p 1), sq_nonneg (kleinPoint q 2 - kleinPoint p 2)]))
  have ht' : t * (t - 1) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right h0
    rw [h 0, h 1, h 2] at hr
    linear_combination hr - t * hq - (1 - t) * hp
  rcases mul_eq_zero.1 ht' with rfl | h1
  · exact hpr (kleinPoint_injective (funext fun j => by rw [h j]; ring))
  · exact hqr (kleinPoint_injective (funext fun j => by rw [h j, sub_eq_zero.1 h1]; ring))

/-- **The vertices of a 2-cell span a plane of the Klein model.** -/
theorem finrank_vectorSpan (hS : S.Γ ≤ orientationPreserving) (hF : IsTwoCell S g F) :
    Module.finrank ℝ (vectorSpan ℝ (kleinPoint '' F)) = 2 := by
  obtain ⟨hcard, P, P', hP, hP', hne, rfl⟩ := hF
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ :=
    (two_lt_ncard_iff (finite_of_ncard_pos (by omega))).1 hcard
  have hv : ∀ {u}, u ∈ P ∩ P' →
      kleinPoint u - kleinPoint p ∈ vectorSpan ℝ (kleinPoint '' (P ∩ P')) :=
    fun hu => vsub_mem_vectorSpan ℝ (mem_image_of_mem _ hu) (mem_image_of_mem _ hp)
  refine le_antisymm ?_ ?_
  · obtain ⟨f, -, -, hf, u, -, hu⟩ := exists_separating_canonicalCell hS hP hP' hne
    rw [← hf] at hp
    have hle : vectorSpan ℝ (kleinPoint '' (P ∩ P')) ≤ LinearMap.ker f.linear := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      rw [← hf] at ha hb
      change f.linear (kleinPoint a -ᵥ kleinPoint b) = 0
      rw [AffineMap.linearMap_vsub, ha.2, hb.2, vsub_self]
    have hlt : LinearMap.ker f.linear ≠ ⊤ := fun h => hu.ne' (by
      have : f.linear (kleinPoint u -ᵥ kleinPoint p) = 0 :=
        LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
      rwa [AffineMap.linearMap_vsub, hp.2, vsub_eq_sub, sub_zero] at this)
    have := Submodule.finrank_lt hlt
    have := Submodule.finrank_mono hle
    rw [Module.finrank_fin_fun] at *
    omega
  · have e : (vectorSpan ℝ (kleinPoint '' (P ∩ P'))).subtype ∘ ![⟨_, hv hq⟩, ⟨_, hv hr⟩] =
        ![kleinPoint q - kleinPoint p, kleinPoint r - kleinPoint p] := by
      ext i
      fin_cases i <;> rfl
    exact (Fintype.card_fin 2).symm.trans_le (LinearIndependent.of_comp _
      (e ▸ linearIndependent_sub hpq hpr hqr)).fintype_card_le_finrank

/-- No 3-cell is a 2-cell. -/
theorem not_isTwoCell_of_isCanonicalCell (hS : S.Γ ≤ orientationPreserving)
    (hP : S.IsCanonicalCell g P) : ¬ IsTwoCell S g P := fun h => by
  have := finrank_vectorSpan hS h
  rw [← direction_affineSpan, hP.2.choose_spec.2.2, AffineSubspace.direction_top, finrank_top,
    Module.finrank_fin_fun] at this
  omega

/-- The face `∞, 0, 1` of the ideal octahedron `∞, 0, 1, i, 1 + i, (1 + i)/2` is a 2-cell. -/
theorem isTwoCell_triangle :
    IsTwoCell picardModel (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos)
      {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)} := by
  refine (isTwoCell_iff_face picardModel_le_orientationPreserving).2 ⟨?_, _,
    isCanonicalCell_octahedron, (LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toAffineMap, ?_, ?_, ?_⟩
  · exact (ncard_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩).ge
  · simp [Picard.octahedronVertices, kleinPoint_infty, kleinPoint_coe, normSq_apply]
    norm_num
  · exact ⟨((I : ℂ) : OnePoint ℂ), by simp [Picard.octahedronVertices],
      by simp [kleinPoint_coe]⟩
  · ext p
    constructor
    · rintro (rfl | rfl | rfl) <;>
        simp [Picard.octahedronVertices, kleinPoint_infty, kleinPoint_coe]
    · rintro ⟨(rfl | rfl | rfl | rfl | rfl | rfl), h⟩ <;>
        simp [kleinPoint_coe, normSq_apply] at h ⊢ <;> norm_num at h

/-- The triangle of `∞`, `0` and `1 + i`, which cuts the octahedron in two, is no 2-cell. -/
theorem not_isTwoCell_triangle :
    ¬ IsTwoCell picardModel (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos)
      {∞, ((0 : ℂ) : OnePoint ℂ), ((1 + I : ℂ) : OnePoint ℂ)} := by
  -- a 3-cell with these vertices is the octahedron: its vertices `1` and `i` are on different sides
  have key : ∀ P, picardModel.IsCanonicalCell
      (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos) P →
      {∞, ((0 : ℂ) : OnePoint ℂ), ((1 + I : ℂ) : OnePoint ℂ)} ⊆ P →
        Picard.octahedronVertices = P := fun P hP hsub => by
    by_contra hne
    obtain ⟨f, hf, -, hf₀, p, hp, hpos⟩ := exists_separating_canonicalCell
      picardModel_le_orientationPreserving isCanonicalCell_octahedron hP hne
    have h0 : ∀ q ∈ ({∞, ((0 : ℂ) : OnePoint ℂ), ((1 + I : ℂ) : OnePoint ℂ)} :
        Set (OnePoint ℂ)), f (kleinPoint q) = 0 := fun q hq => by
      have : q ∈ Picard.octahedronVertices ∩ P := ⟨by
        rcases hq with rfl | rfl | rfl <;> simp [Picard.octahedronVertices], hsub hq⟩
      rw [← hf₀] at this
      exact this.2
    obtain ⟨a, hlin⟩ : ∃ a : Fin 3 → ℝ, ∀ v, f v = v 0 * a 0 + v 1 * a 1 + v 2 * a 2 + f 0 :=
      ⟨fun i => f.linear fun j => if i = j then 1 else 0, fun v => by
        have := f.map_vadd 0 v
        rw [vadd_eq_add, add_zero, LinearMap.pi_apply_eq_sum_univ, Fin.sum_univ_three] at this
        exact this⟩
    have h₁ := hf ((1 : ℂ) : OnePoint ℂ) (by simp [Picard.octahedronVertices])
    have h₂ := hf ((I : ℂ) : OnePoint ℂ) (by simp [Picard.octahedronVertices])
    have h₃ := h0 ∞ (by simp)
    have h₄ := h0 ((0 : ℂ) : OnePoint ℂ) (by simp)
    have h₅ := h0 ((1 + I : ℂ) : OnePoint ℂ) (by simp)
    rw [hlin] at h₁ h₂ h₃ h₄ h₅ hpos
    simp [kleinPoint_infty, kleinPoint_coe, normSq_apply] at h₁ h₂ h₃ h₄ h₅
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kleinPoint_infty, kleinPoint_coe, normSq_apply] at hpos <;> norm_num at * <;> linarith
  rintro ⟨-, P, P', hP, hP', hne, e⟩
  exact hne ((key P hP (e.trans_subset inter_subset_left)).symm.trans
    (key P' hP' (e.trans_subset inter_subset_right)))

/-- The group of the manifold permutes the 2-cells. -/
theorem isTwoCell_image (hS : S.Γ ≤ orientationPreserving) {A : SL(2, ℂ)} (hA : moebius A ∈ S.Γ)
    (hF : IsTwoCell S g F) : IsTwoCell S g (moebiusAtInfinity A '' F) := by
  obtain ⟨hcard, P, P', hP, hP', hne, rfl⟩ := hF
  have hinj : Function.Injective (moebiusAtInfinity A) :=
    Function.LeftInverse.injective (g := moebiusAtInfinity A⁻¹) (moebiusAtInfinity_inv_apply A)
  exact ⟨hcard.trans_eq (ncard_image_of_injective _ hinj).symm, _, _,
    isCanonicalCell_image hS hA hP, isCanonicalCell_image hS hA hP', hinj.image_injective.ne hne,
    image_inter hinj⟩

end Published2.CanonicalDecomposition.TwoCellSanity
