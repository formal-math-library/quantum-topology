/-
Tests for ideal triangles developed in the hyperbolic plane with given shears.
-/
import Canon.Lemmas.Links2.ShearedTriangles
import Canon.Published2.ShearedTriangles
import Canon.Teichmuller.Shear.Sanity

/-!
# Tests for developments with given shears

* The developments of the universal covering of a surface are the immersions with shear parameters
  of the surface (`isShearCoordinates_iff`).
* The shear parameters are positive, they are determined by the development, and they do not change
  under isometries of the hyperbolic plane.  The mirror image of a development is not a development.
* For every `t > 0` there is an ideal square whose diagonal has the shear parameter `t`.
-/

namespace Published2.ShearedTriangles.Sanity

open Set Topology UpperHalfPlane Surface Teichmuller
open scoped MatrixGroups

variable {S F E F' E' : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E}
  {side : F' → Fin 3 → E'} {π : IdealRealization side → S} {φ : F' → F}

/-- A triangle of a covering surface glued from triangles lifts a face. -/
theorem isFaceLift_mk (hφ : ∀ p y, π (.mk side p y) = T.faceMap (φ p) y) (p : F') :
    IsFaceLift T π (φ p) (IdealRealization.mk side p) :=
  ⟨IdealRealization.continuous_mk side p, hφ p⟩

/-- Two triangles of a covering surface which lie over one face and have a common point, with the
same barycentric coordinates in both, are equal. -/
theorem mk_eq_mk (hπ : IsCoveringMap π) {f : F} {J J' : idealTriangle → IdealRealization side}
    (hJ : IsFaceLift T π f J) (hJ' : IsFaceLift T π f J') {y : idealTriangle} (h : J y = J' y) :
    J = J' := by
  have : PreconnectedSpace idealTriangle := inferInstance
  exact hπ.eq_of_comp_eq hJ.1 hJ'.1 (funext fun y => by simp [hJ.2, hJ'.2]) y h

/-- Every lift of a face is one of the triangles of the covering surface. -/
theorem exists_eq_mk (hπ : IsCoveringMap π) (hφ : ∀ p y, π (.mk side p y) = T.faceMap (φ p) y)
    {f : F} {J : idealTriangle → IdealRealization side} (hJ : IsFaceLift T π f J) :
    ∃ p, φ p = f ∧ J = IdealRealization.mk side p := by
  obtain ⟨p, y, hy⟩ := IdealRealization.exists_rep (J IdealRealization.centre)
  have h := hJ.2 IdealRealization.centre
  rw [← hy, hφ] at h
  obtain ⟨rfl, rfl⟩ := T.eq_of_faceMap_eq_of_pos (x := IdealRealization.centre)
    (fun _ => by norm_num [IdealRealization.centre]) h.symm
  exact ⟨p, rfl, mk_eq_mk hπ hJ (isFaceLift_mk hφ p) hy.symm⟩

/-- **The shear parameters of a surface.** Let the universal covering of a surface `S` with the
ideal triangulation `T` be glued from triangles, the triangle `p` lying over the face `φ p`.  Then
the developments of the universal covering are the immersions which define the shear parameters of
`S` in the official notion `Teichmuller.IsShearCoordinates`, where the boundary edges carry the
number `1`. -/
theorem isShearCoordinates_iff [SimplyConnectedSpace (IdealRealization side)]
    (hside : SideLeTwo side) (hπ : IsCoveringMap π) (hπ' : Function.Surjective π)
    (hφ : ∀ p y, π (.mk side p y) = T.faceMap (φ p) y) {dev : IdealRealization side → ℍ}
    {x : E → ℝ} {x' : E' → ℝ} (hx : ∀ p k, x' (side p k) = x (T.side (φ p) k)) :
    IsShearCoordinates T π dev x ↔
      IsShearDevelopment side x' dev ∧ (∀ e, 0 < x e) ∧ ∀ e, T.IsBoundaryEdge e → x e = 1 := by
  constructor
  · rintro ⟨-, ⟨hc, hi⟩, hpos, hb, hf, hn⟩
    refine ⟨⟨hc, hi, fun p k => ?_, fun p q k l hpq hs g hg => ?_⟩, hpos, hb⟩
    · exact (ShearSanity.exists_isStandardFace_iff _ 0 k).1 (hf _ _ (isFaceLift_mk hφ p))
    · have hJ := isFaceLift_mk hφ p
      have hJ' := isFaceLift_mk hφ q
      let t : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
      have hpt (j : Fin 3) : (sidePoint j t : Fin 3 → ℝ) j = 1 / 2 ∧
          (sidePoint j t : Fin 3 → ℝ) (j + 1) = 1 / 2 :=
        ⟨(sideAt_self j _).trans (by norm_num [t]), sideAt_add_one j _⟩
      have h₀ : IdealRealization.mk side p (sidePoint k t) =
          IdealRealization.mk side q (sidePoint l t) :=
        IdealRealization.mk_eq_mk_of_glued ⟨k, l, hpq, hs, sidePoint_add_two k t,
          sidePoint_add_two l t, (hpt l).1.trans (hpt k).2.symm, (hpt l).2.trans (hpt k).1.symm⟩
      have hface : T.faceMap (φ p) (sidePoint k t) = T.faceMap (φ q) (sidePoint l t) := by
        rw [← hφ, ← hφ, h₀]
      have hs' := side_eq_of_faceMap_eq T (sidePoint_add_two k t) (sidePoint_add_two l t) hface
      have hne : (φ p, k) ≠ (φ q, l) := fun h => by
        obtain ⟨h', rfl⟩ := Prod.mk.inj h
        have hmk := congrFun (mk_eq_mk hπ hJ (h' ▸ hJ') h₀) IdealRealization.centre
        rw [IdealRealization.mk_eq_mk_iff hside] at hmk
        rcases hmk with ⟨rfl, -⟩ | ⟨i, -, -, -, hi, -⟩
        · exact hpq rfl
        · norm_num [IdealRealization.centre] at hi
      obtain ⟨g', hg', hr⟩ := hn _ _ k l hne hs' _ _ hJ hJ' (IsFaceLift.eq_along_side hπ hne hs'
        hJ hJ' (sidePoint_add_two k t) (sidePoint_add_two l t) h₀)
      rw [hx, ← hr]
      exact congrArg range (funext fun y => IsStandardFace.smul_eq_smul hg hg' _)
  · rintro ⟨h, hpos, hb⟩
    refine ⟨⟨inferInstance, hπ, hπ'⟩, ⟨h.continuous, h.injOn⟩, hpos, hb, fun f J hJ => ?_,
      fun f f' k k' hne hs J J' hJ hJ' hagree => ?_⟩
    · obtain ⟨p, rfl, rfl⟩ := exists_eq_mk hπ hφ hJ
      exact h.exists_isStandardFace p 0
    · obtain ⟨p, rfl, rfl⟩ := exists_eq_mk hπ hφ hJ
      obtain ⟨q, rfl, rfl⟩ := exists_eq_mk hπ hφ hJ'
      obtain ⟨y, y', hy, hy', hyy⟩ := exists_glued_points T hne hs
      have hmk := hagree y y' hy hy' hyy
      rw [IdealRealization.mk_eq_mk_iff hside] at hmk
      obtain ⟨g, hg⟩ := h.exists_isStandardFace p k
      refine ⟨g, hg, ?_⟩
      rw [← hx]
      rcases hmk with ⟨rfl, rfl⟩ | ⟨i, j, hij, hs', hi, hj, -, -⟩
      · exact absurd (by rw [side_unique y.2 hy hy']) hne
      · obtain rfl := side_unique y.2 hy hi
        obtain rfl := side_unique y'.2 hy' hj
        exact h.range_eq p q k k' hij hs' g hg

section Glued

variable {side : F → Fin 3 → E} {dev : IdealRealization side → ℍ} {x x' : E → ℝ}

/-- The shear parameters are positive along the edges where two triangles meet. -/
theorem pos_of_isShearDevelopment (h : IsShearDevelopment side x dev) {p q : F} {k l : Fin 3}
    (hpq : (p, k) ≠ (q, l)) (hs : side p k = side q l) : 0 < x (side p k) := by
  obtain ⟨g, hg⟩ := h.exists_isStandardFace p k
  exact pos_of_range_eq_shearedTriangle (h.range_eq p q k l hpq hs g hg) IdealRealization.centre

/-- The development determines its shear parameters along the edges where two triangles meet. -/
theorem eq_of_isShearDevelopment (h : IsShearDevelopment side x dev)
    (h' : IsShearDevelopment side x' dev) {p q : F} {k l : Fin 3} (hpq : (p, k) ≠ (q, l))
    (hs : side p k = side q l) : x (side p k) = x' (side p k) := by
  obtain ⟨g, hg⟩ := h.exists_isStandardFace p k
  exact shearedTriangle_injective (pos_of_isShearDevelopment h hpq hs)
    (pos_of_isShearDevelopment h' hpq hs)
    ((h.range_eq p q k l hpq hs g hg).symm.trans (h'.range_eq p q k l hpq hs g hg))

/-- Only the numbers of the edges where two triangles meet matter. -/
theorem isShearDevelopment_congr (h : IsShearDevelopment side x dev)
    (hx : ∀ p q k l, (p, k) ≠ (q, l) → side p k = side q l → x (side p k) = x' (side p k)) :
    IsShearDevelopment side x' dev :=
  ⟨h.continuous, h.injOn, h.exists_isStandardFace, fun p q k l hpq hs g hg =>
    (h.range_eq p q k l hpq hs g hg).trans (congrArg _ (hx p q k l hpq hs))⟩

/-- The shear parameters do not change when the development is followed by an isometry. -/
theorem isShearDevelopment_smul (h : IsShearDevelopment side x dev) (A : SL(2, ℝ)) :
    IsShearDevelopment side x fun a => A • dev a := by
  refine ⟨(continuous_const_smul A).comp h.continuous, fun a => ?_, fun p k => ?_,
    fun p q k l hpq hs g hg => ?_⟩
  · obtain ⟨U, hU, hi⟩ := h.injOn a
    exact ⟨U, hU, fun b hb c hc hbc => hi hb hc (MulAction.injective A hbc)⟩
  · obtain ⟨g, hg⟩ := h.exists_isStandardFace p k
    exact ⟨g * A⁻¹, by simpa only [mul_smul, inv_smul_smul] using hg⟩
  · simp only [← mul_smul] at hg ⊢
    exact h.range_eq p q k l hpq hs (g * A) hg

/-- The mirror image of a development is not a development, since it reverses the orientation. -/
theorem not_isShearDevelopment_mirror [Nonempty F] (h : IsShearDevelopment side x dev)
    {dev' : IdealRealization side → ℍ} (hdev : ∀ a, (dev' a : ℂ) = -(starRingEnd ℂ) (dev a : ℂ)) :
    ¬ IsShearDevelopment side x' dev' := by
  intro h'
  obtain ⟨p⟩ := ‹Nonempty F›
  obtain ⟨g, hg⟩ := h.exists_isStandardFace p 0
  obtain ⟨g', hg'⟩ := h'.exists_isStandardFace p 0
  refine hg.not_mirror (fun y => mirrorConj_smul_coe g (hdev _)) (g' * (mirrorConj g)⁻¹) ?_
  simpa only [mul_smul, inv_smul_smul] using hg'

end Glued

section Square

/-- **The ideal square.** The two triangles of a square are glued along the diagonal `0` and
developed as the ideal triangles with the vertices `∞, -1, 0` and `∞, 0, t`.  The shear parameter of
the diagonal is `t`. -/
theorem isShearDevelopment_square_iff {dev : IdealRealization squareSide → ℍ} (hc : Continuous dev)
    (hi : Function.Injective dev) {t : ℝ} (ht : 0 < t)
    (h₀ : ∀ y, (dev (.mk squareSide 0 y) : ℂ) = idealPoint (-1) 0 y)
    (h₁ : ∀ y, (dev (.mk squareSide 1 y) : ℂ) = idealPoint 0 t y)
    (x : Fin 5 → ℝ) : IsShearDevelopment squareSide x dev ↔ x 0 = t := by
  have hside : SideLeTwo squareSide := by unfold SideLeTwo; decide
  let T := IdealTriangulation.ofSide squareSide (by decide) hside
  have key : ∀ p q k l, (p, k) ≠ (q, l) → squareSide p k = squareSide q l → squareSide p k = 0 := by
    decide
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_isStandardFace 0 2
    exact square_shear_eq (T := T) dev ht h₀ h₁ (pos_of_isShearDevelopment h (k := 2) (l := 0)
      (p := 0) (q := 1) (by decide) rfl) hg (h.range_eq 0 1 2 0 (by decide) rfl g hg)
  · intro hx
    have h := (ShearSanity.isShearCoordinates_square_iff T rfl dev hc hi t ht h₀ h₁
      ![t, 1, 1, 1, 1]).2 ⟨rfl, rfl, rfl, rfl, rfl⟩
    have := h.1.1
    refine isShearDevelopment_congr ((isShearCoordinates_iff (T := T) (φ := id) hside
      isCoveringMap_id Function.surjective_id (fun _ _ => rfl) fun _ _ => rfl).1 h).1
      fun p q k l hpq hs => ?_
    rw [key p q k l hpq hs, hx]
    rfl

/-- For every `t > 0` there is an ideal square with the shear parameter `t` along its diagonal. -/
theorem exists_isShearDevelopment_square {t : ℝ} (ht : 0 < t) :
    ∃ dev, ∀ x, IsShearDevelopment squareSide x dev ↔ x 0 = t :=
  ⟨squareDev t ht, isShearDevelopment_square_iff (continuous_squareDev t ht)
    (injective_squareDev t ht) ht (fun _ => rfl) fun _ => rfl⟩

end Square

end Published2.ShearedTriangles.Sanity
