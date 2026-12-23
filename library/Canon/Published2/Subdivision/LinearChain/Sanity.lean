/-
Tests for linear chains and their cone, subdivision and homotopy operators.
-/
import Canon.AlgebraicTopology.SingularHomology.BarycentricSubdivision
import Canon.Lemmas.Links2.Subdivision.Singular
import Canon.Published2.Subdivision.LinearChain
import Canon.Published2.Subdivision.LinearSimplex.Sanity
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Tests for linear chains

The boundary has square zero, and the cones contract the augmented complex.  The subdivision of a
segment and of a triangle, and the chains by which the homotopy joins a point and a segment to their
subdivisions, are written out.  The linear chains are a subgroup of the singular chains.  All
operators agree with those of the library's file on barycentric subdivision.
-/

namespace Published2.LinearChain.Sanity

universe u v w

open Finsupp

section Algebra

variable {E : Type u} {Y : Set E} {n : ℕ}

/-- Example. The boundary of a segment. -/
theorem boundary_segment (a b : Y) :
    boundary Y 0 (single ![a, b] 1) = single ![b] 1 - single ![a] 1 := by
  have h0 : Fin.removeNth 0 ![a, b] = ![b] := List.ofFn_inj.1 rfl
  have h1 : Fin.removeNth 1 ![a, b] = ![a] := List.ofFn_inj.1 rfl
  rw [boundary_single, Fin.sum_univ_two, h0, h1, sub_eq_add_neg, ← single_neg]
  norm_num

/-- Example. The boundary of a triangle. -/
theorem boundary_triangle (a b c : Y) :
    boundary Y 1 (single ![a, b, c] 1) =
      single ![b, c] 1 - single ![a, c] 1 + single ![a, b] 1 := by
  have h0 : Fin.removeNth 0 ![a, b, c] = ![b, c] := List.ofFn_inj.1 rfl
  have h1 : Fin.removeNth 1 ![a, b, c] = ![a, c] := List.ofFn_inj.1 rfl
  have h2 : Fin.removeNth 2 ![a, b, c] = ![a, b] := List.ofFn_inj.1 rfl
  rw [boundary_single, Fin.sum_univ_three, h0, h1, h2, sub_eq_add_neg, ← single_neg]
  norm_num

/-- Property. The boundary of a boundary is zero. -/
theorem boundary_comp_boundary : boundary Y n ∘ₗ boundary Y (n + 1) = 0 :=
  LinearMap.ext boundary_boundary

/-- Example. The augmentation of a point is one. -/
theorem augmentation_point (a : Y) : augmentation Y (single ![a] 1) = 1 := by
  rw [augmentation, linearCombination_single, one_smul]

/-- Property. The augmentation vanishes on boundaries. -/
theorem augmentation_comp_boundary : augmentation Y ∘ₗ boundary Y 0 = 0 := by
  refine TupleComplex.hom_ext fun w => ?_
  have hw : w = ![w 0, w 1] := List.ofFn_inj.1 rfl
  rw [LinearMap.comp_apply, hw, boundary_segment, map_sub, augmentation_point, augmentation_point,
    sub_self, LinearMap.zero_apply]

/-- Example. The cone on a segment. -/
theorem cone_segment (p a b : Y) : cone p 1 (single ![a, b] 1) = single ![p, a, b] 1 :=
  cone_single p _ 1

/-- Property. The boundary of a cone in positive dimensions: the cone operator contracts the
complex. -/
theorem boundary_cone_succ (b : Y) (c : LinearChain Y (n + 1)) :
    boundary Y (n + 1) (cone b (n + 1) c) = c - cone b n (boundary Y n c) :=
  boundary_cone b c

/-- Property. The boundary of a cone in dimension zero. -/
theorem boundary_cone_zero (b : Y) (c : LinearChain Y 0) :
    boundary Y 0 (cone b 0 c) = c - augmentation Y c • single ![b] 1 := by
  suffices h : boundary Y 0 ∘ₗ cone b 0 =
      LinearMap.id - (augmentation Y).smulRight (single ![b] 1) from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  have hw : w = ![w 0] := List.ofFn_inj.1 rfl
  rw [LinearMap.comp_apply, hw, cone_single, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, augmentation_point, one_smul]
  exact boundary_segment b _

variable {F : Type v} {Z : Set F} {G : Type w} {W : Set G}

/-- Example. The image of a segment. -/
theorem map_segment (f : Y → Z) (a b : Y) : map f 1 (single ![a, b] 1) = single ![f a, f b] 1 := by
  rw [map_single]
  exact congrArg (single · 1) (List.ofFn_inj.1 rfl)

/-- Property. The induced maps form a functor. -/
theorem map_comp (g : Z → W) (f : Y → Z) : map (g ∘ f) n = map g n ∘ₗ map f n :=
  lmapDomain_comp ℤ ℤ (f ∘ ·) (g ∘ ·)

/-- Property. The induced maps are chain maps. -/
theorem boundary_comp_map (f : Y → Z) : boundary Z n ∘ₗ map f (n + 1) = map f n ∘ₗ boundary Y n :=
  LinearMap.ext fun c => (map_boundary f c).symm

end Algebra

section Subdivision

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {Y : Set E} (hY : Convex ℝ Y) {n : ℕ}

/-- Example. The barycentre of a segment is its midpoint. -/
theorem barycentre_segment (a b : Y) : (barycentre hY ![a, b] : E) = midpoint ℝ (a : E) b := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add]
  change ∑ i, (((1 : ℕ) : ℝ) + 1)⁻¹ • ((![a, b] i : Y) : E) = _
  rw [Fin.sum_univ_two]
  norm_num

/-- Property. The barycentre is the mean of the vertices. -/
theorem smul_barycentre (w : Fin (n + 1) → Y) :
    ((n : ℝ) + 1) • (barycentre hY w : E) = ∑ i, (w i : E) := by
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  change ((n : ℝ) + 1) • ∑ i, ((n : ℝ) + 1)⁻¹ • (w i : E) = _
  rw [← Finset.smul_sum, smul_inv_smul₀ h]

/-- Example. Subdivision fixes the chains of dimension zero. -/
theorem subdivision_zero (c : LinearChain Y 0) : subdivision hY 0 c = c := rfl

/-- Example. The subdivision of a segment with midpoint `m` consists of its two halves. -/
theorem subdivision_segment {a b m : Y} (hm : m = barycentre hY ![a, b]) :
    subdivision hY 1 (single ![a, b] 1) = single ![m, b] 1 - single ![m, a] 1 := by
  rw [subdivision_single, boundary_segment, subdivision_zero, map_sub, cone_single, cone_single, hm]
  rfl

/-- Example. The subdivision of a triangle consists of six triangles. -/
theorem subdivision_triangle {a b c p q r m : Y} (hp : p = barycentre hY ![b, c])
    (hq : q = barycentre hY ![a, c]) (hr : r = barycentre hY ![a, b])
    (hm : m = barycentre hY ![a, b, c]) :
    subdivision hY 2 (single ![a, b, c] 1) =
      single ![m, p, c] 1 - single ![m, p, b] 1 - (single ![m, q, c] 1 - single ![m, q, a] 1) +
        (single ![m, r, b] 1 - single ![m, r, a] 1) := by
  rw [subdivision_single, boundary_triangle, map_add, map_sub, subdivision_segment hY hp,
    subdivision_segment hY hq, subdivision_segment hY hr]
  simp only [map_add, map_sub, cone_single, hm]
  rfl

/-- Example. A segment with different ends is not its own subdivision. -/
theorem subdivision_segment_ne {a b : Y} (h : a ≠ b) :
    subdivision hY 1 (single ![a, b] 1) ≠ single ![a, b] 1 := by
  intro h1
  rw [subdivision_segment hY rfl] at h1
  have h2 : barycentre hY ![a, b] ≠ a := fun h3 => h <| Subtype.ext <| by
    have h4 := barycentre_segment hY a b
    rw [h3] at h4
    exact (left_eq_midpoint_iff ℝ).1 h4
  have h3 (c : Y) : ![a, b] ≠ ![barycentre hY ![a, b], c] := fun h4 => h2 (congrFun h4 0).symm
  have h4 := DFunLike.congr_fun h1 ![a, b]
  rw [Finsupp.sub_apply, single_eq_of_ne (h3 b), single_eq_of_ne (h3 a), single_eq_same] at h4
  norm_num at h4

/-- Property. Subdivision is a chain map. -/
theorem boundary_comp_subdivision :
    boundary Y n ∘ₗ subdivision hY (n + 1) = subdivision hY n ∘ₗ boundary Y n :=
  LinearMap.ext (boundary_subdivision hY)

/-- Example. The operator `T` joins a point to itself by the constant segment. -/
theorem subdivisionHomotopy_point (a : Y) :
    subdivisionHomotopy hY 0 (single ![a] 1) = single ![a, a] 1 := by
  rw [subdivisionHomotopy, linearCombination_single, one_smul, cone_single, barycentre_zero]
  rfl

/-- Example. The operator `T` on a segment with midpoint `m`. -/
theorem subdivisionHomotopy_segment {a b m : Y} (hm : m = barycentre hY ![a, b]) :
    subdivisionHomotopy hY 1 (single ![a, b] 1) =
      single ![m, a, b] 1 - (single ![m, b, b] 1 - single ![m, a, a] 1) := by
  rw [subdivisionHomotopy_single, boundary_segment, map_sub (subdivisionHomotopy hY 0),
    subdivisionHomotopy_point, subdivisionHomotopy_point]
  simp only [map_sub, cone_single, hm]
  rfl

/-- Property. The operator `T` is a chain homotopy from subdivision to the identity. -/
theorem boundary_comp_subdivisionHomotopy :
    boundary Y (n + 1) ∘ₗ subdivisionHomotopy hY (n + 1) +
        subdivisionHomotopy hY n ∘ₗ boundary Y n =
      LinearMap.id - subdivision hY (n + 1) :=
  LinearMap.ext (boundary_subdivisionHomotopy hY)

end Subdivision

section Simplices

open CategoryTheory Opposite Simplicial

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E} (hY : Convex ℝ Y) {n : ℕ}

/-- Example. The identity map of a segment, as a linear chain. -/
theorem identity_segment : identity 1 = single ![stdSimplex.vertex 0, stdSimplex.vertex 1] 1 :=
  congrArg (single · 1) (List.ofFn_inj.1 rfl)

/-- Property. The singular chain of a linear simplex is this simplex, followed by the map. -/
theorem pushforward_simplex (R : Type v) [CommRing R] {X : Type w} [TopologicalSpace X]
    (f : C(Y, X)) (w : Fin (n + 1) → Y) :
    pushforward R hY f n (single w 1) =
      (single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm (f.comp (simplex hY w))) 1 :
        (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) :=
  pushforward_single R hY f w

/-- Example. The identity linear simplex is the identity map of the standard simplex. -/
theorem pushforward_identity_id (n : ℕ) :
    pushforward ℤ (convex_stdSimplex ℝ _) (ContinuousMap.id _) n (identity n) =
      (single (((TopCat.of (stdSimplex ℝ (Fin (n + 1)))).toSSetObjEquiv (op ⦋n⦌)).symm
        (ContinuousMap.id _)) 1 :
        (TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin (n + 1))))) _⦋n⦌ →₀ ℤ) := by
  have h := SingularChain.pushforward_identity ℤ
    (((TopCat.of (stdSimplex ℝ (Fin (n + 1)))).toSSetObjEquiv (op ⦋n⦌)).symm (ContinuousMap.id _))
  rwa [Equiv.apply_symm_apply] at h

/-- Property. The linear chains are a subgroup of the integral singular chains. -/
theorem pushforward_id_injective :
    Function.Injective (pushforward ℤ hY (ContinuousMap.id Y) n) := by
  have h : pushforward ℤ hY (ContinuousMap.id Y) n = (lmapDomain ℤ ℤ fun w =>
      ((TopCat.of Y).toSSetObjEquiv (op ⦋n⦌)).symm (simplex hY w) :
      LinearChain Y n →ₗ[ℤ] (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ →₀ ℤ) :=
    TupleComplex.hom_ext fun w => (pushforward_single ℤ hY _ w).trans <|
      (mapDomain_single
        (f := fun w => ((TopCat.of Y).toSSetObjEquiv (op ⦋n⦌)).symm (simplex hY w))).symm
  rw [h]
  exact mapDomain_injective ((Equiv.injective _).comp (SimplexSanity.simplex_injective hY))

/-- Property. The inclusion in the singular chains is compatible with the boundary. -/
theorem d_comp_pushforward (R : Type v) [CommRing R] {X : Type w} [TopologicalSpace X] (f : C(Y, X))
    (c : LinearChain Y (n + 1)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom
        (pushforward R hY f (n + 1) c) = pushforward R hY f n (boundary Y n c) :=
  d_pushforward R hY f c

end Simplices

section Library

variable {E : Type u} {Y : Set E} {n : ℕ}

/-- The boundary in the library's complex of linear chains is the boundary of ordered tuples. -/
private theorem library_boundary (k : ℕ) :
    _root_.LinearChain.boundary Y k = TupleComplex.bdry Y k := by
  refine TupleComplex.hom_ext fun w => ?_
  rw [TupleComplex.bdry_single, _root_.LinearChain.boundary, linearCombination_single, one_smul]
  rfl

/-- Link. The boundary is the one of the library's complex of linear chains, where the degree counts
vertices. -/
theorem boundary_eq_library : boundary Y n = _root_.LinearChain.boundary Y (n + 1) :=
  (boundary_eq_bdry Y n).trans (library_boundary _).symm

/-- Link. The cone operator is that of the library. -/
theorem cone_eq_library (b : Y) : cone b n = _root_.LinearChain.cone b (n + 1) :=
  rfl

variable [AddCommGroup E] [Module ℝ E] (hY : Convex ℝ Y)

/-- Link. The barycentre is that of the library. -/
theorem barycentre_eq_library (w : Fin (n + 1) → Y) :
    barycentre hY w = _root_.LinearChain.barycenter hY w := by
  refine Subtype.ext ?_
  change ∑ i, ((n : ℝ) + 1)⁻¹ • (w i : E) = Finset.univ.centerMass _ _
  simp [Finset.centerMass, Finset.smul_sum]

/-- Link. Barycentric subdivision of linear chains is that of the library. -/
theorem subdivision_eq_library : subdivision hY n = _root_.LinearChain.subdivision hY (n + 1) := by
  suffices h : ∀ k, TupleComplex.sd (fun _ w => barycentre hY w) k =
      _root_.LinearChain.subdivision hY k from (subdivision_eq_sd hY n).trans (h _)
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    refine TupleComplex.hom_ext fun w => ?_
    rw [TupleComplex.sd_single, ih, barycentre_eq_library, ← library_boundary]
    refine Eq.symm ((linearCombination_single ℤ 1 w).trans ?_)
    exact one_smul ℤ _

/-- Link. The operator `T` on linear chains is that of the library. -/
theorem subdivisionHomotopy_eq_library :
    subdivisionHomotopy hY n = _root_.LinearChain.subdivisionHomotopy hY (n + 1) := by
  suffices h : ∀ k, TupleComplex.hty (fun _ w => barycentre hY w) k =
      _root_.LinearChain.subdivisionHomotopy hY k from (subdivisionHomotopy_eq_hty hY n).trans (h _)
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    refine TupleComplex.hom_ext fun w => ?_
    rw [TupleComplex.hty_single, ih, barycentre_eq_library, ← library_boundary]
    refine Eq.symm ((linearCombination_single ℤ 1 w).trans ?_)
    exact one_smul ℤ _

end Library

end Published2.LinearChain.Sanity
