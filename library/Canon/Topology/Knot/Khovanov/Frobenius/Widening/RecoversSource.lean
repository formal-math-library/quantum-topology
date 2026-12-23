import Mathlib.Analysis.Normed.Module.Connected
import Canon.Topology.Knot.Khovanov.Frobenius.Sanity

noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  ClosedOrientedManifold Khovanov
open scoped TensorProduct
universe u
namespace Khovanov.FrobeniusSanity
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M]

/-- `S^i_j`, here a cobordism `W` with `W.IsElementary j i`, is the unit sphere `S² ⊂ ℝ³` minus
`j + i` disjoint open discs of radius `r < 1/2`: its surface is homeomorphic, by a topological
embedding, onto that set, the `j` incoming circles bounding the discs labelled by `Fin j` and the
`i` outgoing circles those labelled by `Fin i`. That the set is one piece is
`isElementary_connectedSpace`; it has genus `0`, the minimal possible genus.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, Figure 2, pdf p. 8.
Catalogue: qt-not-elementary-cobordism-notation-s-i-j. -/
theorem isElementary_eq_sphere_diff_balls {Y₀ Y₁ : ClosedOrientedManifold.{u} 1}
    {W : Cobordism Y₀ Y₁} {i j : ℕ} (h : W.IsElementary j i) :
    ∃ (f : W.W → EuclideanSpace ℝ (Fin (1 + 2)))
      (c : Fin j ⊕ Fin i → EuclideanSpace ℝ (Fin (1 + 2))) (r : ℝ),
      Topology.IsEmbedding f ∧ 0 < r ∧ r < 1 / 2 ∧ (∀ β, c β ∈ Metric.sphere 0 1) ∧
      (∀ β γ, β ≠ γ → 2 * r < dist (c β) (c γ)) ∧
      Set.range f = Metric.sphere 0 1 \ ⋃ β, Metric.ball (c β) r ∧
      Set.range (f ∘ W.inclIn) =
        ⋃ α : Fin j, Metric.sphere 0 1 ∩ Metric.sphere (c (.inl α)) r ∧
      Set.range (f ∘ W.inclOut) =
        ⋃ α : Fin i, Metric.sphere 0 1 ∩ Metric.sphere (c (.inr α)) r := by
  obtain ⟨f, c, r, hf, hr, hr2, hc, hsep, hrange, hin, hout⟩ := h
  have h0 : EuclideanSpace.single (0 : Fin (1 + 2)) (0 : ℝ) = 0 :=
    (PiLp.single_eq_zero_iff _ _).2 rfl
  refine ⟨f, c, r, hf.isEmbedding, hr, hr2, fun β => ?_, fun β γ hβγ => ?_, ?_, ?_, ?_⟩
  · simpa [h0] using hc β
  · rw [dist_eq_norm]; exact hsep β γ hβγ
  · rw [hrange]; ext x
    simp [h0, dist_eq_norm]
  · rw [hin]; ext x
    simp [h0, and_comm]
  · rw [hout]; ext x
    simp [h0, and_comm]

open Metric Set in
/-- A circle `S² ∩ S(c, r)` on the unit sphere of `ℝ³` about a point `c` of it, `0 < r < 2`, is
preconnected: it is the image of the circle of radius `√(1 - a²)` in the plane `c^⊥` under
`y ↦ a c + y`, `a = 1 - r²/2`.

See more: Khovanov, A functor-valued invariant of tangles, §2.1, Figure 2, pdf p. 8.
Catalogue: qt-not-elementary-cobordism-notation-s-i-j. -/
theorem isPreconnected_sphere_inter_sphere {c : EuclideanSpace ℝ (Fin (1 + 2))} (hc : ‖c‖ = 1)
    {r : ℝ} (hr0 : 0 < r) (hr : r < 2) :
    IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1 ∩ sphere c r) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 2))) = 2 + 1) := ⟨by simp⟩
  have hK : 1 < Module.rank ℝ (ℝ ∙ c)ᗮ := by
    rw [← Module.finrank_eq_rank, Submodule.finrank_orthogonal_span_singleton (n := 2) hc0]
    norm_num
  set a : ℝ := 1 - r ^ 2 / 2 with ha
  have ha2 : a ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> nlinarith
  have hS := (isPreconnected_sphere hK (0 : (ℝ ∙ c)ᗮ) (Real.sqrt (1 - a ^ 2))).image
    (fun y : (ℝ ∙ c)ᗮ => a • c + (y : EuclideanSpace ℝ (Fin (1 + 2)))) (by fun_prop)
  convert hS using 1
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    rw [mem_sphere_zero_iff_norm] at hx1
    rw [mem_sphere_iff_norm] at hx2
    have hxc : inner ℝ x c = a := by
      have := norm_sub_sq_real x c
      rw [hx1, hx2, hc] at this
      rw [ha]; linarith
    have hy : x - a • c ∈ (ℝ ∙ c)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hc, real_inner_comm, hxc]
      ring
    refine ⟨⟨x - a • c, hy⟩, ?_, by simp⟩
    rw [mem_sphere_zero_iff_norm, Submodule.coe_norm]
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [norm_sub_sq_real, hx1, real_inner_smul_right, hxc, norm_smul, hc, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  · rintro ⟨y, hy, rfl⟩
    rw [mem_sphere_zero_iff_norm, Submodule.coe_norm] at hy
    have hyc : inner ℝ c (y : EuclideanSpace ℝ (Fin (1 + 2))) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
    have hy2 : ‖(y : EuclideanSpace ℝ (Fin (1 + 2)))‖ ^ 2 = 1 - a ^ 2 := by
      rw [hy, Real.sq_sqrt (by linarith)]
    have hn : ‖a • c + (y : EuclideanSpace ℝ (Fin (1 + 2)))‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, hyc, norm_smul, hc, Real.norm_eq_abs,
        mul_one, sq_abs, hy2]
      ring
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have := norm_nonneg (a • c + (y : EuclideanSpace ℝ (Fin (1 + 2))))
      nlinarith
    · rw [mem_sphere_iff_norm]
      have h2 : ‖a • c + (y : EuclideanSpace ℝ (Fin (1 + 2))) - c‖ ^ 2 = r ^ 2 := by
        rw [norm_sub_sq_real, hn, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hc, real_inner_comm, hyc, ha]
        ring
      have := norm_nonneg (a • c + (y : EuclideanSpace ℝ (Fin (1 + 2))) - c)
      nlinarith

open Metric Set in
/-- The unit sphere of `ℝ³` minus finitely many open discs of radius `0 < r < 1` about points of
it, pairwise more than `2r` apart, is connected: nonempty, and a split of it into two closed parts
would, by the connected boundary circles, extend over the closed discs to a split of the sphere.

See more: Khovanov, A functor-valued invariant of tangles, §2.1, Figure 2, pdf p. 8.
Catalogue: qt-not-elementary-cobordism-notation-s-i-j. -/
theorem isConnected_sphere_diff_balls {ι : Type*} [Finite ι]
    (c : ι → EuclideanSpace ℝ (Fin (1 + 2))) {r : ℝ} (hc : ∀ β, ‖c β‖ = 1) (hr0 : 0 < r)
    (hr : r < 1) (hsep : ∀ β γ, β ≠ γ → 2 * r < dist (c β) (c γ)) :
    IsConnected (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1 \ ⋃ β, ball (c β) r) := by
  classical
  have hsph : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1) :=
    isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 1
  have hdisj : ∀ {β γ : ι} {x : EuclideanSpace ℝ (Fin (1 + 2))}, x ∈ closedBall (c β) r →
      x ∈ closedBall (c γ) r → β = γ := by
    intro β γ x hβ hγ
    by_contra hne
    have h1 := hsep β γ hne
    have h2 := dist_triangle_right (c β) (c γ) x
    rw [mem_closedBall, dist_comm] at hβ hγ
    linarith
  have hDc : ∀ β, IsClosed (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1 ∩ closedBall (c β) r) :=
    fun _ => isClosed_sphere.inter isClosed_closedBall
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have he : EuclideanSpace.single (0 : Fin (1 + 2)) (1 : ℝ) ∈
        sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1 := by
      simp
    obtain ⟨β, -⟩ := mem_iUnion.1 (h he)
    have hm : -c β ∈ sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1 := by simp [hc β]
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 (h hm)
    have hγβ : γ ≠ β := by
      rintro rfl
      rw [mem_ball, dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, hc] at hγ
      norm_num at hγ
      linarith
    obtain ⟨x, -, hxβ, hxT'⟩ := isPreconnected_closed_iff.1 hsph
      (sphere 0 1 ∩ closedBall (c β) r)
      (⋃ δ ∈ {δ | δ ≠ β}, sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1 ∩ closedBall (c δ) r)
      (hDc β) ((Set.toFinite _).isClosed_biUnion fun δ _ => hDc δ)
      (fun x hx => by
        obtain ⟨δ, hδ⟩ := mem_iUnion.1 (h hx)
        by_cases hδβ : δ = β
        · subst hδβ; exact Or.inl ⟨hx, ball_subset_closedBall hδ⟩
        · exact Or.inr (mem_iUnion₂.2 ⟨δ, hδβ, hx, ball_subset_closedBall hδ⟩))
      ⟨c β, by simp [hc β], by simp [hc β], mem_closedBall_self hr0.le⟩
      ⟨-c β, hm, mem_iUnion₂.2 ⟨γ, hγβ, hm, ball_subset_closedBall hγ⟩⟩
    obtain ⟨δ, hδ, hxδ⟩ := mem_iUnion₂.1 hxT'
    exact hδ (hdisj hxδ.2 hxβ.2)
  set R := sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1 \ ⋃ β, ball (c β) r with hR
  have hRc : IsClosed R := isClosed_sphere.sdiff (isOpen_iUnion fun _ => isOpen_ball)
  have hRD : ∀ β x, x ∈ R → x ∈ closedBall (c β) r → x ∈ sphere (c β) r := fun β x hxR hxD =>
    mem_sphere.2 (le_antisymm hxD (not_lt.1 fun h => hxR.2 (mem_iUnion.2 ⟨β, h⟩)))
  have hAR : ∀ β, sphere 0 1 ∩ sphere (c β) r ⊆ R := fun β x hx => ⟨hx.1, fun hx' => by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hx'
    obtain rfl := hdisj (sphere_subset_closedBall hx.2) (ball_subset_closedBall hγ)
    exact (ne_of_lt (mem_ball.1 hγ)) (mem_sphere.1 hx.2)⟩
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub hne hne'
  by_contra hempty
  have hcirc : ∀ β, sphere 0 1 ∩ sphere (c β) r ⊆ t ∨ sphere 0 1 ∩ sphere (c β) r ⊆ t' := by
    intro β
    by_contra h
    rw [not_or, not_subset, not_subset] at h
    obtain ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyt'⟩⟩ := h
    have hyt : y ∈ t := ((hsub (hAR β hy)).resolve_right hyt')
    have hxt' : x ∈ t' := ((hsub (hAR β hx)).resolve_left hxt)
    obtain ⟨z, hz, hzt⟩ := isPreconnected_closed_iff.1
      (isPreconnected_sphere_inter_sphere (hc β) hr0 (by linarith)) t t' ht ht'
      ((hAR β).trans hsub) ⟨y, hy, hyt⟩ ⟨x, hx, hxt'⟩
    exact hempty ⟨z, hAR β hz, hzt⟩
  set T := (R ∩ t) ∪ ⋃ β ∈ {β | sphere 0 1 ∩ sphere (c β) r ⊆ t},
    sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1 ∩ closedBall (c β) r
  set T' := (R ∩ t') ∪ ⋃ β ∈ {β | ¬ sphere 0 1 ∩ sphere (c β) r ⊆ t},
    sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1 ∩ closedBall (c β) r
  have hT : IsClosed T := (hRc.inter ht).union ((Set.toFinite _).isClosed_biUnion fun β _ => hDc β)
  have hT' : IsClosed T' :=
    (hRc.inter ht').union ((Set.toFinite _).isClosed_biUnion fun β _ => hDc β)
  have hcover : sphere 0 1 ⊆ T ∪ T' := by
    intro x hx
    by_cases hxR : x ∈ R
    · rcases hsub hxR with h | h
      · exact Or.inl (Or.inl ⟨hxR, h⟩)
      · exact Or.inr (Or.inl ⟨hxR, h⟩)
    · have : x ∈ ⋃ β, ball (c β) r := by
        by_contra h'; exact hxR ⟨hx, h'⟩
      obtain ⟨β, hβ⟩ := mem_iUnion.1 this
      by_cases hβt : sphere 0 1 ∩ sphere (c β) r ⊆ t
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨β, hβt, hx, ball_subset_closedBall hβ⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨β, hβt, hx, ball_subset_closedBall hβ⟩))
  obtain ⟨p, hpR, hpt⟩ := hne
  obtain ⟨q, hqR, hqt'⟩ := hne'
  obtain ⟨x, hx, hxT, hxT'⟩ := isPreconnected_closed_iff.1 hsph T T' hT hT'
    hcover ⟨p, hpR.1, Or.inl ⟨hpR, hpt⟩⟩ ⟨q, hqR.1, Or.inl ⟨hqR, hqt'⟩⟩
  rcases hxT with ⟨hxR, hxt⟩ | hxT
  · rcases hxT' with ⟨-, hxt'⟩ | hxT'
    · exact hempty ⟨x, hxR, hxt, hxt'⟩
    · obtain ⟨γ, hγ, hxD⟩ := mem_iUnion₂.1 hxT'
      have hxt' : x ∈ t' :=
        ((hcirc γ).resolve_left hγ) ⟨hx, hRD γ x hxR hxD.2⟩
      exact hempty ⟨x, hxR, hxt, hxt'⟩
  · obtain ⟨β, hβ, hxD⟩ := mem_iUnion₂.1 hxT
    rcases hxT' with ⟨hxR, hxt'⟩ | hxT'
    · exact hempty ⟨x, hxR, hβ ⟨hx, hRD β x hxR hxD.2⟩, hxt'⟩
    · obtain ⟨γ, hγ, hxD'⟩ := mem_iUnion₂.1 hxT'
      obtain rfl := hdisj hxD.2 hxD'.2
      exact hγ hβ

/-- `S^i_j` is connected, the print's ⸤connected cobordism⸥: the surface of every `W` with
`W.IsElementary j i` is a connected space (one piece, never a union of several).
See more: Khovanov, A functor-valued invariant of tangles, §2.1, Figure 2, pdf p. 8.
Catalogue: qt-not-elementary-cobordism-notation-s-i-j. -/
theorem isElementary_connectedSpace {Y₀ Y₁ : ClosedOrientedManifold.{u} 1}
    {W : Cobordism Y₀ Y₁} {i j : ℕ} (h : W.IsElementary j i) : ConnectedSpace W.W := by
  obtain ⟨f, c, r, hf, hr0, hr, hc, hsep, hrange, -, -⟩ :=
    isElementary_eq_sphere_diff_balls h
  have hconn := isConnected_sphere_diff_balls c
    (fun β => mem_sphere_zero_iff_norm.1 (hc β)) hr0 (by linarith) hsep
  rw [← hrange, ← Set.image_univ] at hconn
  rw [connectedSpace_iff_univ]
  exact ⟨hconn.1.of_image, hf.isPreconnected_image.1 hconn.2⟩

end Khovanov.FrobeniusSanity
end

noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  ClosedOrientedManifold Khovanov
open scoped TensorProduct
universe u
namespace Khovanov.FrobeniusSanity
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M]
variable {C : OrientedBordismCategory.{u} 1} {S : DisjointUnionMonoidal C} {K : Type} [CommRing K]

/-- The merge `F(S^1_2) = m` is graded of degree `-1`: it sends `A_i ⊗ A_j` into `A_{i+j-1}`.
This matches the source when `Z(S¹)` carries the grading of `A` transported along
`circleEquiv`; otherwise no grading is imposed here, whereas the source grades `F(1) = A`
by (11).
See more: Khovanov, A categorification of the Jones polynomial, §2.3, unnumbered (eq. 20),
pdf pp. 7-8.
Catalogue: qt-con-two-dimensional-tqft-associated-to-a-frobenius-algebra. -/
theorem frobeniusTQFT_merge_mem_frobeniusGrading
    (Z : FrobeniusTQFT GroundRing (DualNumber GroundRing) (deformedComul GroundRing GroundRing.c)
      (deformedCounit GroundRing GroundRing.c) S)
    (W : Cobordism (Z.circle ⊗ Z.circle : S.Cob) Z.circle) (hW : W.IsElementary 2 1)
    {i j : ℤ} (x y : Z.toFunctor.obj Z.circle) (hx : Z.circleEquiv x ∈ frobeniusGrading i)
    (hy : Z.circleEquiv y ∈ frobeniusGrading j) :
    Z.circleEquiv ((μ Z.toFunctor Z.circle Z.circle ≫ Z.toFunctor.map W.toClass).hom
      (x ⊗ₜ[GroundRing] y)) ∈ frobeniusGrading (i + j - 1) := by
  rw [Z.map_mul W hW]
  exact mul_mem_frobeniusGrading hx hy

end Khovanov.FrobeniusSanity
end

noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  ClosedOrientedManifold Khovanov
open scoped TensorProduct
universe u
namespace Khovanov.FrobeniusSanity
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M]
variable {C : OrientedBordismCategory.{u} 1} {S : DisjointUnionMonoidal C} {K : Type} [CommRing K]

/-- The split `F(S^2_1) = Δ` is graded of degree `-1`: it sends `A_j` into degree `j - 1` of the
product grading of `A ⊗ A`. This matches the source when `Z(S¹)` carries the grading of `A`
transported along `circleEquiv`; otherwise no grading is imposed here, whereas the source
grades `F(2) = A ⊗ A` by (17).
See more: Khovanov, A categorification of the Jones polynomial, §2.3, unnumbered (eq. 20),
pdf pp. 7-8.
Catalogue: qt-con-two-dimensional-tqft-associated-to-a-frobenius-algebra. -/
theorem frobeniusTQFT_split_mem_frobeniusTensorGrading
    (Z : FrobeniusTQFT GroundRing (DualNumber GroundRing) (deformedComul GroundRing GroundRing.c)
      (deformedCounit GroundRing GroundRing.c) S)
    (W : Cobordism Z.circle (Z.circle ⊗ Z.circle : S.Cob)) (hW : W.IsElementary 1 2)
    {j : ℤ} (x : Z.toFunctor.obj Z.circle) (hx : Z.circleEquiv x ∈ frobeniusGrading j) :
    tmulFinTwo (TensorProduct.map Z.circleEquiv.toLinearMap Z.circleEquiv.toLinearMap
      ((Z.toFunctor.map W.toClass ≫ δ Z.toFunctor Z.circle Z.circle).hom x)) ∈
      frobeniusTensorGrading (Fin 2) (j - 1) := by
  rw [Z.map_comul W hW]
  exact tmulFinTwo_deformedComul_mem hx

/-- The birth `F(S^1_0) = ι` is graded of degree `1`: it sends `R_k` into `A_{k+1}`. This agrees
with the source where `Z(S¹)` bears the grading of `A` carried along `circleEquiv`; where it does
not, the Lean grades nothing, while the source's `F(1) = A` is graded by (11).
See more: Khovanov, A categorification of the Jones polynomial, §2.3, unnumbered (eq. 20),
pdf pp. 7-8.
Catalogue: qt-con-two-dimensional-tqft-associated-to-a-frobenius-algebra. -/
theorem frobeniusTQFT_birth_mem_frobeniusGrading
    (Z : FrobeniusTQFT GroundRing (DualNumber GroundRing) (deformedComul GroundRing GroundRing.c)
      (deformedCounit GroundRing GroundRing.c) S)
    (W : Cobordism (𝟙_ S.Cob) Z.circle) (hW : W.IsElementary 0 1)
    {k : ℤ} {r : GroundRing} (hr : r ∈ GroundRing.grading k) :
    Z.circleEquiv ((ε Z.toFunctor ≫ Z.toFunctor.map W.toClass).hom r) ∈
      frobeniusGrading (k + 1) := by
  have h := LinearMap.map_smul (ε Z.toFunctor ≫ Z.toFunctor.map W.toClass).hom r
    (1 : GroundRing)
  simp only [smul_eq_mul, mul_one] at h
  rw [h, LinearEquiv.map_smul, Z.map_unit W hW]
  exact ⟨by simpa using hr, by simp⟩

/-- The death `F(S^0_1) = ε` is graded of degree `1`: it sends `A_j` into `R_{j+1}`. This agrees
with the source where `Z(S¹)` bears the grading of `A` carried along `circleEquiv`; where it does
not, the Lean grades nothing, while the source's `F(1) = A` is graded by (11).
See more: Khovanov, A categorification of the Jones polynomial, §2.3, unnumbered (eq. 20),
pdf pp. 7-8.
Catalogue: qt-con-two-dimensional-tqft-associated-to-a-frobenius-algebra. -/
theorem frobeniusTQFT_death_mem_grading
    (Z : FrobeniusTQFT GroundRing (DualNumber GroundRing) (deformedComul GroundRing GroundRing.c)
      (deformedCounit GroundRing GroundRing.c) S)
    (W : Cobordism Z.circle (𝟙_ S.Cob)) (hW : W.IsElementary 1 0)
    {j : ℤ} (x : Z.toFunctor.obj Z.circle) (hx : Z.circleEquiv x ∈ frobeniusGrading j) :
    (Z.toFunctor.map W.toClass ≫ η Z.toFunctor).hom x ∈ GroundRing.grading (j + 1) := by
  obtain ⟨f, hf⟩ := exists_counit_homOfDegree_one
  have h := f.map_mem hx
  rw [hf, add_comm] at h
  rw [← Z.map_counit W hW x]
  exact h

end Khovanov.FrobeniusSanity
end
