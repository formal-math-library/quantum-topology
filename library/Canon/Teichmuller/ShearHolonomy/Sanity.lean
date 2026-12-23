/-
Tests of the holonomy representation of shear parameters: the rules, the sphere with three
punctures, the simply connected surfaces and the annulus.
-/
import Canon.Teichmuller.ShearHolonomy
import Canon.Teichmuller.Shear.Sanity
import Canon.Lemmas.Teichmuller.ShearHolonomy
import Canon.Lemmas.Teichmuller.ShearHolonomyExamples
import Canon.Surface.IdealTriangulation.Witnesses.Triangle

/-!
# Tests of the holonomy representation of shear parameters

The first section gives the rules: a holonomy representation exists exactly for positive
parameters equal to `1` on the boundary edges, a developing map has one holonomy representation
only, two holonomy representations of the same parameters are conjugate and every conjugate of
one is one, the representation can be read on the developed triangles and on any universal
covering space, and the lift of the holonomy along an immersed closed curve
(`Teichmuller.IsHolonomyLift`) is a matrix of the representation.

The examples are the sphere with three punctures, whose complete hyperbolic structure has the
parameters `1`, `1`, `1` and the level two group of integral matrices as holonomy; the simply
connected surfaces, such as the square and the triangle, whose group is trivial; and the
annulus, where the holonomy of the generator is a hyperbolic translation whose length is given
by the two parameters.
-/

namespace Teichmuller

namespace ShearHolonomySanity

open UpperHalfPlane Topology
open scoped MatrixGroups

universe u

/-! ### Rules -/

section Rules

variable {S X F E G : Type*} [TopologicalSpace S] [TopologicalSpace X] [Group G] [MulAction G X]
  {T : Surface.IdealTriangulation S F E} {π : X → S} {x : E → ℝ} {r r' : G →* PSL(2, ℝ)}

/-- Property. The parameters of a holonomy representation are positive, with the value `1` on
the boundary edges, and the group acts by covering transformations. -/
theorem isShearHolonomy_parameters (h : IsShearHolonomy T π x r) :
    (∀ e, 0 < x e) ∧ (∀ e, T.IsBoundaryEdge e → x e = 1) ∧ ∀ (γ : G) (c : X), π (γ • c) = π c := by
  obtain ⟨-, hπ, dev, hdev, -⟩ := h
  exact ⟨hdev.2.2.1, hdev.2.2.2.1, fun γ c => hπ.map_smul γ⟩

/-- Property. The parameters of a holonomy representation are given by their values on the
interior edges, the edges to which the source attaches a number. -/
theorem eq_of_forall_interior {x' : E → ℝ} (h : IsShearHolonomy T π x r)
    (h' : IsShearHolonomy T π x' r') (hi : ∀ e, ¬ T.IsBoundaryEdge e → x e = x' e) : x = x' := by
  funext e
  by_cases he : T.IsBoundaryEdge e
  · rw [(isShearHolonomy_parameters h).2.1 e he, (isShearHolonomy_parameters h').2.1 e he]
  · exact hi e he

/-- Property. A developing map has only one holonomy representation: if `r` and `r'` both carry
to itself a developing map with shear parameters, then `r = r'`. -/
theorem eq_of_isShearCoordinates {dev : X → ℍ} (hdev : IsShearCoordinates T π dev x)
    (h : ∀ γ : G, ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = r γ ∧ ∀ c : X, dev (γ • c) = A • dev c)
    (h' : ∀ γ : G, ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = r' γ ∧ ∀ c : X, dev (γ • c) = A • dev c) :
    r = r' := by
  ext γ
  obtain ⟨A, hA, hAc⟩ := h γ
  obtain ⟨A', hA', hAc'⟩ := h' γ
  rw [← hA, ← hA']
  exact hdev.mk_eq_mk_of_smul_eq (φ := fun c => γ • c) hAc hAc'

/-- Property. Every conjugate of a holonomy representation is a holonomy representation of the
same parameters: the developing map is followed by an isometry of the hyperbolic plane. -/
theorem isShearHolonomy_conj (h : IsShearHolonomy T π x r) (g : PSL(2, ℝ)) :
    IsShearHolonomy T π x ((MulAut.conj g).toMonoidHom.comp r) := by
  obtain ⟨hX, hπ, dev, hdev, hr⟩ := h
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective g
  refine ⟨hX, hπ, fun a => B • dev a, (ShearSanity.isShearCoordinates_smul T π dev x B).2 hdev,
    fun γ => ?_⟩
  obtain ⟨A, hA, hAc⟩ := hr γ
  refine ⟨B * A * B⁻¹, ?_, fun c => ?_⟩
  · simp [← hA]
  · change B • dev (γ • c) = (B * A * B⁻¹) • B • dev c
    rw [hAc, mul_smul, mul_smul, inv_smul_smul]

/-- Property. The holonomy representation is well defined modulo conjugation: two holonomy
representations of the same parameters are conjugate in `PSL(2, ℝ)`. -/
theorem exists_conj_of_isShearHolonomy (h : IsShearHolonomy T π x r)
    (h' : IsShearHolonomy T π x r') : ∃ g : PSL(2, ℝ), ∀ γ : G, r' γ = g * r γ * g⁻¹ := by
  obtain ⟨hX, hπ, dev, hdev, hr⟩ := h
  obtain ⟨-, -, dev', hdev', hr'⟩ := h'
  obtain ⟨g, hg⟩ := hdev.exists_conj_eq hdev' hπ
  refine ⟨(g : PSL(2, ℝ)), fun γ => ?_⟩
  obtain ⟨A, hA, hAc⟩ := hr γ
  obtain ⟨A', hA', hAc'⟩ := hr' γ
  rw [← hA, ← hA', hg γ A A' hAc hAc']
  simp

/-- Property. The holonomy representations of given parameters are the conjugates of any one
of them. -/
theorem isShearHolonomy_iff_conj (h : IsShearHolonomy T π x r) :
    IsShearHolonomy T π x r' ↔ ∃ g : PSL(2, ℝ), ∀ γ : G, r' γ = g * r γ * g⁻¹ := by
  refine ⟨exists_conj_of_isShearHolonomy h, ?_⟩
  rintro ⟨g, hg⟩
  have e : r' = (MulAut.conj g).toMonoidHom.comp r := by
    ext γ
    rw [hg γ]
    rfl
  rw [e]
  exact isShearHolonomy_conj h g

/-- Property. Such holonomy representations exist: on a simply connected covering space that is
locally path-connected, with the action of the group of its covering transformations, positive
numbers on the edges, equal to `1` on the boundary edges, have a holonomy representation, and
no other numbers have one. -/
theorem exists_isShearHolonomy_iff {S : Type*} [TopologicalSpace S] {F : Type u} {E : Type*}
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (T : Surface.IdealTriangulation S F E)
    {π : X → S} (hπ : IsQuotientCoveringMap π G) (x : E → ℝ) :
    (∃ r : G →* PSL(2, ℝ), IsShearHolonomy T π x r) ↔
      (∀ e, 0 < x e) ∧ ∀ e, T.IsBoundaryEdge e → x e = 1 := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨(isShearHolonomy_parameters h).1, (isShearHolonomy_parameters h).2.1⟩
  · rintro ⟨hx, hb⟩
    obtain ⟨dev, hd, hdev⟩ := exists_isShearCoordinates_of_simplyConnected T hπ hx hb
    obtain ⟨r, hr⟩ := hdev.exists_monoidHom hd hπ
    exact ⟨r, inferInstance, hπ, dev, hdev, hr⟩

/-- Property. The holonomy representation carries the developed triangles to the developed
triangles: the face `γ • J` is a lifted face, and the triangle developed from it is the image
under `r γ` of the triangle developed from the lifted face `J`. -/
theorem exists_range_smul_eq (h : IsShearHolonomy T π x r) :
    ∃ dev : X → ℍ, IsShearCoordinates T π dev x ∧ ∀ γ : G, ∃ A : SL(2, ℝ),
      (A : PSL(2, ℝ)) = r γ ∧ ∀ (f : F) (J : Surface.idealTriangle → X), IsFaceLift T π f J →
        IsFaceLift T π f (fun y => γ • J y) ∧
        Set.range (fun y => dev (γ • J y)) = (fun z => A • z) '' Set.range fun y => dev (J y) := by
  obtain ⟨-, hπ, dev, hdev, hr⟩ := h
  refine ⟨dev, hdev, fun γ => ?_⟩
  obtain ⟨A, hA, hAc⟩ := hr γ
  refine ⟨A, hA, fun f J hJ => ⟨hJ.smul hπ γ, ?_⟩⟩
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun y => hAc (J y))

/-- Property. The holonomy representation is the homomorphism of the source, which is read on
the developed triangles, corner to corner.  Let `dev` be any map with the shear parameters `x`
on the universal covering space; it need not change by a Möbius transformation under the
covering transformations.  Then `r` is a holonomy representation of `x` as soon as, for every
`γ`, every lifted face `J` and every Möbius transformation `a` that puts the triangle developed
from `J` in normal form, the transformation `a` after the inverse of `r γ` puts the triangle
developed from `γ • J` in the same normal form; and a holonomy representation has this property
for its own developing map. -/
theorem isShearHolonomy_iff_faces {S : Type*} [TopologicalSpace S] {F : Type u} {E : Type*}
    {T : Surface.IdealTriangulation S F E} {π : X → S} {x : E → ℝ} {r : G →* PSL(2, ℝ)}
    [SimplyConnectedSpace X] (hπ : IsQuotientCoveringMap π G) :
    IsShearHolonomy T π x r ↔ ∃ dev : X → ℍ, IsShearCoordinates T π dev x ∧
      ∀ (γ : G) (f : F) (J : Surface.idealTriangle → X), IsFaceLift T π f J →
        ∀ a : SL(2, ℝ), IsStandardFace (fun y => a • dev (J y)) 0 →
          ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = r γ ∧
            IsStandardFace (fun y => (a * A⁻¹) • dev (γ • J y)) 0 := by
  constructor
  · rintro ⟨-, -, dev, hdev, hr⟩
    refine ⟨dev, hdev, fun γ f J hJ a ha => ?_⟩
    obtain ⟨A, hA, hAc⟩ := hr γ
    exact ⟨A, hA, by simpa only [hAc, mul_smul, inv_smul_smul] using ha⟩
  · rintro ⟨dev, hdev, h⟩
    obtain ⟨dev', hd', hdev', hsame⟩ := hdev.exists_isDevelopment_faces hπ
    obtain ⟨r', hr'⟩ := hdev'.exists_monoidHom hd' hπ
    have h' : ∀ (γ : G) (f : F) (J : Surface.idealTriangle → X), IsFaceLift T π f J →
        ∀ a : SL(2, ℝ), IsStandardFace (fun y => a • dev (J y)) 0 →
          ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = r' γ ∧
            IsStandardFace (fun y => (a * A⁻¹) • dev (γ • J y)) 0 := by
      intro γ f J hJ a ha
      obtain ⟨A, hA, hAc⟩ := hr' γ
      refine ⟨A, hA, (hsame f _ (hJ.smul hπ γ) 0 _).2 ?_⟩
      simpa only [hAc, mul_smul, inv_smul_smul] using (hsame f J hJ 0 a).1 ha
    obtain rfl : r = r' := (hdev.existsUnique_monoidHom_faces hπ).unique h h'
    exact ⟨inferInstance, hπ, dev', hdev', hr'⟩

/-- Property. The holonomy representation does not depend on the universal covering space on
which it is read.  Let `φ` be a continuous map from a universal covering space `X` with group
`G` to another one `X'` with group `G'`, commuting with the projections and carrying the action
of `G` to that of `G'` through a homomorphism `θ`; such maps exist and are isomorphisms.  Then
a holonomy representation `r'` read on `X'` gives the holonomy representation `r' ∘ θ` read on
`X`. -/
theorem isShearHolonomy_comp {X' G' : Type*} [TopologicalSpace X'] [Group G'] [MulAction G' X']
    [SimplyConnectedSpace X] (hπ : IsQuotientCoveringMap π G) {π' : X' → S} (φ : C(X, X'))
    (θ : G →* G') (hφ : ∀ c, π' (φ c) = π c) (hθ : ∀ (g : G) (c : X), φ (g • c) = θ g • φ c)
    {r' : G' →* PSL(2, ℝ)} (h' : IsShearHolonomy T π' x r') :
    IsShearHolonomy T π x (r'.comp θ) := by
  obtain ⟨-, -, dev', hdev', hr'⟩ := h'
  refine ⟨inferInstance, hπ, fun c => dev' (φ c),
    hdev'.comp_continuousMap hπ.isCoveringMap hπ.toIsQuotientMap.surjective φ hφ, fun g => ?_⟩
  obtain ⟨A, hA, hAc⟩ := hr' (θ g)
  exact ⟨A, hA, fun c => by
    change dev' (φ (g • c)) = A • dev' (φ c)
    rw [hθ, hAc]⟩

/-- Property. The lift to `SL(2, ℝ)` of the holonomy along an immersed closed curve
(`Teichmuller.IsHolonomyLift`) lifts the holonomy representation: for a developing map carried
to itself by `r`, the matrix `M` obtained along a closed curve `γ` of the surface is a matrix
of `r g`, where `g` is the covering transformation that carries the start of a lift of the
curve to its end. -/
theorem exists_mk_eq_of_isHolonomyLift (h : IsShearHolonomy T π x r) :
    ∃ dev : X → ℍ, IsShearCoordinates T π dev x ∧
      ∀ (γ : ℝ → S) (M : SL(2, ℝ)), IsHolonomyLift π dev γ M →
        ∃ (κ : ℝ → X) (g : G), (∀ t, π (κ t) = γ t) ∧ κ 1 = g • κ 0 ∧
          (M : PSL(2, ℝ)) = r g := by
  obtain ⟨-, hπ, dev, hdev, hr⟩ := h
  have := hπ.toContinuousConstSMul
  refine ⟨dev, hdev, fun γ M hM => ?_⟩
  obtain ⟨-, hper, κ, hκc, hκ, hsm, hreg, hT⟩ := hM
  have h01 : π (κ 1) = π (κ 0) := by
    rw [hκ, hκ]
    simpa using hper 0
  obtain ⟨g, hg⟩ := hπ.apply_eq_iff_mem_orbit.1 h01
  refine ⟨κ, g, hκ, hg.symm, ?_⟩
  obtain ⟨A, hA, hAc⟩ := hr g
  rw [← hA]
  have hshift : (fun t => g • κ t) = fun t => κ (t + 1) :=
    hdev.1.2.1.eq_of_comp_eq ((continuous_const_smul g).comp hκc)
      (hκc.comp (continuous_id.add continuous_const))
      (funext fun t => by simp [hπ.map_smul, hκ, hper t]) 0 (by simpa using hg)
  have hAt : ∀ t, A • dev (κ t) = dev (κ (t + 1)) := fun t => by
    rw [← hAc, congrFun hshift t]
  rcases hT.eq_or_eq_neg_of_smul_eq hAt ((hsm.differentiable (by simp)) 0) (hreg 0) with e | e
  · rw [e]
  · rw [e]
    exact sl2_mk_eq_mk_iff.2 (Or.inr (neg_neg M).symm)

end Rules

/-! ### The sphere with three punctures -/

section Sphere

open FareySet.Modular (sanov translation translation_mem)
open Hyperbolic.Pleated

/-- Example. The sphere with three punctures, glued from two ideal triangles, is covered by the
upper half-plane, and the group of its covering transformations is the level two group of
integral matrices.  The holonomy representation of the shear parameters `1`, `1`, `1` sends a
matrix of this group to its class in `PSL(2, ℝ)`: the developing map is the identity. -/
theorem isShearHolonomy_sphere :
    IsShearHolonomy sphereTriangulation
      (sphereProj : ℍ → Surface.IdealRealization sphereSide) (fun _ => 1) sanovHolonomy :=
  ⟨inferInstance, isQuotientCoveringMap_sphereProjFun, id, isShearCoordinates_sphereProj,
    fun γ => ⟨_, rfl, fun c => sanov_smul_eq γ c⟩⟩

/-- Example. The holonomy representations of the shear parameters `1`, `1`, `1` of the sphere
with three punctures are the conjugates of the inclusion of the level two group. -/
theorem isShearHolonomy_sphere_iff (r : sanov →* PSL(2, ℝ)) :
    IsShearHolonomy sphereTriangulation
      (sphereProj : ℍ → Surface.IdealRealization sphereSide) (fun _ => 1) r ↔
      ∃ g : PSL(2, ℝ), ∀ γ : sanov, r γ = g * sanovHolonomy γ * g⁻¹ :=
  isShearHolonomy_iff_conj isShearHolonomy_sphere

/-- Example. A loop around a puncture of the sphere has parabolic holonomy: for the parameters
`1`, `1`, `1`, every matrix of the holonomy of the translation by `2`, which generates the
covering transformations that fix the cusp at infinity, has trace `2` or `-2`, and the
holonomy of this loop is not trivial. -/
theorem trace_sq_of_isShearHolonomy_sphere (r : sanov →* PSL(2, ℝ))
    (h : IsShearHolonomy sphereTriangulation
      (sphereProj : ℍ → Surface.IdealRealization sphereSide) (fun _ => 1) r) :
    r ⟨translation, translation_mem⟩ ≠ 1 ∧ ∀ A : SL(2, ℝ),
      (A : PSL(2, ℝ)) = r ⟨translation, translation_mem⟩ →
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 4 := by
  obtain ⟨g, hg⟩ := (isShearHolonomy_sphere_iff r).1 h
  constructor
  · intro h1
    rw [hg, mul_inv_eq_one, mul_eq_left] at h1
    exact sanovHolonomy_translation_ne_one h1
  · intro A hA
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective g
    rw [hg, sanovHolonomy_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul] at hA
    rw [sl2_trace_sq_eq_of_mk_eq_mk hA, sl2_trace_conj, map_translation, Matrix.trace_fin_two_of]
    norm_num

/-- Non-example. The trivial homomorphism is not a holonomy representation of the shear
parameters `1`, `1`, `1` of the sphere with three punctures. -/
theorem not_isShearHolonomy_sphere_one :
    ¬ IsShearHolonomy sphereTriangulation
      (sphereProj : ℍ → Surface.IdealRealization sphereSide) (fun _ => 1)
      (1 : sanov →* PSL(2, ℝ)) :=
  fun h => (trace_sq_of_isShearHolonomy_sphere 1 h).1 rfl

end Sphere

/-! ### Simply connected surfaces -/

section SimplyConnected

variable {G : Type*} [Group G] [Subsingleton G]

/-- Degenerate case. A simply connected surface is its own universal covering space and its
group is trivial.  The homomorphism from the trivial group is then a holonomy representation of
the shear parameters of every developing map on the surface itself. -/
theorem isShearHolonomy_id_iff {S F E : Type*} [TopologicalSpace S] [SimplyConnectedSpace S]
    [MulAction G S] (T : Surface.IdealTriangulation S F E) (x : E → ℝ) (r : G →* PSL(2, ℝ)) :
    IsShearHolonomy T (id : S → S) x r ↔ ∃ dev : S → ℍ, IsShearCoordinates T id dev x := by
  constructor
  · rintro ⟨-, -, dev, hdev, -⟩
    exact ⟨dev, hdev⟩
  · rintro ⟨dev, hdev⟩
    refine ⟨inferInstance, isQuotientCoveringMap_id_of_subsingleton, dev, hdev, fun γ => ?_⟩
    rw [Subsingleton.elim γ 1]
    exact ⟨1, by rw [map_one]; rfl, fun c => by rw [one_smul, one_smul]⟩

/-- Example. The square cut by a diagonal into two ideal triangles is simply connected.  The
homomorphism from the trivial group is a holonomy representation of the parameters `x` exactly
when the parameter of the diagonal is positive and the four sides carry the value `1`: for
`t > 0` the two faces are developed onto the ideal triangles with vertices `∞, -1, 0` and
`∞, 0, t`. -/
theorem isShearHolonomy_square_iff [MulAction G (Surface.IdealRealization squareSide)]
    (x : Fin 5 → ℝ) (r : G →* PSL(2, ℝ)) :
    IsShearHolonomy squareTriangulation id x r ↔
      0 < x 0 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1 := by
  constructor
  · intro h
    obtain ⟨hpos, hbd, -⟩ := isShearHolonomy_parameters h
    have hb := square_isBoundaryEdge_iff (T := squareTriangulation) rfl
    exact ⟨hpos 0, hbd 1 ((hb 1).2 (by decide)), hbd 2 ((hb 2).2 (by decide)),
      hbd 3 ((hb 3).2 (by decide)), hbd 4 ((hb 4).2 (by decide))⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact (isShearHolonomy_id_iff _ _ _).2 ⟨squareDev (x 0) h0,
      (ShearSanity.isShearCoordinates_square_iff squareTriangulation rfl (squareDev (x 0) h0)
        (continuous_squareDev _ h0) (injective_squareDev _ h0) (x 0) h0 (fun _ => rfl)
        (fun _ => rfl) x).2 ⟨rfl, h1, h2, h3, h4⟩⟩

/-- Degenerate case. The ideal triangle, triangulated by itself, has no interior edge, and its
three boundary edges carry the value `1`: the homomorphism from the trivial group is a holonomy
representation of these parameters, and of no others. -/
theorem isShearHolonomy_triangle_iff [MulAction G Surface.idealTriangle] (x : Fin 3 → ℝ)
    (r : G →* PSL(2, ℝ)) :
    IsShearHolonomy Surface.IdealTriangulation.triangle id x r ↔ ∀ e, x e = 1 := by
  have hb : ∀ e : Fin 3, Surface.IdealTriangulation.triangle.IsBoundaryEdge e := fun e =>
    ⟨((), e), rfl, fun q hq => Prod.ext rfl hq⟩
  constructor
  · intro h e
    exact (isShearHolonomy_parameters h).2.1 e (hb e)
  · intro hx
    obtain ⟨r', hr'⟩ := (exists_isShearHolonomy_iff Surface.IdealTriangulation.triangle
      (isQuotientCoveringMap_id_of_subsingleton (G := G)) x).2
      ⟨fun e => by rw [hx e]; exact one_pos, fun e _ => hx e⟩
    have e : r = r' := MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]
    rw [e]
    exact hr'

end SimplyConnected

/-! ### The annulus -/

section Annulus

/-- Example. The annulus with one puncture on each boundary component is cut into two ideal
triangles by two arcs; its universal covering space is a strip of triangles, on which the
integers act by shifts.  For the parameters `a ^ 2` and `b ^ 2` along the two arcs, a holonomy
representation sends the shift by `n` to the class of the dilation `z ↦ exp (ℓ n) z`, where
`exp (ℓ / 2) + exp (-ℓ / 2) = a b + a⁻¹ b + a⁻¹ b⁻¹`. -/
theorem isShearHolonomy_annulus {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ Real.exp (ℓ / 2) + Real.exp (-(ℓ / 2)) = a * b + a⁻¹ * b + a⁻¹ * b⁻¹ ∧
      IsShearHolonomy annulusTriangulation annulusProj ![a ^ 2, b ^ 2, 1, 1]
        (annulusHolonomy ℓ) := by
  obtain ⟨ℓ, β, hℓ, hv, hx⟩ := exists_isShearCoordinates_annulusDev ha hb
  exact ⟨ℓ, hℓ, hv, inferInstance, isQuotientCoveringMap_annulusProj, annulusDev ℓ β, hx,
    fun n => ⟨dil (ℓ * (Multiplicative.toAdd n : ℤ) / 2), (annulusHolonomy_apply ℓ n).symm,
      fun c => annulusDev_vadd hℓ β _ c⟩⟩

/-- Example. The trace of the holonomy of the core of the annulus is given by the parameters:
for the parameters `a ^ 2` and `b ^ 2` along the two arcs, every matrix of the holonomy of the
generator of the group has trace `a b + a⁻¹ b + a⁻¹ b⁻¹` or the opposite number. -/
theorem trace_sq_of_isShearHolonomy_annulus {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (r : Multiplicative ℤ →* PSL(2, ℝ))
    (h : IsShearHolonomy annulusTriangulation annulusProj ![a ^ 2, b ^ 2, 1, 1] r)
    (A : SL(2, ℝ)) (hA : (A : PSL(2, ℝ)) = r (Multiplicative.ofAdd 1)) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = (a * b + a⁻¹ * b + a⁻¹ * b⁻¹) ^ 2 := by
  obtain ⟨ℓ, -, hv, h0⟩ := isShearHolonomy_annulus ha hb
  obtain ⟨g, hg⟩ := exists_conj_of_isShearHolonomy h0 h
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective g
  rw [hg, annulusHolonomy_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul] at hA
  rw [sl2_trace_sq_eq_of_mk_eq_mk hA, sl2_trace_conj, dil_apply, Matrix.trace_fin_two_of, ← hv]
  simp

/-- Non-example. The holonomy of the annulus depends on the parameters: no homomorphism is a
holonomy representation both of the parameters `1`, `1` and of the parameters `1`, `4` along
the two arcs, since the traces of the generator would be `± 3` and `± 9 / 2`; and the trivial
homomorphism is a holonomy representation of neither. -/
theorem not_isShearHolonomy_annulus (r : Multiplicative ℤ →* PSL(2, ℝ))
    (h : IsShearHolonomy annulusTriangulation annulusProj ![1, 1, 1, 1] r) :
    ¬ IsShearHolonomy annulusTriangulation annulusProj ![1, 4, 1, 1] r ∧ r ≠ 1 := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (r (Multiplicative.ofAdd 1))
  have h1 : IsShearHolonomy annulusTriangulation annulusProj ![1 ^ 2, 1 ^ 2, 1, 1] r := by
    simpa using h
  have t1 := trace_sq_of_isShearHolonomy_annulus one_pos one_pos r h1 A hA
  constructor
  · intro h'
    have h2 : IsShearHolonomy annulusTriangulation annulusProj ![1 ^ 2, 2 ^ 2, 1, 1] r := by
      norm_num
      exact h'
    have t2 := trace_sq_of_isShearHolonomy_annulus one_pos two_pos r h2 A hA
    rw [t1] at t2
    norm_num at t2
  · rintro rfl
    have hA' : ((1 : SL(2, ℝ)) : PSL(2, ℝ)) = (1 : Multiplicative ℤ →* PSL(2, ℝ))
        (Multiplicative.ofAdd 1) := rfl
    have t3 := trace_sq_of_isShearHolonomy_annulus one_pos one_pos 1 h1 1 hA'
    norm_num [Matrix.trace_fin_two] at t3

end Annulus

end ShearHolonomySanity

end Teichmuller
