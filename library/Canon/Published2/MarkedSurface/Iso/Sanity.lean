/-
Tests for the isomorphisms of marked surfaces.
-/
import Canon.Published2.MarkedSurface.Iso
import Canon.Lemmas.Bordism.BoundingPrecomp
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Manifold.DiffeomorphicPairs
import Canon.Surface.MappingClassGroup.Sanity
import Canon.Surface.MarkedMappingClassGroup
import Canon.Topology.Surface.MarkedSurface.Puncture

/-!
# Tests for `Published2.MarkedSurface.Iso`

* The isomorphisms form a groupoid: `refl_trans`, `trans_refl`, `trans_assoc`, `symm_trans_self`,
  `self_trans_symm`.
* Links: two marked surfaces are isomorphic exactly when the pairs of surface and marked points are
  diffeomorphic (`nonempty_iso_iff_diffeomorphicPairs`); the automorphisms of a marked surface form
  the group whose quotient by isotopy is its mapping class group (`exists_equiv_markedDiffeoGroup`).
* Examples: a half-turn of the plane exchanges two marked points (`exists_iso_plane_pair`), planes
  with finitely many marked points are classified by their number (`nonempty_iso_plane_iff`), a
  rotation of the closed annulus carries one marked boundary point to another
  (`exists_iso_annulus`), and so does a translation of the closed half-plane
  (`exists_iso_halfPlane`).
* Failures: complex conjugation reverses the orientation of the plane (`not_exists_iso_conj`,
  `exists_iso_conj_neg`), a translation moves the marked point (`not_exists_iso_add`), and a marked
  point on the boundary is not carried to one in the interior (`isEmpty_iso_halfPlane`).
* Invariants: the number of marked points (`ncard_eq`), the marked points (`apply_mem_iff`), the
  boundary (`apply_mem_boundary_iff`) and the punctures (`isPuncture_apply_iff`).
-/

namespace Published2.MarkedSurface.IsoSanity

open scoped Manifold ContDiff
open Module

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {S'' : Type*} [TopologicalSpace S''] [ChartedSpace H'' S''] [IsManifold I'' ∞ S'']
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {S₃ : Type*} [TopologicalSpace S₃] [ChartedSpace H₃ S₃] [IsManifold I₃ ∞ S₃]
  {o : Manifold.Orientation I S} {M : Set S} {o' : Manifold.Orientation I' S'} {M' : Set S'}
  {o'' : Manifold.Orientation I'' S''} {M'' : Set S''} {o₃ : Manifold.Orientation I₃ S₃}
  {M₃ : Set S₃}

/-- An isomorphism is determined by its map. -/
theorem ext_apply {f g : Iso o M o' M'} (h : ∀ x, f.toDiffeomorph x = g.toDiffeomorph x) :
    f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

/-- The identity followed by an isomorphism is that isomorphism. -/
theorem refl_trans (f : Iso o M o' M') : (Iso.refl o M).trans f = f :=
  ext_apply fun _ => rfl

/-- An isomorphism followed by the identity is that isomorphism. -/
theorem trans_refl (f : Iso o M o' M') : f.trans (Iso.refl o' M') = f :=
  ext_apply fun _ => rfl

/-- Composition is associative. -/
theorem trans_assoc (f : Iso o M o' M') (g : Iso o' M' o'' M'') (h : Iso o'' M'' o₃ M₃) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  ext_apply fun _ => rfl

/-- An isomorphism followed by its inverse is the identity. -/
theorem self_trans_symm (f : Iso o M o' M') : f.trans f.symm = Iso.refl o M :=
  ext_apply fun x => f.toDiffeomorph.symm_apply_apply x

/-- The inverse of an isomorphism followed by it is the identity. -/
theorem symm_trans_self (f : Iso o M o' M') : f.symm.trans f = Iso.refl o' M' :=
  ext_apply fun x => f.toDiffeomorph.apply_symm_apply x

/-- The composite applies the first isomorphism first. -/
theorem trans_apply (f : Iso o M o' M') (g : Iso o' M' o'' M'') (x : S) :
    (f.trans g).toDiffeomorph x = g.toDiffeomorph (f.toDiffeomorph x) :=
  rfl

/-- Link with the relation of the library: some isomorphism of marked surfaces exists exactly when
the pairs `(S, M)` and `(S', M')` of an oriented manifold and a subset are diffeomorphic. -/
theorem nonempty_iso_iff_diffeomorphicPairs :
    Nonempty (Iso o M o' M') ↔ o.DiffeomorphicPairs o' M M' :=
  ⟨fun ⟨f⟩ => ⟨f.toDiffeomorph, f.preserves, f.image_eq⟩, fun ⟨f, h, h'⟩ => ⟨⟨f, h, h'⟩⟩⟩

/-- Link with the mapping class group of the library: the automorphisms of a marked surface are the
members of the group `Surface.markedDiffeoGroup o M`, whose quotient by isotopy is the mapping
class group `Surface.MarkedMod o M`, and composites correspond to products. -/
theorem exists_equiv_markedDiffeoGroup (o : Manifold.Orientation I S) (M : Set S) :
    ∃ e : Iso o M o M ≃ Surface.markedDiffeoGroup o M,
      (∀ f x, (e f : S ≃ₜ S) x = f.toDiffeomorph x) ∧ ∀ f g, e (f.trans g) = e g * e f := by
  refine ⟨⟨fun f => ⟨f.toDiffeomorph.toHomeomorph, ⟨f.toDiffeomorph.contMDiff,
      f.toDiffeomorph.symm.contMDiff, f.preserves⟩, f.image_eq⟩,
    fun h => ⟨⟨h.1.toEquiv, h.2.1.1, h.2.1.2.1⟩, h.2.1.2.2, h.2.2⟩, fun f => ?_, fun h => ?_⟩,
    fun _ _ => rfl, fun _ _ => ?_⟩
  · exact ext_apply fun _ => rfl
  · exact Subtype.ext (Homeomorph.ext fun _ => rfl)
  · exact Subtype.ext (Homeomorph.ext fun _ => rfl)

/-- Isomorphic marked surfaces have the same number of marked points. -/
theorem ncard_eq (f : Iso o M o' M') : M.ncard = M'.ncard := by
  rw [← f.image_eq]
  exact (Set.ncard_image_of_injective M f.toDiffeomorph.injective).symm

/-- An isomorphism maps exactly the marked points to marked points. -/
theorem apply_mem_iff (f : Iso o M o' M') (x : S) : f.toDiffeomorph x ∈ M' ↔ x ∈ M := by
  have h : f.toDiffeomorph x ∈ f.toDiffeomorph '' M ↔ f.toDiffeomorph x ∈ M' :=
    Set.ext_iff.1 f.image_eq _
  exact h.symm.trans f.toDiffeomorph.injective.mem_set_image

/-- An isomorphism maps exactly the boundary points to boundary points. -/
theorem apply_mem_boundary_iff (f : Iso o M o' M') (x : S) :
    f.toDiffeomorph x ∈ I'.boundary S' ↔ x ∈ I.boundary S :=
  Set.ext_iff.1 (f.toDiffeomorph.isLocalDiffeomorph.preimage_boundary (by simp)) x

/-- An isomorphism maps exactly the punctures, the marked points in the interior, to punctures. -/
theorem isPuncture_apply_iff {P : Finset S} {P' : Finset S'} (f : Iso o (P : Set S) o' P') (x : S) :
    MarkedSurface.IsPuncture I' P' (f.toDiffeomorph x) ↔ MarkedSurface.IsPuncture I P x := by
  have h := not_congr (apply_mem_boundary_iff f x)
  have h' := apply_mem_iff f x
  rw [← Set.mem_compl_iff, ← Set.mem_compl_iff, ModelWithCorners.compl_boundary,
    ModelWithCorners.compl_boundary] at h
  exact and_congr h' h

end General

section Plane

variable (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))

/-- The half-turn `z ↦ p + q - z` is an automorphism of the plane marked at `p` and `q` that
exchanges the two marked points. -/
theorem exists_iso_plane_pair (p q : ℂ) :
    ∃ f : Iso (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q}
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q},
      f.toDiffeomorph p = q ∧ f.toDiffeomorph q = p :=
  ⟨⟨⟨(Homeomorph.subLeft (p + q)).toEquiv, Surface.Plane.contMDiff_subLeft _,
    Surface.Plane.contMDiff_subLeft_symm _⟩, Surface.Plane.preserves_subLeft w _,
    Surface.Plane.subLeft_image_pair p q⟩, add_sub_cancel_left p q, add_sub_cancel_right p q⟩

/-- Two planes with finitely many marked points are isomorphic exactly when they have the same
number of marked points. -/
theorem nonempty_iso_plane_iff {M M' : Set ℂ} (hM : M.Finite) (hM' : M'.Finite) :
    Nonempty (Iso (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) M
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) M') ↔ M.ncard = M'.ncard := by
  refine ⟨fun ⟨f⟩ => ncard_eq f, fun h => ?_⟩
  have : Finite M := hM
  have : Finite M' := hM'
  obtain ⟨e⟩ : Nonempty (M ≃ M') := Finite.card_eq.1 h
  obtain ⟨h, hh, hσ⟩ := Surface.MappingClassGroupSanity.exists_mem_diffeoGroup_apply_tuple w
    (p := fun x : M => (x : ℂ)) (q := fun x : M => (e x : ℂ)) Subtype.val_injective
    (Subtype.val_injective.comp e.injective)
  refine ⟨⟨⟨h.toEquiv, hh.1.1.1, hh.1.1.2.1⟩, hh.1.1.2.2, ?_⟩⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hσ ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).2
  · intro hy
    exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, (hσ _).trans (by rw [e.apply_symm_apply])⟩

/-- Complex conjugation is no automorphism of the plane: it reverses the orientation. -/
theorem not_exists_iso_conj :
    ¬ ∃ f : Iso (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅,
      ∀ z, f.toDiffeomorph z = starRingEnd ℂ z := by
  rintro ⟨f, hf⟩
  have h : (f.toDiffeomorph : ℂ → ℂ) = Complex.conjCLE.toHomeomorph := funext hf
  exact Surface.Plane.not_preserves_conjCLE w (h ▸ f.preserves)

/-- Complex conjugation is an isomorphism from the plane to the plane with the opposite
orientation. -/
theorem exists_iso_conj_neg :
    ∃ f : Iso (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅
        (-Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅,
      ∀ z, f.toDiffeomorph z = starRingEnd ℂ z := by
  let c : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := ⟨Complex.conjCLE.toHomeomorph.toEquiv,
    Surface.Plane.contMDiff_conj, Surface.Plane.contMDiff_conj_symm⟩
  exact ⟨⟨c, ((Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).preserves_or_neg_of_diffeomorph _
    c).resolve_left (Surface.Plane.not_preserves_conjCLE w), Set.image_empty _⟩, fun _ => rfl⟩

/-- A translation that moves the only marked point of the plane is no automorphism. -/
theorem not_exists_iso_add {c : ℂ} (hc : c ≠ 0) :
    ¬ ∃ f : Iso (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {0}
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {0}, ∀ z, f.toDiffeomorph z = z + c := by
  rintro ⟨f, hf⟩
  have h := (apply_mem_iff f 0).2 rfl
  rw [hf, zero_add] at h
  exact hc h

end Plane

/-- The closed annulus is a compact surface with boundary.  A rotation carries a marked point on one
of its boundary circles to any other point of that circle. -/
theorem exists_iso_annulus (a b : Circle) :
    ((a, 0) : Circle × unitInterval) ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × unitInterval) ∧
      ∃ f : Iso (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) {(a, 0)}
        (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) {(b, 0)},
      ∀ x, f.toDiffeomorph x = (b / a * x.1, x.2) := by
  constructor
  · rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    exact ⟨Set.mem_univ _, Or.inl rfl⟩
  · refine ⟨⟨(BordismB.SolidTorus.circleRotation (b / a)).prodCongr
      (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞), fun p => ?_, ?_⟩, fun x => rfl⟩
    · exact Manifold.Orientation.PreservesAt.prodMap
        (BordismB.SolidTorus.preserves_circleRotation (b / a) p.1)
        ((Manifold.Orientation.icc 0 1).preserves_diffeomorph_refl p.2)
        ((BordismB.SolidTorus.circleRotation (b / a)).mdifferentiable (by simp) _)
        ((Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).mdifferentiable (by simp) _)
    · exact Set.image_singleton.trans (congrArg _ (Prod.ext (div_mul_cancel b a) rfl))

section HalfPlane

variable (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
  (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))

/-- A translation of the closed half-plane along its boundary line is an isomorphism from the
half-plane with one marked boundary point to the half-plane with another. -/
theorem exists_iso_halfPlane {p q : EuclideanHalfSpace 2} (hp : p.1 0 = 0) (hq : q.1 0 = 0) :
    ∃ f : Iso (Manifold.Orientation.ofModel (𝓡∂ 2) w) {p}
        (Manifold.Orientation.ofModel (𝓡∂ 2) w) {q},
      ∀ x, (f.toDiffeomorph x).1 = x.1 + (q.1 - p.1) := by
  have hv : (q.1 - p.1) 0 = 0 := by simp [hp, hq]
  refine ⟨⟨⟨(Surface.HalfSpace.shift _ hv).toEquiv, Surface.HalfSpace.contMDiff_shift _ hv,
    Surface.HalfSpace.contMDiff_shift_symm _ hv⟩, Surface.HalfSpace.preserves_shift _ hv w, ?_⟩,
    fun x => rfl⟩
  refine (Set.image_singleton).trans (congrArg _ (Subtype.ext ?_))
  exact add_sub_cancel p.1 q.1

/-- The half-plane marked at a boundary point is not isomorphic to the half-plane marked at an
interior point. -/
theorem isEmpty_iso_halfPlane {p q : EuclideanHalfSpace 2} (hp : p.1 0 = 0) (hq : 0 < q.1 0) :
    IsEmpty (Iso (Manifold.Orientation.ofModel (𝓡∂ 2) w) {p}
        (Manifold.Orientation.ofModel (𝓡∂ 2) w) {q}) := by
  refine ⟨fun f => ?_⟩
  have h : f.toDiffeomorph p = q := (apply_mem_iff f p).2 rfl
  have h' := (apply_mem_boundary_iff f p).2 ((Surface.HalfSpace.mem_boundary_iff p).2 hp)
  rw [h, Surface.HalfSpace.mem_boundary_iff] at h'
  exact hq.ne' h'

end HalfPlane

end Published2.MarkedSurface.IsoSanity
