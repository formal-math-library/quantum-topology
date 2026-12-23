import Canon.Published.Bordism.StructuredPlane
import Mathlib

/-!
# Tests for planes with a tangential structure

* The frame bundle of a family of vector spaces `E x` of dimension `d`: a structured plane is the
  same as an injective linear map from one of the `E x` to the ambient space, that is, a plane with
  an isomorphism onto one of the fibres.
* The one-point space: a structured plane is a plane.
* The group `GL(d, ℝ)` itself: a structured plane is a framed plane.
* The plane has dimension `d`, and it is carried along with the structure by injective linear maps.
* There is no structured plane in a space of smaller dimension.
-/

namespace Published.Bordism.StructuredPlaneSanity

open Matrix structuredPlanes

variable {d : ℕ} {P : Type*} {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W']
  [Module ℝ W'] [MulAction (GL (Fin d) ℝ) P] [TopologicalSpace P] [TopologicalSpace W]
  [TopologicalSpace W']

/-! ### First properties -/

/-- Property. A matrix that acts on the frame and on the point of `P` does not change the class. -/
theorem mk_smul (g : GL (Fin d) ℝ) (b : PlaneFrame d W) (p : P) :
    mk (g • b) (g • p) = mk b p :=
  Quotient.sound ⟨g, rfl⟩

/-- Value. To act on the point of `P` by a matrix `g` is to replace the frame `b` by the frame `b g`,
whose `j`-th vector is the combination of the vectors of `b` with the coefficients of the `j`-th
column of `g`. -/
theorem mk_smul_right (g : GL (Fin d) ℝ) (b : PlaneFrame d W) (p : P) :
    ∃ b' : PlaneFrame d W, (∀ j, b'.1 j = ∑ i, g.1 i j • b.1 i) ∧ mk b (g • p) = mk b' p := by
  refine ⟨g⁻¹ • b, fun j => ?_, ?_⟩
  · change ∑ i, ((g⁻¹)⁻¹).1 i j • b.1 i = ∑ i, g.1 i j • b.1 i
    rw [inv_inv]
  · have h := mk_smul g (g⁻¹ • b) p
    rwa [smul_inv_smul] at h

/-- Property. Two pairs have the same class only if a matrix carries one to the other. -/
theorem mk_eq_mk_iff (b b' : PlaneFrame d W) (p p' : P) :
    mk b p = mk b' p' ↔ ∃ g : GL (Fin d) ℝ, g • b' = b ∧ g • p' = p :=
  Quotient.eq''.trans (exists_congr fun _ => Prod.ext_iff)

/-- Property. Every structured plane has a frame. -/
theorem exists_mk_eq (c : structuredPlanes d P W) :
    ∃ (b : PlaneFrame d W) (p : P), mk b p = c := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  exact ⟨x.1, x.2, rfl⟩

/-- Property. The underlying space of a structured plane has dimension `d`. -/
theorem finrank_plane (c : structuredPlanes d P W) : Module.finrank ℝ (plane c) = d := by
  obtain ⟨b, p, rfl⟩ := exists_mk_eq c
  exact (finrank_span_eq_card b.2).trans (Fintype.card_fin d)

/-- Property. An injective linear map carries the plane along with the structure. -/
theorem plane_map (f : W →ₗ[ℝ] W') (hf : Function.Injective f) (c : structuredPlanes d P W) :
    plane (structuredPlanes.map f hf c) = (plane c).map f := by
  obtain ⟨b, p, rfl⟩ := exists_mk_eq c
  change Submodule.span ℝ (Set.range (f ∘ b.1)) = (Submodule.span ℝ (Set.range b.1)).map f
  rw [Submodule.map_span, Set.range_comp]

/-- Property. The space of structured planes has the quotient topology: a map out of it is continuous
exactly when it is continuous in the frame and the point of `P`. -/
theorem isQuotientMap_mk :
    Topology.IsQuotientMap fun x : PlaneFrame d W × P => mk x.1 x.2 :=
  isQuotientMap_quotient_mk'

/-- Non-example. A space of dimension less than `d` has no structured plane. -/
theorem isEmpty_of_finrank_lt [FiniteDimensional ℝ W] (h : Module.finrank ℝ W < d) :
    IsEmpty (structuredPlanes d P W) :=
  ⟨fun c => absurd ((plane c).finrank_le) (by rw [finrank_plane]; exact not_le.2 h)⟩

/-! ### Frames of one plane -/

omit [TopologicalSpace W] in
/-- Property. Two frames of the same plane differ by an invertible matrix. -/
theorem exists_smul_eq (b b' : PlaneFrame d W)
    (h : Submodule.span ℝ (Set.range b.1) = Submodule.span ℝ (Set.range b'.1)) :
    ∃ g : GL (Fin d) ℝ, g • b = b' := by
  let B := Module.Basis.span b.2
  let B' := (Module.Basis.span b'.2).map (LinearEquiv.ofEq _ _ h.symm)
  refine ⟨⟨B'.toMatrix B, B.toMatrix B', B'.toMatrix_mul_toMatrix_flip B,
    B.toMatrix_mul_toMatrix_flip B'⟩, Subtype.ext (funext fun j => ?_)⟩
  have h1 : (B' j : W) = b'.1 j := by
    simp [B', Module.Basis.span_apply]
  have h2 : ∑ i, B.repr (B' j) i • (B i : W) = B' j := by
    have h3 := congrArg (Submodule.subtype _) (B.sum_repr (B' j))
    rwa [_root_.map_sum] at h3
  change ∑ i, B.toMatrix B' i j • b.1 i = b'.1 j
  rw [← h1, ← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.toMatrix_apply]
  exact congrArg _ (congrArg Subtype.val (Module.Basis.span_apply b.2 i)).symm

/-- Example. Without any structure, when `P` is a point, a structured plane is a plane: the map to
the planes is injective, and every subspace of dimension `d` is in its image. -/
theorem plane_injective [Subsingleton P] :
    Function.Injective (plane : structuredPlanes d P W → Submodule ℝ W) := by
  intro c c' h
  obtain ⟨b, p, rfl⟩ := exists_mk_eq c
  obtain ⟨b', p', rfl⟩ := exists_mk_eq c'
  obtain ⟨g, hg⟩ := exists_smul_eq b' b h.symm
  exact (mk_eq_mk_iff b b' p p').2 ⟨g, hg, Subsingleton.elim _ _⟩

/-- Example. Every subspace of dimension `d` carries a structure, if there is a point of `P`. -/
theorem exists_plane_eq [Nonempty P] (V : Submodule ℝ W) (hV : Module.finrank ℝ V = d)
    [FiniteDimensional ℝ V] : ∃ c : structuredPlanes d P W, plane c = V := by
  let B := Module.finBasisOfFinrankEq ℝ V hV
  refine ⟨mk ⟨V.subtype ∘ B, B.linearIndependent.map' _ V.ker_subtype⟩ (Classical.arbitrary P), ?_⟩
  change Submodule.span ℝ (Set.range (V.subtype ∘ B)) = V
  rw [Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_top, V.range_subtype]

/-- Example. When `P` is the group `GL(d, ℝ)`, a structured plane is a plane with a frame: each
class has exactly one frame that goes with the unit matrix. -/
theorem existsUnique_frame [TopologicalSpace (GL (Fin d) ℝ)]
    (c : structuredPlanes d (GL (Fin d) ℝ) W) : ∃! b : PlaneFrame d W, mk b 1 = c := by
  obtain ⟨b, g, rfl⟩ := exists_mk_eq c
  refine ⟨g⁻¹ • b, ?_, fun b' hb' => ?_⟩
  · have := mk_smul g⁻¹ b g
    rwa [smul_eq_mul, inv_mul_cancel] at this
  · obtain ⟨h, rfl, hh⟩ := (mk_eq_mk_iff b' b 1 g).1 hb'
    rw [eq_inv_of_mul_eq_one_left hh]

/-! ### The frame bundle of a family of vector spaces -/

section FrameBundle

variable {X : Type*} {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Σ x, PlaneFrame d (E x))]

/-- Example. When `P` is the frame bundle of a family of vector spaces `E x` of dimension `d`, a
structured plane is the same as a point `x` with an injective linear map from `E x` to the ambient
space, hence a plane with an isomorphism onto the fibre `E x`. -/
theorem existsUnique_linearMap (hE : ∀ x, Module.finrank ℝ (E x) = d)
    [∀ x, FiniteDimensional ℝ (E x)]
    (c : structuredPlanes d (Σ x, PlaneFrame d (E x)) W) :
    ∃! y : Σ x, {φ : E x →ₗ[ℝ] W // Function.Injective φ},
      ∀ p : PlaneFrame d (E y.1), mk (p.map y.2.1 y.2.2) ⟨y.1, p⟩ = c := by
  obtain ⟨b, ⟨x, p₀⟩, rfl⟩ := exists_mk_eq c
  have span_top (x : X) (p : PlaneFrame d (E x)) : Submodule.span ℝ (Set.range p.1) = ⊤ :=
    p.2.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hE])
  let B := Module.Basis.mk p₀.2 (span_top x p₀).ge
  let φ : E x →ₗ[ℝ] W := B.constr ℝ b.1
  have hB (j : Fin d) : B j = p₀.1 j := Module.Basis.mk_apply _ _ j
  have hφ₀ (j : Fin d) : φ (p₀.1 j) = b.1 j := by rw [← hB, Module.Basis.constr_basis]
  have hφ : Function.Injective φ := by
    have h : φ = (Fintype.linearCombination ℝ b.1).comp B.equivFun.toLinearMap :=
      B.ext fun j => by simp [φ, Fintype.linearCombination_apply, Module.Basis.equivFun_apply,
        Finsupp.single_apply]
    rw [h, LinearMap.coe_comp]
    exact (linearIndependent_iff_injective_fintypeLinearCombination.1 b.2).comp B.equivFun.injective
  have hmap : p₀.map φ hφ = b := Subtype.ext (funext hφ₀)
  refine ⟨⟨x, φ, hφ⟩, fun p => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := exists_smul_eq p₀ p ((span_top x p₀).trans (span_top x p).symm)
    rw [PlaneFrame.map_smul, hmap]
    exact mk_smul g b (⟨x, p₀⟩ : Σ x, PlaneFrame d (E x))
  · rintro ⟨x', φ', hφ'⟩ h
    let B' := Module.finBasisOfFinrankEq ℝ (E x') (hE x')
    have h' := h ⟨B', B'.linearIndependent⟩
    generalize (⟨B', B'.linearIndependent⟩ : PlaneFrame d (E x')) = p at h'
    obtain ⟨g, hg, hg'⟩ := (mk_eq_mk_iff _ _ _ _).1 h'
    rw [Sigma.smul_mk] at hg'
    cases hg'
    rw [PlaneFrame.map_smul] at hg
    have h2 : b = p₀.map φ' hφ' := MulAction.injective g hg
    have h3 : φ' = φ := B.ext fun j => by
      rw [hB, hφ₀, h2]
      rfl
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext h3))

end FrameBundle

end Published.Bordism.StructuredPlaneSanity
