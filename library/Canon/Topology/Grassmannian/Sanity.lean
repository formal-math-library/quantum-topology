import Canon.Topology.Grassmannian
import Canon.Lemmas.Analysis.StarProjection
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.Grassmannian
import Mathlib.Topology.Maps.Basic

/-!
# Tests for the real Grassmannian

The tests check the projection model `RealGrassmannian d E` against the classical descriptions of
the Grassmannian: its points are in bijection with the `d`-dimensional subspaces, and so with the
points of Mathlib's algebraic Grassmannian of quotients of rank `n - d`, the orthogonal
group acts transitively with quotient topology (so that the space is `O(n) / (O(d) × O(n - d))`),
it is compact, `Gr_0` and `Gr_n` are points, passing to orthogonal complements identifies `Gr_d`
with `Gr_{n-d}`, the Grassmannian of lines in the plane is a circle, and a linear isometric
embedding induces the map of Grassmannians that sends a plane to its image.  The reflection in a
plane, `1 - 2 P`, is an orthogonal involution, and planes of two orthogonal summands have a
direct sum.
-/

namespace RealGrassmannian

namespace Sanity

open Module

universe u

variable {d d' : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-! ### Points and planes -/

/-- The plane of a point of `Gr_d(E)` has dimension `d`. -/
theorem finrank_toSubmodule (P : RealGrassmannian d E) : finrank ℝ P.toSubmodule = d :=
  P.2.2

/-- A point of the Grassmannian is the orthogonal projection onto its plane. -/
theorem val_eq_starProjection (P : RealGrassmannian d E) :
    P.1 = P.toSubmodule.starProjection := by
  obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp P.2.1
  exact h

/-- A point of the Grassmannian is determined by its plane. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : RealGrassmannian d E → Submodule ℝ E) :=
  fun P Q h => Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff P.2.1 Q.2.1).mpr h)

/-- Every subspace of dimension `d` is the plane of exactly one point of `Gr_d(E)`: the points
of the Grassmannian are the `d`-dimensional subspaces. -/
theorem existsUnique_toSubmodule_eq (K : Submodule ℝ E) (hK : finrank ℝ K = d) :
    ∃! P : RealGrassmannian d E, P.toSubmodule = K := by
  refine ⟨⟨K.starProjection, isStarProjection_starProjection, ?_⟩, ?_, ?_⟩
  · rw [Submodule.range_starProjection]; exact hK
  · exact Submodule.range_starProjection K
  · intro Q hQ
    exact toSubmodule_injective (hQ.trans (Submodule.range_starProjection K).symm)

/-- The plane of the point given by the orthogonal projection onto `K` is `K`. -/
theorem toSubmodule_eq_of_val_eq (K : Submodule ℝ E) (P : RealGrassmannian d E)
    (h : P.1 = K.starProjection) : P.toSubmodule = K := by
  show P.1.range = K
  rw [h, Submodule.range_starProjection]

/-- Link with Mathlib's algebraic Grassmannian `Module.Grassmannian ℝ E k`, the set of the
submodules whose quotient has rank `k`: for `d` at most the dimension `n` of `E`, sending a point
to its plane is a bijection from `Gr_d(E)` onto `Module.Grassmannian ℝ E (n - d)`. -/
theorem exists_equiv_moduleGrassmannian (hd : d ≤ finrank ℝ E) :
    ∃ e : RealGrassmannian d E ≃ Module.Grassmannian ℝ E (finrank ℝ E - d),
      ∀ P, (e P).toSubmodule = P.toSubmodule := by
  have hrank : ∀ K : Submodule ℝ E, ∀ p : PrimeSpectrum ℝ,
      rankAtStalk (R := ℝ) (E ⧸ K) p = finrank ℝ (E ⧸ K) := fun K p => by
    rw [rankAtStalk_eq_finrank_of_free]; rfl
  let f : RealGrassmannian d E → Module.Grassmannian ℝ E (finrank ℝ E - d) := fun P =>
    { toSubmodule := P.toSubmodule
      finite_quotient := inferInstance
      projective_quotient := inferInstance
      rankAtStalk_eq := fun p => by
        rw [hrank, Submodule.finrank_quotient, finrank_toSubmodule P] }
  have hf : Function.Bijective f := by
    constructor
    · intro P Q h
      exact toSubmodule_injective (congrArg Module.Grassmannian.toSubmodule h)
    · intro N
      obtain ⟨p⟩ : Nonempty (PrimeSpectrum ℝ) := inferInstance
      have h1 : finrank ℝ (E ⧸ N.toSubmodule) = finrank ℝ E - d := by
        rw [← hrank N.toSubmodule p]; exact N.rankAtStalk_eq p
      have h2 : finrank ℝ N.toSubmodule = d := by
        have := Submodule.finrank_quotient_add_finrank N.toSubmodule
        omega
      obtain ⟨P, hP, -⟩ := existsUnique_toSubmodule_eq N.toSubmodule h2
      exact ⟨P, Module.Grassmannian.ext hP⟩
  exact ⟨Equiv.ofBijective f hf, fun P => rfl⟩

/-- The trace of the projection of a point of `Gr_d(E)` is `d`. -/
theorem trace_val (P : RealGrassmannian d E) :
    LinearMap.trace ℝ E (P.1 : E →ₗ[ℝ] E) = d := by
  rw [StarProjection.trace_eq_finrank_range P.2.1, P.2.2]

/-! ### Small and large planes -/

/-- The only point of `Gr_0(E)` is the zero operator. -/
theorem val_eq_zero (P : RealGrassmannian 0 E) : P.1 = 0 := by
  have h : P.1.range = ⊥ := Submodule.finrank_eq_zero.mp P.2.2
  ext x
  have hx : P.1 x ∈ P.1.range := ⟨x, rfl⟩
  rw [h] at hx
  simpa using hx

/-- The only point of `Gr_n(E)`, with `n` the dimension of `E`, is the identity operator. -/
theorem val_eq_one (P : RealGrassmannian (finrank ℝ E) E) : P.1 = 1 := by
  have h : P.1.range = ⊤ := Submodule.eq_top_of_finrank_eq P.2.2
  obtain ⟨_, hP⟩ := isStarProjection_iff_eq_starProjection_range.mp P.2.1
  rw [hP]
  simp only [h]
  exact Submodule.starProjection_top'

/-- The Grassmannian `Gr_d(E)` has a point exactly when `d` is at most the dimension of `E`. -/
theorem nonempty_iff : Nonempty (RealGrassmannian d E) ↔ d ≤ finrank ℝ E := by
  constructor
  · rintro ⟨P⟩
    rw [← P.2.2]
    exact Submodule.finrank_le _
  · intro h
    obtain ⟨K, hK⟩ := StarProjection.exists_submodule_finrank_eq (E := E) h
    obtain ⟨P, -, -⟩ := existsUnique_toSubmodule_eq K hK
    exact ⟨P⟩

/-- The Grassmannian `Gr_d(E)` is empty exactly when `d` exceeds the dimension of `E`. -/
theorem isEmpty_iff : IsEmpty (RealGrassmannian d E) ↔ finrank ℝ E < d := by
  rw [← not_nonempty_iff, nonempty_iff, not_le]

/-! ### Topology -/

/-- The Grassmannian is compact. -/
theorem compactSpace : CompactSpace (RealGrassmannian d E) :=
  isCompact_iff_compactSpace.mp (StarProjection.isCompact_setOf_finrank_range_eq d)

/-- Passing to the orthogonal complement is a homeomorphism from `Gr_d(E)` to `Gr_{d'}(E)` when
`d + d'` is the dimension of `E`. -/
theorem exists_homeomorph_orthogonal (h : d + d' = finrank ℝ E) :
    ∃ φ : RealGrassmannian d E ≃ₜ RealGrassmannian d' E,
      ∀ P, (φ P).toSubmodule = P.toSubmodule ᗮ := by
  have key : ∀ {a b : ℕ}, a + b = finrank ℝ E → ∀ P : RealGrassmannian a E,
      IsStarProjection (1 - P.1) ∧ finrank ℝ (1 - P.1).range = b := by
    intro a b hab P
    refine ⟨P.2.1.one_sub, ?_⟩
    have := StarProjection.finrank_range_one_sub P.2.1
    rw [P.2.2] at this
    omega
  refine ⟨{ toFun := fun P => ⟨1 - P.1, key h P⟩
            invFun := fun P => ⟨1 - P.1, key ((add_comm d' d).trans h) P⟩
            left_inv := fun P => Subtype.ext (sub_sub_cancel 1 P.1)
            right_inv := fun P => Subtype.ext (sub_sub_cancel 1 P.1)
            continuous_toFun :=
              Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
            continuous_invFun :=
              Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _ }, ?_⟩
  intro P
  exact StarProjection.range_one_sub P.2.1

/-! ### The action of the orthogonal group -/

/-- The orthogonal group acts transitively on the `d`-planes: any two points of `Gr_d(E)` are
conjugate by an orthogonal transformation. -/
theorem exists_unitary_conj_eq (P Q : RealGrassmannian d E) :
    ∃ u : unitary (E →L[ℝ] E), (u : E →L[ℝ] E) * P.1 * star (u : E →L[ℝ] E) = Q.1 :=
  StarProjection.exists_unitary_conj_eq P.2.1 Q.2.1 (P.2.2.trans Q.2.2.symm)

/-- An orthogonal transformation `u` moves the plane `K` of a point `P` to the plane `u K`, and
the moved point is `u P u⁻¹`. -/
theorem range_conj (u : unitary (E →L[ℝ] E)) (P : RealGrassmannian d E) :
    ((u : E →L[ℝ] E) * P.1 * star (u : E →L[ℝ] E)).range =
      P.toSubmodule.map ((u : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
  StarProjection.range_conj u P.1

/-- The action of the orthogonal group of `E` on `Gr_d(E)`: the point `u P u⁻¹`. -/
noncomputable def conj (u : unitary (E →L[ℝ] E)) (P : RealGrassmannian d E) :
    RealGrassmannian d E :=
  ⟨(u : E →L[ℝ] E) * P.1 * star (u : E →L[ℝ] E), StarProjection.isStarProjection_conj u P.2.1,
    (StarProjection.finrank_range_conj u P.1).trans P.2.2⟩

/-- The orbit map `u ↦ u P u⁻¹` of the orthogonal group at any point `P` is a quotient map onto
the Grassmannian: the Grassmannian is the homogeneous space of the orthogonal group by the
stabiliser of a plane. -/
theorem isQuotientMap_conj (P : RealGrassmannian d E) :
    Topology.IsQuotientMap fun u : unitary (E →L[ℝ] E) => conj u P := by
  have := StarProjection.compactSpace_unitary (E := E)
  have hc : Continuous fun u : unitary (E →L[ℝ] E) => conj u P := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.mul continuous_const).mul
      (continuous_star.comp continuous_subtype_val)
  refine hc.isClosedMap.isQuotientMap hc fun Q => ?_
  obtain ⟨u, hu⟩ := exists_unitary_conj_eq P Q
  exact ⟨u, Subtype.ext hu⟩

/-- The stabiliser of a point consists of the orthogonal transformations that map its plane onto
itself (and hence also the orthogonal complement onto itself): the block-diagonal subgroup
`O(d) × O(n - d)`. -/
theorem conj_eq_self_iff (u : unitary (E →L[ℝ] E)) (P : RealGrassmannian d E) :
    conj u P = P ↔ P.toSubmodule.map ((u : E →L[ℝ] E) : E →ₗ[ℝ] E) = P.toSubmodule := by
  rw [← range_conj]
  constructor
  · intro h
    exact congrArg toSubmodule h
  · intro h
    exact toSubmodule_injective h

/-! ### Lines in the plane -/

/-- The real axis of the complex plane is a point of `Gr_1(ℂ)`: its projection is `z ↦ re z`. -/
theorem exists_realAxis :
    ∃ P : RealGrassmannian 1 ℂ, ∀ z : ℂ, P.1 z = (z.re : ℂ) := by
  refine ⟨⟨StarProjection.lineProj 1, StarProjection.isStarProjection_lineProj (by simp),
    StarProjection.finrank_range_lineProj (by simp)⟩, fun z => ?_⟩
  show StarProjection.lineProj 1 z = _
  rw [StarProjection.lineProj_apply, one_mul, Complex.add_conj]
  push_cast
  ring

/-- An oblique projection is not a point of the Grassmannian: the idempotent operator
`z ↦ re z + im z` of the complex plane has the real axis as its range, but it is not
self-adjoint. -/
theorem not_exists_oblique :
    ¬ ∃ P : RealGrassmannian 1 ℂ, ∀ z : ℂ, P.1 z = ((z.re + z.im : ℝ) : ℂ) := by
  rintro ⟨P, hP⟩
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp P.2.1.isSelfAdjoint) 1
    Complex.I
  simp only [ContinuousLinearMap.coe_coe, Complex.inner, hP] at hs
  simp at hs

/-- The identity of the complex plane is not a point of `Gr_1(ℂ)`: its rank is two. -/
theorem not_exists_one : ¬ ∃ P : RealGrassmannian 1 ℂ, P.1 = 1 := by
  rintro ⟨P, hP⟩
  have h := trace_val P
  rw [hP, StarProjection.trace_complex] at h
  simp at h

/-- The Grassmannian of lines in the plane is a circle: the line spanned by a unit vector `w` of
the complex plane corresponds to the point `w ^ 2` of the unit circle, which is `2 P(1) - 1` in
terms of the projection `P` onto the line. -/
theorem exists_homeomorph_circle :
    ∃ φ : RealGrassmannian 1 ℂ ≃ₜ Circle, ∀ P, (φ P : ℂ) = 2 * P.1 1 - 1 := by
  refine ⟨{ toFun := fun P => ⟨2 * P.1 1 - 1,
              mem_sphere_zero_iff_norm.2 (StarProjection.norm_two_mul_sub_one P.2.1)⟩
            invFun := fun c => ⟨StarProjection.lineProj c,
              StarProjection.isStarProjection_lineProj c.norm_coe,
              StarProjection.finrank_range_lineProj c.norm_coe⟩
            left_inv := fun P => Subtype.ext (StarProjection.eq_lineProj P.2.1 P.2.2).symm
            right_inv := fun c => Circle.ext (by
              show 2 * StarProjection.lineProj (c : ℂ) 1 - 1 = c
              rw [StarProjection.lineProj_apply]; simp)
            continuous_toFun := by
              refine Continuous.subtype_mk ?_ _
              exact (continuous_const.mul
                (continuous_subtype_val.clm_apply continuous_const)).sub continuous_const
            continuous_invFun := by
              refine Continuous.subtype_mk ?_ _
              exact StarProjection.continuous_lineProj.comp continuous_subtype_val }, ?_⟩
  intro P
  rfl

/-! ### Functoriality -/

/-- A linear isometric embedding `φ : E → F` induces a continuous injective map of Grassmannians
that sends a plane to its image under `φ`. -/
theorem exists_map {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (φ : E →ₗᵢ[ℝ] F) :
    ∃ f : RealGrassmannian d E → RealGrassmannian d F, Continuous f ∧ Function.Injective f ∧
      ∀ P : RealGrassmannian d E, (f P).toSubmodule = P.toSubmodule.map φ.toLinearMap := by
  let f : RealGrassmannian d E → RealGrassmannian d F := fun P =>
    ⟨_, StarProjection.isStarProjection_map φ P.2.1,
      (StarProjection.finrank_range_map φ P.1).trans P.2.2⟩
  have hf : ∀ P : RealGrassmannian d E, (f P).toSubmodule = P.toSubmodule.map φ.toLinearMap :=
    fun P => StarProjection.range_map φ P.1
  refine ⟨f,
    Continuous.subtype_mk ((StarProjection.continuous_map φ).comp continuous_subtype_val) _,
    fun P Q h => ?_, hf⟩
  have h' : (f P).toSubmodule = (f Q).toSubmodule := congrArg toSubmodule h
  rw [hf P, hf Q] at h'
  exact toSubmodule_injective (Submodule.map_injective_of_injective φ.injective h')

/-! ### Reflections and direct sums -/

/-- The reflection in a plane.  For a point `P` of `Gr_d(E)` the operator `1 - 2 P` is an
orthogonal involution of `E`: it is multiplication by `-1` on the plane of `P` and the identity
on its orthogonal complement. -/
theorem exists_reflection (P : RealGrassmannian d E) :
    ∃ τ : unitary (E →L[ℝ] E), (τ : E →L[ℝ] E) = 1 - 2 • P.1 ∧
      (τ : E →L[ℝ] E) * (τ : E →L[ℝ] E) = 1 ∧
      (∀ x ∈ P.toSubmodule, (τ : E →L[ℝ] E) x = -x) ∧
      ∀ x ∈ P.toSubmoduleᗮ, (τ : E →L[ℝ] E) x = x := by
  have hPP : P.1 * P.1 = P.1 := P.2.1.isIdempotentElem.eq
  have hstar : star P.1 = P.1 := P.2.1.isSelfAdjoint.star_eq
  have hsq : (1 - 2 • P.1) * (1 - 2 • P.1) = (1 : E →L[ℝ] E) := by
    have : (1 - 2 • P.1) * (1 - 2 • P.1) = 1 - 4 • P.1 + 4 • (P.1 * P.1) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
        smul_smul]
      module
    rw [this, hPP]
    module
  have hst : star (1 - 2 • P.1 : E →L[ℝ] E) = 1 - 2 • P.1 := by
    rw [star_sub, star_one, star_smul, hstar]
    simp
  refine ⟨⟨1 - 2 • P.1, by rw [Unitary.mem_iff, hst]; exact ⟨hsq, hsq⟩⟩, rfl, hsq, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    have h1 : P.1 (P.1 y) = P.1 y := congrArg (fun f : E →L[ℝ] E => f y) hPP
    change (1 - 2 • P.1 : E →L[ℝ] E) (P.1 y) = -P.1 y
    simp only [sub_apply, one_apply_eq_self, smul_apply, h1]
    module
  · intro x hx
    rw [toSubmodule, ← StarProjection.range_one_sub P.2.1] at hx
    obtain ⟨y, rfl⟩ := hx
    have h1 : P.1 (P.1 y) = P.1 y := congrArg (fun f : E →L[ℝ] E => f y) hPP
    change (1 - 2 • P.1 : E →L[ℝ] E) ((1 - P.1 : E →L[ℝ] E) y) = (1 - P.1 : E →L[ℝ] E) y
    simp only [sub_apply, one_apply_eq_self, smul_apply, map_sub, h1]
    module

/-- Direct sums.  Let `φ` and `ψ` be linear isometric embeddings of `E` and of `E'` into `F` with
orthogonal images, as the two summands of `E ⊕ E'`.  A `d`-plane of `E` and a `d'`-plane of `E'`
have a direct sum, a `(d + d')`-plane of `F`: the span of their images under `φ` and `ψ`. -/
theorem exists_directSum {E' F : Type u} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (φ : E →ₗᵢ[ℝ] F) (ψ : E' →ₗᵢ[ℝ] F)
    (h : ∀ x y, inner ℝ (φ x) (ψ y) = 0) (P : RealGrassmannian d E)
    (Q : RealGrassmannian d' E') :
    ∃ R : RealGrassmannian (d + d') F,
      R.toSubmodule = P.toSubmodule.map φ.toLinearMap ⊔ Q.toSubmodule.map ψ.toLinearMap := by
  set A : F →L[ℝ] F := φ.toContinuousLinearMap ∘L P.1 ∘L
    ContinuousLinearMap.adjoint φ.toContinuousLinearMap with hA
  set B : F →L[ℝ] F := ψ.toContinuousLinearMap ∘L Q.1 ∘L
    ContinuousLinearMap.adjoint ψ.toContinuousLinearMap with hB
  have hAp : IsStarProjection A := StarProjection.isStarProjection_map φ P.2.1
  have hBp : IsStarProjection B := StarProjection.isStarProjection_map ψ Q.2.1
  -- the adjoint of `φ` kills the image of `ψ`, and conversely
  have h1 : ∀ y, ContinuousLinearMap.adjoint φ.toContinuousLinearMap (ψ y) = 0 := fun y => by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ContinuousLinearMap.adjoint_inner_right]
    exact h _ y
  have h2 : ∀ x, ContinuousLinearMap.adjoint ψ.toContinuousLinearMap (φ x) = 0 := fun x => by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm]
    exact h x _
  have hAB : A * B = 0 := by
    ext z
    change φ (P.1 (ContinuousLinearMap.adjoint φ.toContinuousLinearMap
      (ψ (Q.1 (ContinuousLinearMap.adjoint ψ.toContinuousLinearMap z))))) = 0
    rw [h1, map_zero, map_zero]
  have hBA : B * A = 0 := by
    ext z
    change ψ (Q.1 (ContinuousLinearMap.adjoint ψ.toContinuousLinearMap
      (φ (P.1 (ContinuousLinearMap.adjoint φ.toContinuousLinearMap z))))) = 0
    rw [h2, map_zero, map_zero]
  have hS : IsStarProjection (A + B) := hAp.add hBp hAB
  have hAA : ∀ z, A (A z) = A z := fun z =>
    congrArg (fun f : F →L[ℝ] F => f z) hAp.isIdempotentElem.eq
  have hBB : ∀ z, B (B z) = B z := fun z =>
    congrArg (fun f : F →L[ℝ] F => f z) hBp.isIdempotentElem.eq
  have hAB' : ∀ z, A (B z) = 0 := fun z => congrArg (fun f : F →L[ℝ] F => f z) hAB
  have hBA' : ∀ z, B (A z) = 0 := fun z => congrArg (fun f : F →L[ℝ] F => f z) hBA
  have hrange : (A + B).range = A.range ⊔ B.range := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact Submodule.add_mem_sup ⟨z, rfl⟩ ⟨z, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact ⟨A z, by change A (A z) + B (A z) = A z; rw [hAA, hBA', add_zero]⟩
      · rintro _ ⟨z, rfl⟩
        exact ⟨B z, by change A (B z) + B (B z) = B z; rw [hAB', hBB, zero_add]⟩
  have hrank : finrank ℝ (A + B).range = d + d' := by
    have t1 := StarProjection.trace_eq_finrank_range hAp
    have t2 := StarProjection.trace_eq_finrank_range hBp
    have t3 := StarProjection.trace_eq_finrank_range hS
    have t4 : LinearMap.trace ℝ F ((A + B : F →L[ℝ] F) : F →ₗ[ℝ] F) =
        LinearMap.trace ℝ F (A : F →ₗ[ℝ] F) + LinearMap.trace ℝ F (B : F →ₗ[ℝ] F) := by
      rw [← map_add]
      rfl
    have r1 : finrank ℝ A.range = d := (StarProjection.finrank_range_map φ P.1).trans P.2.2
    have r2 : finrank ℝ B.range = d' := (StarProjection.finrank_range_map ψ Q.1).trans Q.2.2
    rw [t4, t1, t2, r1, r2] at t3
    exact_mod_cast t3.symm
  refine ⟨⟨A + B, hS, hrank⟩, ?_⟩
  change (A + B).range = _
  rw [hrange, hA, hB, StarProjection.range_map, StarProjection.range_map]
  rfl

end Sanity

end RealGrassmannian
