import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Lemmas.Tangle.Higher.GaussExamples
import Canon.Published2.StructuredTangle.NormalStructure
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.VectorBundle.Hom

/-!
# Tests for structures on the normal bundle of a submanifold

*Values.*  A map from a linear subspace of a Euclidean space to `P` is a structure exactly when its
values lie over the orthogonal complement of the subspace.

*Orientations.*  The unit circle of the plane, whose normal line at `z` is spanned by `z`, has
exactly one structure for the Grassmannian itself, exactly two for the circle of oriented lines,
the outward and the inward normals, and none for the universal cover of the circle of lines.

*Framings.*  For the paths in the Grassmannian that end at a given plane, a structure is a framing
of the submanifold in the sense of Lurie.

*Normal structures.*  For the planes with an isomorphism to a fibre of a vector bundle on `B`, a
structure is a map to `B` with an isomorphism of the pullback of the bundle and the normal bundle.

*What is excluded.*  The closed half-line has no structure, as it is not a submanifold; a nonempty
set has no structure with values in the empty space.
-/

namespace Published2.StructuredTangle

namespace NormalStructureSanity

open HigherBord HigherTangle Module StarProjection

open scoped ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {τ : StableFraming I X W V} {c : ℕ} {P : Type*} [TopologicalSpace P]
  {θ : C(P, RealGrassmannian c V)} {M₀ : Set X}

/-- A structure is determined by its lift. -/
theorem ext_lift {S T : NormalStructure τ θ M₀} (h : ∀ x, S.lift x = T.lift x) : S = T := by
  have hl : S.lift = T.lift := ContinuousMap.ext h
  cases S
  cases T
  simp only at hl
  subst hl
  rfl

/-- A point of a plane of the Grassmannian is determined by the plane. -/
theorem grassmannian_ext {Q R : RealGrassmannian c V} (h : Q.toSubmodule = R.toSubmodule) : Q = R :=
  Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff Q.2.1 R.2.1).mpr h)

/-- If the planes have at most one point of `P` over them, there is at most one structure: for the
Grassmannian itself, a structure is no extra datum. -/
theorem subsingleton_of_injective (hθ : Function.Injective θ) :
    Subsingleton (NormalStructure τ θ M₀) :=
  ⟨fun S T => ext_lift fun x =>
    hθ (grassmannian_ext ((S.lift_gauss x).trans (T.lift_gauss x).symm))⟩

/-- A nonempty set has no structure with values in the empty space. -/
theorem isEmpty_of_isEmpty [IsEmpty P] (hM : M₀.Nonempty) : IsEmpty (NormalStructure τ θ M₀) :=
  ⟨fun S => isEmptyElim (S.lift ⟨_, hM.some_mem⟩)⟩

/-- The dimension of a submanifold with a structure: the dimensions of its tangent space and of the
stabilising space and the codimension add up to the dimension of the ambient space. -/
theorem finrank_tangentSpaceAt_add [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (S : NormalStructure τ θ M₀) (x : M₀) :
    finrank ℝ (tangentSpaceAt I M₀ x) + finrank ℝ W + c = finrank ℝ V := by
  have h : finrank ℝ (τ.gaussPlane M₀ x) = c := by
    rw [← S.lift_gauss x]
    exact (θ (S.lift x)).2.2
  rw [← h]
  exact τ.finrank_gaussPlane_add M₀ x

/-- For the space of paths in the Grassmannian that end at the plane `P₀`, over the Grassmannian by
the first point of a path, a structure is a framing with base plane `P₀`. -/
theorem exists_equiv_framing (P₀ : Submodule ℝ V)
    (θ : C({γ : C(unitInterval, RealGrassmannian c V) // (γ 1).toSubmodule = P₀},
      RealGrassmannian c V)) (hθ : ∀ γ, θ γ = γ.1 0) :
    ∃ e : NormalStructure τ θ M₀ ≃ Framing τ c M₀ P₀,
      ∀ S x t, (e S).toFun x t = (S.lift x).1 t :=
  ⟨{ toFun S :=
      { isSubmanifold := S.isSubmanifold
        toFun x := (S.lift x).1
        continuous_toFun := by fun_prop
        map_zero x := (congrArg RealGrassmannian.toSubmodule (hθ _).symm).trans (S.lift_gauss x)
        map_one x := (S.lift x).2 }
     invFun F :=
      { isSubmanifold := F.isSubmanifold
        lift := ⟨fun x => ⟨⟨F.toFun x, F.continuous_toFun.comp
          (continuous_const.prodMk continuous_id)⟩, F.map_one x⟩,
            (ContinuousMap.continuous_of_continuous_uncurry _ F.continuous_toFun).subtype_mk _⟩
        lift_gauss x := (congrArg RealGrassmannian.toSubmodule (hθ _)).trans (F.map_zero x) }
     left_inv _ := rfl
     right_inv _ := rfl }, fun _ _ _ => rfl⟩

/-- Let `L` be a vector bundle on `B` and `P` the space of the planes with an isomorphism to a fibre
of `L`.  A structure is a map `f` to `B` with, for every point `x`, an isomorphism of the fibre of
`L` at `f x` with the normal plane at `x`. -/
theorem exists_lift_eq_iff_bundle {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : B → Type*} [TopologicalSpace (Bundle.TotalSpace F L)]
    [∀ b, TopologicalSpace (L b)] [∀ b, AddCommGroup (L b)] [∀ b, Module ℝ (L b)]
    [FiberBundle F L] [VectorBundle ℝ F L]
    (θ : C({φ : Bundle.TotalSpace (F →L[ℝ] V) fun b => L b →L[ℝ] V // Function.Injective φ.2},
      RealGrassmannian c V)) (hθ : ∀ φ, (θ φ).toSubmodule = φ.1.2.range)
    (g : C(M₀, {φ : Bundle.TotalSpace (F →L[ℝ] V) fun b => L b →L[ℝ] V //
      Function.Injective φ.2})) :
    (∃ S : NormalStructure τ θ M₀, S.lift = g) ↔
      (∀ x ∈ M₀, ∃ F : E → Fin c → ℝ, IsLocalEquationAt I M₀ x F) ∧
        ∀ x, (g x).1.2.range = τ.gaussPlane M₀ x :=
  ⟨fun ⟨S, h⟩ => h ▸ ⟨S.isSubmanifold, fun x => (hθ _).symm.trans (S.lift_gauss x)⟩,
    fun h => ⟨⟨h.1, g, fun x => (hθ _).trans (h.2 x)⟩, rfl⟩⟩

end General

section Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P]

/-- A map from a linear subspace to `P` is the lift of a structure exactly when all of its values
lie over the orthogonal complement of the subspace. -/
theorem exists_lift_eq_iff (K : Submodule ℝ E) (θ : C(P, RealGrassmannian (finrank ℝ Kᗮ) E))
    (g : C((K : Set E), P)) :
    (∃ S : NormalStructure (StableFraming.self E) θ (K : Set E), S.lift = g) ↔
      ∀ x, (θ (g x)).toSubmodule = Kᗮ := by
  have key : ∀ x : (K : Set E), (StableFraming.self E).gaussPlane (K : Set E) x = Kᗮ := fun x => by
    rw [StableFraming.gaussPlane_self, tangentSpace_submodule K x.2]
  constructor
  · rintro ⟨S, rfl⟩ x
    exact (S.lift_gauss x).trans (key x)
  · exact fun h => ⟨⟨fun x _ => (exists_isLocalEquation_submodule K rfl x).imp fun _ hF =>
      isLocalEquationAt_self_iff.2 hF, g, fun x => (h x).trans (key x).symm⟩, rfl⟩

end Submodule

/-- The closed half-line is not a submanifold, and has no structure. -/
theorem isEmpty_Ici {P : Type} [TopologicalSpace P] (θ : C(P, RealGrassmannian 0 ℝ)) :
    IsEmpty (NormalStructure (StableFraming.self ℝ) θ (Set.Ici (0 : ℝ))) :=
  ⟨fun S => not_exists_isLocalEquation_Ici ((S.isSubmanifold 0 Set.self_mem_Ici).imp fun _ hF =>
    isLocalEquationAt_self_iff.1 hF)⟩

section Circle

/-- The normal line of the unit circle at `z` is spanned by `z`. -/
theorem gaussPlane_circle (z : Metric.sphere (0 : ℂ) 1) :
    (StableFraming.self ℂ).gaussPlane (Metric.sphere (0 : ℂ) 1) z = ℝ ∙ (z : ℂ) := by
  have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
  rw [StableFraming.gaussPlane_self, orthogonal_tangentSpace_circle hz, range_lineProj_sq hz]

/-- The unit circle is a submanifold of codimension one. -/
theorem isSubmanifold_circle : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ∃ F : ℂ → Fin 1 → ℝ,
    IsLocalEquationAt (modelWithCornersSelf ℝ ℂ) (Metric.sphere (0 : ℂ) 1) z F := fun _ hz =>
  ⟨circleEq, isLocalEquationAt_self_iff.2 (isLocalEquation_circle (mem_sphere_zero_iff_norm.1 hz))⟩

/-- For the Grassmannian itself the unit circle has exactly one structure, whose lift sends `z` to
the line spanned by `z`. -/
theorem existsUnique_circle :
    ∃! S : NormalStructure (StableFraming.self ℂ) (ContinuousMap.id (RealGrassmannian 1 ℂ))
      (Metric.sphere (0 : ℂ) 1), ∀ z, (S.lift z).toSubmodule = ℝ ∙ (z : ℂ) := by
  have hz : ∀ z : Metric.sphere (0 : ℂ) 1, ‖(z : ℂ) ^ 2‖ = 1 := fun z => by
    rw [norm_pow, mem_sphere_zero_iff_norm.1 z.2, one_pow]
  have hl : ∀ z : Metric.sphere (0 : ℂ) 1, (lineProj ((z : ℂ) ^ 2)).range = ℝ ∙ (z : ℂ) := fun z =>
    range_lineProj_sq (mem_sphere_zero_iff_norm.1 z.2)
  refine ⟨⟨isSubmanifold_circle,
    ⟨fun z => ⟨lineProj ((z : ℂ) ^ 2), isStarProjection_lineProj (hz z),
      finrank_range_lineProj (hz z)⟩,
        (continuous_lineProj.comp (continuous_subtype_val.pow 2)).subtype_mk _⟩,
    fun z => (hl z).trans (gaussPlane_circle z).symm⟩, hl, fun S hS => ext_lift fun z =>
      grassmannian_ext ((hS z).trans (hl z).symm)⟩

/-- The circle of oriented lines of the plane: its points are the unit vectors, which lie over the
lines that they span. -/
theorem exists_orientedLines : ∃ θ : C(Metric.sphere (0 : ℂ) 1, RealGrassmannian 1 ℂ),
    ∀ z, (θ z).toSubmodule = ℝ ∙ (z : ℂ) :=
  let ⟨S, hS, _⟩ := existsUnique_circle
  ⟨S.lift, hS⟩

/-- The unit circle has exactly two structures for the circle of oriented lines, the outward and the
inward normal vectors. -/
theorem exists_lift_eq_iff_circle (θ : C(Metric.sphere (0 : ℂ) 1, RealGrassmannian 1 ℂ))
    (hθ : ∀ z, (θ z).toSubmodule = ℝ ∙ (z : ℂ))
    (g : C(Metric.sphere (0 : ℂ) 1, Metric.sphere (0 : ℂ) 1)) :
    (∃ S : NormalStructure (StableFraming.self ℂ) θ (Metric.sphere (0 : ℂ) 1), S.lift = g) ↔
      (∀ z, g z = z) ∨ ∀ z, g z = -z := by
  constructor
  · rintro ⟨S, rfl⟩
    have h : ∀ z, S.lift z = z ∨ S.lift z = -z := fun z => by
      have h1 := (hθ (S.lift z)).symm.trans ((S.lift_gauss z).trans (gaussPlane_circle z))
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
        (h1 ▸ Submodule.mem_span_singleton_self ((S.lift z : Metric.sphere (0 : ℂ) 1) : ℂ))
      have hn := congrArg norm ha
      rw [norm_smul, mem_sphere_zero_iff_norm.1 z.2, mem_sphere_zero_iff_norm.1 (S.lift z).2,
        mul_one, Real.norm_eq_abs] at hn
      rcases (abs_eq zero_le_one).1 hn with rfl | rfl
      · exact .inl (Subtype.ext (by simpa using ha.symm))
      · exact .inr (Subtype.ext (by simpa using ha.symm))
    have hc : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
        (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 1)
    have hA : IsClosed {z | S.lift z = z} := isClosed_eq S.lift.continuous continuous_id
    have hB : IsClosed {z | S.lift z = -z} := isClosed_eq S.lift.continuous continuous_neg
    have hAB : {z | S.lift z = z}ᶜ = {z | S.lift z = -z} := by
      ext z
      refine ⟨fun hz => (h z).resolve_left hz, fun hz hz' => ?_⟩
      have h2 : (z : ℂ) = -z := congrArg Subtype.val (hz'.symm.trans hz)
      have h3 : (z : ℂ) = 0 := self_eq_neg.1 h2
      exact Metric.ne_of_mem_sphere z.2 one_ne_zero h3
    rcases isClopen_iff.1 ⟨hA, isClosed_compl_iff.1 (hAB ▸ hB)⟩ with h0 | h1
    · exact .inr fun z => (h z).resolve_left fun hz => Set.eq_empty_iff_forall_notMem.1 h0 z hz
    · exact .inl fun z => Set.eq_univ_iff_forall.1 h1 z
  · intro h
    refine ⟨⟨isSubmanifold_circle, g, fun z => ?_⟩, rfl⟩
    rw [gaussPlane_circle, hθ]
    rcases h with h | h
    · rw [h]
    · rw [h, coe_neg_sphere, ← Set.neg_singleton, Submodule.span_neg]

/-- The unit circle has no structure for the universal cover of the circle of lines: its Gauss map
goes around this circle twice, and does not lift. -/
theorem isEmpty_circle (θ : C(ℝ, RealGrassmannian 1 ℂ))
    (hθ : ∀ t : ℝ, (θ t).toSubmodule = ℝ ∙ Complex.exp (t * Complex.I)) :
    IsEmpty (NormalStructure (StableFraming.self ℂ) θ (Metric.sphere (0 : ℂ) 1)) := by
  refine ⟨fun S => not_exists_homotopy_lineProj_sq
    ⟨fun p => lineProj (Complex.exp (((1 - (p.2 : ℝ)) * S.lift p.1 : ℝ) * Complex.I) ^ 2),
      lineProj 1, ?_, fun p => isStarProjection_lineProj ?_, fun z => ?_, fun z => by simp⟩⟩
  · have := S.lift.continuous
    exact continuous_lineProj.comp (by fun_prop)
  · rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  · have h1 := (hθ (S.lift z)).symm.trans ((S.lift_gauss z).trans (gaussPlane_circle z))
    have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    have he := Complex.norm_exp_ofReal_mul_I (S.lift z)
    simp only [Set.Icc.coe_zero, sub_zero, one_mul]
    refine (ContinuousLinearMap.IsStarProjection.ext_iff (isStarProjection_lineProj (by simp [he]))
      (isStarProjection_lineProj (by simp [hz]))).mpr ?_
    rw [range_lineProj_sq he, range_lineProj_sq hz, h1]

end Circle

end NormalStructureSanity

end Published2.StructuredTangle
