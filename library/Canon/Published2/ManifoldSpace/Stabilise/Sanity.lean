import Canon.Lemmas.Links2.ManifoldSpace.Planes
import Canon.Published2.ManifoldSpace.Stabilise
import Canon.Published2.ThetaGrassmannian

/-!
# Tests for the stabilisation of spaces of submanifolds

* The members of a stabilised family in coordinates.
* The empty manifold goes to the empty manifold, an affine plane with constant structure to such a
  plane, and a point of the line to a point of the plane.
* Maps for composites, and the structures in a vector bundle.
-/

namespace Published2.ManifoldSpace.StabiliseSanity

open CategoryTheory Opposite Set

section General

variable {V V' V'' Y Y' Y'' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup V'']
  [NormedSpace ℝ V''] [FiniteDimensional ℝ V''] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace Y''] {n : ℕ∞} {d : ℕ} {ξ : Y → Submodule ℝ V} {ξ' : Y' → Submodule ℝ V'}
  {ξ'' : Y'' → Submodule ℝ V''} {f : V →L[ℝ] V'} (hf : Function.Injective f) (j : C(Y, Y'))
  (hξ : ∀ y, ξ' (j y) = (ξ y).map f.toLinearMap)

/-- **The underlying manifolds** are the images. -/
theorem image_fst_member_pushforward {P : TopCat.{0}ᵒᵖ}
    (W : (structuredFamilies n d univ ξ).obj P) (p : P.unop) :
    Prod.fst '' StructuredFamily.member ((pushforward n d hf j hξ).app P W) p =
      f '' (Prod.fst '' W.member p) :=
  image_fst_image_map f j _

/-- **The empty manifold** goes to the empty manifold. -/
theorem pushforward_emptyFamily (P : TopCat.{0}ᵒᵖ) :
    (pushforward n d hf j hξ).app P (emptyFamily n d univ ξ P) = emptyFamily n d univ ξ' P :=
  StructuredFamily.ext (funext fun _ => image_empty _)

/-- **Affine planes** with constant structure go to affine planes with constant structure. -/
theorem member_pushforward_affinePlane {P : TopCat.{0}ᵒᵖ}
    (W : (structuredFamilies n d univ ξ).obj P) (p : P.unop) (y : Y) (v : V)
    (h : W.member p = affinePlane ξ y v) :
    StructuredFamily.member ((pushforward n d hf j hξ).app P W) p =
      affinePlane ξ' (j y) (f v) := by
  change Prod.map f j '' W.member p = _
  rw [h]
  ext ⟨x, z⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨h1, rfl⟩, h2⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
    exact ⟨(hξ y).ge ⟨x - v, h1, map_sub f x v⟩, rfl⟩
  · rintro ⟨h1, rfl⟩
    obtain ⟨u, hu, h2⟩ := (hξ y).le h1
    refine ⟨(u + v, y), ⟨by simpa using hu, rfl⟩, Prod.ext ?_ rfl⟩
    exact (map_add f u v).trans (eq_sub_iff_add_eq.1 h2)

/-- **Composites** of injective linear maps. -/
theorem pushforward_comp {g : V' →L[ℝ] V''} (hg : Function.Injective g) (j' : C(Y', Y''))
    (hξ' : ∀ y, ξ'' (j' y) = (ξ' y).map g.toLinearMap)
    (h : Function.Injective (g.comp f))
    (h' : ∀ y, ξ'' (j'.comp j y) = (ξ y).map (g.comp f).toLinearMap) :
    pushforward n d hf j hξ ≫ pushforward n d hg j' hξ' = pushforward n d h (j'.comp j) h' := by
  ext P W
  exact StructuredFamily.ext (funext fun p => image_image _ _ _)

end General

/-! ### Stabilisation -/

/-- **Coordinates.** The members of the stabilised family have the last coordinate zero. -/
theorem mem_member_stabilise {N : ℕ} {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    (n : ℕ∞) (d k : ℕ) {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {ξ' : Y' → Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1)))} (j : C(Y, Y'))
    (hξ : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap)
    {P : TopCat.{0}ᵒᵖ} (W : (confined n d k ξ).toFunctor.obj P) (p : P.unop)
    (x : EuclideanSpace ℝ (Fin (N + 1))) (y : Y') :
    (x, y) ∈ StructuredFamily.member ((stabilise n d k j hξ).app P W).1 p ↔ x (Fin.last N) = 0 ∧
      ∃ z ∈ W.1.member p, (∀ i, z.1 i = x i.castSucc) ∧ j z.2 = y := by
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨by simp [EuclideanSpace.stageInclusion], z, hz,
      fun i => by simp [EuclideanSpace.stageInclusion], rfl⟩
  · rintro ⟨h0, z, hz, h1, rfl⟩
    refine ⟨z, hz, Prod.ext ?_ rfl⟩
    ext i
    induction i using Fin.lastCases with
    | last => simp [EuclideanSpace.stageInclusion, h0]
    | cast i => simp [EuclideanSpace.stageInclusion, h1]

/-- **A point** of the line goes to a point of the plane. -/
theorem exists_stabilise_point (x : EuclideanSpace ℝ (Fin 1)) :
    ∃ W : (confined 0 0 1 fun _ : Unit =>
        (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1)))).toFunctor.obj (op (TopCat.of Unit)),
      W.1.member () = {(x, ())} ∧
      StructuredFamily.member
        ((stabilise 0 0 1 (ξ' := fun _ => ⊥) (.id Unit) (by simp)).app _ W).1 () =
          {(EuclideanSpace.stageInclusion 1 x, ())} := by
  let R : RealGrassmannian 0 (EuclideanSpace ℝ (Fin 1)) := ⟨0, .zero _, by simp⟩
  have hR : R.toSubmodule = ⊥ := LinearMap.range_zero
  have h := isStructuredFamily_affinePlane (P := Unit) (g := fun _ : Unit => R) (y := id)
    (v := fun _ => x) continuous_const isOpen_univ continuousOn_id continuousOn_const (by simp) 0
  rw [show (fun _ : Unit => R.toSubmodule) = fun _ => ⊥ from funext fun _ => hR] at h
  have h1 : {z : EuclideanSpace ℝ (Fin 1) × Unit | () ∈ univ ∧ z ∈ affinePlane (fun _ => ⊥) () x} =
      {(x, ())} := by
    ext z
    simp [affinePlane, sub_eq_zero, Prod.ext_iff]
  exact ⟨⟨⟨_, h⟩, fun _ _ _ i hi => absurd i.2 (not_lt.2 hi)⟩, h1,
    (congrArg (Prod.map _ _ '' ·) h1).trans image_singleton⟩

/-- **Vector bundles.** The structures of planes in a vector bundle have such a map of values. -/
theorem toSubmodule_stabilise {B : Type} {d : ℕ} {F : Type} {E : B → Type} [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace F E)] [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E] {N : ℕ} (y : StructuredPlane d F E (EuclideanSpace ℝ (Fin N))) :
    (StructuredPlane.stabilise N y).plane.toSubmodule =
      y.plane.toSubmodule.map (EuclideanSpace.stageInclusion N).toLinearMap :=
  StructuredPlane.toSubmodule_map _ _ y

end Published2.ManifoldSpace.StabiliseSanity
