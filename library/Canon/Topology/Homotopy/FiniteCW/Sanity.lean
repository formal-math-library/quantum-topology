/-
Tests for the category of finite based CW-spaces.
-/
import Canon.Topology.Homotopy.FiniteCW
import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor
import Canon.Lemmas.Topology.CWComplex.FiniteSpaces
import Canon.Topology.CWComplex.Classical.IsFinite
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Tests for the category of finite based CW-spaces

* Objects: every object is Hausdorff, compact and has finitely many connected components; being
  an object depends neither on the base point nor on the space up to homeomorphism.
* Examples: the circle, the spheres, the finite discrete spaces (among them the point and the
  sphere of dimension zero), products such as the torus.
* Non-examples: the discrete space of the natural numbers and the real line, which are CW
  complexes with infinitely many cells; the Cantor space, which is compact and Hausdorff; the
  indiscrete spaces with more than one point, which are not Hausdorff.
* Morphisms: the morphisms between two objects are exactly the based continuous maps; there are
  two of them from the sphere of dimension zero to itself.
* The condition on the objects is that of a finite CW complex, `Topology.CWComplex.IsFinite`,
  and the category has the same objects as the property `PointedTop.IsFiniteCW` of the spectra
  library; it is equivalent to that library's category `PointedTop.FiniteCW`.
-/

namespace PointedTopCat.FiniteCWSanity

universe u

open CategoryTheory Topology Set Metric

/-! ### Objects -/

/-- A Hausdorff space with a finite CW structure, with any base point, is an object of `CW`. -/
theorem exists_obj_eq {X : Type u} [TopologicalSpace X] [T2Space X]
    (h : ∃ _ : CWComplex (univ : Set X), RelCWComplex.Finite (univ : Set X)) (x : X) :
    ∃ Z : FiniteCW.{u}, Z.obj = PointedTopCat.of X x :=
  ⟨⟨PointedTopCat.of X x, ‹T2Space X›, h⟩, rfl⟩

/-- The underlying space of an object of `CW` is Hausdorff. -/
theorem t2Space (X : FiniteCW.{u}) : T2Space X.obj.right := by
  obtain ⟨h, -⟩ := X.property
  exact h

/-- The underlying space of an object of `CW` is compact. -/
theorem compactSpace (X : FiniteCW.{u}) : CompactSpace X.obj.right := by
  obtain ⟨_, _, _⟩ := X.property
  exact CWComplex.compactSpace_of_finite

/-- The underlying space of an object of `CW` has finitely many connected components. -/
theorem finite_connectedComponents (X : FiniteCW.{u}) :
    Finite (ConnectedComponents X.obj.right) := by
  obtain ⟨_, _, _⟩ := X.property
  exact CWComplex.finite_connectedComponents

/-- Being an object of `CW` does not depend on the base point, and is invariant under
homeomorphisms of the underlying space: no CW structure is part of an object. -/
theorem exists_obj_eq_of_homeomorph (X : FiniteCW.{u}) {Y : Type u} [TopologicalSpace Y]
    (e : X.obj.right ≃ₜ Y) (y : Y) : ∃ Z : FiniteCW.{u}, Z.obj = PointedTopCat.of Y y := by
  obtain ⟨h, c, hc⟩ := X.property
  have : T2Space Y := e.t2Space
  exact exists_obj_eq (exists_finite_cwComplex_of_homeomorph ⟨c, hc⟩ e) y

/-- Any point of an object of `CW` may serve as its base point. -/
theorem exists_obj_eq_of_point (X : FiniteCW.{u}) (x : X.obj.right) :
    ∃ Z : FiniteCW.{u}, Z.obj = PointedTopCat.of X.obj.right x :=
  exists_obj_eq_of_homeomorph X (Homeomorph.refl _) x

/-! ### Examples -/

/-- The circle, with any base point, is an object of `CW`. -/
theorem exists_obj_eq_circle (x : UnitAddCircle) :
    ∃ Z : FiniteCW.{0}, Z.obj = PointedTopCat.of UnitAddCircle x :=
  exists_obj_eq UnitAddCircle.exists_finite_cwComplex x

/-- The sphere of dimension `n`, as the one-point compactification of `ℝⁿ`, is an object of
`CW`. -/
theorem exists_obj_eq_onePoint (n : ℕ) (x : OnePoint (Fin n → ℝ)) :
    ∃ Z : FiniteCW.{0}, Z.obj = PointedTopCat.of (OnePoint (Fin n → ℝ)) x :=
  exists_obj_eq (OnePoint.exists_finite_cwComplex n) x

/-- The unit sphere of `ℝⁿ⁺¹` is an object of `CW`. -/
theorem exists_obj_eq_sphere (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ Z : FiniteCW.{0},
      Z.obj = PointedTopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x :=
  exists_obj_eq (EuclideanSpace.exists_finite_cwComplex_sphere n) x

/-- A finite discrete space is an object of `CW`; so are the point and the two-point sphere of
dimension zero. -/
theorem exists_obj_eq_of_finite_discrete (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    [Finite X] (x : X) : ∃ Z : FiniteCW.{u}, Z.obj = PointedTopCat.of X x :=
  exists_obj_eq (CWComplex.exists_finite_of_finite_discrete X) x

/-- The product of two objects of `CW`, based at the pair of the base points, is an object of
`CW`. -/
theorem exists_obj_eq_prod (X Y : FiniteCW.{u}) :
    ∃ Z : FiniteCW.{u},
      Z.obj = PointedTopCat.of (X.obj.right × Y.obj.right) (X.obj.pt, Y.obj.pt) := by
  obtain ⟨hX, cX, hcX⟩ := X.property
  obtain ⟨hY, cY, hcY⟩ := Y.property
  exact exists_obj_eq (exists_finite_cwComplex_prod ⟨cX, hcX⟩ ⟨cY, hcY⟩) _

/-- The torus is an object of `CW`. -/
theorem exists_obj_eq_torus (x : UnitAddCircle × UnitAddCircle) :
    ∃ Z : FiniteCW.{0}, Z.obj = PointedTopCat.of (UnitAddCircle × UnitAddCircle) x :=
  exists_obj_eq (exists_finite_cwComplex_prod UnitAddCircle.exists_finite_cwComplex
    UnitAddCircle.exists_finite_cwComplex) x

/-! ### Non-examples -/

/-- No object of `CW` has the discrete space of the natural numbers as underlying space: it is
a CW complex, with infinitely many cells, and is not compact. -/
theorem not_exists_homeomorph_nat : ¬ ∃ X : FiniteCW.{0}, Nonempty (X.obj.right ≃ₜ ℕ) := by
  rintro ⟨X, ⟨e⟩⟩
  have := compactSpace X
  have : CompactSpace ℕ := e.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

/-- No object of `CW` has the real line as underlying space: the real line is not compact. -/
theorem not_exists_homeomorph_real : ¬ ∃ X : FiniteCW.{0}, Nonempty (X.obj.right ≃ₜ ℝ) := by
  rintro ⟨X, ⟨e⟩⟩
  have := compactSpace X
  have : CompactSpace ℝ := e.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

/-- No object of `CW` has the Cantor space as underlying space, although the Cantor space is
compact and Hausdorff: it has infinitely many connected components. -/
theorem not_exists_homeomorph_cantor :
    ¬ ∃ X : FiniteCW.{0}, Nonempty (X.obj.right ≃ₜ (ℕ → Bool)) := by
  rintro ⟨X, ⟨e⟩⟩
  have hfin := finite_connectedComponents X
  have hinf : Infinite (ConnectedComponents (ℕ → Bool)) :=
    infinite_connectedComponents_of_totallyDisconnected
  have hinj : Function.Injective (Continuous.connectedComponentsMap e.symm.continuous) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    have h1 : e.symm a ∈ connectedComponent (e.symm b) := ConnectedComponents.coe_eq_coe'.1 hab
    have h2 : e (e.symm a) ∈ connectedComponent (e (e.symm b)) :=
      e.continuous.image_connectedComponent_subset _ ⟨_, h1, rfl⟩
    rw [e.apply_symm_apply, e.apply_symm_apply] at h2
    exact ConnectedComponents.coe_eq_coe'.2 h2
  have hfin' : Finite (ConnectedComponents (ℕ → Bool)) := Finite.of_injective _ hinj
  exact not_finite (ConnectedComponents (ℕ → Bool))

/-- No object of `CW` has an indiscrete space with more than one point as underlying space,
although a finite such space has a cell structure with its points as cells: such a space is not
Hausdorff. -/
theorem not_exists_homeomorph_of_indiscreteTopology {Y : Type} [TopologicalSpace Y]
    [IndiscreteTopology Y] [Nontrivial Y] :
    ¬ ∃ X : FiniteCW.{0}, Nonempty (X.obj.right ≃ₜ Y) := by
  rintro ⟨X, ⟨e⟩⟩
  have hX := t2Space X
  have hY : T2Space Y := e.t2Space
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
  exact not_t2Space_of_indiscreteTopology hxy hY

/-! ### Morphisms -/

/-- The morphisms between two objects of `CW` are exactly the based continuous maps between
them. -/
theorem hom_bijective (X Y : FiniteCW.{u}) :
    Function.Bijective (fun f : X ⟶ Y =>
      (⟨f.hom.right.hom, congrArg (fun h => h.hom PUnit.unit) (Under.w f.hom)⟩ :
        ContinuousMap.BasedMap X.obj.pt Y.obj.pt)) := by
  constructor
  · intro f g h
    have h' : f.hom.right.hom = g.hom.right.hom := congrArg Subtype.val h
    apply ObjectProperty.hom_ext
    apply Under.UnderMorphism.ext
    exact TopCat.hom_ext h'
  · rintro ⟨g, hg⟩
    refine ⟨ObjectProperty.homMk (Under.homMk (TopCat.ofHom g) ?_), rfl⟩
    ext p
    cases p
    exact hg

/-- There are exactly two morphisms of `CW` from the sphere of dimension zero, the two-point
space based at one of its points, to itself: the identity and the constant map. -/
theorem card_hom_sphereZero (X : FiniteCW.{0}) (hX : X.obj = PointedTopCat.of Bool false) :
    Nat.card (X ⟶ X) = 2 := by
  obtain ⟨Y, hY⟩ := X
  subst hX
  rw [Nat.card_congr (Equiv.ofBijective _ (hom_bijective _ _))]
  have e : ContinuousMap.BasedMap (PointedTopCat.of Bool false).pt
      (PointedTopCat.of Bool false).pt ≃ Bool :=
    { toFun := fun f => f.1 true
      invFun := fun b =>
        ⟨⟨fun c => c && b, (continuous_of_discreteTopology : Continuous fun c : Bool => c && b)⟩,
          rfl⟩
      left_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        ext c
        cases c
        · exact hf.symm
        · exact Bool.true_and _
      right_inv := fun b => Bool.true_and b }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `CW` is a full subcategory of the category of based spaces. -/
theorem full_faithful_ι :
    (ObjectProperty.ι IsFiniteCW.{u}).Full ∧ (ObjectProperty.ι IsFiniteCW.{u}).Faithful ∧
      ∀ X : FiniteCW.{u}, (ObjectProperty.ι IsFiniteCW.{u}).obj X = X.obj :=
  ⟨inferInstance, inferInstance, fun _ => rfl⟩

/-! ### Other statements of the same condition -/

/-- A based space is an object of `CW` exactly when it is Hausdorff and the set of all its
points carries a CW structure that is a finite CW complex, `Topology.CWComplex.IsFinite`. -/
theorem isFiniteCW_iff_exists_isFinite (X : PointedTopCat.{u}) :
    (∃ Z : FiniteCW.{u}, Z.obj = X) ↔
      T2Space X.right ∧
        ∃ _ : CWComplex (univ : Set X.right), CWComplex.IsFinite (univ : Set X.right) := by
  constructor
  · rintro ⟨Z, rfl⟩
    obtain ⟨h, c, hc⟩ := Z.property
    exact ⟨h, c, RelCWComplex.finite_iff_finite_cells.1 hc⟩
  · rintro ⟨h, c, hc⟩
    exact ⟨⟨X, h, c, RelCWComplex.finite_iff_finite_cells.2 hc⟩, rfl⟩

/-- A based space of the spectra library satisfies `PointedTop.IsFiniteCW` exactly when the
corresponding based space is an object of `CW`. -/
theorem isFiniteCW_iff_exists_obj_eq (X : PointedTop.{u}) :
    PointedTop.IsFiniteCW X ↔
      ∃ Z : FiniteCW.{u}, Z.obj = PointedTop.toPointedTopCat.obj X := by
  constructor
  · rintro ⟨h, c⟩
    exact ⟨⟨PointedTop.toPointedTopCat.obj X, h, c⟩, rfl⟩
  · rintro ⟨Z, hZ⟩
    have hp : IsFiniteCW (PointedTop.toPointedTopCat.obj X) := hZ ▸ Z.property
    obtain ⟨h, c⟩ := hp
    exact ⟨h, c⟩

/-- The category `PointedTop.FiniteCW` of finite based CW-spaces of the spectra library is
equivalent to `CW`, by an equivalence that sends a based space of that library to the
corresponding based space. -/
theorem exists_equivalence_finiteCW :
    ∃ e : PointedTop.FiniteCW.{u} ≌ FiniteCW.{u}, ∀ X : PointedTop.FiniteCW.{u},
      (e.functor.obj X).obj = PointedTop.toPointedTopCat.obj X.obj := by
  have : IsFiniteCW.{u}.IsClosedUnderIsomorphisms := ⟨fun {X Y} i hX => by
    obtain ⟨h, c, hc⟩ := hX
    let e : X.right ≃ₜ Y.right := TopCat.homeoOfIso ((Under.forget _).mapIso i)
    have : T2Space Y.right := e.t2Space
    exact ⟨this, exists_finite_cwComplex_of_homeomorph ⟨c, hc⟩ e⟩⟩
  exact ⟨PointedTop.equivPointedTopCat.congrFullSubcategory (P := PointedTop.IsFiniteCW)
    (Q := IsFiniteCW) (funext fun X => propext ⟨fun ⟨h, c⟩ => ⟨h, c⟩, fun ⟨h, c⟩ => ⟨h, c⟩⟩),
    fun _ => rfl⟩

end PointedTopCat.FiniteCWSanity
