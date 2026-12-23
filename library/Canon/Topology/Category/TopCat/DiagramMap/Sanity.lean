import Canon.Topology.Category.TopCat.DiagramMap
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.IsConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Real.Lemmas

namespace TopCat.DiagramMap

open CategoryTheory Limits

universe w v u

section General

variable {I : Type u} [Category.{v} I] {X Y Z : I ⥤ TopCat.{w}}

/-- A map of diagrams is determined by the values of its components. -/
theorem ext_app (η θ : DiagramMap X Y) (h : ∀ (i : I) (x : X.obj i), η.app i x = θ.app i x) :
    η = θ := by
  obtain ⟨a, ha⟩ := η
  obtain ⟨b, hb⟩ := θ
  have hab : a = b := funext fun i => DFunLike.ext _ _ (h i)
  subst hab
  rfl

/-- The compatibility of the components, evaluated at a point of `X i`. -/
theorem naturality_apply (η : DiagramMap X Y) {i j : I} (α : i ⟶ j) (x : X.obj i) :
    Y.map α (η.app i x) = η.app j (X.map α x) :=
  DFunLike.congr_fun (η.naturality α) x

/-- Each component of a map of diagrams is continuous. -/
theorem continuous_app (η : DiagramMap X Y) (i : I) : Continuous fun x : X.obj i => η.app i x :=
  (η.app i).continuous

/-- The link with Mathlib: a map of diagrams is a natural transformation of functors. -/
def toNatTrans (η : DiagramMap X Y) : X ⟶ Y where
  app i := TopCat.ofHom (η.app i)
  naturality i j α := by
    ext x
    exact (naturality_apply η α x).symm

/-- The link with Mathlib, conversely: a natural transformation is a map of diagrams. -/
def ofNatTrans (τ : X ⟶ Y) : DiagramMap X Y where
  app i := (τ.app i).hom
  naturality i j α := by
    ext x
    exact (ConcreteCategory.congr_hom (τ.naturality α) x).symm

/-- The maps of diagrams `X → Y` are the morphisms `X ⟶ Y` of the functor category
`I ⥤ TopCat`. -/
def equivNatTrans : DiagramMap X Y ≃ (X ⟶ Y) where
  toFun := toNatTrans
  invFun := ofNatTrans
  left_inv _ := rfl
  right_inv _ := rfl

/-- The components of the natural transformation of a map of diagrams are its components. -/
theorem toNatTrans_app_apply (η : DiagramMap X Y) (i : I) (x : X.obj i) :
    (toNatTrans η).app i x = η.app i x :=
  rfl

/-- The identity map of a diagram, with identity components. -/
def id (X : I ⥤ TopCat.{w}) : DiagramMap X X where
  app i := ContinuousMap.id (X.obj i)
  naturality _ _ _ := rfl

/-- The composite of two maps of diagrams, formed component by component. -/
def comp (η : DiagramMap X Y) (θ : DiagramMap Y Z) : DiagramMap X Z where
  app i := (θ.app i).comp (η.app i)
  naturality i j α := by
    ext x
    exact (naturality_apply θ α (η.app i x)).trans
      (congrArg (fun y => θ.app j y) (naturality_apply η α x))

/-- The identity map of diagrams is the identity of the functor category. -/
theorem toNatTrans_id (X : I ⥤ TopCat.{w}) : toNatTrans (id X) = 𝟙 X :=
  rfl

/-- Composing component by component is the composition of the functor category. -/
theorem toNatTrans_comp (η : DiagramMap X Y) (θ : DiagramMap Y Z) :
    toNatTrans (comp η θ) = toNatTrans η ≫ toNatTrans θ :=
  rfl

/-- A map of diagrams is an isomorphism of the functor category exactly when each of its
components is a homeomorphism. -/
theorem isIso_toNatTrans_iff (η : DiagramMap X Y) :
    IsIso (toNatTrans η) ↔ ∀ i : I, IsHomeomorph fun x : X.obj i => η.app i x := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact forall_congr' fun i => TopCat.isIso_iff_isHomeomorph _

end General

section Constant

variable {I : Type u} [Category.{v} I]

/-- A continuous map `T → S` is a map between the constant diagrams at `T` and at `S`. -/
def const (T S : TopCat.{w}) (f : C(T, S)) :
    DiagramMap ((Functor.const I).obj T) ((Functor.const I).obj S) where
  app _ := f
  naturality _ _ _ := rfl

/-- For a map between constant diagrams, the components at the two ends of a morphism of `I`
agree. -/
theorem app_eq_of_hom {T S : TopCat.{w}}
    (η : DiagramMap ((Functor.const I).obj T) ((Functor.const I).obj S)) {i j : I} (α : i ⟶ j)
    (x : T) : @Eq S (η.app i x) (η.app j x) :=
  naturality_apply η α x

/-- Over a connected category, the maps between two constant diagrams are the continuous maps
between the two spaces. -/
theorem const_surjective [IsConnected I] (T S : TopCat.{w}) :
    Function.Surjective (const (I := I) T S) := by
  intro η
  obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
  refine ⟨η.app i₀, ext_app _ _ fun i x => ?_⟩
  exact constant_of_preserves_morphisms (α := S) (fun k => η.app k x)
    (fun _ _ α => app_eq_of_hom η α x) i₀ i

/-- A diagram has exactly one map to the constant diagram at the one-point space. -/
def toPoint (X : I ⥤ TopCat.{w}) :
    DiagramMap X ((Functor.const I).obj (TopCat.of PUnit.{w + 1})) where
  app _ := ContinuousMap.const _ PUnit.unit
  naturality _ _ _ := rfl

/-- The map to the constant one-point diagram is the only one. -/
theorem eq_toPoint (X : I ⥤ TopCat.{w})
    (η : DiagramMap X ((Functor.const I).obj (TopCat.of PUnit.{w + 1}))) : η = toPoint X :=
  ext_app _ _ fun _ _ => rfl

/-- The maps from the colimit of a diagram `X` to a space `Z` are the maps of diagrams from `X`
to the constant diagram at `Z`. -/
noncomputable def colimitHomEquiv (X : I ⥤ TopCat.{w}) [HasColimit X] (Z : TopCat.{w}) :
    (colimit X ⟶ Z) ≃ DiagramMap X ((Functor.const I).obj Z) :=
  (colimit.isColimit X).homEquiv.trans equivNatTrans.symm

/-- The component at `i` of the map of diagrams of a map `g` out of the colimit is the composite
of the inclusion of `X i` in the colimit with `g`. -/
theorem colimitHomEquiv_app_apply (X : I ⥤ TopCat.{w}) [HasColimit X] (Z : TopCat.{w})
    (g : colimit X ⟶ Z) (i : I) (x : X.obj i) :
    (colimitHomEquiv X Z g).app i x = g (colimit.ι X i x) :=
  rfl

end Constant

section Sequence

/-- A ladder of commuting squares between two sequences of spaces is a map between the two
sequences, seen as diagrams indexed by the natural numbers. -/
def ofSequence {A B : ℕ → TopCat.{w}} (f : ∀ n, A n ⟶ A (n + 1)) (g : ∀ n, B n ⟶ B (n + 1))
    (a : ∀ n, C(A n, B n)) (h : ∀ n (x : A n), g n (a n x) = a (n + 1) (f n x)) :
    DiagramMap (Functor.ofSequence f) (Functor.ofSequence g) :=
  ofNatTrans (NatTrans.ofSequence (fun n => TopCat.ofHom (a n)) fun n => by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    ext x
    exact (h n x).symm)

/-- The components of the map of sequences of a ladder are the rungs of the ladder. -/
theorem ofSequence_app {A B : ℕ → TopCat.{w}} (f : ∀ n, A n ⟶ A (n + 1))
    (g : ∀ n, B n ⟶ B (n + 1)) (a : ∀ n, C(A n, B n))
    (h : ∀ n (x : A n), g n (a n x) = a (n + 1) (f n x)) (n : ℕ) (x : A n) :
    (ofSequence f g a h).app n x = a n x :=
  rfl

/-- A family of maps that is not a map of diagrams: between the constant sequences at the real
line, the identity in degree `0` and the zero map in the other degrees are homotopic, but they
are not the components of any map of diagrams. -/
theorem not_exists_app_zero_eq_id :
    ¬ ∃ η : DiagramMap ((Functor.const ℕ).obj (TopCat.of ℝ)) ((Functor.const ℕ).obj (TopCat.of ℝ)),
      (∀ x : ℝ, @Eq ℝ (η.app 0 x) x) ∧ ∀ x : ℝ, @Eq ℝ (η.app 1 x) 0 := by
  rintro ⟨η, h₀, h₁⟩
  have h := app_eq_of_hom η (homOfLE (Nat.zero_le 1)) (1 : ℝ)
  rw [h₀, h₁] at h
  exact one_ne_zero h

end Sequence

end TopCat.DiagramMap
