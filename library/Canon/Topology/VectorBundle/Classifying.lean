import Canon.Geometry.Manifold.Instances.Grassmannian
import Canon.Topology.VectorBundle.ContinuousFunctor
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Topology.Category.TopCat.Basic


universe u v w

open CategoryTheory Opposite Bundle FGModuleCat RealIsoCat

namespace Bundle

section Homotopy

variable {R : Type*} [Semiring R] {B₁ B₂ F₁ F₂ : Type*} {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
  [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module R (E₁ b)] [∀ b, AddCommMonoid (E₂ b)]
  [∀ b, Module R (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]

structure BundleMap.Homotopy (f g : BundleMap R F₁ E₁ F₂ E₂) where
  toBundleMap : unitInterval → BundleMap R F₁ E₁ F₂ E₂
  source : toBundleMap 0 = f
  target : toBundleMap 1 = g
  continuous_toFun :
    Continuous fun p : TotalSpace F₁ E₁ × unitInterval => (toBundleMap p.2).toFun p.1

def BundleMap.Homotopic (f g : BundleMap R F₁ E₁ F₂ E₂) : Prop :=
  Nonempty (BundleMap.Homotopy f g)

end Homotopy

section CartesianProd

variable {B₁ B₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]

abbrev CartesianProd (E₁ : B₁ → Type*) (E₂ : B₂ → Type*) : B₁ × B₂ → Type _ :=
  (⇑(ContinuousMap.fst : C(B₁ × B₂, B₁)) *ᵖ E₁) ×ᵇ (⇑(ContinuousMap.snd : C(B₁ × B₂, B₂)) *ᵖ E₂)

end CartesianProd

section ExternalFunctorBundle

variable {B : Type*} [TopologicalSpace B] {B' : Type*} [TopologicalSpace B']

def LocalCoordSystem.comap {V : RealIsoCat.{u}} {W : B → RealIsoCat.{u}} (f : C(B', B))
    (c : LocalCoordSystem V W) : LocalCoordSystem V fun b' => W (f b') where
  baseSet := f ⁻¹' c.baseSet
  isOpen_baseSet := c.isOpen_baseSet.preimage f.continuous
  iso b' hb' := c.iso (f b') hb'

variable {k : ℕ} (T : (Fin k → RealIsoCat.{u}) ⥤ RealIsoCat.{u}) {Bs : Fin k → Type v}
  [∀ i, TopologicalSpace (Bs i)]

abbrev ExternalFunctorBundle (ξ : ∀ i, Bs i → RealIsoCat.{u}) : (∀ i, Bs i) → Type u :=
  FunctorBundle T fun b i => ξ i (b i)

instance ExternalFunctorBundle.topologicalSpace {F : Fin k → Type u} [∀ i, AddCommGroup (F i)]
    [∀ i, Module ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)] [∀ i, TopologicalSpace (F i)]
    {E : ∀ i, Bs i → Type u} [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
    [∀ i b, FiniteDimensional ℝ (E i b)] [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] :
    TopologicalSpace (TotalSpace (FunctorModel T fun i => mk (F i))
      (ExternalFunctorBundle T fun i b => mk (E i b))) :=
  functorBundleTopology T fun i =>
    LocalCoordSystem.comap (ContinuousMap.eval i) '' linearCoordSystems (F i) (E i)

variable {Bs' : Fin k → Type v} [∀ i, TopologicalSpace (Bs' i)] {F : Fin k → Type u}
  {E : ∀ i, Bs i → Type u} [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
  [∀ i b, FiniteDimensional ℝ (E i b)] [∀ i, TopologicalSpace (TotalSpace (F i) (E i))]
  {F' : Fin k → Type u} {E' : ∀ i, Bs' i → Type u} [∀ i b, AddCommGroup (E' i b)]
  [∀ i b, Module ℝ (E' i b)] [∀ i b, FiniteDimensional ℝ (E' i b)]
  [∀ i, TopologicalSpace (TotalSpace (F' i) (E' i))]

noncomputable def ExternalFunctorBundle.fiberEquiv
    (g : ∀ i, BundleMap ℝ (F i) (E i) (F' i) (E' i)) (b : ∀ i, Bs i) :
    ExternalFunctorBundle T (fun i b => mk (E i b)) b ≃ₗ[ℝ]
      ExternalFunctorBundle T (fun i b => mk (E' i b)) fun i => (g i).baseMap (b i) :=
  toLinearEquiv (T.map fun i => homMk ((g i).fiberEquiv (b i)))

noncomputable def ExternalFunctorBundle.map [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, AddCommGroup (F' i)] [∀ i, Module ℝ (F' i)]
    [∀ i, FiniteDimensional ℝ (F' i)] (g : ∀ i, BundleMap ℝ (F i) (E i) (F' i) (E' i)) :
    TotalSpace (FunctorModel T fun i => mk (F i)) (ExternalFunctorBundle T fun i b => mk (E i b)) →
      TotalSpace (FunctorModel T fun i => mk (F' i))
        (ExternalFunctorBundle T fun i b => mk (E' i b)) :=
  fun x => ⟨fun i => (g i).baseMap (x.proj i), ExternalFunctorBundle.fiberEquiv T g x.proj x.snd⟩

end ExternalFunctorBundle

section CharacteristicClass

variable {B : Type} [TopologicalSpace B] {F : Type*} {E : B → Type*} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] {n : ℕ}

noncomputable def characteristicClass (H : TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{w})
    (c : H.obj (op (TopCat.of (Grassmannian ℝ RealInfinity n))))
    (g : BundleMap ℝ F E (EuclideanSpace ℝ (Fin n)) (Grassmannian.Tautological ℝ RealInfinity n))
    (hg : Continuous g.baseMap) : H.obj (op (TopCat.of B)) :=
  (H.map (TopCat.ofHom ⟨g.baseMap, hg⟩).op).hom c

end CharacteristicClass

end Bundle
