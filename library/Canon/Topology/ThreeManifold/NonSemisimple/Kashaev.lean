import Canon.AlgebraicTopology.TQFT.NonSemisimple.UniversalConstruction
import Canon.AlgebraicTopology.TQFT.NonSemisimple.SkeinModule
import Canon.CGP.ZInvariant.Sanity
import Canon.Topology.Knot.ColoredJones.Kashaev
import Canon.Topology.ThreeManifold.NonSemisimple.DecoratedSurface
import Canon.Topology.ThreeManifold.NonSemisimple.Invariant
import Canon.RingTheory.HopfAlgebra.Topological.Basic
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.LinearAlgebra.TensorPower.Basic


open Set Topology CategoryTheory unitInterval QuantumSl2 TensorProduct

noncomputable section

open CGP

variable {r : ℕ} [r.AtLeastTwo]

instance RelFirstCohomologyClass.instZero {X : Type*} [TopologicalSpace X] {B : Set X}
    {A : Type*} [AddCommGroup A] : Zero (FirstCohomologyClass.Relative X B A) :=
  ⟨{ toFun := fun _ => 0, homotopic := fun _ => rfl, trans := fun _ _ => (add_zero 0).symm
     conj := fun _ _ => rfl
     onPath := by intros; exact 0
     onPath_trans := by intros; simp
     onPath_loop := by intros; rfl }⟩

instance FirstCohomologyClass.instZero {X : Type*} [TopologicalSpace X] {A : Type*}
    [AddCommGroup A] : Zero (FirstCohomologyClass X A) :=
  ⟨{ toFun := fun _ => 0, homotopic := fun _ => rfl, trans := fun _ _ => (add_zero 0).symm
     conj := fun _ _ => rfl }⟩

def DecoratedSurface.IsCohomologicallyTrivial (S : DecoratedSurface r) : Prop :=
  S.cohomologyClass = 0

def DecoratedCobordism.IsCohomologicallyTrivial {S₁ S₂ : DecoratedSurface r}
    (W : DecoratedCobordism S₁ S₂) : Prop :=
  W.cohomologyClass = 0

/-- Decorated cobordisms up to diffeomorphism. -/
def CobHom (S₁ S₂ : DecoratedSurface r) : Type 1 :=
  Quot fun W W' : DecoratedCobordism S₁ S₂ => W.IsDiffeomorphic W'

/-- The category structure on decorated surfaces with the classes of cobordisms as morphisms and
gluing as composition. -/
structure Cob (r : ℕ) [r.AtLeastTwo] where
  id : ∀ S : DecoratedSurface r, CobHom S S
  comp : ∀ {S₁ S₂ S₃ : DecoratedSurface r}, CobHom S₁ S₂ → CobHom S₂ S₃ → CobHom S₁ S₃
  comp_mk : ∀ {S₁ S₂ S₃ : DecoratedSurface r} (M : DecoratedCobordism S₁ S₂)
    (N : DecoratedCobordism S₂ S₃) (X : DecoratedCobordism S₁ S₃), M.IsGluing N X →
      comp (Quot.mk _ M) (Quot.mk _ N) = Quot.mk _ X
  id_comp : ∀ {S₁ S₂ : DecoratedSurface r} (f : CobHom S₁ S₂), comp (id S₁) f = f
  comp_id : ∀ {S₁ S₂ : DecoratedSurface r} (f : CobHom S₁ S₂), comp f (id S₂) = f
  assoc : ∀ {S₁ S₂ S₃ S₄ : DecoratedSurface r} (f : CobHom S₁ S₂) (g : CobHom S₂ S₃)
    (h : CobHom S₃ S₄), comp (comp f g) h = comp f (comp g h)

abbrev Cob.toCategory (C : Cob r) : Category.{1} (DecoratedSurface r) where
  Hom S₁ S₂ := CobHom S₁ S₂
  id S := C.id S
  comp f g := C.comp f g
  id_comp f := C.id_comp f
  comp_id f := C.comp_id f
  assoc f g h := C.assoc f g h

def CobHom.IsCohomologicallyTrivial {S₁ S₂ : DecoratedSurface r} (f : CobHom S₁ S₂) : Prop :=
  ∀ W : DecoratedCobordism S₁ S₂, (Quot.mk _ W : CobHom S₁ S₂) = f →
    DecoratedCobordism.IsCohomologicallyTrivial W

abbrev Cob.cob0MorphismProperty (C : Cob r) :
    letI := C.toCategory
    MorphismProperty (ObjectProperty.FullSubcategory
      (DecoratedSurface.IsCohomologicallyTrivial (r := r))) :=
  letI := C.toCategory
  fun _ _ f => CobHom.IsCohomologicallyTrivial f.hom

def Cob.Cob0 (C : Cob r)
    (hid : ∀ S : DecoratedSurface r, DecoratedSurface.IsCohomologicallyTrivial S →
      (C.id S).IsCohomologicallyTrivial)
    (hcomp : ∀ {S₁ S₂ S₃ : DecoratedSurface r} (f : CobHom S₁ S₂) (g : CobHom S₂ S₃),
      f.IsCohomologicallyTrivial → g.IsCohomologicallyTrivial →
        (C.comp f g).IsCohomologicallyTrivial) : Type 1 :=
  letI := C.toCategory
  letI : C.cob0MorphismProperty.IsMultiplicative :=
    { id_mem := fun S => hid S.obj S.property
      comp_mem := fun f g hf hg => hcomp f.hom g.hom hf hg }
  WideSubcategory C.cob0MorphismProperty

instance Cob.cob0Category (C : Cob r)
    (hid : ∀ S : DecoratedSurface r, DecoratedSurface.IsCohomologicallyTrivial S →
      (C.id S).IsCohomologicallyTrivial)
    (hcomp : ∀ {S₁ S₂ S₃ : DecoratedSurface r} (f : CobHom S₁ S₂) (g : CobHom S₂ S₃),
      f.IsCohomologicallyTrivial → g.IsCohomologicallyTrivial →
        (C.comp f g).IsCohomologicallyTrivial) :
    Category.{1} (C.Cob0 hid hcomp) :=
  letI := C.toCategory
  letI : C.cob0MorphismProperty.IsMultiplicative :=
    { id_mem := fun S => hid S.obj S.property
      comp_mem := fun f g hf hg => hcomp f.hom g.hom hf hg }
  WideSubcategory.category C.cob0MorphismProperty

def Cob.cob0Inclusion (C : Cob r)
    (hid : ∀ S : DecoratedSurface r, DecoratedSurface.IsCohomologicallyTrivial S →
      (C.id S).IsCohomologicallyTrivial)
    (hcomp : ∀ {S₁ S₂ S₃ : DecoratedSurface r} (f : CobHom S₁ S₂) (g : CobHom S₂ S₃),
      f.IsCohomologicallyTrivial → g.IsCohomologicallyTrivial →
        (C.comp f g).IsCohomologicallyTrivial) :
    letI := C.toCategory
    C.Cob0 hid hcomp ⥤ DecoratedSurface r :=
  letI := C.toCategory
  letI : C.cob0MorphismProperty.IsMultiplicative :=
    { id_mem := fun S => hid S.obj S.property
      comp_mem := fun f g hf hg => hcomp f.hom g.hom hf hg }
  wideSubcategoryInclusion C.cob0MorphismProperty ⋙ ObjectProperty.ι _

def QuantumSl2.WeightModule.kashaevModule (r : ℕ) [r.AtLeastTwo] : WeightModule.{0} r :=
  WeightModule.typical r 0 (Or.inr ⟨0, by simp⟩)

namespace DecoratedCobordism

variable {S₁ S₂ : DecoratedSurface r}

def IsKashaevLink (W : DecoratedCobordism S₁ S₂) : Prop :=
  (2 ≤ r ∧ Odd r) ∧ W.graph.diagram.graph.coupons = 0 ∧
    (∀ x : W.toBordismB.carrier, ∃ (h : W.graph.nhd.Nonempty) (e : _),
      W.graph.chart h (W.graph.diagram.strand e (1 / 2)) ∈ connectedComponent x) ∧
    ∀ e, (W.graph.diagram.strand e 0 = W.graph.diagram.strand e 1 ∧
        W.graph.diagram.framing e 0 = W.graph.diagram.framing e 1) ∧
      W.graph.diagram.colouring.ribbon e =
        QuantumGroup.UnrolledSl2.typicalModule r 0

/-- `X` presents the closed manifold, the graph and the weight of `W`, with the zero cohomology
class in place of that of `W`. -/
def IsClosedPresentation
    (W X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) : Prop :=
  ∃ Y : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
    Y.toBordismB = W.toBordismB ∧ HEq Y.graph W.graph ∧ Y.weight = W.weight ∧
      IsCohomologicallyTrivial Y ∧ Y.IsDiffeomorphic X

end DecoratedCobordism

/-- The value at a Kashaev link, with the zero cohomology class, of a diffeomorphism invariant `Z`
of closed decorated cobordisms. Here `Z` is arbitrary: it is not required to satisfy the surgery
formula or the skein relations that characterise the invariant of Costantino, Geer and
Patureau-Mirand, which has to be supplied as `Z` to get the generalized Kashaev invariant. -/
def NInvariant.generalizedKashaevInvariant
    (Z : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) → ℂ)
    (hZ : ∀ X Y : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      X.IsDiffeomorphic Y → Z X = Z Y)
    (W : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (hW : DecoratedCobordism.IsKashaevLink W)
    (X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (h : DecoratedCobordism.IsClosedPresentation W X) : ℂ :=
  Z X

namespace TensorPower

variable {R H : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H]

def whiskerMap (i j : ℕ) {a b : ℕ} (f : ⨂[R]^a H →ₗ[R] ⨂[R]^b H) :
    ⨂[R]^(i + (a + j)) H →ₗ[R] ⨂[R]^(i + (b + j)) H :=
  mulEquiv.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      (mulEquiv.toLinearMap ∘ₗ TensorProduct.map f LinearMap.id ∘ₗ mulEquiv.symm.toLinearMap) ∘ₗ
    mulEquiv.symm.toLinearMap

end TensorPower

namespace CompletedTensorProduct

variable {k : Type*} [Field k] {H : Type*} [AddCommGroup H] [Module (PowerSeries k) H]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}
local notation "ι" => AdicCompletion.of 𝔥

def concatPow {m m' n n' : ℕ}
    (g : ⨂[PowerSeries k]^m H →ₗ[PowerSeries k] AdicCompletion 𝔥 (⨂[PowerSeries k]^n H))
    (g' : ⨂[PowerSeries k]^m' H →ₗ[PowerSeries k] AdicCompletion 𝔥 (⨂[PowerSeries k]^n' H)) :
    ⨂[PowerSeries k]^(m + m') H →ₗ[PowerSeries k]
      AdicCompletion 𝔥 (⨂[PowerSeries k]^(n + n') H) :=
  map TensorPower.mulEquiv.toLinearMap ∘ₗ tensor _ _ ∘ₗ TensorProduct.map g g' ∘ₗ
    TensorPower.mulEquiv.symm.toLinearMap

def whiskerPow (i j : ℕ) {a b : ℕ}
    (f : AdicCompletion 𝔥 (⨂[PowerSeries k]^a H) →ₗ[PowerSeries k]
      AdicCompletion 𝔥 (⨂[PowerSeries k]^b H)) :
    AdicCompletion 𝔥 (⨂[PowerSeries k]^(i + (a + j)) H) →ₗ[PowerSeries k]
      AdicCompletion 𝔥 (⨂[PowerSeries k]^(i + (b + j)) H) :=
  extend (concatPow (ι _) (concatPow (f ∘ₗ ι _) (ι _)))

def IsAdmissibleMap (K : ∀ n : ℕ, Set (AdicCompletion 𝔥 (⨂[PowerSeries k]^n H))) {a b : ℕ}
    (f : AdicCompletion 𝔥 (⨂[PowerSeries k]^a H) →ₗ[PowerSeries k]
      AdicCompletion 𝔥 (⨂[PowerSeries k]^b H)) : Prop :=
  ∀ i j : ℕ, MapsTo (whiskerPow i j f) (K (i + (a + j))) (K (i + (b + j)))

end CompletedTensorProduct
