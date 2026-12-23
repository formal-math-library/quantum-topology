import Canon.Topology.Knot.Khovanov.Cube
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Canon.AlgebraicTopology.TQFT.TwoDim.FrobeniusMonoidal
import Canon.TopManifold.Orientation
import Canon.Topology.Covering.Basic
import Canon.Topology.Knot.Khovanov.Cobordism
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Covering.Basic
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Category
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Quotient

noncomputable section

open CategoryTheory Set Topology Finsupp
open scoped ContDiff Bicategory

namespace FlatTangle

variable {m n : ℕ}

structure Cobordism (a b : FlatTangle m n) where
  carrier : Set ((ℝ × ℝ) × ℝ)
  isCompact : IsCompact carrier
  subset : carrier ⊆ {p | p.1.2 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1}
  smooth : ∀ p ∈ carrier, p.1.2 ∈ Ioo 0 1 → p.2 ∈ Ioo 0 1 → ∃ (V : Set ((ℝ × ℝ) × ℝ))
    (g : (ℝ × ℝ) × ℝ → ℝ), IsOpen V ∧ p ∈ V ∧ ContDiff ℝ ∞ g ∧ (∀ q ∈ V, fderiv ℝ g q ≠ 0) ∧
      carrier ∩ V = {q ∈ V | g q = 0}
  collar : ∃ δ > (0 : ℝ), ∀ p : (ℝ × ℝ) × ℝ,
    (p.2 ∈ Icc 0 δ → (p ∈ carrier ↔ p.1 ∈ a.carrier)) ∧
    (p.2 ∈ Icc (1 - δ) 1 → (p ∈ carrier ↔ p.1 ∈ b.carrier)) ∧
    (p.1.2 ∈ Icc 0 δ → (p ∈ carrier ↔ p.2 ∈ Icc 0 1 ∧ ∃ k : ℕ, k < 2 * n ∧ p.1.1 = k + 1)) ∧
    (p.1.2 ∈ Icc (1 - δ) 1 → (p ∈ carrier ↔ p.2 ∈ Icc 0 1 ∧ ∃ k : ℕ, k < 2 * m ∧ p.1.1 = k + 1))

namespace Cobordism

variable {a b : FlatTangle m n}

def IsIsotopy (S₀ S₁ : Cobordism a b) (F : C(unitInterval × S₀.carrier, (ℝ × ℝ) × ℝ)) : Prop :=
  (∀ x, F (0, x) = x.1) ∧ (∀ s, Function.Injective fun x => F (s, x)) ∧
    (∀ s, ∃ S : Cobordism a b, range (fun x => F (s, x)) = S.carrier) ∧
    range (fun x => F (1, x)) = S₁.carrier ∧
    ∀ s x, (x.1.1.2 = 0 ∨ x.1.1.2 = 1 ∨ x.1.2 = 0 ∨ x.1.2 = 1) → F (s, x) = x.1

/-- The surface `S` is swept out by the tangle `a` while its second coordinate is reparametrised:
at the time `s` it is the image of `a` under `(x, y) ↦ (x, φ s y)`, where `φ s` is a smooth family
of increasing diffeomorphisms of the line that fix `0` and `1`, starting with the identity. These
surfaces represent the associator and the unitors. Those swept out by other motions of a tangle,
which move its points sideways too, do not count. -/
def IsIsotopyTrace (S : Cobordism a b) : Prop :=
  ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) ∧ (∀ s y, 0 < deriv (φ s) y) ∧
    (∀ s, φ s 0 = 0 ∧ φ s 1 = 1) ∧ (∀ y, φ 0 y = y) ∧
    S.carrier = {p | p.2 ∈ Icc 0 1 ∧ ∃ y, (p.1.1, y) ∈ a.carrier ∧ p.1.2 = φ p.2 y}

def Isotopic (S₀ S₁ : Cobordism a b) : Prop := ∃ F, IsIsotopy S₀ S₁ F

def product (T : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) := {p | p.1 ∈ T ∧ p.2 ∈ Icc 0 1}

def hcomp (S₂ S₁ : Set ((ℝ × ℝ) × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  (fun p => ((p.1.1, p.1.2 / 2), p.2)) '' S₁ ∪ (fun p => ((p.1.1, (p.1.2 + 1) / 2), p.2)) '' S₂

def vcomp (S₂ S₁ : Set ((ℝ × ℝ) × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  (fun p => (p.1, p.2 / 2)) '' S₁ ∪ (fun p => (p.1, (p.2 + 1) / 2)) '' S₂

end Cobordism

open Cobordism

structure TwoCategory.Obj : Type where
  as : ℕ

structure TwoCategory where
  bicategory : Bicategory TwoCategory.Obj
  hom₁ : ∀ n m : TwoCategory.Obj, (letI := bicategory; n ⟶ m) ≃ FlatTangle m.as n.as
  comp₁ : letI := bicategory; ∀ {n m k : TwoCategory.Obj} (f : n ⟶ m) (g : m ⟶ k),
    (hom₁ n k (f ≫ g)).carrier = FlatTangle.comp (hom₁ m k g).carrier (hom₁ n m f).carrier
  id₁ : letI := bicategory; ∀ n : TwoCategory.Obj, (hom₁ n n (𝟙 n)).carrier = vert n.as
  hom₂ : letI := bicategory; ∀ {n m : TwoCategory.Obj} (f g : n ⟶ m),
    (f ⟶ g) ≃ Quot (@Isotopic m.as n.as (hom₁ n m f) (hom₁ n m g))
  comp₂ : letI := bicategory; ∀ {n m : TwoCategory.Obj} {f g h : n ⟶ m} (η : f ⟶ g) (θ : g ⟶ h)
    (S₁ : Cobordism (hom₁ n m f) (hom₁ n m g)) (S₂ : Cobordism (hom₁ n m g) (hom₁ n m h))
    (S : Cobordism (hom₁ n m f) (hom₁ n m h)), S.carrier = vcomp S₂.carrier S₁.carrier →
      hom₂ f g η = Quot.mk _ S₁ → hom₂ g h θ = Quot.mk _ S₂ → hom₂ f h (η ≫ θ) = Quot.mk _ S
  id₂ : letI := bicategory; ∀ {n m : TwoCategory.Obj} (f : n ⟶ m)
    (S : Cobordism (hom₁ n m f) (hom₁ n m f)), S.carrier = product (hom₁ n m f).carrier →
      hom₂ f f (𝟙 f) = Quot.mk _ S
  hcomp₂ : letI := bicategory; ∀ {n m k : TwoCategory.Obj} {f f' : n ⟶ m} {g g' : m ⟶ k}
    (η : f ⟶ f') (θ : g ⟶ g') (S₁ : Cobordism (hom₁ n m f) (hom₁ n m f'))
    (S₂ : Cobordism (hom₁ m k g) (hom₁ m k g'))
    (S : Cobordism (hom₁ n k (f ≫ g)) (hom₁ n k (f' ≫ g'))),
    S.carrier = hcomp S₂.carrier S₁.carrier → hom₂ f f' η = Quot.mk _ S₁ →
      hom₂ g g' θ = Quot.mk _ S₂ → hom₂ (f ≫ g) (f' ≫ g') (η ▷ g ≫ f' ◁ θ) = Quot.mk _ S
  associator : letI := bicategory; ∀ {n₀ n₁ n₂ n₃ : TwoCategory.Obj} (f : n₀ ⟶ n₁) (g : n₁ ⟶ n₂)
    (h : n₂ ⟶ n₃), ∃ S : Cobordism (hom₁ n₀ n₃ ((f ≫ g) ≫ h)) (hom₁ n₀ n₃ (f ≫ g ≫ h)),
      S.IsIsotopyTrace ∧ hom₂ _ _ (α_ f g h).hom = Quot.mk _ S
  leftUnitor : letI := bicategory; ∀ {n m : TwoCategory.Obj} (f : n ⟶ m),
    ∃ S : Cobordism (hom₁ n m (𝟙 n ≫ f)) (hom₁ n m f),
      S.IsIsotopyTrace ∧ hom₂ _ _ (λ_ f).hom = Quot.mk _ S
  rightUnitor : letI := bicategory; ∀ {n m : TwoCategory.Obj} (f : n ⟶ m),
    ∃ S : Cobordism (hom₁ n m (f ≫ 𝟙 m)) (hom₁ n m f),
      S.IsIsotopyTrace ∧ hom₂ _ _ (ρ_ f).hom = Quot.mk _ S

structure TangleCells where
  Tangle : ℕ → ℕ → Type
  IsComp : ∀ {k m n : ℕ}, Tangle k n → Tangle k m → Tangle m n → Prop
  IsVert : ∀ {n : ℕ}, Tangle n n → Prop
  Cob : ∀ {m n : ℕ}, Tangle m n → Tangle m n → Type
  Rel : ∀ {m n : ℕ} {a b : Tangle m n}, Cob a b → Cob a b → Prop
  IsVComp : ∀ {m n : ℕ} {a b c : Tangle m n}, Cob a c → Cob b c → Cob a b → Prop
  IsId : ∀ {m n : ℕ} {a : Tangle m n}, Cob a a → Prop
  IsHComp : ∀ {k m n : ℕ} {a a' : Tangle m n} {b b' : Tangle k m} {c c' : Tangle k n},
    Cob c c' → Cob b b' → Cob a a' → Prop
  IsTrace : ∀ {m n : ℕ} {a b : Tangle m n}, Cob a b → Prop

structure TwoCategoryOver (M : TangleCells) where
  bicategory : Bicategory TwoCategory.Obj
  hom₁ : ∀ n m : TwoCategory.Obj, (letI := bicategory; n ⟶ m) ≃ M.Tangle m.as n.as
  comp₁ : letI := bicategory; ∀ {n m k : TwoCategory.Obj} (f : n ⟶ m) (g : m ⟶ k),
    M.IsComp (hom₁ n k (f ≫ g)) (hom₁ m k g) (hom₁ n m f)
  id₁ : letI := bicategory; ∀ n : TwoCategory.Obj, M.IsVert (hom₁ n n (𝟙 n))
  hom₂ : letI := bicategory; ∀ {n m : TwoCategory.Obj} (f g : n ⟶ m),
    (f ⟶ g) ≃ Quot (@TangleCells.Rel M m.as n.as (hom₁ n m f) (hom₁ n m g))
  comp₂ : letI := bicategory; ∀ {n m : TwoCategory.Obj} {f g h : n ⟶ m} (η : f ⟶ g) (θ : g ⟶ h)
    (S₁ : M.Cob (hom₁ n m f) (hom₁ n m g)) (S₂ : M.Cob (hom₁ n m g) (hom₁ n m h))
    (S : M.Cob (hom₁ n m f) (hom₁ n m h)), M.IsVComp S S₂ S₁ →
      hom₂ f g η = Quot.mk _ S₁ → hom₂ g h θ = Quot.mk _ S₂ → hom₂ f h (η ≫ θ) = Quot.mk _ S
  id₂ : letI := bicategory; ∀ {n m : TwoCategory.Obj} (f : n ⟶ m)
    (S : M.Cob (hom₁ n m f) (hom₁ n m f)), M.IsId S → hom₂ f f (𝟙 f) = Quot.mk _ S
  hcomp₂ : letI := bicategory; ∀ {n m k : TwoCategory.Obj} {f f' : n ⟶ m} {g g' : m ⟶ k}
    (η : f ⟶ f') (θ : g ⟶ g') (S₁ : M.Cob (hom₁ n m f) (hom₁ n m f'))
    (S₂ : M.Cob (hom₁ m k g) (hom₁ m k g'))
    (S : M.Cob (hom₁ n k (f ≫ g)) (hom₁ n k (f' ≫ g'))),
    M.IsHComp S S₂ S₁ → hom₂ f f' η = Quot.mk _ S₁ →
      hom₂ g g' θ = Quot.mk _ S₂ → hom₂ (f ≫ g) (f' ≫ g') (η ▷ g ≫ f' ◁ θ) = Quot.mk _ S
  associator : letI := bicategory; ∀ {n₀ n₁ n₂ n₃ : TwoCategory.Obj} (f : n₀ ⟶ n₁) (g : n₁ ⟶ n₂)
    (h : n₂ ⟶ n₃), ∃ S : M.Cob (hom₁ n₀ n₃ ((f ≫ g) ≫ h)) (hom₁ n₀ n₃ (f ≫ g ≫ h)),
      M.IsTrace S ∧ hom₂ _ _ (α_ f g h).hom = Quot.mk _ S
  leftUnitor : letI := bicategory; ∀ {n m : TwoCategory.Obj} (f : n ⟶ m),
    ∃ S : M.Cob (hom₁ n m (𝟙 n ≫ f)) (hom₁ n m f),
      M.IsTrace S ∧ hom₂ _ _ (λ_ f).hom = Quot.mk _ S
  rightUnitor : letI := bicategory; ∀ {n m : TwoCategory.Obj} (f : n ⟶ m),
    ∃ S : M.Cob (hom₁ n m (f ≫ 𝟙 m)) (hom₁ n m f),
      M.IsTrace S ∧ hom₂ _ _ (ρ_ f).hom = Quot.mk _ S

def TangleCells.geometric : TangleCells where
  Tangle m n := FlatTangle m n
  IsComp c g f := c.carrier = FlatTangle.comp g.carrier f.carrier
  IsVert {n} a := a.carrier = vert n
  Cob a b := Cobordism a b
  Rel S₀ S₁ := Isotopic S₀ S₁
  IsVComp S S₂ S₁ := S.carrier = vcomp S₂.carrier S₁.carrier
  IsId {_ _ a} S := S.carrier = product a.carrier
  IsHComp S S₂ S₁ := S.carrier = hcomp S₂.carrier S₁.carrier
  IsTrace S := S.IsIsotopyTrace

def TwoCategory.toOver (T : TwoCategory) : TwoCategoryOver TangleCells.geometric where
  bicategory := T.bicategory
  hom₁ := T.hom₁
  comp₁ := T.comp₁
  id₁ := T.id₁
  hom₂ := T.hom₂
  comp₂ := T.comp₂
  id₂ := T.id₂
  hcomp₂ := T.hcomp₂
  associator := T.associator
  leftUnitor := T.leftUnitor
  rightUnitor := T.rightUnitor

def TwoCategoryOver.toTwoCategory (T : TwoCategoryOver TangleCells.geometric) : TwoCategory where
  bicategory := T.bicategory
  hom₁ := T.hom₁
  comp₁ := T.comp₁
  id₁ := T.id₁
  hom₂ := T.hom₂
  comp₂ := T.comp₂
  id₂ := T.id₂
  hcomp₂ := T.hcomp₂
  associator := T.associator
  leftUnitor := T.leftUnitor
  rightUnitor := T.rightUnitor

def TwoCategory.equivOver : TwoCategory ≃ TwoCategoryOver TangleCells.geometric where
  toFun := TwoCategory.toOver
  invFun := TwoCategoryOver.toTwoCategory
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Manifold in
/-- An abstract cobordism from `a` to `b`: a compact orientable surface whose boundary is embedded
in the boundary of the cylinder, as the boundary of an embedded cobordism from `a` to `b` is. The
inside of the surface is not embedded. It is asked to be orientable because a surface embedded in
the cylinder is; no orientation is chosen. -/
structure AbstractCobordism (a b : FlatTangle m n) where
  Surface : Type
  [topologicalSpace : TopologicalSpace Surface]
  [compactSpace : CompactSpace Surface]
  [t2Space : T2Space Surface]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) Surface]
  orientable : Nonempty (TopManifold.Orientation 2 Surface)
  boundaryMap : (𝓡∂ 2).boundary Surface → (ℝ × ℝ) × ℝ
  isEmbedding : IsEmbedding boundaryMap
  range_boundaryMap : range boundaryMap = {p | p.2 = 0 ∧ p.1 ∈ a.carrier} ∪
    {p | p.2 = 1 ∧ p.1 ∈ b.carrier} ∪ {p | p.2 ∈ Icc 0 1 ∧ p.1 ∈ markedPoints m n}

attribute [instance] AbstractCobordism.topologicalSpace AbstractCobordism.compactSpace
  AbstractCobordism.t2Space AbstractCobordism.chartedSpace

structure DottedCobordism (a b : FlatTangle m n) extends Cobordism a b where
  dots : Multiset carrier

open Classical in
def DottedCobordism.Equiv {a b : FlatTangle m n} (S₀ S₁ : DottedCobordism a b) : Prop :=
  ∃ F, IsIsotopy S₀.toCobordism S₁.toCobordism F ∧ ∀ x ∈ S₁.carrier,
    ((S₀.dots.map fun y => F (1, y)).filter (· ∈ connectedComponentIn S₁.carrier x)).card =
      ((S₁.dots.map Subtype.val).filter (· ∈ connectedComponentIn S₁.carrier x)).card

abbrev DottedHom (a b : FlatTangle m n) : Type := Quot (@DottedCobordism.Equiv m n a b) →₀ ℤ

structure DottedCobordismCategory (m n : ℕ) where
  comp : ∀ {a b c : FlatTangle m n}, DottedHom a b →+ DottedHom b c →+ DottedHom a c
  comp_mk : ∀ {a b c : FlatTangle m n} (S₁ : DottedCobordism a b) (S₂ : DottedCobordism b c)
    (S : DottedCobordism a c), S.carrier = vcomp S₂.carrier S₁.carrier →
      S.dots.map Subtype.val = S₁.dots.map (fun p => (p.1.1, p.1.2 / 2)) +
        S₂.dots.map (fun p => (p.1.1, (p.1.2 + 1) / 2)) →
      comp (single (Quot.mk _ S₁) 1) (single (Quot.mk _ S₂) 1) = single (Quot.mk _ S) 1
  id : ∀ a : FlatTangle m n, DottedHom a a
  id_mk : ∀ (a : FlatTangle m n) (S : DottedCobordism a a), S.carrier = product a.carrier →
    S.dots = 0 → id a = single (Quot.mk _ S) 1
  id_comp : ∀ {a b : FlatTangle m n} (f : DottedHom a b), comp (id a) f = f
  comp_id : ∀ {a b : FlatTangle m n} (f : DottedHom a b), comp f (id b) = f
  assoc : ∀ {a b c d : FlatTangle m n} (f : DottedHom a b) (g : DottedHom b c)
    (h : DottedHom c d), comp (comp f g) h = comp f (comp g h)

namespace DottedCobordismCategory

def Obj (_ : DottedCobordismCategory m n) : Type := FlatTangle m n

instance (C : DottedCobordismCategory m n) : Category C.Obj where
  Hom a b := DottedHom (m := m) (n := n) a b
  id a := C.id a
  comp f g := C.comp f g
  id_comp f := C.id_comp f
  comp_id f := C.comp_id f
  assoc f g h := C.assoc f g h

def IsSphereComponent (X K : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  K ⊆ X ∧ IsClopen ((↑) ⁻¹' K : Set X) ∧
    Nonempty (K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

def cube : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 ∈ Icc (-1) 1 ∧ q.1.2 ∈ Icc (-1) 1 ∧ q.2 ∈ Icc (-1) 1}

def IsNeckCutting {a b : FlatTangle m n} (S Sp Sm : DottedCobordism a b) : Prop :=
  ∃ (e : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) (f : ℝ → ℝ), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
    ContDiff ℝ ∞ f ∧ (∀ z, f (-z) = f z) ∧ AntitoneOn f (Ici 0) ∧ (∀ z, 1 / 2 ≤ |z| → f z = 0) ∧
    1 / 4 < f 0 ∧ (∀ z, f z = 1 / 4 → deriv f z ≠ 0) ∧
    e '' cube ⊆ {p | p.1.2 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1} ∧ (∀ x ∈ S.dots, x.1 ∉ e '' cube) ∧
    e ⁻¹' S.carrier ∩ cube = {q ∈ cube | q.1.1 ^ 2 + q.1.2 ^ 2 = 1 / 4} ∧
    ∀ T ∈ [(Sp, (3 / 4 : ℝ)), (Sm, -3 / 4)], T.1.carrier \ e '' cube = S.carrier \ e '' cube ∧
      e ⁻¹' T.1.carrier ∩ cube = {q ∈ cube | q.1.1 ^ 2 + q.1.2 ^ 2 + f q.2 = 1 / 4} ∧
      T.1.dots.map Subtype.val = S.dots.map Subtype.val + {e ((1 / 2, 0), T.2)}

open Classical in
def localRelations (a b : FlatTangle m n) : Set (DottedHom a b) :=
  {r | ∃ (S S' : DottedCobordism a b) (K : Set ((ℝ × ℝ) × ℝ)) (d : Fin 2),
    IsSphereComponent S.carrier K ∧ S'.carrier = S.carrier \ K ∧
    S'.dots.map Subtype.val = (S.dots.map Subtype.val).filter (· ∉ K) ∧
    ((S.dots.map Subtype.val).filter (· ∈ K)).card = d ∧
    r = single (Quot.mk _ S) 1 - single (Quot.mk _ S') (if d = 1 then 1 else 0)} ∪
  ({r | ∃ (S : DottedCobordism a b) (x : S.carrier),
    2 ≤ ((S.dots.map Subtype.val).filter (· ∈ connectedComponentIn S.carrier x.1)).card ∧
    r = single (Quot.mk _ S) 1} ∪
  {r | ∃ S Sp Sm : DottedCobordism a b, IsNeckCutting S Sp Sm ∧
    r = single (Quot.mk _ S) 1 - single (Quot.mk _ Sp) 1 - single (Quot.mk _ Sm) 1})

def localRelation (C : DottedCobordismCategory m n) : HomRel C.Obj :=
  fun ⦃a b⦄ (f g : DottedHom (m := m) (n := n) a b) => f - g ∈ Submodule.span ℤ (localRelations a b)

abbrev Quotient (C : DottedCobordismCategory m n) : Type := CategoryTheory.Quotient C.localRelation

end DottedCobordismCategory

end FlatTangle

namespace BarNatan

open FlatTangle FlatTangle.Cobordism FlatTangle.DottedCobordismCategory

variable {m n : ℕ}

open Classical in
def scRelations {R : Type*} [CommRing R] (c : R) (a b : FlatTangle m n) :
    Set (Quot (@DottedCobordism.Equiv m n a b) →₀ R) :=
  {r | ∃ (S S' : DottedCobordism a b) (K : Set ((ℝ × ℝ) × ℝ)),
    IsSphereComponent S.carrier K ∧ S'.carrier = S.carrier \ K ∧
    S'.dots.map Subtype.val = S.dots.map Subtype.val ∧
    r = single (Quot.mk _ S) 1 + single (Quot.mk _ S') c}

def siteCorner : Fin 3 → (ℝ × ℝ) × ℝ
  | 0 => ((-1, -1), 1)
  | 1 => ((1, 1), 1)
  | 2 => ((1, -1), -1)

def cornerForm (v q : (ℝ × ℝ) × ℝ) : ℝ := v.1.1 * q.1.1 + v.1.2 * q.1.2 + v.2 * q.2

def site (k : Fin 3) : Set ((ℝ × ℝ) × ℝ) := {q ∈ cube | cornerForm (siteCorner k) q = 5 / 2}

def siteInner : Set ((ℝ × ℝ) × ℝ) := {q ∈ cube | ∀ k, cornerForm (siteCorner k) q < 5 / 2}

def IsThreeSites {a b : FlatTangle m n} (S : DottedCobordism a b)
    (e : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) : Prop :=
  ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ e '' cube ⊆ {p | p.1.2 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1} ∧
    (∀ x ∈ S.dots, x.1 ∉ e '' cube) ∧ e ⁻¹' S.carrier ∩ cube = ⋃ k, site k

def siteFoot (i j : Fin 3) : (ℝ × ℝ) × ℝ :=
  (5 / 6 + 1 / 30 : ℝ) • siteCorner i + (1 / 10 : ℝ) • siteCorner j

def standardCore (i j : Fin 3) : Set ((ℝ × ℝ) × ℝ) :=
  if i = j then
    segment ℝ (siteFoot i (i + 1)) (siteFoot i (i + 1) - (1 / 2 : ℝ) • siteCorner i) ∪
      segment ℝ (siteFoot i (i + 1) - (1 / 2 : ℝ) • siteCorner i)
        (siteFoot i (i + 2) - (1 / 2 : ℝ) • siteCorner i) ∪
      segment ℝ (siteFoot i (i + 2) - (1 / 2 : ℝ) • siteCorner i) (siteFoot i (i + 2))
  else segment ℝ (siteFoot i j) (siteFoot j i)

def IsStandardCores (l : List (Fin 3 × Fin 3)) (κs : List (Set ((ℝ × ℝ) × ℝ))) : Prop :=
  ∃ H : unitInterval → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ,
    Continuous (fun p : unitInterval × ((ℝ × ℝ) × ℝ) => H p.1 p.2) ∧ (∀ q, H 0 q = q) ∧
    (∀ s q, q ∉ siteInner → H s q = q) ∧ κs = l.map fun p => H 1 '' standardCore p.1 p.2

def IsTubeAt {a b : FlatTangle m n} (e : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) (i j : Fin 3)
    (S T : DottedCobordism a b) (κ : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  ∃ (g : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) (f : ℝ → ℝ), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧
    ContDiff ℝ ∞ f ∧ (∀ z, f (-z) = f z) ∧ AntitoneOn f (Ici 0) ∧ (∀ z, 1 / 2 ≤ |z| → f z = 0) ∧
    1 / 4 < f 0 ∧ (∀ z, f z = 1 / 4 → deriv f z ≠ 0) ∧ g '' cube ⊆ e '' cube ∧
    g ⁻¹' S.carrier ∩ cube = {q ∈ cube | q.1.1 ^ 2 + q.1.2 ^ 2 + f q.2 = 1 / 4} ∧
    g '' {q ∈ cube | q.1.1 ^ 2 + q.1.2 ^ 2 + f q.2 = 1 / 4 ∧ 0 < q.2} ⊆ e '' site i ∧
    g '' {q ∈ cube | q.1.1 ^ 2 + q.1.2 ^ 2 + f q.2 = 1 / 4 ∧ q.2 < 0} ⊆ e '' site j ∧
    g ⁻¹' T.carrier ∩ cube = {q ∈ cube | q.1.1 ^ 2 + q.1.2 ^ 2 = 1 / 4} ∧
    T.carrier \ g '' cube = S.carrier \ g '' cube ∧ T.carrier \ S.carrier ⊆ e '' siteInner ∧
    T.dots.map Subtype.val = S.dots.map Subtype.val ∧ κ = g '' {q | q.1 = 0 ∧ 1 / 4 ≤ f q.2}

def IsTubingCores {a b : FlatTangle m n} (e : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) :
    List (Fin 3 × Fin 3) → DottedCobordism a b → DottedCobordism a b →
      List (Set ((ℝ × ℝ) × ℝ)) → Prop
  | [], S, T, κs =>
    T.carrier = S.carrier ∧ T.dots.map Subtype.val = S.dots.map Subtype.val ∧ κs = []
  | p :: l, S, T, κs => ∃ S₁ κ κs', κs = κ :: κs' ∧ IsTubeAt e p.1 p.2 S S₁ κ ∧
    IsTubingCores e l S₁ T κs'

def IsTubing {a b : FlatTangle m n} (e : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ)
    (l : List (Fin 3 × Fin 3)) (S T : DottedCobordism a b) : Prop :=
  ∃ κs, IsTubingCores e l S T κs ∧ IsStandardCores l (κs.map (e ⁻¹' ·))

variable (R : Type*) [CommRing R]

def threeS1Relations (a b : FlatTangle m n) : Set (Quot (@DottedCobordism.Equiv m n a b) →₀ R) :=
  {r | ∃ (e : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ)
    (S C₀₁ H₂ C₀₂ C₁₂ : DottedCobordism a b), IsThreeSites S e ∧
    IsTubing e [(0, 1)] S C₀₁ ∧ IsTubing e [(2, 2)] S H₂ ∧ IsTubing e [(0, 2)] S C₀₂ ∧
    IsTubing e [(1, 2)] S C₁₂ ∧ r = single (Quot.mk _ C₀₁) 1 + single (Quot.mk _ H₂) 1 -
      single (Quot.mk _ C₀₂) 1 - single (Quot.mk _ C₁₂) 1}

def threeS2Relations (a b : FlatTangle m n) : Set (Quot (@DottedCobordism.Equiv m n a b) →₀ R) :=
  {r | ∃ (e : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ)
    (S C₀₁ C₁₂ C₀₂ H₀ H₁ H₂ : DottedCobordism a b), IsThreeSites S e ∧
    IsTubing e [(0, 1)] S C₀₁ ∧ IsTubing e [(1, 2)] S C₁₂ ∧ IsTubing e [(0, 2)] S C₀₂ ∧
    IsTubing e [(0, 0)] S H₀ ∧ IsTubing e [(1, 1)] S H₁ ∧ IsTubing e [(2, 2)] S H₂ ∧
    r = single (Quot.mk _ C₀₁) 1 - single (Quot.mk _ H₀) 1 +
      (single (Quot.mk _ C₁₂) 1 - single (Quot.mk _ H₁) 1) +
      (single (Quot.mk _ C₀₂) 1 - single (Quot.mk _ H₂) 1)}

def threeScRelations {R : Type*} [CommRing R] (c : R) (a b : FlatTangle m n) :
    Set (Quot (@DottedCobordism.Equiv m n a b) →₀ R) :=
  {r | ∃ (e : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ)
    (S C₀₁ C₁₂ C₀₂ H₀ H₁ H₂ P₀ P₁ : DottedCobordism a b), IsThreeSites S e ∧
    IsTubing e [(0, 1)] S C₀₁ ∧ IsTubing e [(1, 2)] S C₁₂ ∧ IsTubing e [(0, 2)] S C₀₂ ∧
    IsTubing e [(0, 0)] S H₀ ∧ IsTubing e [(1, 1)] S H₁ ∧ IsTubing e [(2, 2)] S H₂ ∧
    IsTubing e [(0, 1), (1, 2)] S P₀ ∧ IsTubing e [(0, 1), (1, 2), (2, 0)] S P₁ ∧
    r = single (Quot.mk _ C₀₁) 1 - single (Quot.mk _ H₀) 1 +
      (single (Quot.mk _ C₁₂) 1 - single (Quot.mk _ H₁) 1) +
      (single (Quot.mk _ C₀₂) 1 - single (Quot.mk _ H₂) 1) -
      single (Quot.mk _ P₀) c + single (Quot.mk _ P₁) (c ^ 2)}

end BarNatan
