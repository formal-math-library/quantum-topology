import Canon.Skein.Planar.Tangle
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs

open Set Metric

noncomputable section

universe u v w

namespace PlanarAlgebra

inductive Colour
  | pos (k : ℕ)
  | zero (black : Bool)
  deriving DecidableEq

namespace PlanarTangle

def IsBlackAt (T : PlanarTangle) (i : Fin (T.diagram.n + 1)) : Prop :=
  if i = 0 then T.IsOuterBlack else
    ∃ r > (1 : ℝ), T.diagram.chart i '' {z | 1 < ‖z‖ ∧ ‖z‖ < r} ⊆ T.black

open Classical in
def discColour (T : PlanarTangle) (i : Fin (T.diagram.n + 1)) : Colour :=
  match T.diagram.colour i with
  | 0 => .zero (decide (T.IsBlackAt i))
  | k + 1 => .pos k

open Classical in
def IsMark (T : PlanarTangle) (i : Fin (T.diagram.n + 1)) (a : ℕ) (p : ℂ) : Prop :=
  p ∈ T.diagram.marks i ∧ ∃ w ∈ T.star i,
    let θ := fun q => toIcoMod Real.two_pi_pos 0
      (Complex.arg ((T.diagram.chart i).symm w / (T.diagram.chart i).symm q))
    ((T.diagram.marks i).filter fun q => θ q < θ p).card = a

def Joins (T : PlanarTangle) (i : Fin (T.diagram.n + 1)) (a : ℕ) (i' : Fin (T.diagram.n + 1))
    (a' : ℕ) : Prop :=
  ∃ (s : Fin T.diagram.curves.m) (b : Bool), T.IsMark i a (T.diagram.curves.endpoint (s, b)) ∧
    T.IsMark i' a' (T.diagram.curves.endpoint (s, !b))

def IsIdentity (E : PlanarTangle) : Prop :=
  E.IsAnnular ∧ E.diagram.curves.l = 0 ∧ E.diagram.colour 1 = E.diagram.colour 0 ∧
    (E.IsBlackAt 0 ↔ E.IsBlackAt 1) ∧ ∀ x < 2 * E.diagram.colour 0, E.Joins 0 x 1 x

def IsLeftStraight (j : ℕ) (U : PlanarTangle) : Prop :=
  (∀ x < j, U.Joins 0 x 0 (2 * U.diagram.colour 0 - 1 - x)) ∧
    ∀ (s : Fin U.diagram.curves.m) (b : Bool), 0 < j →
      U.IsMark 0 (j - 1) (U.diagram.curves.endpoint (s, b)) →
      ∀ z ∈ ball 0 1 \ U.strings (.inl s),
        (U.star 0 ∩ closure (connectedComponentIn (ball 0 1 \ U.strings (.inl s)) z)).Nonempty →
        z ∉ (⋃ i : Fin U.diagram.n, U.diagram.disc i.succ) ∪ ⋃ c, U.strings (.inr c)

def IsShift (j r : ℕ) (E : PlanarTangle) : Prop :=
  E.IsAnnular ∧ E.diagram.curves.l = 0 ∧ ¬E.IsBlackAt 0 ∧ ¬E.IsBlackAt 1 ∧
    let m := E.diagram.colour 1; let n := E.diagram.colour 0
    n = j + m + r ∧ (m = 0 → E.IsLeftStraight j ∧ (0 < r → ¬E.IsLeftStraight (j + 1))) ∧
      ∀ x < n, (j ≤ x ∧ x < j + m →
      E.Joins 0 x 1 (x - j) ∧ E.Joins 0 (2 * n - 1 - x) 1 (2 * m - 1 - (x - j))) ∧
      (¬(j ≤ x ∧ x < j + m) → E.Joins 0 x 0 (2 * n - 1 - x))

def IsLoops (l : ℕ) (T : PlanarTangle) : Prop :=
  T.diagram.n = 0 ∧ T.diagram.colour 0 = 0 ∧ T.diagram.curves.m = 0 ∧ T.diagram.curves.l = l

end PlanarTangle

namespace LabelledPlanarTangle

variable {L : ℕ → Type u}

def map {L' : ℕ → Type v} (f : ∀ k, L k → L' k) (T : LabelledPlanarTangle L) :
    LabelledPlanarTangle L' :=
  ⟨T.toPlanarTangle, fun i => f _ (T.label i)⟩

def Equiv (T S : LabelledPlanarTangle L) : Prop :=
  T.toPlanarTangle.Equiv S.toPlanarTangle ∧ ∀ (i : Fin T.diagram.n) (j : Fin S.diagram.n),
    (i : ℕ) = j → (Sigma.mk _ (T.label i) : LabelSet L) = Sigma.mk _ (S.label j)

def IsInsertion (T : LabelledPlanarTangle L) (i : ℕ) (S R : LabelledPlanarTangle L) : Prop :=
  T.IsComposite i S.toPlanarTangle R.toPlanarTangle ∧
    (∀ (j : Fin T.diagram.n) (r : Fin R.diagram.n), (j : ℕ) + 1 ≠ i →
      (r : ℕ) + 1 = (if (j : ℕ) + 1 < i then (j : ℕ) + 1 else j + S.diagram.n) →
      (Sigma.mk _ (R.label r) : LabelSet L) = Sigma.mk _ (T.label j)) ∧
    ∀ (j : Fin S.diagram.n) (r : Fin R.diagram.n), (r : ℕ) + 1 = i + j →
      (Sigma.mk _ (R.label r) : LabelSet L) = Sigma.mk _ (S.label j)

end LabelledPlanarTangle

variable {L : ℕ → Type u}

def TangleClasses.Rep {k : ℕ} (t : TangleClasses L k) (T : LabelledPlanarTangle L) : Prop :=
  ∃ h, (Quot.mk _ ⟨T, h⟩ : TangleClasses L k) = t

def TangleClasses.IsProduct {k : ℕ} (a b c : TangleClasses L k) : Prop :=
  ∃ (M : PlanarTangle) (U : LabelledPlanarTangle fun k => Option (L k))
    (A B C : LabelledPlanarTangle L), M.IsMultiplication k ∧ a.Rep A ∧ b.Rep B ∧ c.Rep C ∧
    LabelledPlanarTangle.IsInsertion ⟨M, fun _ => none⟩ 1 (A.map fun _ => some) U ∧
    U.IsInsertion (A.diagram.n + 1) (B.map fun _ => some) (C.map fun _ => some)

abbrev PlanarTangleAlgebra (K : Type v) [Field K] (L : ℕ → Type u) (k : ℕ) : Type (max u v) :=
  MonoidAlgebra K (TangleClasses L k)

def PlanarTangleAlgebra.IsProduct {K : Type v} [Field K] {k : ℕ}
    (a b c : PlanarTangleAlgebra K L k) : Prop :=
  ∃ μ : a.coeff.support → b.coeff.support → TangleClasses L k,
    (∀ (s : a.coeff.support) (t : b.coeff.support), TangleClasses.IsProduct s.1 t.1 (μ s t)) ∧
    c = ∑ s : a.coeff.support, ∑ t : b.coeff.support,
      MonoidAlgebra.single (μ s t) (a.coeff s * b.coeff t)

def AnnularClasses (L : ℕ → Type u) (j k : ℕ) : Type u :=
  Quot fun A B : {A : LabelledPlanarTangle (fun k => Option (L k)) // 1 ≤ A.diagram.n ∧
      A.diagram.colour 0 = k ∧ A.diagram.colour 1 = j ∧ (k = 0 → ¬A.IsBlackAt 0) ∧
      (j = 0 → ¬A.IsBlackAt 1) ∧ ∀ i : Fin A.diagram.n, A.label i = none ↔ (i : ℕ) = 0} =>
    ∃ σ, A.1.toPlanarTangle.IsRenumbering B.1.toPlanarTangle σ ∧
      (∀ i : Fin A.1.diagram.n, (i : ℕ) = 0 → (σ i : ℕ) = 0) ∧
      ∀ i, (⟨_, A.1.label i⟩ : LabelSet fun k => Option (L k)) = ⟨_, B.1.label (σ i)⟩

namespace AnnularClasses

variable {j k l : ℕ}

def Rep (a : AnnularClasses L j k) (A : LabelledPlanarTangle fun k => Option (L k)) : Prop :=
  ∃ h, (Quot.mk _ ⟨A, h⟩ : AnnularClasses L j k) = a

def IsComp (a₁ : AnnularClasses L j k) (a₂ : AnnularClasses L k l) (a : AnnularClasses L j l) :
    Prop :=
  ∃ A₁ A₂ A : LabelledPlanarTangle fun k => Option (L k),
    a₁.Rep A₁ ∧ a₂.Rep A₂ ∧ a.Rep A ∧ A₂.IsInsertion 1 A₁ A

def IsId (a : AnnularClasses L k k) : Prop :=
  ∃ A : LabelledPlanarTangle fun k => Option (L k), a.Rep A ∧ A.IsIdentity

def IsAct (a : AnnularClasses L j k) (t : TangleClasses L j) (u : TangleClasses L k) : Prop :=
  ∃ (A : LabelledPlanarTangle fun k => Option (L k)) (T U : LabelledPlanarTangle L),
    a.Rep A ∧ t.Rep T ∧ u.Rep U ∧ A.IsInsertion 1 (T.map fun _ => some) (U.map fun _ => some)

def IsLinearAct (K : Type v) [Field K] (a : AnnularClasses L j k)
    (x : PlanarTangleAlgebra K L j) (y : PlanarTangleAlgebra K L k) : Prop :=
  ∃ μ : x.coeff.support → TangleClasses L k, (∀ s : x.coeff.support, a.IsAct s.1 (μ s)) ∧
    y = ∑ s : x.coeff.support, MonoidAlgebra.single (μ s) (x.coeff s)

end AnnularClasses

def IsShiftImage (j r : ℕ) {m n : ℕ} (t : TangleClasses L m) (u : TangleClasses L n) : Prop :=
  ∃ (E : PlanarTangle) (T U : LabelledPlanarTangle L), E.IsShift j r ∧ t.Rep T ∧ u.Rep U ∧
    LabelledPlanarTangle.IsInsertion ⟨E, fun _ => none⟩ 1 (T.map fun _ => some)
      (U.map fun _ => some)

abbrev UniversalPlanarAlgebra (K : Type v) [Field K] (L : ℕ → Type u) : Type (max u v) :=
  DirectSum ℕ (PlanarTangleAlgebra K L) ⧸ Submodule.span K
    {x : DirectSum ℕ (PlanarTangleAlgebra K L) | ∃ (k : ℕ) (t : TangleClasses L k)
      (u : TangleClasses L (k + 1)), IsShiftImage 0 1 t u ∧
      x = DirectSum.lof K ℕ (PlanarTangleAlgebra K L) k (MonoidAlgebra.single t 1) -
        DirectSum.lof K ℕ (PlanarTangleAlgebra K L) (k + 1) (MonoidAlgebra.single u 1)}

abbrev UniversalPlanarAlgebra.of (K : Type v) [Field K] (L : ℕ → Type u) (k : ℕ) :
    PlanarTangleAlgebra K L k →ₗ[K] UniversalPlanarAlgebra K L :=
  Submodule.mkQ _ ∘ₗ DirectSum.lof K ℕ (PlanarTangleAlgebra K L) k

def UniversalPlanarAlgebra.filtration (K : Type v) [Field K] (L : ℕ → Type u) (k : ℕ) :
    Submodule K (UniversalPlanarAlgebra K L) :=
  LinearMap.range (UniversalPlanarAlgebra.of K L k)

def UniversalPlanarAlgebra.IsProduct {K : Type v} [Field K]
    (x y z : UniversalPlanarAlgebra K L) : Prop :=
  ∃ (k : ℕ) (a b c : PlanarTangleAlgebra K L k), PlanarTangleAlgebra.IsProduct a b c ∧
    UniversalPlanarAlgebra.of K L k a = x ∧ UniversalPlanarAlgebra.of K L k b = y ∧
    UniversalPlanarAlgebra.of K L k c = z

def subalgebraJK (K : Type v) [Field K] (L : ℕ → Type u) (j k : ℕ) :
    Submodule K (PlanarTangleAlgebra K L k) :=
  if j ≤ k then Submodule.span K {x | ∃ u : TangleClasses L k,
    (∃ U : LabelledPlanarTangle L, u.Rep U ∧ U.IsLeftStraight j) ∧ x = MonoidAlgebra.single u 1}
  else ⊥

end PlanarAlgebra

open PlanarAlgebra

structure PlanarAlgebra (K : Type u) [Field K] (V : Colour → Type v) [∀ c, AddCommGroup (V c)]
    [∀ c, Module K (V c)] where
  Z : ∀ T : PlanarTangle,
    MultilinearMap K (fun i : Fin T.diagram.n => V (T.discColour i.succ)) (V (T.discColour 0))
  Z_equiv : ∀ T S : PlanarTangle, T.Equiv S →
    ∀ (x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ))
      (y : ∀ i : Fin S.diagram.n, V (S.discColour i.succ)),
    (∀ (i : Fin T.diagram.n) (j : Fin S.diagram.n), (i : ℕ) = j → x i ≍ y j) → Z T x ≍ Z S y
  Z_renumber : ∀ (T S : PlanarTangle) (σ : Fin T.diagram.n ≃ Fin S.diagram.n), T.IsRenumbering S σ →
    ∀ (x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ))
      (y : ∀ i : Fin S.diagram.n, V (S.discColour i.succ)), (∀ i, x i ≍ y (σ i)) → Z T x ≍ Z S y
  Z_comp : ∀ (T S R : PlanarTangle) (i : ℕ), T.IsComposite i S R →
    ∀ (x : ∀ r : Fin R.diagram.n, V (R.discColour r.succ))
      (y : ∀ j : Fin T.diagram.n, V (T.discColour j.succ))
      (w : ∀ j : Fin S.diagram.n, V (S.discColour j.succ)),
    (∀ (j : Fin T.diagram.n) (r : Fin R.diagram.n), (j : ℕ) + 1 ≠ i →
      (r : ℕ) + 1 = (if (j : ℕ) + 1 < i then (j : ℕ) + 1 else j + S.diagram.n) → x r ≍ y j) →
    (∀ (j : Fin S.diagram.n) (r : Fin R.diagram.n), (r : ℕ) + 1 = i + j → x r ≍ w j) →
    (∀ j : Fin T.diagram.n, (j : ℕ) + 1 = i → y j ≍ Z S w) → Z R x ≍ Z T y
  Z_id : ∀ E : PlanarTangle, E.IsIdentity →
    ∀ (x : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)) (i : Fin E.diagram.n), Z E x ≍ x i

namespace PlanarAlgebra

variable {K : Type u} [Field K] {V : Colour → Type v} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)] {W : Colour → Type w} [∀ c, AddCommGroup (W c)] [∀ c, Module K (W c)]

structure Hom (P : PlanarAlgebra K V) (Q : PlanarAlgebra K W) where
  toFun : ∀ c, V c →ₗ[K] W c
  map_Z : ∀ (T : PlanarTangle) (x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)),
    Q.Z T (fun i => toFun _ (x i)) = toFun _ (P.Z T x)

structure Iso (P : PlanarAlgebra K V) (Q : PlanarAlgebra K W) extends Hom P Q where
  bijective : ∀ c, Function.Bijective (toFun c)

def IsSubalgebra (P : PlanarAlgebra K V) (C : ∀ c, Submodule K (V c)) : Prop :=
  ∃ (U : Colour → Type v) (_ : ∀ c, AddCommGroup (U c)) (_ : ∀ c, Module K (U c))
    (Q : PlanarAlgebra K U) (f : Hom Q P), ∀ c, C c = LinearMap.range (f.toFun c)

def SameStructure (P Q : PlanarAlgebra K V) : Prop :=
  ∃ f : Hom P Q, ∀ c, f.toFun c = LinearMap.id

def IsLoopValue (P : PlanarAlgebra K V) (black : Bool) (δ : K) : Prop :=
  ∀ T E : PlanarTangle, T.IsLoops 1 → E.IsLoops 0 → (T.IsOuterBlack ↔ black = false) →
    (E.IsOuterBlack ↔ black = false) → ∀ x y, P.Z T x ≍ δ • P.Z E y

def Colour.ofNat : ℕ → Colour
  | 0 => .zero false
  | k + 1 => .pos k

def subspaceJK (P : PlanarAlgebra K V) (j k : ℕ) : Submodule K (V (Colour.ofNat k)) :=
  if j ≤ k then Submodule.span K {v | ∃ (T : PlanarTangle)
    (x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)),
    T.IsLeftStraight j ∧ T.discColour 0 = Colour.ofNat k ∧ P.Z T x ≍ v}
  else ⊥

end PlanarAlgebra
