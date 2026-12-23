import Canon.Topology.Knot.Khovanov.ArcAlgebra.Basic
import Canon.Topology.Knot.Khovanov.Cobordism.ExtendedTQFT
import Canon.Topology.Knot.Khovanov.Functor.Quantum
import Canon.Topology.Knot.Khovanov.ArcAlgebra.Module
import Canon.Topology.Knot.Khovanov.BarNatan.Bracket
import Canon.Topology.Knot.Khovanov.TraceGroup
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Covering.Basic
import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Monoidal.Internal.Module

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] {m n : ℕ}

namespace CobordismBimodule

variable {R A}

open scoped Classical in
/-- `F_A` of a surface from circles `ι₁ ⊔ ι₂` to circles `κ` with components `Γ`, `s γ` saddles
and a base output circle `base γ` on each: merge onto the base circles, multiply by `m(Δ 1)` per
genus `(2 + s - #circles)/2`, comultiply onto the other output circles.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
def surfaceMap (Δ : A →ₗ[R] A ⊗[R] A) {ι₁ ι₂ κ Γ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ] (in₁ : ι₁ → Γ) (in₂ : ι₂ → Γ) (out : κ → Γ) (base : Γ → κ) (s : Γ → ℕ) :
    (⨂[R] _ : ι₁, A) →ₗ[R] (⨂[R] _ : ι₂, A) →ₗ[R] ⨂[R] _ : κ, A :=
  ((LinearMap.mul R _).compl₁₂ (ArcAlgebra.mergeAlong R A (base ∘ in₁))
      (ArcAlgebra.mergeAlong R A (base ∘ in₂))).compr₂
    (LinearMap.mulRight R (∏ o, if base (out o) = o then
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) o
        (LinearMap.mul' R A (Δ 1) ^ ((2 + s (out o) - (Nat.card {i // in₁ i = out o} +
          Nat.card {i // in₂ i = out o} + Nat.card {k // out k = out o})) / 2))
      else Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (base (out o)))
        (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) o) (Δ 1)))

end CobordismBimodule

namespace StdCobordism

variable (n) in
/-- `Cobₙ` in normal form: the `(n, 0)`-cobordisms without closed circles, i.e. the bijections
`OneCobordism.cap` from the minus points of `n` to its plus points (`n!` of them).
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
abbrev BasicFromZero : Type := {b : StdCobordism n 0 // b.circles = 0}

/-- The points `i`, `j` of `n` are the two ends of an arc of the `(n, 0)`-cobordism `b`: the arc
starting at the minus point `i` ends at the plus point `j`.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
def Joins (b : StdCobordism n 0) (i j : Fin (2 * n)) : Prop :=
  ∃ y : {y : Fin (2 * n) // (OrientedZeroManifold.std n).isPlus y = false},
    y.1 = i ∧ (OneCobordism.cap b y).1 = j

end StdCobordism

namespace CobordismAlgebra

variable {R A}

/-- The circles of `W(b)a` for `a, b ∈ Cobₙ`: the points of `n` joined by an arc of `a` or `b`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def circles (b a : StdCobordism.BasicFromZero n) : Setoid (Fin (2 * n)) :=
  Relation.EqvGen.setoid fun i j => a.1.Joins i j ∨ b.1.Joins i j

variable (R A) in
/-- The summand `_b(Aₙ)_a = F_A(W(b)a) = A^{⊗k}`, one factor per circle of `W(b)a`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
abbrev Summand (b a : StdCobordism.BasicFromZero n) :=
  ⨂[R] _ : Quotient (circles b a), A

end CobordismAlgebra

variable (n) in
/-- The algebra `Aₙ = ⊕_{a,b ∈ Cobₙ} _b(Aₙ)_a` of §6.4, as an `R`-module; its product is
`CobordismAlgebra.mul`, its unit `CobordismAlgebra.one`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
abbrev CobordismAlgebra :=
  ⨁ p : StdCobordism.BasicFromZero n × StdCobordism.BasicFromZero n,
    CobordismAlgebra.Summand R A p.1 p.2

namespace CobordismAlgebra

open scoped Classical in
/-- The inclusion of the summand `_b(Aₙ)_a` into `Aₙ`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def single (b a : StdCobordism.BasicFromZero n) : Summand R A b a →ₗ[R] CobordismAlgebra R A n :=
  DirectSum.lof R _ (fun p : StdCobordism.BasicFromZero n × StdCobordism.BasicFromZero n =>
    Summand R A p.1 p.2) (b, a)

variable {R A}

/-- The components of the surface `Id_{W(c)} S(b) Id_a`: points of `n` joined by an arc of `a`,
`b` or `c`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def components (c b a : StdCobordism.BasicFromZero n) : Setoid (Fin (2 * n)) :=
  Relation.EqvGen.setoid fun i j => a.1.Joins i j ∨ b.1.Joins i j ∨ c.1.Joins i j

open scoped Classical in
/-- The product `_c(Aₙ)_b ⊗ _{b'}(Aₙ)_a → _c(Aₙ)_a` (used at `b' = b`),
`F_A(Id_{W(c)} S(b) Id_a)`: a component with `v` points has `v/2` saddles.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def mulSummand (Δ : A →ₗ[R] A ⊗[R] A) (c b b' a : StdCobordism.BasicFromZero n) :
    Summand R A c b →ₗ[R] Summand R A b' a →ₗ[R] Summand R A c a :=
  CobordismBimodule.surfaceMap Δ (fun q => Quotient.mk (components c b a) q.out)
    (fun q => Quotient.mk (components c b a) q.out)
    (fun q => Quotient.mk (components c b a) q.out) (fun K => Quotient.mk (circles c a) K.out)
    (fun K => Nat.card {i // Quotient.mk (components c b a) i = K} / 2)

open scoped Classical in
/-- The multiplication of `Aₙ`: `x y = mulSummand x y ∈ _c(Aₙ)_a` for `x ∈ _c(Aₙ)_b`,
`y ∈ _b(Aₙ)_a`, and `x y = 0` for `y ∈ _{b'}(Aₙ)_a` with `b' ≠ b`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def mul (Δ : A →ₗ[R] A ⊗[R] A) :
    CobordismAlgebra R A n →ₗ[R] CobordismAlgebra R A n →ₗ[R] CobordismAlgebra R A n :=
  DirectSum.toModule R _ _ fun p => LinearMap.flip <| DirectSum.toModule R _ _ fun q =>
    if q.1 = p.2 then ((mulSummand Δ p.1 p.2 q.1 q.2).compr₂ (single R A p.1 q.2)).flip else 0

variable (R A n) in
/-- The unit `1 = Σ_a 1_a` of `Aₙ`, `1_a = 1 ⊗ ⋯ ⊗ 1 ∈ _a(Aₙ)_a`.
See more: Khovanov, A functor-valued invariant of tangles, Equation (35).
Catalogue: qt-con-algebra-a-n-associated-to-a-commutative-frobenius-algebra. -/
def one : CobordismAlgebra R A n := ∑ᶠ a : StdCobordism.BasicFromZero n, single R A a a 1

end CobordismAlgebra

/-- The circles of `W(t)ab` (for `t = t'`, `b = b'`): points of `Fin 2m ⊔ Fin 2n` (top, bottom)
joined by an arc of `t` or `t'`, of `b` or `b'`, or of `a` (from its tail to its head); for
`t ≠ t'` the components of the surface `Id S(t) Id` on it.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
def StdCobordism.closureSetoid (t t' : StdCobordism.BasicFromZero m) (a : StdCobordism m n)
    (b b' : StdCobordism.BasicFromZero n) : Setoid (Fin (2 * m) ⊕ Fin (2 * n)) :=
  Relation.EqvGen.setoid fun x y =>
    (∃ i j, x = .inl i ∧ y = .inl j ∧ (t.1.Joins i j ∨ t'.1.Joins i j)) ∨
    (∃ i j, x = .inr i ∧ y = .inr j ∧ (b.1.Joins i j ∨ b'.1.Joins i j)) ∨
    ∃ s, x = Sum.elim (fun p => .inr p.1) (fun q => .inl q.1) s ∧
      y = Sum.elim (fun p => .inr p.1) (fun q => .inl q.1) (a.arc s)

/-- The summand `_cF_A(a)_b = F_A(W(c)ab) = A^{⊗k}`, one factor per circle of `W(c)ab`.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
abbrev CobordismBimodule.Summand (a : StdCobordism m n) (c : StdCobordism.BasicFromZero m)
    (b : StdCobordism.BasicFromZero n) :=
  ⨂[R] _ : Quotient (StdCobordism.closureSetoid c c a b b) ⊕ Fin a.circles, A

/-- The `(Aₘ, Aₙ)`-bimodule `F_A(a) = ⊕_{c ∈ Cobᵐ, b ∈ Cobₙ} _cF_A(a)_b` of `a ∈ Ĉobᵐₙ`, as an
`R`-module; its actions are `CobordismBimodule.actLeft`, `CobordismBimodule.actRight`.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
abbrev CobordismBimodule (a : StdCobordism m n) :=
  ⨁ p : StdCobordism.BasicFromZero m × StdCobordism.BasicFromZero n,
    CobordismBimodule.Summand R A a p.1 p.2

namespace CobordismBimodule

variable {R A}

open scoped Classical in
/-- `_d(Aₘ)_c ⊗ _{c'}F_A(a)_b → _dF_A(a)_b` (used at `c' = c`): `F_A(Id_{W(d)} S(c) Id_{ab})`.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
def leftSummand (Δ : A →ₗ[R] A ⊗[R] A) (a : StdCobordism m n)
    (d c c' : StdCobordism.BasicFromZero m) (b : StdCobordism.BasicFromZero n) :
    CobordismAlgebra.Summand R A d c →ₗ[R] Summand R A a c' b →ₗ[R] Summand R A a d b :=
  surfaceMap Δ (fun q => .inl (Quotient.mk (StdCobordism.closureSetoid d c a b b) (.inl q.out)))
    (Sum.map (fun q => Quotient.mk (StdCobordism.closureSetoid d c a b b) q.out) id)
    (Sum.map (fun q => Quotient.mk (StdCobordism.closureSetoid d c a b b) q.out) id)
    (Sum.map (fun K => Quotient.mk (StdCobordism.closureSetoid d d a b b) K.out) id)
    (Sum.elim (fun K => Nat.card {i // Quotient.mk _ (Sum.inl i) = K} / 2) fun _ => 0)

open scoped Classical in
/-- `_dF_A(a)_c ⊗ _{c'}(Aₙ)_b → _dF_A(a)_b` (used at `c' = c`): `F_A(Id_{W(d)a} S(c) Id_b)`.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
def rightSummand (Δ : A →ₗ[R] A ⊗[R] A) (a : StdCobordism m n)
    (d : StdCobordism.BasicFromZero m) (c c' b : StdCobordism.BasicFromZero n) :
    Summand R A a d c →ₗ[R] CobordismAlgebra.Summand R A c' b →ₗ[R] Summand R A a d b :=
  surfaceMap Δ (Sum.map (fun q => Quotient.mk (StdCobordism.closureSetoid d d a c b) q.out) id)
    (fun q => .inl (Quotient.mk (StdCobordism.closureSetoid d d a c b) (.inr q.out)))
    (Sum.map (fun q => Quotient.mk (StdCobordism.closureSetoid d d a c b) q.out) id)
    (Sum.map (fun K => Quotient.mk (StdCobordism.closureSetoid d d a b b) K.out) id)
    (Sum.elim (fun K => Nat.card {i // Quotient.mk _ (Sum.inr i) = K} / 2) fun _ => 0)

open scoped Classical in
/-- The left action of `Aₘ` on `F_A(a)`; non-composable products vanish.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
def actLeft (Δ : A →ₗ[R] A ⊗[R] A) (a : StdCobordism m n) :
    CobordismAlgebra R A m →ₗ[R] CobordismBimodule R A a →ₗ[R] CobordismBimodule R A a :=
  DirectSum.toModule R _ _ fun p => LinearMap.flip <| DirectSum.toModule R _ _ fun q =>
    if q.1 = p.2 then ((leftSummand Δ a p.1 p.2 q.1 q.2).compr₂ (DirectSum.lof R _
      (fun r : StdCobordism.BasicFromZero m × StdCobordism.BasicFromZero n =>
        Summand R A a r.1 r.2) (p.1, q.2))).flip
    else 0

open scoped Classical in
/-- The right action of `Aₙ` on `F_A(a)`; non-composable products vanish.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-con-bimodule-f-a-a-associated-to-a-cobordism. -/
def actRight (Δ : A →ₗ[R] A ⊗[R] A) (a : StdCobordism m n) :
    CobordismBimodule R A a →ₗ[R] CobordismAlgebra R A n →ₗ[R] CobordismBimodule R A a :=
  DirectSum.toModule R _ _ fun p => LinearMap.flip <| DirectSum.toModule R _ _ fun q =>
    if q.1 = p.2 then ((rightSummand Δ a p.1 p.2 q.1 q.2).compr₂ (DirectSum.lof R _
      (fun r : StdCobordism.BasicFromZero m × StdCobordism.BasicFromZero n =>
        Summand R A a r.1 r.2) (p.1, q.2))).flip
    else 0

end CobordismBimodule

namespace CobordismAlgebra

variable {R A}

/-- See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
structure IsAlgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop where
  mul_assoc : ∀ n (x y z : CobordismAlgebra R A n), mul Δ (mul Δ x y) z = mul Δ x (mul Δ y z)
  one_mul : ∀ n (x : CobordismAlgebra R A n), mul Δ (one R A n) x = x
  mul_one : ∀ n (x : CobordismAlgebra R A n), mul Δ x (one R A n) = x

/-- `Aₙ` as a monoid object of `ModuleCat R`: product `x ⊗ y ↦ mul Δ x y`, unit `r ↦ r • one`.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
def toMon {Δ : A →ₗ[R] A ⊗[R] A} (h : IsAlgebra Δ) (n : ℕ) : Mon (ModuleCat.{u} R) where
  X := ModuleCat.of R (CobordismAlgebra R A n)
  mon :=
    { one := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (one R A n))
      mul := ModuleCat.ofHom (TensorProduct.lift (mul Δ))
      one_mul := ModuleCat.MonoidalCategory.tensor_ext fun r x => by
        change mul Δ (r • one R A n) x = r • x
        rw [LinearMap.map_smul₂, h.one_mul]
      mul_one := ModuleCat.MonoidalCategory.tensor_ext fun x r => by
        change mul Δ x (r • one R A n) = r • x
        rw [map_smul, h.mul_one]
      mul_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z => h.mul_assoc n x y z }

end CobordismAlgebra

namespace Bimod

open scoped ModuleCat.MonModuleEquivalenceAlgebra

variable {R} {X Y : Mon (ModuleCat.{u} R)}

/-- The left `X`-module structure of a bimodule `M`: `x • v = actLeft (x ⊗ v)`.
See more: Khovanov, A functor-valued invariant of tangles, Definition 1.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
abbrev leftModule (M : Bimod X Y) : Module X.X M.X where
  smul x v := M.actLeft.hom (x ⊗ₜ v)
  one_smul v :=
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.one_actLeft) ((1 : R) ⊗ₜ v)).trans
      (one_smul R v)
  mul_smul x y v := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.left_assoc) (x ⊗ₜ y ⊗ₜ v)
  smul_zero x := show M.actLeft.hom _ = 0 by rw [TensorProduct.tmul_zero, map_zero]
  smul_add x v w := by show M.actLeft.hom _ = _; rw [TensorProduct.tmul_add, map_add]; rfl
  add_smul x y v := by show M.actLeft.hom _ = _; rw [TensorProduct.add_tmul, map_add]; rfl
  zero_smul v := show M.actLeft.hom _ = 0 by rw [TensorProduct.zero_tmul, map_zero]

/-- The right `Y`-module structure of a bimodule `M` (a left `Yᵐᵒᵖ`-module):
`v • y = actRight (v ⊗ y)`.
See more: Khovanov, A functor-valued invariant of tangles, Definition 1.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
abbrev rightModule (M : Bimod X Y) : Module Y.Xᵐᵒᵖ M.X where
  smul y v := M.actRight.hom (v ⊗ₜ y.unop)
  one_smul v :=
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.actRight_one) (v ⊗ₜ (1 : R))).trans
      (one_smul R v)
  mul_smul y y' v :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.right_assoc) (v ⊗ₜ (y'.unop ⊗ₜ y.unop))
  smul_zero y := show M.actRight.hom _ = 0 by rw [TensorProduct.zero_tmul, map_zero]
  smul_add y v w := by show M.actRight.hom _ = _; rw [TensorProduct.add_tmul, map_add]; rfl
  add_smul y y' v := by
    show M.actRight.hom _ = _; rw [MulOpposite.unop_add, TensorProduct.tmul_add, map_add]; rfl
  zero_smul v := by show M.actRight.hom _ = 0; rw [MulOpposite.unop_zero, TensorProduct.tmul_zero,
    map_zero]

/-- A bimodule object `M` of `ModuleCat R` is sweet: `IsSweetBimodule` for its two module
structures.
See more: Khovanov, A functor-valued invariant of tangles, Definition 1.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
def IsSweet (M : Bimod X Y) : Prop :=
  letI := M.leftModule
  letI := M.rightModule
  letI : SMulCommClass X.X Y.Xᵐᵒᵖ M.X := ⟨fun x y v =>
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.middle_assoc) (x ⊗ₜ v ⊗ₜ y.unop)).symm⟩
  IsSweetBimodule X.X Y.X M.X

end Bimod

namespace CobordismAlgebra

open Bicategory

open scoped ModuleCat.MonModuleEquivalenceAlgebra

attribute [local instance] Bimod.monBicategory

variable {R A} {Δ : A →ₗ[R] A ⊗[R] A}

/-- Sweet 1-cells are closed under composition: `M ⊗_{Aₘ} N` is sweet when `M` and `N` are. This
is the general fact about sweet bimodules remarked after Definition 1 in §2.6 (if `N` is a summand
of `Aₘᵏ` on the left, then `M ⊗_{Aₘ} N` is a summand of `Mᵏ`, and symmetrically on the right); it
is taken as a hypothesis because Mathlib's `Bimod` tensor product is a coequalizer in
`ModuleCat R` with no comparison to a tensor product over the ring `Aₘ`.
See more: Khovanov, A functor-valued invariant of tangles, §2.6, after Definition 1.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
structure SweetClosed (h : IsAlgebra Δ) : Prop where
  comp_mem : ∀ {k l j : InducedBicategory (Mon (ModuleCat.{u} R)) (toMon h)} (f : k ⟶ l)
    (g : l ⟶ j), f.hom.IsSweet → g.hom.IsSweet → (f ≫ g).hom.IsSweet

/-- The sweet 1-cells of `Bimod.monBicategory` between the `Aₙ`; the identity 1-cell, the regular
bimodule `Aₙ`, is sweet (free of rank one on each side).
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
def sweetClass {h : IsAlgebra Δ} (hs : SweetClosed h) :
    OneCellPredicate (InducedBicategory (Mon (ModuleCat.{u} R)) (toMon h)) where
  mem f := f.hom.IsSweet
  id_mem k := by
    let X := toMon h k
    show (Bimod.regular X).IsSweet
    unfold Bimod.IsSweet
    let _ := (Bimod.regular X).leftModule
    let _ := (Bimod.regular X).rightModule
    let eL : X.X ≃ₗ[X.X] (Bimod.regular X).X :=
      { toFun := fun v => v, invFun := fun v => v, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let eR : X.Xᵐᵒᵖ ≃ₗ[X.Xᵐᵒᵖ] (Bimod.regular X).X :=
      { toFun := fun v => v.unop, invFun := fun v => MulOpposite.op v,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl,
        right_inv := fun _ => rfl }
    apply (config := { synthAssignedInstances := false }) IsSweetBimodule.mk
    exacts [Module.Finite.equiv eL, Module.Projective.of_equiv eL, Module.Finite.equiv eR,
      Module.Projective.of_equiv eR]
  comp_mem hf hg := hs.comp_mem _ _ hf hg

/-- The 2-category `B_A` of sweet `A`-bimodules: objects `n ≥ 0`, 1-morphisms `n → m` the sweet
`(Aₘ, Aₙ)`-bimodules, 2-morphisms the bimodule maps, composition the tensor product over `Aₘ`.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
abbrev SweetBimoduleBicategory {h : IsAlgebra Δ} (hs : SweetClosed h) : Type :=
  (PredicateSubbicategory (sweetClass hs))ᵒᵖ

/-- The bicategory structure of `B_A`, from `Bimod.monBicategory`.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered.
Catalogue: qt-def-the-2-category-b-a-of-sweet-a-bimodules. -/
noncomputable instance {h : IsAlgebra Δ} (hs : SweetClosed h) :
    Bicategory (SweetBimoduleBicategory hs) :=
  inferInstance

end CobordismAlgebra
