/-
Tests for the fermionic twist of dimension 1|1 and its powers.
-/
import Canon.Lemmas.FurtherNotions.FermionTwist.DegreeOne
import Canon.Lemmas.FurtherNotions.FermionTwist.FockPowers
import Canon.Lemmas.Supergeometry.Line.ConstantFermion
import Canon.Lemmas.Supergeometry.Line.ConstantPowers
import Canon.Lemmas.Supergeometry.Line.FermionClosed
import Canon.Lemmas.Supergeometry.Line.FermionGluing
import Canon.Lemmas.Supergeometry.Line.FermionUnique
import Canon.Lemmas.Supergeometry.Line.HarmonicSpinors
import Canon.Lemmas.Supergeometry.Line.LabelProduct
import Canon.Lemmas.Supergeometry.Line.NoClosedSpinors
import Canon.Lemmas.Supergeometry.Line.NoEquivalence
import Canon.Lemmas.Supergeometry.Line.PowerParity
import Canon.Lemmas.Supergeometry.Line.PowerRank
import Canon.Supergeometry.EuclideanLine.Twist.Fermionic

/-!
# Tests of the fermionic twist of dimension `1|1` and its powers
-/

namespace Supermanifold.FermionicTwistTest

open ModuleSheaf TopologicalSpace Set Module LineBordism.Over
open scoped Manifold

universe u

section Fermion

/-- Example.  There is a fermionic twist: the Clifford algebras and the Fock modules over the point
extend to families. -/
theorem exists_fermion : ∃ T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}, Nonempty (Fermion T) :=
  ⟨_, ⟨FurtherNotions.fockFermion⟩⟩

variable {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}}

/-- Non-example.  A constant twist is not fermionic. -/
theorem isEmpty_fermion (hT : FermionicPowers.IsConstant T) : IsEmpty (Fermion T) :=
  hT.isEmpty_fermion

variable (F : Fermion T)

/-- Value.  The algebra of the point with reversed sides is the field of complex numbers, with the
spinor of coefficient one as `i`. -/
theorem exists_equiv_complex :
    ∃ φ : ℂ ≃ₗ[ℝ] (T.obj (refl pointObject.reverse.overPoint)).sections ⊤,
      (∀ z w, φ (z * w) = (T.glue (.reflRight _)).app ⊤ (φ z) (φ w)) ∧
        φ Complex.I =
          F.spinor isPoint_superDomain pointObject.reverse.overPoint (pointSpinor 1) := by
  obtain ⟨φ, ⟨-, hm, hφ⟩, -⟩ := isCliffordAlgebra_complex.existsUnique_linearEquiv
    (F.isCliffordAlgebra isPoint_superDomain (A := pointObject.reverse.overPoint) (.reflRight _)
      rfl)
  refine ⟨φ, hm, (congrArg φ ?_).trans (hφ (pointSpinor 1))⟩
  exact ((congrArg (· • Complex.I) (pointSpinor.symm_apply_apply 1)).trans (one_smul ℝ _)).symm

/-- Value.  In the algebra of the point the spinor of coefficient `r` has the square `r ^ 2`. -/
theorem spinor_mul_spinor (r : ℝ) :
    (T.glue (.reflRight (refl pointObject.overPoint))).app ⊤
      (F.spinor isPoint_superDomain pointObject.overPoint (pointSpinor r))
      (F.spinor isPoint_superDomain pointObject.overPoint (pointSpinor r)) =
        r ^ 2 • T.one pointObject.overPoint :=
  (F.spinor_mul_spinor isPoint_superDomain pointObject.overPoint
    (isGreenForm_pointObject_iff.2 rfl) (pointSpinor r)).trans
      (congrArg (· • T.one pointObject.overPoint) (pointGreenForm_pointSpinor r))

/-- Value.  The vacuum of an identity bordism is the unit. -/
theorem vacuum_refl (A : LineObject.OverPoint (superDomain 0 0 ⊤)) :
    F.vacuum isPoint_superDomain (refl A) 0
      (LineBordism.rank_closedSpinors_refl isPoint_superDomain A.1)
        (.constOfIsEmpty ℝ _ _ 1) = T.one A :=
  F.vacuum_refl isPoint_superDomain A _

/-- Value.  The vacuum of an interval commutes with spinors, up to the sign by which the odd
coordinate changes. -/
theorem spinor_vacuum {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ε : ℤˣ) (a : pointObject.Spinor) :
    let B := (pointInterval hℓ ε).overPoint
    let v := F.vacuum isPoint_superDomain B 0 (rank_closedSpinors_pointInterval hℓ ε)
      (.constOfIsEmpty ℝ _ _ 1)
    let ψ := F.spinor isPoint_superDomain pointObject.overPoint a
    (T.glue (.reflRight B)).app ⊤ ψ v = ((ε : ℤ) : ℝ) • (T.glue (.reflLeft B)).app ⊤ v ψ := by
  have hε : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have ha : (pointInterval hℓ ε).IsBoundaryValue a (((ε : ℤ) : ℝ) • a) :=
    (isBoundaryValue_pointInterval_iff hℓ ε).2 (by rw [smul_smul, hε, one_smul])
  exact (F.glue_spinor_vacuum isPoint_superDomain (pointInterval hℓ ε).overPoint _ _ ha).trans
    ((congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _))

include F in
/-- Value.  A closed manifold over the point gets a line, with the parity of the dimension of its
harmonic spinors, which is finite. -/
theorem isLine {S : Supermanifold.{0}} (hS : S.IsPoint) {A₀ A₁ : LineObject.OverPoint S}
    (B : LineBordism.Over A₀ A₁) (_ : IsEmpty A₀.1.core.space) (_ : IsEmpty A₁.1.core.space) :
    FiniteDimensional ℝ B.closedSpinors ∧ finrank ℝ ((T.obj B).sections ⊤) = 1 ∧
      ∀ x : (T.obj B).sections ⊤, (T.obj B).HasDegree x (finrank ℝ B.closedSpinors) :=
  have : Subsingleton S.space := let ⟨_, _, ⟨_⟩⟩ := hS; inferInstance
  have := B.1.finiteDimensional_closedSpinors hS.2.1
  ⟨this, F.isLine hS B (finrank_eq_rank ℝ _).symm⟩

include F in
/-- Value.  A circle on which the odd coordinate can be chosen globally gets an odd line, one on
which it changes its sign an even line. -/
theorem isLine_spinCircle {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℤˣ) :
    let V := T.obj ((LineFamily.productCoords (p := 0) 0 ⊤).spinCircleBordism hℓ ε).overPoint
    finrank ℝ (V.sections ⊤) = 1 ∧ ∀ x : V.sections ⊤, V.HasDegree x (if ε = 1 then 1 else 0) :=
  F.isLine_spinCircle isPoint_superDomain _ hℓ ε

/-- Value.  A circle is cut into two arcs.  The vacua of the arcs are glued to zero if the odd
coordinate can be chosen globally on the circle, and to a generator if it changes its sign. -/
theorem glue_vacuum_arcs {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℤˣ) :
    let z := LineFamily.GlobalCoords.zeroTime 0 (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))
    let v₁ := F.vacuum isPoint_superDomain (z.firstArc hℓ ε).overPoint 0
      (z.rank_firstArc hℓ ε isPoint_superDomain) (.constOfIsEmpty ℝ _ _ 1)
    let v₂ := F.vacuum isPoint_superDomain (z.secondArc hℓ ε).overPoint 0
      (z.rank_secondArc hℓ ε isPoint_superDomain) (.constOfIsEmpty ℝ _ _ 1)
    (T.glue (z.gluing hℓ ε)).app ⊤ v₂ v₁ = 0 ↔ ε = 1 := by
  intro z v₁ v₂
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact iff_of_true (z.glue_vacuum_eq_zero hℓ F isPoint_superDomain) rfl
  · exact iff_of_false (z.glue_vacuum_ne_zero hℓ F isPoint_superDomain) (by decide)

/-- Value.  If the odd coordinate can be chosen globally on the circle, a generator arises from the
vacua of the arcs when a suitable spinor is inserted where they meet. -/
theorem exists_glue_spinor_arcs {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let z := LineFamily.GlobalCoords.zeroTime 0 (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))
    let v₁ := F.vacuum isPoint_superDomain (z.firstArc hℓ 1).overPoint 0
      (z.rank_firstArc hℓ 1 isPoint_superDomain) (.constOfIsEmpty ℝ _ _ 1)
    let v₂ := F.vacuum isPoint_superDomain (z.secondArc hℓ 1).overPoint 0
      (z.rank_secondArc hℓ 1 isPoint_superDomain) (.constOfIsEmpty ℝ _ _ 1)
    ∃ b : (z.cutCircle hℓ 1).Spinor, (T.glue (z.gluing hℓ 1)).app ⊤ v₂
      ((T.glue (.reflRight _)).app ⊤
        (F.spinor isPoint_superDomain (z.cutCircle hℓ 1).overPoint b) v₁) ≠ 0 :=
  LineFamily.GlobalCoords.ZeroTime.exists_glue_spinor_ne_zero _ hℓ F isPoint_superDomain

variable {T' : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} {S : Supermanifold.{0}}

/-- The isomorphisms `φ` between the values of two twists over `S` preserve the actions of the
algebras on the bimodules. -/
def PreservesActions (φ : ∀ (A₀ A₁ : LineObject.OverPoint S) (B : LineBordism.Over A₀ A₁),
    (T.obj B).sections ⊤ ≃ₗ[ℝ] (T'.obj B).sections ⊤) : Prop :=
  ∀ A₀ A₁ (B : LineBordism.Over A₀ A₁),
    (∀ a x, φ A₀ A₁ B ((T.glue (.reflRight B)).app ⊤ a x) =
      (T'.glue (.reflRight B)).app ⊤ (φ A₁ A₁ (refl A₁) a) (φ A₀ A₁ B x)) ∧
    ∀ x a, φ A₀ A₁ B ((T.glue (.reflLeft B)).app ⊤ x a) =
      (T'.glue (.reflLeft B)).app ⊤ (φ A₀ A₁ B x) (φ A₀ A₀ (refl A₀) a)

/-- Property.  Over the point the fermionic twist is unique: there is exactly one family of
isomorphisms between the values of two such twists that preserves spinors, vacua and the actions of
the algebras. -/
theorem existsUnique_linearEquiv (F' : Fermion T') (hS : S.IsPoint) :
    ∃! φ : ∀ (A₀ A₁ : LineObject.OverPoint S) (B : LineBordism.Over A₀ A₁),
        (T.obj B).sections ⊤ ≃ₗ[ℝ] (T'.obj B).sections ⊤,
      (∀ A a, φ A A (refl A) (F.spinor hS A a) = F'.spinor hS A a) ∧
        (∀ A₀ A₁ (B : LineBordism.Over A₀ A₁) k hk d,
          φ A₀ A₁ B (F.vacuum hS B k hk d) = F'.vacuum hS B k hk d) ∧ PreservesActions φ :=
  F.existsUnique_linearEquiv F' hS

end Fermion

section Powers

open FermionicPowers

/-- Example.  The fermionic twist has powers of all degrees. -/
theorem nonempty_fermionicPowers : Nonempty FermionicPowers.{0} :=
  FurtherNotions.nonempty_fermionicPowers

/-- In every degree the empty object gets the functions on the parameter space, so over the point
the field of real numbers. -/
theorem bijective_smul_one (P : FermionicPowers.{u}) (n : ℤ) {S : Supermanifold.{u}}
    (A : LineObject.OverPoint S) (hA : IsEmpty A.1.core.space) :
    Function.Bijective fun a : S.functions ⊤ => a • (P.twist n).one A := by
  let := S.functionsTopology ⊤
  have h := (P.twist n).isFreeOn_one A hA ⊤
  rw [((P.twist n).obj _).restrict_refl] at h
  exact h.bijective

/-- So a field theory of degree `n` has a partition function: a closed manifold gets a linear form
on its value under the twist. -/
theorem existsUnique_partitionFunction (P : FermionicPowers.{u}) (n : ℤ)
    (Φ : LineFieldTheory (P.twist n) 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) {S : Supermanifold.{u}}
    {A : LineObject.OverPoint S} (hA : IsEmpty A.1.core.space) (B : LineBordism.Over A A) :
    ∃! Z : ((P.twist n).obj B).sections ⊤ →ₗ[S.functions ⊤] S.functions ⊤,
      ∀ x, (Φ.act B).app ⊤ x (Φ.unit A hA) = Z x • Φ.unit A hA := by
  let := S.functionsTopology ⊤
  have e := (Φ.isFreeOn_unit A hA).real ⊤
  rw [(Φ.obj _).restrict_refl] at e
  let φ := LinearEquiv.ofBijective (LinearMap.toSpanSingleton (S.functions ⊤) _ (Φ.unit A hA))
    e.bijective
  let ψ : ((P.twist n).obj B).sections ⊤ →ₗ[S.functions ⊤] (Φ.obj A).sections ⊤ :=
    { toFun x := (Φ.act B).app ⊤ x (Φ.unit A hA)
      map_add' x y := LinearMap.map_add₂ _ x y _
      map_smul' a x := (Φ.act B).app_smul_left ⊤ a x _ }
  refine ⟨φ.symm.toLinearMap ∘ₗ ψ, fun x => (φ.apply_symm_apply (ψ x)).symm, fun Z h => ?_⟩
  ext x
  exact e.injective ((h x).symm.trans (φ.apply_symm_apply (ψ x)).symm)

/-- The twist of degree zero is constant, the fermionic one of degree minus one is not. -/
theorem isConstant_twist (P : FermionicPowers.{0}) :
    IsConstant (P.twist 0) ∧ ¬ IsConstant (P.twist (-1)) :=
  ⟨P.isPower 0, fun h => h.isEmpty_fermion.elim P.isFermionic.some⟩

/-- The twist of degree one is dual to the fermionic one and not fermionic itself: its Clifford
algebras have the other sign. -/
theorem isEmpty_fermion_one (P : FermionicPowers.{0}) : IsEmpty (Fermion (P.twist 1)) :=
  FurtherNotions.isEmpty_fermion_one P

/-- Nor are the twists of even degree. -/
theorem odd_of_fermion (P : FermionicPowers.{0}) {n : ℤ} (F : Fermion (P.twist n)) : Odd n :=
  FurtherNotions.odd_of_fermion P F

/-- The twist of the empty part of the one-point manifold, which is zero on nonempty objects and
bordisms, is not constant. -/
theorem not_isConstant_partTwist :
    ¬ IsConstant (partTwist 𝓘(ℝ, PUnit.{1}) (⊥ : Clopens PUnit.{1})) :=
  fun h => zero_ne_one (finrank_partTwist.symm.trans h.hasRank.finrank_eq)

/-- The twists of degree one and minus one give dual lines to families of circles. -/
theorem exists_isTensor (P : FermionicPowers.{u}) {S : Supermanifold.{u}}
    {A₀ A₁ : LineObject.OverPoint S} (B : LineBordism.Over A₀ A₁) (h₀ : IsEmpty A₀.1.core.space)
    (h₁ : IsEmpty A₁.1.core.space) :
    ∃ b : Bilinear ((P.twist 1).obj B) ((P.twist (-1)).obj B) (functionsSheaf S), b.IsTensor :=
  P.exists_isTensor B h₀ h₁

/-- In degree `n` a circle on which the odd coordinate can be chosen globally gets a family with the
parity of `n`. -/
theorem hasDegree_spinCircle (P : FermionicPowers.{0}) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℤ) :
    let V := (P.twist n).obj
      ((LineFamily.productCoords (p := 0) 0 ⊤).spinCircleBordism hℓ 1).overPoint
    ∀ x : V.sections ⊤, V.HasDegree x n.natAbs :=
  P.isHomogeneous_spinCircle isPoint_superDomain _ hℓ n ⊤

/-- So field theories of odd degree are zero on this circle. -/
theorem act_spinCircle (P : FermionicPowers.{0}) {n : ℤ} (hn : Odd n)
    (Φ : LineFieldTheory (P.twist n) 𝓘(ℝ, PUnit.{1}) PUnit.{1}) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (Φ.act ((LineFamily.productCoords (p := 0) 0 ⊤).spinCircleBordism hℓ 1).overPoint).app ⊤ = 0 :=
  P.act_spinCircle isPoint_superDomain _ hℓ hn Φ ⊤

/-- Every twist is its own first power. -/
theorem isPower_one (T : LineTwist.{u} 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) : IsPower T 1 T :=
  ⟨_, isConstant_constantTwist, isProduct_constantTwist T⟩

/-- The powers of the constant twist are constant. -/
theorem isPower_constant (n : ℕ) :
    IsPower (constantTwist.{u} 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) n (constantTwist _ _) :=
  isPower_constantTwist n

/-- The second power of the twist of a set of labels is the twist of the pairs of labels. -/
theorem isPower_labelTwist (F : Type) [Finite F] :
    IsPower (labelTwist F 𝓘(ℝ, PUnit.{1}) PUnit.{1}) 2 (labelTwist (F × F) _ _) :=
  ⟨_, isPower_one _, isProduct_labelTwist⟩

/-- If the algebra that a twist gives to a point has `m` generators, then that of its power with the
exponent `n` has the dimension `m ^ n`. -/
theorem finrank_isPower {T P : LineTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1}} {m n : ℕ}
    (hT : T.HasRank m) (h : IsPower T n P) :
    finrank ℝ ((P.obj (refl pointObject.overPoint)).sections ⊤) = m ^ n :=
  (hT.isPower h).finrank_eq

/-- The identity of the constant twist is an equivalence. -/
theorem isEquivalence_constantTheory :
    IsEquivalence (constantTheory (.const PUnit.unit.{u + 1})) :=
  fun {S} _ _ _ U =>
    ⟨fun x y h => (mul_one (M := S.functions U) x).symm.trans
      ((LinearMap.congr_fun h (1 : S.functions U)).trans (mul_one (M := S.functions U) y)),
      fun b v => ⟨b.app U v (1 : S.functions U), (b.app_eq_mul v).symm⟩⟩

/-- The theory that evaluates functions on labellings at one of several labels is no equivalence:
its action is not injective. -/
theorem not_isEquivalence_labelTheory {F : Type} [Finite F] [Nontrivial F] (i : F) :
    ¬ IsEquivalence (labelTheory i (.const PUnit.unit.{1})) :=
  Supermanifold.not_isEquivalence_labelTheory i

/-- The theory of the empty part of the one-point manifold is no equivalence: its action on a circle
does not give all functions. -/
theorem not_isEquivalence_partTheory :
    ¬ IsEquivalence (partTheory ⊥ (.const PUnit.unit.{1})) :=
  Supermanifold.not_isEquivalence_partTheory

end Powers

end Supermanifold.FermionicTwistTest
