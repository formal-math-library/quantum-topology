/-
Tests of the Clifford twist of dimension 1|1.
-/
import Canon.Lemmas.Supergeometry.Line.FermionPointValue
import Canon.Lemmas.Supergeometry.Line.FermionProduct
import Canon.Lemmas.Supergeometry.Line.FermionTransport
import Canon.Lemmas.Supergeometry.Line.InsertionClosed
import Canon.Supergeometry.EuclideanLine.Twist.Clifford
import Canon.Supergeometry.EuclideanLine.Twist.FreeFermions.Sanity
import Canon.Lemmas.Supergeometry.Line.FermionConstant
import Canon.Lemmas.Supergeometry.Line.FermionDuality
import Canon.Lemmas.Supergeometry.Line.FermionFockModule
import Canon.Lemmas.Supergeometry.Line.FermionCongr

/-!
# Tests of the Clifford twist of dimension `1|1`

The Clifford twist of degree `n` is determined by its free fermions up to exactly one isomorphism,
so that its choice has no effect.  It is constant only in degree zero.  The twists of degrees of one
sign multiply, and the lines that the twists of opposite degrees give a closed bordism are dual.  In
degree `n` the algebra of the point zero of the line has `|n|` generators.  In degree `-1` the
algebra of an object over a point is the Clifford algebra of its spinors, and the line of a closed
bordism is the dual of the top exterior power of its harmonic spinors.
-/

noncomputable section

namespace Supermanifold.CliffordTwistSanity

open TopologicalSpace LineBordism LineBordism.Over ModuleSheaf
open scoped Manifold ContDiff

/-- The Clifford twist has free fermions. -/
theorem nonempty_freeFermions (n : ℤ) : Nonempty (FreeFermions n (cliffordTwist n)) :=
  Classical.choose_spec Supermanifold.exists_fermionicPowers n

/-- A twist has free fermions of degree `n` if and only if it is isomorphic to the Clifford twist of
this degree. -/
theorem nonempty_iso_iff (n : ℤ) (T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}) :
    Nonempty ((cliffordTwist n).Iso T) ↔ Nonempty (FreeFermions n T) :=
  let ⟨F⟩ := nonempty_freeFermions n
  ⟨fun ⟨θ⟩ => ⟨F.congr θ⟩, fun ⟨F'⟩ => ⟨F.twistIso F'⟩⟩

/-- **Agreement with the source.**  The twists of all degrees are the powers that the source
describes: that of degree `-1` has its Clifford algebras, Fock modules and lines, that of degree `1`
is dual to it, and the others are their tensor powers. -/
theorem exists_fermionicPowers : ∃ P : FermionicPowers.{0}, P.twist = cliffordTwist :=
  ⟨Classical.choose Supermanifold.exists_fermionicPowers, rfl⟩

/-- In degree `-1` it takes objects to the Clifford algebras of their spinors and bordisms to their
Fock modules, compatibly with maps, disjoint unions and gluing. -/
theorem nonempty_fermion : Nonempty (Fermion (cliffordTwist (-1))) :=
  (Classical.choose Supermanifold.exists_fermionicPowers).isFermionic

/-- The twists of other degrees are tensor powers of those of degrees `1` and `-1`. -/
theorem isPower (n : ℕ) : FermionicPowers.IsPower (cliffordTwist 1) n (cliffordTwist n) ∧
    FermionicPowers.IsPower (cliffordTwist (-1)) n (cliffordTwist (-n)) :=
  ⟨(Classical.choose Supermanifold.exists_fermionicPowers).isPower n,
    (Classical.choose Supermanifold.exists_fermionicPowers).isPower_neg n⟩

/-- The product of the twists of degrees `1` and `-1` is equivalent to the constant twist. -/
theorem exists_isEquivalence :
    ∃ P, FermionicPowers.IsProduct (cliffordTwist 1) (cliffordTwist (-1)) P ∧
      ∃ Φ : LineFieldTheory P 𝓘(ℝ, PUnit.{1}) PUnit.{1}, FermionicPowers.IsEquivalence Φ :=
  (Classical.choose Supermanifold.exists_fermionicPowers).exists_isEquivalence

/-- Exactly one isomorphism between the Clifford twist and another twist with free fermions sends
insertions to insertions. -/
theorem existsUnique_iso {n : ℤ} {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}}
    (F : FreeFermions n (cliffordTwist n)) (F' : FreeFermions n T) :
    ∃! θ : (cliffordTwist n).Iso T, ∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S}
      (B : LineBordism.Over A₀ A₁) (U : Opens S.space) L,
        (θ.hom B).app U (F.insert B L) = F'.insert B L :=
  F.existsUnique_twistIso F'

/-- The Clifford twist is constant only in degree zero. -/
theorem nonempty_iso_constantTwist_iff (n : ℤ) :
    Nonempty ((cliffordTwist n).Iso (constantTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1})) ↔ n = 0 := by
  rw [nonempty_iso_iff]
  refine ⟨fun ⟨F⟩ => by_contra fun h => (isEmpty_freeFermions_constantTwist h).false F, ?_⟩
  rintro rfl
  exact ⟨freeFermionsZero⟩

/-- The tensor product of the Clifford twists of two degrees of one sign is that of their sum. -/
theorem nonempty_product (a b : ℤ) (h : 0 ≤ a * b) :
    Nonempty (LineTwist.Product (cliffordTwist a) (cliffordTwist b) (cliffordTwist (a + b))) :=
  let ⟨F⟩ := nonempty_freeFermions a
  let ⟨F'⟩ := nonempty_freeFermions b
  let ⟨G⟩ := nonempty_freeFermions (a + b)
  ⟨F.product h F' G⟩

/-- The twist of degree `n` gives the point zero of the line the Clifford algebra with `|n|` odd
generators that anticommute and have the square `-1` if `n` is positive and `1` if `n` is
negative. -/
theorem exists_cliffordAlgebra (n : ℤ) :
    ∃ φ : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n.natAbs =>
        -(n.sign : ℝ)) ≃ₗ[ℝ] ((cliffordTwist n).obj (refl pointObject.overPoint)).sections ⊤,
      φ 1 = (cliffordTwist n).one _ ∧ (∀ x y, φ (x * y) =
        ((cliffordTwist n).glue (.reflRight (refl pointObject.overPoint))).app ⊤ (φ x) (φ y)) ∧
          ∀ v, ((cliffordTwist n).obj _).HasDegree (φ (CliffordAlgebra.ι _ v)) 1 :=
  let ⟨F⟩ := nonempty_freeFermions n
  F.exists_cliffordAlgebra_pointObject

/-- The Clifford twist and its inverse are not isomorphic: the odd elements of the algebra of the
point zero have squares of opposite signs. -/
theorem isEmpty_iso_neg_one : IsEmpty ((cliffordTwist 1).Iso (cliffordTwist (-1))) :=
  ⟨fun θ => by
    obtain ⟨F⟩ := (nonempty_iso_iff 1 _).1 ⟨θ⟩
    exact absurd (F.sign_eq rfl (by decide) (exists_cliffordAlgebra (-1))) (by decide)⟩

variable {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S}

/-- Over a point the twist of degree `-1` gives an object the Clifford algebra of the spinors on its
core. -/
theorem exists_isCliffordAlgebra (hS : S.IsPoint) (A : LineObject.ToPoint S) :
    ∃ j, A.1.IsCliffordAlgebra (((cliffordTwist (-1)).glue (.reflRight (refl A))).app ⊤)
      ((cliffordTwist (-1)).one A) j :=
  let ⟨F⟩ := nonempty_freeFermions (-1)
  let ⟨_, hp⟩ := LineObject.exists_frames hS A.1 (0 : Fin 1)
  (F.exists_isCliffordAlgebra hS rfl hp).imp fun _ h => h.1

/-- Over a point the twist of degree `-1` gives a closed bordism the dual of the top exterior power
of its harmonic spinors: a form goes to the insertion in some frames if its values are the
determinants of the coefficients in these frames. -/
theorem existsUnique_linearEquiv (F : FreeFermions (-1) (cliffordTwist (-1))) (hS : S.IsPoint)
    [IsEmpty A₀.1.core.space] [IsEmpty A₁.1.core.space] (B : LineBordism.Over A₀ A₁) {k : ℕ}
    (hk : Module.finrank ℝ B.closedSpinors = k) :
    ∃! θ : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((cliffordTwist (-1)).obj B).sections ⊤,
      ∀ (d : B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) (p : Fin k → B.MovingFrame 1 ⊤),
        (∀ (h : Fin k → B.closedSpinors) (M : Matrix (Fin k) (Fin k) ℝ),
          (∀ i j s, ((p i).2.1 s).HasCoefficient (h j).1 (M i j)) → d h = M.det) →
            θ d = F.insert B (List.ofFn p) :=
  F.existsUnique_linearEquiv hS B hk

/-- The lines that the twists of degrees `n` and `-n` give a closed bordism are dual. -/
theorem exists_isTensor (n : ℤ) [IsEmpty A₀.1.core.space] [IsEmpty A₁.1.core.space]
    (B : LineBordism.Over A₀ A₁) : ∃ β : Bilinear ((cliffordTwist n).obj B)
      ((cliffordTwist (-n)).obj B) (functionsSheaf S), β.IsTensor :=
  let ⟨F⟩ := nonempty_freeFermions n
  let ⟨F'⟩ := nonempty_freeFermions (-n)
  ⟨_, F.isTensor_pairing F' freeFermionsZero B⟩

/-- The twist of degree `-1` takes every bordism over the point to its Fock module. -/
theorem exists_isFockModule {S : Supermanifold.{0}} (hS : S.IsPoint) :
    ∃ j : ∀ A : LineObject.ToPoint S,
        A.1.Spinor →ₗ[ℝ] ((cliffordTwist (-1)).obj (refl A)).sections ⊤,
      ∀ {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁), ∃ k v,
        B.IsFockModule (((cliffordTwist (-1)).glue (.reflRight (refl A₀))).app ⊤)
          ((cliffordTwist (-1)).one A₀) (j A₀)
            (((cliffordTwist (-1)).glue (.reflRight (refl A₁))).app ⊤) ((cliffordTwist (-1)).one A₁)
              (j A₁) (((cliffordTwist (-1)).glue (.reflRight B)).app ⊤)
                (((cliffordTwist (-1)).glue (.reflLeft B)).app ⊤) (k := k) v := by
  obtain ⟨F⟩ := nonempty_freeFermions (-1)
  exact F.exists_isFockModule hS

/-- The twist of degree one takes an object to the Clifford algebra of the object with the sides
exchanged, which has the opposite form. -/
theorem exists_isCliffordAlgebra_reverse {S : Supermanifold.{0}} (hS : S.IsPoint)
    (A : LineObject.ToPoint S) (m : Gluing (refl A) (refl A) (refl A)) (hm : m.first = .id _) :
    ∃ j, A.1.reverse.IsCliffordAlgebra (((cliffordTwist 1).glue m).app ⊤) ((cliffordTwist 1).one A)
      j := by
  obtain ⟨F⟩ := nonempty_freeFermions 1
  exact F.exists_isCliffordAlgebra_reverse hS hm

end Supermanifold.CliffordTwistSanity

end
