import Canon.Published2.LieSuper.OfPairing
import Canon.Published2.LieSuper.EvenPart
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Tactic

/-!
# Tests for Lie superalgebras from a pairing on a module
-/

namespace Published2.LieSuper.OfPairingSanity

universe u

open LieSuperalgebraB

section General

variable {R G M : Type*} [CommRing R] [LieRing G] [LieAlgebra R G] [AddCommGroup M] [Module R M]
  [LieRingModule G M] [LieModule R G M] {Φ : M →ₗ[R] M →ₗ[R] G} (h1 : ∀ u v, Φ u v = Φ v u)
  (h2 : ∀ (x : G) (u v : M), ⁅x, Φ u v⁆ = Φ ⁅x, u⁆ v + Φ u ⁅x, v⁆)
  (h3 : ∀ u v w : M, ⁅Φ u v, w⁆ + ⁅Φ v w, u⁆ + ⁅Φ w u, v⁆ = 0)

/-- The brackets of homogeneous elements: even elements have the bracket of `G`, an even and an odd
element give the action of `G` on `M`, and two odd elements the pairing. -/
theorem ofPairing_bracket (x y : G) (u v : M) :
    (ofPairing Φ h1 h2 h3).bracket (x, 0) (y, 0) = (⁅x, y⁆, 0) ∧
      (ofPairing Φ h1 h2 h3).bracket (x, 0) (0, v) = (0, ⁅x, v⁆) ∧
      (ofPairing Φ h1 h2 h3).bracket (0, u) (0, v) = (Φ u v, 0) := by
  simp [ofPairing]

/-- The even part is the Lie algebra `G`. -/
theorem hasEvenPart_ofPairing : HasEvenPart (ofPairing Φ h1 h2 h3) G := by
  have h0 : ∀ p : (ofPairing Φ h1 h2 h3).part 0, p.1.2 = 0 := fun p => by
    simpa [ofPairing] using p.2
  refine ⟨{ toFun := fun p => p.1.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun x => ⟨(x, 0), by simp [ofPairing]⟩
            left_inv := fun p => Subtype.ext (Prod.ext rfl (h0 p).symm)
            right_inv := fun _ => rfl }, fun p q r h => ?_⟩
  change r.1.1 = ⁅p.1.1, q.1.1⁆
  simpa [ofPairing, h0 p] using congrArg Prod.fst h

end General

/-- If two is invertible, every Lie superalgebra is isomorphic to one given by such a pairing. -/
theorem exists_ofPairing_isIsomorphic {R : Type*} {L : Type u} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup L] [Module R L] (g : LieSuperalgebraB R L) :
    ∃ (G M : Type u) (_ : LieRing G) (_ : LieAlgebra R G) (_ : AddCommGroup M) (_ : Module R M)
      (_ : LieRingModule G M) (_ : LieModule R G M) (Φ : M →ₗ[R] M →ₗ[R] G)
      (h1 : ∀ u v, Φ u v = Φ v u) (h2 : ∀ (x : G) (u v : M), ⁅x, Φ u v⁆ = Φ ⁅x, u⁆ v + Φ u ⁅x, v⁆)
      (h3 : ∀ u v w : M, ⁅Φ u v, w⁆ + ⁅Φ v w, u⁆ + ⁅Φ w u, v⁆ = 0),
      (ofPairing Φ h1 h2 h3).IsIsomorphic g := by
  have b00 : ∀ x y : g.part 0, g.bracket x y ∈ g.part 0 := fun x y => by
    simpa using g.bracket_mem 0 0 x y x.2 y.2
  have b01 : ∀ (x : g.part 0) (y : g.part 1), g.bracket x y ∈ g.part 1 := fun x y => by
    simpa using g.bracket_mem 0 1 x y x.2 y.2
  have b11 : ∀ x y : g.part 1, g.bracket x y ∈ g.part 0 := fun x y =>
    g.bracket_mem 1 1 x y x.2 y.2
  have s00 : ∀ x y : g.part 0, g.bracket x y = -g.bracket y x := fun x y => by
    simpa using g.bracket_skew 0 0 x y x.2 y.2
  have s01 : ∀ (x : g.part 0) (y : g.part 1), g.bracket y x = -g.bracket x y := fun x y => by
    simpa using g.bracket_skew 1 0 y x y.2 x.2
  have s11 : ∀ x y : g.part 1, g.bracket x y = g.bracket y x := fun x y => by
    simpa [ZMod.val_one] using g.bracket_skew 1 1 x y x.2 y.2
  let A : LieRing (g.part 0) :=
    { bracket := fun x y => ⟨g.bracket x y, b00 x y⟩
      add_lie := fun x y z => Subtype.ext (by simp)
      lie_add := fun x y z => Subtype.ext (by simp)
      lie_self := fun x => Subtype.ext (by
        have h1 : (2 : R) • g.bracket x x = 0 := by
          rw [two_smul]
          nth_rewrite 1 [s00 x x]
          exact neg_add_cancel _
        simpa using congrArg (⅟(2 : R) • ·) h1)
      leibniz_lie := fun x y z => Subtype.ext (by
        have h1 := g.jacobi 0 0 0 x y z x.2 y.2 z.2
        simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul] at h1
        have h2 := s00 ⟨_, b00 x y⟩ z
        have h3 := s00 z x
        change g.bracket x (g.bracket y z) =
          g.bracket (g.bracket x y) z + g.bracket y (g.bracket x z)
        rw [h3, map_neg] at h1
        rw [h2]
        linear_combination (norm := module) h1) }
  let B : LieAlgebra R (g.part 0) := { lie_smul := fun c x y => Subtype.ext (by
    change g.bracket x (c • (y : L)) = c • g.bracket x y
    exact map_smul _ _ _) }
  let C : LieRingModule (g.part 0) (g.part 1) :=
    { bracket := fun x y => ⟨g.bracket x y, b01 x y⟩
      add_lie := fun x y z => Subtype.ext (by simp)
      lie_add := fun x y z => Subtype.ext (by simp)
      leibniz_lie := fun x y z => Subtype.ext (by
        have h1 := g.jacobi 0 0 1 x y z x.2 y.2 z.2
        simp only [ZMod.val_zero, mul_zero, zero_mul, pow_zero, one_smul] at h1
        rw [s01 x z, map_neg, s01 ⟨_, b00 x y⟩ z] at h1
        change g.bracket x (g.bracket y z) =
          g.bracket (g.bracket x y) z + g.bracket y (g.bracket x z)
        linear_combination (norm := module) h1) }
  let D : LieModule R (g.part 0) (g.part 1) :=
    { smul_lie := fun c x y => Subtype.ext (by
        change g.bracket (c • (x : L)) y = c • g.bracket x y
        simp)
      lie_smul := fun c x y => Subtype.ext (by
        change g.bracket x (c • (y : L)) = c • g.bracket x y
        simp) }
  let Φ : g.part 1 →ₗ[R] g.part 1 →ₗ[R] g.part 0 :=
    LinearMap.mk₂ R (fun u v => ⟨g.bracket u v, b11 u v⟩) (fun _ _ _ => Subtype.ext (by simp))
      (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
      (fun _ _ _ => Subtype.ext (by simp))
  refine ⟨g.part 0, g.part 1, A, B, inferInstance, inferInstance, C, D, Φ,
    fun u v => Subtype.ext (s11 u v), fun x u v => Subtype.ext ?_, fun u v w => Subtype.ext ?_,
    Submodule.prodEquivOfIsCompl _ _ g.isCompl, ?_, ?_⟩
  · have h1 := g.jacobi 0 1 1 x u v x.2 u.2 v.2
    simp only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one, one_smul] at h1
    rw [s01 x v, map_neg, s11 v ⟨_, b01 x u⟩] at h1
    change g.bracket x (g.bracket u v) = g.bracket (g.bracket x u) v + g.bracket u (g.bracket x v)
    linear_combination (norm := module) h1
  · have h1 := g.jacobi 1 1 1 u v w u.2 v.2 w.2
    simp only [ZMod.val_one, mul_one, pow_one] at h1
    rw [s01 ⟨_, b11 v w⟩ u, s01 ⟨_, b11 u v⟩ w, s01 ⟨_, b11 w u⟩ v] at h1
    change g.bracket (g.bracket u v) w + g.bracket (g.bracket v w) u +
      g.bracket (g.bracket w u) v = 0
    linear_combination (norm := module) h1
  · rintro i ⟨x, u⟩ h
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · obtain rfl : u = 0 := by simpa [ofPairing] using h
      simp
    · obtain rfl : x = 0 := by simpa [ofPairing] using h
      simp
  · rintro ⟨x, u⟩ ⟨y, v⟩
    change g.bracket x y + g.bracket u v + (g.bracket x v - g.bracket y u) =
      g.bracket (x + u : L) (y + v)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, s01 y u]
    abel

section Supersymmetry

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The supersymmetry algebra of the line: an even element `H` and an odd element `Q` with
`[Q, Q] = H`. -/
theorem ofPairing_supersymmetry (h1 : ∀ x u v : ℚ, ⁅x, LinearMap.mul ℚ ℚ u v⁆ =
      LinearMap.mul ℚ ℚ ⁅x, u⁆ v + LinearMap.mul ℚ ℚ u ⁅x, v⁆)
    (h2 : ∀ u v w : ℚ, ⁅LinearMap.mul ℚ ℚ u v, w⁆ + ⁅LinearMap.mul ℚ ℚ v w, u⁆ +
      ⁅LinearMap.mul ℚ ℚ w u, v⁆ = 0) :
    (ofPairing (LinearMap.mul ℚ ℚ) mul_comm h1 h2).bracket (0, 1) (0, 1) = (1, 0) := by
  simp [ofPairing]

end Supersymmetry

/-! ### The orthosymplectic Lie superalgebras `osp(1|2n)` -/

section Symplectic

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : LinearMap.BilinForm R V}

/-- The endomorphism `w ↦ B(u, w) v + B(v, w) u` of a module with an alternating form `B` preserves
the form infinitesimally. -/
theorem symplectic_mem (hB : B.IsAlt) (u v : V) :
    (B u).smulRight v + (B v).smulRight u ∈ skewAdjointLieSubalgebra B := by
  refine (LinearMap.mem_skewAdjointSubmodule _).2 fun x y => ?_
  have h1 := hB.neg_eq x v
  have h2 := hB.neg_eq x u
  simp only [LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul,
    LinearMap.smul_apply, smul_eq_mul, Pi.neg_apply, map_neg]
  linear_combination - B u y * h1 - B v y * h2

/-- The pairing of the module `V` with values in the Lie algebra `sp(V)` of an alternating form. -/
def symplecticPairing (hB : B.IsAlt) : V →ₗ[R] V →ₗ[R] skewAdjointLieSubalgebra B :=
  LinearMap.mk₂ R (fun u v => ⟨_, symplectic_mem hB u v⟩)
    (fun u u' v => Subtype.ext (LinearMap.ext fun w => by simp; module))
    (fun c u v => Subtype.ext (LinearMap.ext fun w => by simp; module))
    (fun u v v' => Subtype.ext (LinearMap.ext fun w => by simp; module))
    (fun c u v => Subtype.ext (LinearMap.ext fun w => by simp; module))

/-- The value of an endomorphism of the pairing. -/
theorem symplecticPairing_apply (hB : B.IsAlt) (u v w : V) :
    (symplecticPairing hB u v).1 w = B u w • v + B v w • u := rfl

/-- The Lie superalgebra `sp(V) ⊕ V` of a module with an alternating form, `osp(1|2n)` for a
non-degenerate form in dimension `2n`. -/
def symplectic (hB : B.IsAlt) : LieSuperalgebraB R (skewAdjointLieSubalgebra B × V) :=
  ofPairing (symplecticPairing hB) (fun u v => Subtype.ext (add_comm _ _))
    (fun x u v => Subtype.ext (LinearMap.ext fun w => by
      have h1 := (LinearMap.mem_skewAdjointSubmodule _).1 x.2 u w
      have h2 := (LinearMap.mem_skewAdjointSubmodule _).1 x.2 v w
      simp only [Pi.neg_apply, map_neg] at h1 h2
      change x.1 (B u w • v + B v w • u) - (B u (x.1 w) • v + B v (x.1 w) • u) =
        (B (x.1 u) w • v + B v w • x.1 u) + (B u w • x.1 v + B (x.1 v) w • u)
      rw [h1, h2, map_add, map_smul, map_smul]
      module))
    fun u v w => by
      have h1 := hB.neg_eq u v
      have h2 := hB.neg_eq v w
      have h3 := hB.neg_eq w u
      change (B u w • v + B v w • u) + (B v u • w + B w u • v) + (B w v • u + B u v • w) = 0
      rw [← h1, ← h2, ← h3]
      module

/-- The square of an odd element `u` is the endomorphism `w ↦ 2 B(u, w) u`. -/
theorem symplectic_bracket_self (hB : B.IsAlt) (u w : V) :
    ((symplectic hB).bracket (0, u) (0, u)).1.1 w = (2 * B u w) • u := by
  rw [symplectic, (ofPairing_bracket _ _ _ 0 0 u u).2.2, symplecticPairing_apply, ← add_smul,
    two_mul]

end Symplectic

end Published2.LieSuper.OfPairingSanity
