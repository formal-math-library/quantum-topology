import Canon.Skein.QuantumTorus.ChekhovFockTriangulated
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic

noncomputable section

namespace ChekhovFockTriangulatedTriangleBase

open LinearMap.BilinForm CombinatorialTriangulation

/-- `Z_a Z_b = ω^{B(a,b)} Z_{a+b}` in the quantum torus of a lattice.

See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
theorem monomial_mul {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] (ω : Rˣ)
    (B : LinearMap.BilinForm ℤ E) (a b : E) :
    QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b =
      ((ω ^ B a b : Rˣ) : R) • QuantumTorus.monomial R ω B (a + b) := by
  have h := RingQuot.mkAlgHom_rel R (s := fun x y : FreeAlgebra R E =>
    (∃ a b, x = .ι R a * .ι R b ∧ y = algebraMap R _ ↑(ω ^ B a b) * .ι R (a + b)) ∨
      (x = .ι R 0 ∧ y = 1)) (Or.inl ⟨a, b, rfl, rfl⟩)
  rw [map_mul, map_mul, AlgHom.commutes] at h
  rw [Algebra.smul_def]
  exact h

/-- The algebra map `T_ω(E) → S`, `Z_a ↦ 1`, into a commutative `R`-algebra `S` in which
`ω` maps to `1`.

See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
def toTrivial {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] (S : Type*) [CommRing S]
    [Algebra R S] (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (h : algebraMap R S ω = 1) :
    QuantumTorus R ω B →ₐ[R] S :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun _ => (1 : S), by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hu : Units.map (algebraMap R S : R →* S) ω = 1 := Units.ext h
      have hn : algebraMap R S ((ω ^ B a b : Rˣ) : R) = 1 := by
        have := congrArg Units.val (map_zpow (Units.map (algebraMap R S : R →* S)) ω (B a b))
        rw [hu, one_zpow, Units.val_one, Units.coe_map] at this
        exact this
      simp [hn]
    · simp⟩

/-- `toTrivial` sends every monomial `Z_a` to `1`.

See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
theorem toTrivial_monomial {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] (S : Type*)
    [CommRing S] [Algebra R S] (ω : Rˣ) (B : LinearMap.BilinForm ℤ E)
    (h : algebraMap R S ω = 1) (a : E) :
    toTrivial S ω B h (QuantumTorus.monomial R ω B a) = 1 := by
  simp [toTrivial, QuantumTorus.monomial]

/-- BW's relation of `T^q_T` for every commutative ring `R` and unit `q`: `X_1 X_0 = q² X_0 X_1`
(sides counter-clockwise; BW's clockwise `X_{j1} X_{j2} = q² X_{j2} X_{j1}`).
See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
theorem triangle_rel {R : Type*} [CommRing R] (q : Rˣ) :
    (QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1) *
      QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) : TriangleAlgebra R q) =
      ((q : R) ^ 2) • (QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 0 1) *
        QuantumTorus.monomial R q triangleAlgebraForm (Pi.single 1 1)) := by
  have h1 : triangleAlgebraForm (Pi.single 1 1) (Pi.single 0 1) = 1 := by
    simp [triangleAlgebraForm, Fin.sum_univ_three]
  have h2 : triangleAlgebraForm (Pi.single 0 1) (Pi.single 1 1) = -1 := by
    simp [triangleAlgebraForm, Fin.sum_univ_three]
  rw [monomial_mul, monomial_mul, h1, h2, smul_smul]
  congr 1
  · simp [pow_two]
  · congr 1; exact add_comm _ _

/-- The base ring of the witness: `ZMod 5 × ZMod 5`, a finite commutative ring.
See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
abbrev Base : Type := ZMod 5 × ZMod 5

/-- The unit `q = (2, 1)` of `ZMod 5 × ZMod 5`, with inverse `(3, 1)`.
See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
def q₀ : Baseˣ := ⟨(2, 1), (3, 1), by decide, by decide⟩

/-- `q₀² ≠ 1`: the coefficient of the witness's relation is not `1`.
See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
theorem q₀_sq_ne_one : ((q₀ : Base) ^ 2) ≠ 1 := by
  decide

/-- Fact (1), the declaration at the named instance: in `TriangleAlgebra (ZMod 5 × ZMod 5) q₀`,
`X_1 X_0 = q₀² X_0 X_1`.
See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
theorem rel_at_base :
    (QuantumTorus.monomial Base q₀ triangleAlgebraForm (Pi.single 1 1) *
      QuantumTorus.monomial Base q₀ triangleAlgebraForm (Pi.single 0 1) : TriangleAlgebra Base q₀) =
      ((q₀ : Base) ^ 2) • (QuantumTorus.monomial Base q₀ triangleAlgebraForm (Pi.single 0 1) *
        QuantumTorus.monomial Base q₀ triangleAlgebraForm (Pi.single 1 1)) :=
  triangle_rel q₀

/-- Non-degeneracy of the instance: the generator `X_0` of `TriangleAlgebra (ZMod 5 × ZMod 5) q₀`
is not zero (the algebra map onto `ZMod 5` along the second factor, where `q₀` is `1`, sends it
to `1`). That `X_0, X_1` fail to commute there is not proved in this file.
See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
theorem generator_ne_zero :
    (QuantumTorus.monomial Base q₀ triangleAlgebraForm (Pi.single 0 1) : TriangleAlgebra Base q₀)
      ≠ 0 := by
  let _ : Algebra Base (ZMod 5) := (RingHom.snd (ZMod 5) (ZMod 5)).toAlgebra
  intro h
  have h1 := toTrivial_monomial (ZMod 5) q₀ triangleAlgebraForm (by decide) (Pi.single 0 1)
  rw [h, map_zero] at h1
  exact absurd h1 (by decide)

/-- Fact (2), the source's assumption negated at the same instance: the base `ZMod 5 × ZMod 5` is
not `ℂ`: no ring isomorphism `ZMod 5 × ZMod 5 ≃+* ℂ` exists, the one finite, the other not.
See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
theorem base_not_complex : ¬ Nonempty (Base ≃+* ℂ) := by
  rintro ⟨e⟩
  have : Finite ℂ := Finite.of_equiv _ e.toEquiv
  exact not_finite_iff_infinite.mpr (Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective)
    this

/-- The printed case back: over `ℂ` with `q = i`, `X_1 X_0 = q² X_0 X_1 = -X_0 X_1`.
See more: Bonahon–Wong, Quantum traces for representations of surface groups, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-torus-of-a-triangle-chekhov-fock-triangle-algebra. -/
theorem rel_at_complex :
    (QuantumTorus.monomial ℂ (Units.mk0 Complex.I Complex.I_ne_zero) triangleAlgebraForm
        (Pi.single 1 1) *
      QuantumTorus.monomial ℂ (Units.mk0 Complex.I Complex.I_ne_zero) triangleAlgebraForm
        (Pi.single 0 1) : TriangleAlgebra ℂ (Units.mk0 Complex.I Complex.I_ne_zero)) =
      (-1 : ℂ) • (QuantumTorus.monomial ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
          triangleAlgebraForm (Pi.single 0 1) *
        QuantumTorus.monomial ℂ (Units.mk0 Complex.I Complex.I_ne_zero) triangleAlgebraForm
          (Pi.single 1 1)) := by
  rw [triangle_rel, Units.val_mk0, Complex.I_sq]

end ChekhovFockTriangulatedTriangleBase
