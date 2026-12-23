import Canon.RepresentationTheory.Hecke.Trace

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.HeckeTraceWidening.PairingTrace

/-- The Coxeter system of type `A₂`: two generators `s₀, s₁` with `(s₀ s₁)³ = 1`.
See more: Elias–Williamson, *Soergel calculus*, §6.7, unnumbered, p. 69.

Catalogue: rt-def-trace-d. -/
abbrev systemA₂ : CoxeterSystem (CoxeterMatrix.A 2) (CoxeterMatrix.A 2).Group :=
  (CoxeterMatrix.A 2).toCoxeterSystem

/-- `ε(a · 1) = a`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.1, unnumbered, p. 6.

Catalogue: rt-def-trace-d. -/
theorem heckeTrace_smul_one {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (a : ℤ[T;T⁻¹]) : cs.heckeTrace (a • 1) = a := by
  have h1 : cs.heckeTrace 1 = 1 := by
    change (Finsupp.single (1 : W) (1 : ℤ[T;T⁻¹])) 1 = 1
    simp
  rw [map_smul, h1, smul_eq_mul, mul_one]

/-- `ε(i(h)) = ε(h)`: the `δ_e`-coefficient of `i(h) δ_e` is that of `h δ_e`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§5, unnumbered (proof of Theorem 5.15), p. 18.

Catalogue: rt-def-trace-d. -/
theorem heckeTrace_heckeIndexInversion {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (h : cs.heckeAlgebra) :
    cs.heckeTrace (cs.heckeIndexInversion h).unop = cs.heckeTrace h := by
  exact Exists.choose_spec (p := fun g : cs.heckeAlgebra ↦ ∀ x y,
    (g : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single y 1) x =
      (h : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single x 1) y) _ 1 1

/-- Soergel's bilinear pairing `⟨F, G⟩ = ε(i(F) G)` on the Hecke algebra of type `A₂`: linear in
both slots (`σ = id`), not semi-linear.
See more: Elias–Williamson, *Soergel calculus*, §6.7, unnumbered, p. 69.

Catalogue: rt-def-trace-d. -/
def soergelPairing :
    systemA₂.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] systemA₂.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  LinearMap.mk₂ ℤ[T;T⁻¹]
    (fun F G ↦ systemA₂.heckeTrace ((systemA₂.heckeIndexInversion F).unop * G))
    (fun _ _ _ ↦ by simp only [map_add, MulOpposite.unop_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, MulOpposite.unop_smul, smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [mul_add, map_add])
    (fun _ _ _ ↦ by simp only [mul_smul_comm, map_smul])

/-- Fact (1): the trace of Soergel's pairing on the Hecke algebra of type `A₂` is the standard
trace: `ε_P(h) = ⟨h, 1⟩ = ε(i(h)) = ε(h)`.
See more: Elias–Williamson, *Soergel calculus*, §6.7, unnumbered, p. 69.
Catalogue: rt-def-trace-d. -/
theorem heckePairingTrace_soergelPairing :
    systemA₂.heckePairingTrace soergelPairing = systemA₂.heckeTrace := by
  refine LinearMap.ext fun h ↦ ?_
  change systemA₂.heckeTrace ((systemA₂.heckeIndexInversion h).unop * 1) = _
  rw [mul_one, heckeTrace_heckeIndexInversion]

/-- Fact (2): at the same instance the standing assumption fails: Soergel's pairing is not
semi-linear (bar-semilinear in the second slot), since `⟨1, v · 1⟩ = v ≠ v⁻¹ = v̄ ⟨1, 1⟩`.
See more: Elias–Williamson, *Soergel calculus*, §6.7, unnumbered, p. 69.
Catalogue: rt-def-trace-d. -/
theorem soergelPairing_not_semilinear :
    soergelPairing 1 ((T 1 : ℤ[T;T⁻¹]) • 1) ≠ invert (T 1) * soergelPairing 1 1 := by
  have hP : ∀ y, soergelPairing 1 y = systemA₂.heckeTrace y := fun y ↦ by
    change systemA₂.heckeTrace ((systemA₂.heckeIndexInversion 1).unop * y) = _
    rw [map_one, MulOpposite.unop_one, one_mul]
  rw [hP, hP, heckeTrace_smul_one, ← one_smul ℤ[T;T⁻¹] (1 : systemA₂.heckeAlgebra),
    heckeTrace_smul_one, invert_T, mul_one]
  intro h
  have h' := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) h
  simp only [T_apply] at h'
  norm_num at h'

/-- The bar involution of `ℤ[v, v⁻¹]`, `v ↦ v⁻¹`, as a ring map.
See more: Elias–Williamson, *Soergel calculus*, §6.7, unnumbered, p. 69.

Catalogue: rt-def-trace-d. -/
abbrev bar : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingEquiv.toRingHom

/-- A semi-linear pairing, of the printed kind: `(x, y) = ε(x) ε(y)‾`, linear in the first slot and
bar-semilinear in the second.
See more: Elias–Williamson, *Soergel calculus*, §6.7, unnumbered, p. 69.

Catalogue: rt-def-trace-d. -/
def barPairing :
    systemA₂.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] systemA₂.heckeAlgebra →ₛₗ[bar] ℤ[T;T⁻¹] :=
  LinearMap.mk₂'ₛₗ (RingHom.id _) bar
    (fun x y ↦ systemA₂.heckeTrace x * invert (systemA₂.heckeTrace y))
    (fun _ _ _ ↦ by simp only [map_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun _ _ _ ↦ by
      simp only [map_smul, smul_eq_mul, map_mul, mul_left_comm]
      rfl)

/-- A case of the printed kind given back (not the printed pairing `(−,−)_D`): the semi-linear
pairing `(x, y) = ε(x) ε(y)‾` meets its `→ₛₗ[bar]` field at `(1, v · 1)`, and its trace `h ↦ (h, 1)`
is the standard trace `ε`.
See more: Elias–Williamson, *Soergel calculus*, §6.7, unnumbered, p. 69.
Catalogue: rt-def-trace-d. -/
theorem heckePairingTrace_barPairing :
    barPairing 1 ((T 1 : ℤ[T;T⁻¹]) • 1) = invert (T 1) * barPairing 1 1 ∧
      systemA₂.heckePairingTrace barPairing = systemA₂.heckeTrace := by
  refine ⟨?_, LinearMap.ext fun h ↦ ?_⟩
  · change systemA₂.heckeTrace 1 * invert (systemA₂.heckeTrace (T 1 • 1)) =
      invert (T 1) * (systemA₂.heckeTrace 1 * invert (systemA₂.heckeTrace 1))
    rw [heckeTrace_smul_one, ← one_smul ℤ[T;T⁻¹] (1 : systemA₂.heckeAlgebra),
      heckeTrace_smul_one, map_one, mul_one, one_mul, mul_one]
  · change systemA₂.heckeTrace h * invert (systemA₂.heckeTrace 1) = _
    rw [← one_smul ℤ[T;T⁻¹] (1 : systemA₂.heckeAlgebra), heckeTrace_smul_one, map_one, mul_one]

end CoxeterSystem.HeckeTraceWidening.PairingTrace
