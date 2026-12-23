/-
Tests for classical limits.
-/
import Canon.RingTheory.Poisson.ClassicalLimit
import Canon.RingTheory.Poisson.Quantization
import Canon.Lemmas.Poisson.ClassicalLimitCompletion
import Canon.Lemmas.Poisson.SmallQuantization
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.NoncommRing

/-!
# Tests for `PoissonAlgebra.IsClassicalLimit`

* A separated algebra without `h`-torsion whose quotient by `h` is commutative has exactly one bracket
  for which the quotient is its classical limit.
* The commutator of two elements is `h` times exactly one element, whose class is the bracket, and
  the bracket is read on any lifts.
* In the classical limit the parameter is zero, and the reduction is linear over the scalars.
* A commutative algebra without `h`-torsion has only the zero bracket as classical limit.
* For a topologically free algebra over `k⟦h⟧` this is the source's definition by an isomorphism
  `Θ` of `k`-algebras; for a deformation quantization it is the condition that it induces the
  bracket.
* An algebra has the classical limit exactly when it embeds in its completion and the completion is a
  quantization in the sense of the source; the quantizations are the complete algebras among these.
* Example: the quantum torus at `q = e ^ (h / 4)` has the Laurent polynomials in `l` and `m` with
  `{l, m} = l m / 2` as classical limit.
* Example: `SmallPoisson.Quantum k` has `{x, y} = x` as classical limit and no other bracket.
* Example: evaluation at `1` of Laurent polynomials, with the zero bracket, at `T - 1`.
* Non-examples: the integers modulo four at `2`, as `2` kills `2`; the power series with the Laurent
  series as a second factor, where every power of `h` divides `(0, 1)`; the power series as their own
  limit at `h`, as `h` is not zero there; a reduction that is conjugate linear.
-/

namespace PoissonAlgebra.ClassicalLimitSanity

open PowerSeries

variable {R S C A : Type*} [CommRing R] [CommRing C] [Algebra R C] [CommRing S] [Ring A]
  [Algebra S A] {P P' : PoissonAlgebra R C} {f : S →+* R} {π : A →+* C} {h : S}

/-- The multiples of `h` go to zero. -/
theorem map_smul_eq_zero (H : P.IsClassicalLimit f π h) (b : A) : π (h • b) = 0 :=
  (H.2.1 _).2 ⟨b, rfl⟩

/-- The reduction is linear over the reduction of the scalars. -/
theorem map_smul_eq (H : P.IsClassicalLimit f π h) (r : S) (a : A) : π (r • a) = f r • π a := by
  rw [Algebra.smul_def, map_mul, H.2.2.1, ← Algebra.smul_def]

/-- In the classical limit the parameter is zero. -/
theorem algebraMap_parameter_eq_zero (H : P.IsClassicalLimit f π h) :
    algebraMap R C (f h) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, ← map_one π, ← map_smul_eq H, map_smul_eq_zero H]

/-- What every power of `h` divides is zero. -/
theorem eq_zero_of_forall_pow_smul (H : P.IsClassicalLimit f π h) {x : A}
    (hx : ∀ n : ℕ, ∃ y, x = h ^ n • y) : x = 0 :=
  (Hadic.isHausdorff_span_iff h).1 H.2.2.2.2.1 x hx

/-- What `h` kills is zero. -/
theorem eq_zero_of_smul_eq_zero (H : P.IsClassicalLimit f π h) {z : A} (hz : h • z = 0) :
    z = 0 :=
  H.2.2.2.1 (by simpa using hz)

/-- Commutators are multiples of `h`. -/
theorem exists_commutator (H : P.IsClassicalLimit f π h) (a b : A) :
    ∃ z, a * b - b * a = h • z :=
  (H.2.1 _).1 (by rw [map_sub, map_mul, map_mul, mul_comm, sub_self])

/-- The bracket is read on any lifts of its arguments. -/
theorem exists_bracket_eq (H : P.IsClassicalLimit f π h) (x y : C) :
    ∃ a b z, π a = x ∧ π b = y ∧ a * b - b * a = h • z ∧ P.bracket x y = π z := by
  obtain ⟨a, rfl⟩ := H.1 x
  obtain ⟨b, rfl⟩ := H.1 y
  obtain ⟨z, hz⟩ := exists_commutator H a b
  exact ⟨a, b, z, rfl, rfl, hz, H.2.2.2.2.2 a b z hz⟩

/-- The commutator can be divided by `h`: the quotient is unique. -/
theorem existsUnique_commutator (H : P.IsClassicalLimit f π h) (a b : A) :
    ∃! z, a * b - b * a = h • z := by
  obtain ⟨z, hz⟩ := exists_commutator H a b
  exact ⟨z, hz, fun z' hz' => H.2.2.2.1 (hz'.symm.trans hz)⟩

/-- The source's form: `A / h A` is isomorphic to `C` by a map `Θ` compatible with the projection,
and `Θ` takes the class of the commutator of any lifts divided by `h` to the bracket. -/
theorem exists_quotientEquiv (H : P.IsClassicalLimit f π h) :
    (∀ a, a ∈ RingHom.ker π ↔ ∃ b, a = h • b) ∧
      ∃ Θ : A ⧸ RingHom.ker π ≃+* C, (∀ a, Θ (Ideal.Quotient.mk _ a) = π a) ∧
        ∀ (x y : C) (a b z : A), Θ (Ideal.Quotient.mk _ a) = x → Θ (Ideal.Quotient.mk _ b) = y →
          a * b - b * a = h • z → Θ (Ideal.Quotient.mk _ z) = P.bracket x y := by
  refine ⟨H.2.1, RingHom.quotientKerEquivOfSurjective H.1, fun a => ?_, ?_⟩
  · exact RingHom.quotientKerEquivOfSurjective_apply_mk H.1 a
  · intro x y a b z hx hy hz
    rw [RingHom.quotientKerEquivOfSurjective_apply_mk] at hx hy ⊢
    rw [← hx, ← hy, H.2.2.2.2.2 a b z hz]

/-- The classical limit has one bracket. -/
theorem bracket_eq (H : P.IsClassicalLimit f π h) (H' : P'.IsClassicalLimit f π h) :
    P.bracket = P'.bracket :=
  LinearMap.ext fun x => LinearMap.ext fun y => by
    obtain ⟨a, b, z, rfl, rfl, hz, hxy⟩ := exists_bracket_eq H x y
    rw [hxy, H'.2.2.2.2.2 a b z hz]

/-- A commutative algebra has only the zero bracket as classical limit. -/
theorem bracket_eq_zero_of_mul_comm (H : P.IsClassicalLimit f π h)
    (hA : ∀ a b : A, a * b = b * a) (x y : C) : P.bracket x y = 0 := by
  obtain ⟨a, rfl⟩ := H.1 x
  obtain ⟨b, rfl⟩ := H.1 y
  rw [H.2.2.2.2.2 a b 0 (by rw [hA, sub_self, smul_zero]), map_zero]

/-- **Existence.**  A separated algebra without `h`-torsion whose quotient by `h` is commutative has
a classical limit: the class of a commutator divided by `h` is a Poisson bracket. -/
theorem exists_isClassicalLimit (hf : Function.Surjective f) (hπ : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ ∃ b, a = h • b) (halg : ∀ r, π (algebraMap S A r) = algebraMap R C (f r))
    (hreg : IsSMulRegular A h) (hsep : IsHausdorff (Ideal.span {h}) A) :
    ∃ P : PoissonAlgebra R C, P.IsClassicalLimit f π h := by
  have hdiv : ∀ a b : A, ∃ c, a * b - b * a = h • c := fun a b =>
    (hker _).1 (by rw [map_sub, map_mul, map_mul, mul_comm, sub_self])
  have hzero : ∀ a : A, π (h • a) = 0 := fun a => (hker _).2 ⟨a, rfl⟩
  have hsmulπ : ∀ r a, π (r • a) = f r • π a := fun r a => by
    rw [Algebra.smul_def, map_mul, halg, ← Algebra.smul_def]
  choose D hD using hdiv
  set σ := Function.surjInv hπ
  have hσ : ∀ a, π (σ a) = a := Function.surjInv_eq hπ
  let φ : C → C → C := fun a b => π (D (σ a) (σ b))
  have hwd : ∀ a b c : A, a * b - b * a = h • c → φ (π a) (π b) = π c := by
    intro a b c hc
    set a' := σ (π a)
    set b' := σ (π b)
    obtain ⟨u, hu⟩ := (hker (a - a')).1 (by rw [map_sub, hσ, sub_self])
    obtain ⟨v, hv⟩ := (hker (b - b')).1 (by rw [map_sub, hσ, sub_self])
    have ha : a = a' + h • u := by rw [← hu]; abel
    have hb : b = b' + h • v := by rw [← hv]; abel
    have key : c = D a' b' + (a' * v - v * a') + (u * b' - b' * u) + h • (u * v - v * u) := by
      apply hreg
      show h • c = h • _
      rw [← hc, smul_add, smul_add, smul_add, ← hD, ha, hb]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul]
      abel
    rw [key]
    simp only [map_add, map_sub, map_mul, hzero]
    show π (D a' b') = _
    ring
  have hval : ∀ (a b : C) (a' b' c : A), π a' = a → π b' = b →
      a' * b' - b' * a' = h • c → φ a b = π c := by
    rintro _ _ a' b' c rfl rfl hc
    exact hwd a' b' c hc
  have hskew : ∀ a b, φ b a = -φ a b := fun a b => by
    rw [hval b a (σ b) (σ a) (-D (σ a) (σ b)) (hσ b) (hσ a)
      (by rw [smul_neg, ← hD, neg_sub]), map_neg]
  have hadd : ∀ a a' b, φ (a + a') b = φ a b + φ a' b := fun a a' b => by
    rw [hval (a + a') b (σ a + σ a') (σ b) (D (σ a) (σ b) + D (σ a') (σ b))
      (by rw [map_add, hσ, hσ]) (hσ b) (by rw [smul_add, ← hD, ← hD]; noncomm_ring), map_add]
  have hsmul : ∀ (r : R) a b, φ (r • a) b = r • φ a b := fun r a b => by
    obtain ⟨s, rfl⟩ := hf r
    rw [hval (f s • a) b (s • σ a) (σ b) (s • D (σ a) (σ b)) (by rw [hsmulπ, hσ]) (hσ b)
      (by rw [smul_comm, ← hD, smul_mul_assoc, mul_smul_comm, smul_sub]), hsmulπ]
  let B : C →ₗ[R] C →ₗ[R] C := LinearMap.mk₂ R φ hadd hsmul
    (fun a b b' => by rw [hskew _ a, hadd, hskew _ b, hskew _ b', neg_add]; simp only [neg_neg])
    (fun r a b => by rw [hskew _ a, hsmul, hskew _ b, smul_neg, neg_neg])
  refine ⟨⟨B, fun a => ?_, fun a b c => ?_, fun a b c => ?_⟩, hπ, hker, halg, hreg, hsep,
    fun a b c h => hwd a b c h⟩
  · show φ a a = 0
    rw [hval a a (σ a) (σ a) 0 (hσ a) (hσ a) (by rw [sub_self, smul_zero]), map_zero]
  · show φ a (φ b c) = φ (φ a b) c + φ b (φ a c)
    rw [hval a (φ b c) _ _ (D (σ a) (D (σ b) (σ c))) (hσ a) rfl (hD _ _),
      hval (φ a b) c _ _ (D (D (σ a) (σ b)) (σ c)) rfl (hσ c) (hD _ _),
      hval b (φ a c) _ _ (D (σ b) (D (σ a) (σ c))) (hσ b) rfl (hD _ _), ← map_add]
    refine congrArg π (hreg (hreg ?_))
    have eL : ∀ x y z : A, h • (z * D x y) = z * (x * y - y * x) := fun x y z => by
      rw [← mul_smul_comm, ← hD]
    have eR : ∀ x y z : A, h • (D x y * z) = (x * y - y * x) * z := fun x y z => by
      rw [← smul_mul_assoc, ← hD]
    show h • h • _ = h • h • _
    rw [smul_add, smul_add, ← hD, ← hD, ← hD, smul_sub, smul_sub, smul_sub]
    simp only [eL, eR]
    noncomm_ring
  · show φ a (b * c) = φ a b * c + b * φ a c
    rw [hval a (b * c) (σ a) (σ b * σ c) (D (σ a) (σ b) * σ c + σ b * D (σ a) (σ c)) (hσ a)
      (by rw [map_mul, hσ, hσ]) (by
        rw [smul_add, ← smul_mul_assoc, ← hD, ← mul_smul_comm, ← hD]
        noncomm_ring),
      map_add, map_mul, map_mul, hσ, hσ]

/-- A separated algebra without `h`-torsion whose quotient by `h` is commutative determines the
bracket. -/
theorem existsUnique_bracket (hf : Function.Surjective f) (hπ : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ ∃ b, a = h • b) (halg : ∀ r, π (algebraMap S A r) = algebraMap R C (f r))
    (hreg : IsSMulRegular A h) (hsep : IsHausdorff (Ideal.span {h}) A) :
    ∃! B : C →ₗ[R] C →ₗ[R] C, ∃ P : PoissonAlgebra R C, P.bracket = B ∧ P.IsClassicalLimit f π h := by
  obtain ⟨P, hP⟩ := exists_isClassicalLimit hf hπ hker halg hreg hsep
  exact ⟨P.bracket, ⟨P, rfl, hP⟩, fun B ⟨P', hB, hP'⟩ => hB ▸ bracket_eq hP' hP⟩

section Field

variable {k A₀ A : Type*} [Field k] [CommRing A₀] [Algebra k A₀] [Ring A] [Algebra k⟦X⟧ A]

/-- A topologically free algebra has no `h`-torsion. -/
theorem isSMulRegular_of_equiv (e : A ≃ₗ[k⟦X⟧] A₀⟦X⟧) : IsSMulRegular A (X : k⟦X⟧) :=
  DeformationQuantization.isSMulRegular_of_linearEquiv e

/-- **The source's definition.**  A topologically free algebra `A` over `k⟦h⟧` has the Poisson
algebra `(A₀, P)` as classical limit exactly when there is an isomorphism `Θ` of `k`-algebras from
`A / h A` to `A₀` with `Θ ((a b - b a) / h) = {Θ a, Θ b}`. -/
theorem exists_isClassicalLimit_iff_exists_algEquiv [Algebra k A] [IsScalarTower k k⟦X⟧ A]
    (P : PoissonAlgebra k A₀) (hA : Nonempty (A ≃ₗ[k⟦X⟧] A₀⟦X⟧)) (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a, a ∈ I ↔ ∃ b, a = (X : k⟦X⟧) • b) :
    (∃ π : A →+* A₀, P.IsClassicalLimit constantCoeff π (X : k⟦X⟧)) ↔
      ∃ Θ : (A ⧸ I) ≃ₐ[k] A₀, ∀ a b z : A, a * b - b * a = (X : k⟦X⟧) • z →
        Θ (Ideal.Quotient.mk I z) =
          P.bracket (Θ (Ideal.Quotient.mk I a)) (Θ (Ideal.Quotient.mk I b)) := by
  have hC : ∀ r : k, algebraMap k A r = algebraMap k⟦X⟧ A (C r) := fun r => by
    rw [IsScalarTower.algebraMap_apply k k⟦X⟧ A]; rfl
  constructor
  · rintro ⟨π, H⟩
    let π' : A →ₐ[k] A₀ := { π with
      commutes' := fun r => by
        show π _ = _
        rw [hC, H.2.2.1, constantCoeff_C] }
    have hker : ∀ a, a ∈ I → π' a = 0 := fun a ha => (H.2.1 a).2 ((hI a).1 ha)
    refine ⟨AlgEquiv.ofBijective (Ideal.Quotient.liftₐ I π' hker) ⟨?_, fun c => ?_⟩,
      fun a b z hz => ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI a).2 ((H.2.1 a).1 hx))
    · obtain ⟨a, rfl⟩ := H.1 c
      exact ⟨Ideal.Quotient.mk I a, rfl⟩
    · exact (H.2.2.2.2.2 a b z hz).symm
  · rintro ⟨Θ, hΘ⟩
    have hX : ∀ b : A, Θ (Ideal.Quotient.mk I ((X : k⟦X⟧) • b)) = 0 := fun b => by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ((hI _).2 ⟨b, rfl⟩), map_zero]
    obtain ⟨e⟩ := hA
    refine ⟨(Θ : (A ⧸ I) →+* A₀).comp (Ideal.Quotient.mk I),
      Θ.surjective.comp Ideal.Quotient.mk_surjective, fun a => ?_, fun r => ?_,
      isSMulRegular_of_equiv e, DeformationQuantization.isHausdorff_of_linearEquiv e,
      fun a b z hz => (hΘ a b z hz).symm⟩
    · rw [← hI, ← Ideal.Quotient.eq_zero_iff_mem]
      exact map_eq_zero_iff Θ Θ.injective
    · obtain ⟨s, hs⟩ := X_dvd_iff.2 (show constantCoeff (r - C (constantCoeff r)) = 0 by simp)
      show Θ (Ideal.Quotient.mk I (algebraMap k⟦X⟧ A r)) = _
      rw [eq_add_of_sub_eq hs, map_add, map_mul, ← Algebra.smul_def, map_add, map_add, hX, zero_add,
        ← hC, map_add, map_mul, constantCoeff_X, zero_mul, zero_add, constantCoeff_C]
      exact Θ.commutes _

/-- A deformation quantization has no `h`-torsion. -/
theorem isSMulRegular_X (Q : DeformationQuantization k A₀ A) : IsSMulRegular A (X : k⟦X⟧) :=
  isSMulRegular_of_equiv Q.topologicallyFree.some

/-- For a deformation quantization it says that the quantization induces the bracket. -/
theorem isClassicalLimit_iff_inducesBracket (Q : DeformationQuantization k A₀ A)
    (P : PoissonAlgebra k A₀) :
    P.IsClassicalLimit constantCoeff Q.reduction (X : k⟦X⟧) ↔ Q.InducesBracket P :=
  ⟨fun H => H.2.2.2.2.2, fun H => ⟨Q.reduction_surjective, Q.reduction_eq_zero_iff,
    Q.reduction_algebraMap, isSMulRegular_X Q, Q.isHausdorff, H⟩⟩

/-- A quantization is a deformation quantization with this classical limit. -/
theorem nonempty_quantization_iff (P : PoissonAlgebra k A₀) :
    Nonempty (P.Quantization A) ↔
      ∃ Q : DeformationQuantization k A₀ A, P.IsClassicalLimit constantCoeff Q.reduction (X : k⟦X⟧) :=
  ⟨fun ⟨Q⟩ => ⟨Q.toDeformationQuantization,
      (isClassicalLimit_iff_inducesBracket _ P).2 Q.inducesBracket⟩,
    fun ⟨Q, hQ⟩ => ⟨⟨Q, (isClassicalLimit_iff_inducesBracket Q P).1 hQ⟩⟩⟩

/-- **The quantizations of the source** are the `h`-adically complete algebras among those with the
classical limit. -/
theorem exists_quantization_iff_isAdicComplete (P : PoissonAlgebra k A₀) (π : A →+* A₀) :
    (∃ Q : P.Quantization A, Q.reduction = π) ↔
      P.IsClassicalLimit constantCoeff π (X : k⟦X⟧) ∧ IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A :=
  isClassicalLimit_and_isAdicComplete_iff.symm

/-- The completion of an algebra with the classical limit `(A₀, P)` is a quantization of it, with the
same reduction. -/
theorem exists_quantization_of_isClassicalLimit {P : PoissonAlgebra k A₀} {π : A →+* A₀}
    (H : P.IsClassicalLimit constantCoeff π (X : k⟦X⟧)) :
    ∃ Q : P.Quantization (Hadic.completion k A),
      ∀ a, Q.reduction (Hadic.toCompletion k A a) = π a :=
  H.exists_quantization_completion

/-- **The source's definition, for the completion.**  An algebra has the classical limit `(A₀, P)`
exactly when it embeds in its completion and the completion, which is topologically free, is a
quantization of `(A₀, P)` with the same reduction. -/
theorem isClassicalLimit_iff_exists_quantization (P : PoissonAlgebra k A₀) (π : A →+* A₀) :
    P.IsClassicalLimit constantCoeff π (X : k⟦X⟧) ↔
      Function.Injective (Hadic.toCompletion k A) ∧
        ∃ Q : P.Quantization (Hadic.completion k A),
          ∀ a, Q.reduction (Hadic.toCompletion k A a) = π a :=
  isClassicalLimit_iff_exists_quantization_completion

end Field

section Small

variable {k : Type*} [Field k]

/-- Example: the noncommutative `SmallPoisson.Quantum k` has `{x, y} = x` as classical limit. -/
theorem isClassicalLimit_small :
    (SmallPoisson.bracket k 1).IsClassicalLimit constantCoeff
      (SmallPoisson.quantization k).reduction
      (X : k⟦X⟧) :=
  ⟨(SmallPoisson.quantization k).reduction_surjective,
    (SmallPoisson.quantization k).reduction_eq_zero_iff,
    (SmallPoisson.quantization k).reduction_algebraMap,
    isSMulRegular_X (SmallPoisson.quantization k),
    (SmallPoisson.quantization k).isHausdorff,
    (SmallPoisson.inducesBracket_iff 1).mpr rfl⟩

/-- Value: the bracket of the example has `{x, y} = x`. -/
theorem bracket_x_y_small (P : PoissonAlgebra k (SmallPoisson.Classical k))
    (H : P.IsClassicalLimit constantCoeff
      (SmallPoisson.quantization k).reduction (X : k⟦X⟧)) :
    P.bracket (SmallPoisson.x k) (SmallPoisson.y k) = SmallPoisson.x k := by
  rw [bracket_eq H isClassicalLimit_small, SmallPoisson.bracket_x_y, one_smul]

/-- Non-example: `{x, y} = s x` is not the classical limit of the example for `s ≠ 1`. -/
theorem not_isClassicalLimit_small {s : k} (hs : s ≠ 1) :
    ¬ (SmallPoisson.bracket k s).IsClassicalLimit constantCoeff
      (SmallPoisson.quantization k).reduction
      (X : k⟦X⟧) := by
  intro H
  have h1 := bracket_x_y_small _ H
  rw [SmallPoisson.bracket_x_y] at h1
  refine hs ?_
  simpa [SmallPoisson.x] using congrArg (fun t : SmallPoisson.Classical k => t.snd.1) h1

/-- Non-example: the reduction has to be linear over `ℂ`, not conjugate linear. -/
theorem not_isClassicalLimit_conj (P : PoissonAlgebra ℂ (SmallPoisson.Classical ℂ)) :
    ¬ P.IsClassicalLimit ((starRingEnd ℂ).comp constantCoeff)
      (SmallPoisson.quantization ℂ).reduction (X : ℂ⟦X⟧) := by
  intro H
  have h1 := map_smul_eq H (C Complex.I) 1
  rw [Algebra.smul_def, mul_one, (SmallPoisson.quantization ℂ).reduction_algebraMap, map_one] at h1
  have h2 := congrArg TrivSqZeroExt.fst h1
  have h3 := congrArg Complex.im h2
  simp [TrivSqZeroExt.algebraMap_eq_inl] at h3
  norm_num at h3

end Small

section Torus

open Skein QuantumTorus

/-- The parameter `q = e ^ (h / 4)` of the source, a unit of `ℂ⟦h⟧`. -/
noncomputable def expQuarter : ℂ⟦X⟧ˣ where
  val := rescale (1 / 4 : ℂ) (exp ℂ)
  inv := rescale (-(1 / 4) : ℂ) (exp ℂ)
  val_inv := by
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero_apply, constantCoeff_exp, map_one]
  inv_val := by
    rw [exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero_apply, constantCoeff_exp, map_one]

/-- The integer powers of `e ^ (h / 4)` are the series `e ^ (n h / 4)`. -/
theorem coe_expQuarter_zpow (n : ℤ) :
    ((expQuarter ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = rescale (n / 4 : ℂ) (exp ℂ) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    show _ * rescale (1 / 4 : ℂ) (exp ℂ) = _
    rw [exp_mul_exp_eq_exp_add]
    congr 2
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    show _ * rescale (-(1 / 4) : ℂ) (exp ℂ) = _
    rw [exp_mul_exp_eq_exp_add]
    congr 2
    push_cast
    ring

theorem constantCoeff_expQuarter_zpow (n : ℤ) :
    constantCoeff ((expQuarter ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = 1 := by
  rw [coe_expQuarter_zpow, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

/-- Half of `n` is the coefficient of `h` in `q ^ n - q ^ (-n)`. -/
theorem exists_expQuarter_zpow_sub (n : ℤ) :
    ∃ d : ℂ⟦X⟧, ((expQuarter ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) - ((expQuarter ^ (-n) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = X * d ∧
      constantCoeff d = n / 2 := by
  obtain ⟨d, hd⟩ := X_dvd_iff.2 (show constantCoeff (((expQuarter ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) -
      ((expQuarter ^ (-n) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)) = 0 by
    rw [map_sub, constantCoeff_expQuarter_zpow, constantCoeff_expQuarter_zpow, sub_self])
  refine ⟨d, hd, ?_⟩
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_succ_X_mul, ← hd, map_sub, coe_expQuarter_zpow,
    coe_expQuarter_zpow, coeff_rescale, coeff_rescale, coeff_exp]
  simp
  ring

/-- The quantum torus at `q = e ^ (h / 4)`, over `ℂ⟦h⟧`. -/
noncomputable abbrev Torus : Type := QuantumTorus ℂ⟦X⟧ expQuarter detForm

/-- Setting `h = 0` in the quantum torus gives the Laurent polynomials in two variables. -/
noncomputable def torusReduction : Torus →+* AddMonoidAlgebra ℂ (ℤ × ℤ) :=
  letI : Algebra ℂ⟦X⟧ (AddMonoidAlgebra ℂ (ℤ × ℤ)) :=
    ((algebraMap ℂ _).comp constantCoeff).toAlgebra
  (lift (q := expQuarter) (ω := detForm) (fun a => AddMonoidAlgebra.single a (1 : ℂ))
    (fun a b => by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        constantCoeff_expQuarter_zpow, map_one, one_mul, AddMonoidAlgebra.single_mul_single,
        one_mul])
    AddMonoidAlgebra.one_def.symm).toRingHom

theorem torusReduction_algebraMap (r : ℂ⟦X⟧) :
    torusReduction (algebraMap ℂ⟦X⟧ Torus r) = algebraMap ℂ _ (constantCoeff r) :=
  letI : Algebra ℂ⟦X⟧ (AddMonoidAlgebra ℂ (ℤ × ℤ)) :=
    ((algebraMap ℂ _).comp constantCoeff).toAlgebra
  (lift (q := expQuarter) (ω := detForm) (fun a => AddMonoidAlgebra.single a (1 : ℂ))
    _ _).commutes r

theorem torusReduction_smul (r : ℂ⟦X⟧) (x : Torus) :
    torusReduction (r • x) = constantCoeff r • torusReduction x := by
  rw [Algebra.smul_def, map_mul, torusReduction_algebraMap, ← Algebra.smul_def]

theorem torusReduction_e (a : ℤ × ℤ) :
    torusReduction (e expQuarter detForm a) = AddMonoidAlgebra.single a 1 :=
  letI : Algebra ℂ⟦X⟧ (AddMonoidAlgebra ℂ (ℤ × ℤ)) :=
    ((algebraMap ℂ _).comp constantCoeff).toAlgebra
  lift_e _ _ _ a

/-- The reduction acts on the coefficients. -/
theorem coeff_torusReduction (x : Torus) (a : ℤ × ℤ) :
    (torusReduction x).coeff a = constantCoeff ((basis expQuarter detForm).repr x a) := by
  induction (Submodule.eq_top_iff'.1 (span_e (q := expQuarter) (ω := detForm)) x)
    using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [torusReduction_e, repr_e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs <;> simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [torusReduction_smul, hx]

/-- **Example.**  At `q = e ^ (h / 4)` the quantum torus, which contains the skein algebra of the
torus, has the Laurent polynomials in two variables as classical limit, with the bracket
`{e_a, e_b} = det (a, b) / 2 e_(a + b)`. -/
theorem isClassicalLimit_torus :
    ∃ P : PoissonAlgebra ℂ (AddMonoidAlgebra ℂ (ℤ × ℤ)),
      P.IsClassicalLimit constantCoeff torusReduction (X : ℂ⟦X⟧) ∧ ∀ a b,
        P.bracket (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1) =
          AddMonoidAlgebra.single (a + b) ((detForm a b : ℂ) / 2) := by
  have hreg : IsSMulRegular Torus (X : ℂ⟦X⟧) := fun x y hxy => by
    refine (basis expQuarter detForm).repr.injective (Finsupp.ext fun a => X_mul_cancel ?_)
    have h := congrArg (fun z => (basis expQuarter detForm).repr z a) hxy
    simpa using h
  have hsep : IsHausdorff (Ideal.span {(X : ℂ⟦X⟧)}) Torus := by
    refine (Hadic.isHausdorff_span_iff _).2 fun x hx =>
      (basis expQuarter detForm).repr.injective (Finsupp.ext fun a => ext fun n => ?_)
    obtain ⟨y, rfl⟩ := hx (n + 1)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_X_pow_mul', if_neg (by omega), map_zero,
      Finsupp.zero_apply, map_zero]
  have hsurj : Function.Surjective torusReduction := fun y => by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩
    | single a r =>
      exact ⟨C r • e expQuarter detForm a, by
        rw [torusReduction_smul, torusReduction_e, constantCoeff_C, AddMonoidAlgebra.smul_single,
          smul_eq_mul, mul_one]⟩
  have hker : ∀ x, torusReduction x = 0 ↔ ∃ y, x = (X : ℂ⟦X⟧) • y := fun x => by
    refine ⟨fun hx => ?_, ?_⟩
    · have h0 : ∀ a, ∃ c : ℂ⟦X⟧, (basis expQuarter detForm).repr x a = X * c := fun a =>
        X_dvd_iff.2 (by rw [← coeff_torusReduction, hx, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply])
      choose c hc using h0
      refine ⟨∑ a ∈ ((basis expQuarter detForm).repr x).support, c a • e expQuarter detForm a, ?_⟩
      rw [Finset.smul_sum]
      conv_lhs => rw [← (basis expQuarter detForm).linearCombination_repr x,
        Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hc, basis_apply, mul_smul]
    · rintro ⟨y, rfl⟩
      rw [torusReduction_smul, constantCoeff_X, zero_smul]
  obtain ⟨P, hP⟩ := exists_isClassicalLimit (fun c => ⟨C c, constantCoeff_C c⟩) hsurj hker
    torusReduction_algebraMap hreg hsep
  refine ⟨P, hP, fun a b => ?_⟩
  obtain ⟨d, hd, hd0⟩ := exists_expQuarter_zpow_sub (detForm a b)
  have h := hP.2.2.2.2.2 (e expQuarter detForm a) (e expQuarter detForm b)
    (d • e expQuarter detForm (a + b)) (by
      rw [e_mul_e, e_mul_e, add_comm b a, detForm_swap a b, ← sub_smul, hd, mul_smul])
  rwa [torusReduction_e, torusReduction_e, torusReduction_smul, torusReduction_e, hd0,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one] at h

end Torus
/-- Non-example: the power series are not their own classical limit at `h`, as `h` does not go
to zero. -/
theorem not_isClassicalLimit_id (P : PoissonAlgebra ℚ⟦X⟧ ℚ⟦X⟧) :
    ¬ P.IsClassicalLimit (RingHom.id ℚ⟦X⟧) (RingHom.id ℚ⟦X⟧) (X : ℚ⟦X⟧) := fun H =>
  X_ne_zero (algebraMap_parameter_eq_zero H)

/-- Non-example: the integers modulo four have no classical limit at `2`, as `2` kills `2`. -/
theorem not_isClassicalLimit_zmod_four (P : PoissonAlgebra ℤ (ZMod 2)) :
    ¬ P.IsClassicalLimit (RingHom.id ℤ) (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))
      (2 : ℤ) := fun H =>
  absurd (eq_zero_of_smul_eq_zero H (z := (2 : ZMod 4)) (by decide)) (by decide)

/-- Non-example: with the Laurent series as a second factor the power series have no classical limit
at `h`, as every power of `h` divides `(0, 1)`. -/
theorem not_isClassicalLimit_prod_fractionRing (P : PoissonAlgebra ℚ ℚ)
    (π : ℚ⟦X⟧ × FractionRing ℚ⟦X⟧ →+* ℚ) :
    ¬ P.IsClassicalLimit constantCoeff π (X : ℚ⟦X⟧) := fun H => by
  have hX : ∀ n : ℕ, algebraMap ℚ⟦X⟧ (FractionRing ℚ⟦X⟧) X ^ n ≠ 0 := fun n =>
    pow_ne_zero n (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero X_ne_zero))
  refine one_ne_zero (congrArg Prod.snd (eq_zero_of_forall_pow_smul H
    (x := ((0 : ℚ⟦X⟧), (1 : FractionRing ℚ⟦X⟧))) fun n =>
      ⟨(0, (algebraMap ℚ⟦X⟧ (FractionRing ℚ⟦X⟧) X ^ n)⁻¹), ?_⟩))
  refine Prod.ext (smul_zero _).symm ?_
  rw [Prod.smul_snd, Algebra.smul_def, map_pow, mul_inv_cancel₀ (hX n)]

/-- Example off formal power series: Laurent polynomials in `T` have `ℚ` as classical limit at
`T - 1`, with the zero bracket. -/
theorem isClassicalLimit_laurent (P : PoissonAlgebra ℚ ℚ) (hP : P.bracket = 0) :
    P.IsClassicalLimit (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1)
      (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1) (LaurentPolynomial.T 1 - 1) := by
  have hreg : IsSMulRegular (LaurentPolynomial ℚ) (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℚ) := by
    refine fun a b hab => mul_left_cancel₀ (sub_ne_zero.2 fun h => ?_) hab
    rw [← LaurentPolynomial.T_zero] at h
    exact one_ne_zero (AddMonoidAlgebra.single_left_injective (R := ℚ) one_ne_zero h)
  refine ⟨fun c => ⟨LaurentPolynomial.C c, LaurentPolynomial.eval₂_C _ _ c⟩, fun p => ⟨fun hp => ?_,
    ?_⟩, fun _ => rfl, hreg, ?_, fun a b z hz => ?_⟩
  · obtain ⟨n, q, hq⟩ := p.exists_T_pow
    have h1 : q.IsRoot 1 := by
      have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1) hq
      rw [map_mul, hp, zero_mul, LaurentPolynomial.eval₂_toLaurent] at h
      exact h
    obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.2 h1
    refine ⟨Polynomial.toLaurent q' * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
    have hp' : p = Polynomial.toLaurent q * LaurentPolynomial.T (-(n : ℤ)) := by
      rw [hq, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        mul_one]
    rw [smul_eq_mul, hp', hq', map_mul, map_sub, Polynomial.toLaurent_X, map_one, map_one,
      mul_assoc]
  · rintro ⟨q, rfl⟩
    simp
  · have := IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℚ))
      (LaurentPolynomial ℚ) inferInstance
    refine IsHausdorff.of_isDomain _ fun h => ?_
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 ((Ideal.eq_top_iff_one _).1 h)
    simpa using congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1) hq
  · have hz0 : z = 0 := hreg (by simpa [mul_comm b a] using hz.symm)
    simp [hz0, hP]

end PoissonAlgebra.ClassicalLimitSanity
