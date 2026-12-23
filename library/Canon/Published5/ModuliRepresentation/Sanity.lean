/-
Tests for the ∗-representations of the quantum moduli space of a punctured surface.
-/
import Canon.Lemmas.Published5.ModuliRepresentation
import Canon.Lemmas.Published5.SchwartzAction.Maximal
import Canon.Published5.ModuliRepresentation
import Canon.Published5.QuantumFunctions.Sanity
import Canon.QuantumTeichmuller.MappingClassOperator.Sanity
import Canon.RepresentationTheory.ProjectiveUnitary

/-!
# Tests for the ∗-representations of the quantum moduli space

* A ∗-representation is determined by its Schwartz spaces (`eq_of_schwartzSpace_eq`), and none has
  larger ones than another (`eq_of_schwartzSpace_le`).  The mapping classes that fix the central
  character have a projective unitary representation on them (`exists_isProjectiveUnitary`), which
  moves the functions by the mapping class (`apply_mappingClass`).  Sums of monomials act by symmetric
  operators (`isSymmetric_of_sum`).
* Values: in the two copies of the ring of functions the parameter `q` is `exp (π i ħ)` and
  `exp (π i / ħ)` (`apply_parameter`), and the function of a puncture with the value `λ` is
  `exp (-λ)` and `exp (-λ / ħ)` (`apply_cuspFraction`).
* Example: the torus with one puncture, for every `ħ` and every central character (`torus_exists`).
* Failure: with the two copies exchanged it is no representation (`not_exists_swap`).
-/

noncomputable section

open FareySet FareySet.IdealTriangulation Published5.SchwartzAction Skein.QuantumTorus
open scoped TensorProduct LaurentPolynomial

namespace Published5.ModuliRepresentationTests

section General

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {κ : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : NondegenerateTriangulation G p κ ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}
  {hW : ∀ T : NondegenerateTriangulation G p κ ι, T.1.IsHeisenbergRepresentation ħ lam (W T)}

/-- Property: a ∗-representation is determined by its Schwartz spaces. -/
theorem eq_of_schwartzSpace_eq {R R' : ModuliRepresentation hW}
    (h : R.schwartzSpace = R'.schwartzSpace) : R = R' := by
  have h2 (T) (x : V T) (hx : x ∈ R.schwartzSpace T) (hx' : x ∈ R'.schwartzSpace T) a :=
    R.apply_eq_of_mem R' hx hx' a
  cases R
  cases R'
  cases h
  congr
  exact funext fun T => RingHom.ext fun a => LinearMap.ext fun x =>
    Subtype.ext (h2 T x x.2 x.2 a)

/-- Property: the Schwartz spaces are maximal, so those of a ∗-representation do not lie in larger ones
of another. -/
theorem eq_of_schwartzSpace_le {R R' : ModuliRepresentation hW}
    (h : R.schwartzSpace ≤ R'.schwartzSpace) : R' = R :=
  eq_of_schwartzSpace_eq (R.maximal R'.isStarRepresentation
    ⟨fun hR z hz => (R'.flip hR ⟨z, hz⟩).1, fun hT J hJ z hz => (R'.transport hT J hJ ⟨z, hz⟩).1⟩
    fun T z => ⟨h T z.2, R'.apply_eq_of_mem R (h T z.2) z.2⟩)

/-- Property: the operator of a mapping class preserves the Schwartz space, and the mapping class
moves the functions, by some lift to the Farey set. -/
theorem apply_mappingClass (R : ModuliRepresentation hW) {T : NondegenerateTriangulation G p κ ι}
    {φ : S ≃ₜ S} {u : V T →L[ℂ] V T} (hu : IsMappingClassIntertwiner hW T φ u) :
    ∃ Φ : orderNormalizer G C, IsSymmetryOver p κ φ Φ ∧ ∀ z : R.schwartzSpace T,
      ∃ hz : u z ∈ R.schwartzSpace T, ∀ Ψ, IsMappingClassAction formalParameter Φ Ψ →
        ∀ A A' B B' : QuantumFunctions G p κ ι, A'.1 = Ψ A.1 → B'.1 = Ψ B.1 →
          (R.action T (A' ⊗ₜ B') ⟨u z, hz⟩ : V T) = u (R.action T (A ⊗ₜ B) z) := by
  obtain ⟨T', σ, Φ, J, K, w, hΦ, hT', hK, hJ, rfl⟩ := hu
  refine ⟨Φ, hΦ, fun z => ?_⟩
  obtain ⟨hz, h1⟩ := R.transport hT' J hJ z
  obtain ⟨hz', h2⟩ := R.flip hK ⟨J z, hz⟩
  exact ⟨hz', fun Ψ hΨ A A' B B' hA hB => (h2 _).trans (congrArg K (h1 Ψ hΨ A A' B B' hA hB))⟩

/-- Property: the mapping classes that fix the central character have a projective unitary
representation on `V T` that preserves the Schwartz space. -/
theorem exists_isProjectiveUnitary (R : ModuliRepresentation hW)
    (T : NondegenerateTriangulation G p κ ι) (Γ : Subgroup (S ≃ₜ S))
    (hΓ : ∀ φ ∈ Γ, ∃ Φ : orderNormalizer G C,
      IsSymmetryOver p κ φ Φ ∧ ∀ d, lam ((Φ : Equiv.Perm C) d) = lam d) :
    ∃ ρ : Γ → unitary (V T →L[ℂ] V T), Representation.IsProjectiveUnitary ρ ∧
      ∀ φ : Γ, IsMappingClassIntertwiner hW T (φ : S ≃ₜ S) (ρ φ : V T →L[ℂ] V T) ∧
        ∀ z : R.schwartzSpace T, (ρ φ : V T →L[ℂ] V T) z ∈ R.schwartzSpace T := by
  choose Φ hΦ hlam using fun φ : Γ => hΓ φ φ.2
  choose u hu using fun φ => R.exists_mappingClass T (hΦ φ) (hlam φ)
  refine ⟨fun φ => ⟨u φ, (R.projective (hu φ) (hu 1) (hu (φ * 1))).1⟩, fun φ ψ => ?_,
    fun φ => ⟨hu φ, fun z => ?_⟩⟩
  · obtain ⟨z, hz⟩ := (R.projective (hu φ) (hu ψ) (hu (φ * ψ))).2
    refine ⟨z⁻¹, ?_⟩
    change u φ * u ψ = ((z⁻¹ : Circle) : ℂ) • u (φ * ψ)
    rw [hz, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
  · obtain ⟨_, -, h⟩ := apply_mappingClass R (hu φ)
    exact (h z).1

set_option maxHeartbeats 1000000 in
-- The conjugation of functions is unfolded to that of the quantum space.
/-- Property: a function that is a sum of monomials in the coordinates of a triangulation acts by
symmetric operators. -/
theorem isSymmetric_of_sum (R : ModuliRepresentation hW) (T : NondegenerateTriangulation G p κ ι)
    {A : QuantumFunctions G p κ ι} {s : Finset _}
    (hA : A.1.1 T.1 = toFractionField formalParameter T.1.edgeFormInner
      (∑ k ∈ s, e formalParameter T.1.edgeFormInner k)) :
    (R.action T (A ⊗ₜ 1)).IsSymmetric ∧ (R.action T (1 ⊗ₜ A)).IsSymmetric := by
  have hs (r : ℤ[T;T⁻¹] → ℤ[T;T⁻¹]) (h0 : r 0 = 0) (h1 : r 1 = 1) :
      ((Finsupp.indicator s fun _ _ => 1).sum fun k c =>
        r c • e formalParameter T.1.edgeFormInner k) =
      ∑ k ∈ s, e formalParameter T.1.edgeFormInner k := by
    rw [Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _ (by simp [h0])]
    exact Finset.sum_congr rfl fun k hk => by simp [Finsupp.indicator_of_mem hk, h1]
  have hsum := hA.trans (congrArg (fun x => toFractionField formalParameter T.1.edgeFormInner x)
    (hs (fun r => r) rfl rfl).symm)
  have hconj := (QuantumFunctionsTests.conj_sum T.1 (A := A.1) hsum).trans
    ((congrArg (fun x => toFractionField formalParameter T.1.edgeFormInner x)
      (hs (fun r => LaurentPolynomial.invert r) (map_zero _) (map_one _))).trans hA.symm)
  have hstar : star A = A :=
    (QuantumFunctionsTests.existsUnique_laurent T).2 (star A) A hconj
  have h1 (a) (x y : R.schwartzSpace T) := (R.isStarRepresentation T).inner_apply a x y
  exact ⟨fun x y => by simpa [hstar] using h1 (A ⊗ₜ 1) x y,
    fun x y => by simpa [hstar] using h1 (1 ⊗ₜ A) x y⟩

/-- Value: the parameter `q` is the number `exp (π i ħ)` in the first copy of the functions and
`exp (π i / ħ)` in the second. -/
theorem apply_parameter (R : ModuliRepresentation hW) (T : NondegenerateTriangulation G p κ ι)
    {A : QuantumFunctions G p κ ι} (hA : A.1 = (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • 1) :
    R.action T (A ⊗ₜ 1) = Complex.exp (Real.pi * ħ * Complex.I) • 1 ∧
      R.action T (1 ⊗ₜ A) = Complex.exp (Real.pi / ħ * Complex.I) • 1 := by
  have h1 := R.apply_monomial T (A := A) (r := LaurentPolynomial.T 1) (k := 0) (θ := 0) ?_ ?_
  · have h2 (c : ℂ) : phaseHom c (LaurentPolynomial.T 1) = Complex.exp (Real.pi * c * Complex.I) :=
      phaseHom_formalParameter c
    simpa [div_eq_mul_inv, h2] using h1
  · rw [hA, e_zero, map_smul, map_one]
    rfl
  · intro t
    simp [Function.extend_zero, (hW T).map_zero, ← Pi.zero_def]

/-- Value: on a surface without boundary the function of a puncture, the product of the coordinates
of the edges that end there, is the number `exp (-λ)` in the first copy and `exp (-λ / ħ)` in the
second, for the value `λ` of the central character. -/
theorem apply_cuspFraction (R : ModuliRepresentation hW) (T : NondegenerateTriangulation G p κ ι)
    (hT : ∀ i, T.1.IsInnerEdge i) (c : C) {A : QuantumFunctions G p κ ι}
    (hA : A.1.1 T.1 = T.1.cuspFraction formalParameter c) :
    R.action T (A ⊗ₜ 1) = Complex.exp (-lam c) • 1 ∧
      R.action T (1 ⊗ₜ A) = Complex.exp (-lam c / ħ) • 1 := by
  have h1 := R.apply_monomial T (A := A) (r := 1) (k := fun i => T.1.cuspEndCount c i.1)
    (θ := lam c) ?_ ?_
  · simpa [div_eq_mul_inv, mul_comm] using h1
  · rw [hA, one_smul]
    rfl
  · intro t
    have h2 : (fun i : ι => ((Function.extend (Subtype.val : {i // T.1.IsInnerEdge i} → ι)
        (fun i => (T.1.cuspEndCount c i.1 : ℤ)) 0 i : ℤ) : ℝ)) =
        fun i => (T.1.cuspEndCount c i : ℝ) := by
      funext i
      rw [show i = (⟨i, hT i⟩ : {i // T.1.IsInnerEdge i}).1 from rfl,
        Subtype.val_injective.extend_apply]
      simp
    rw [h2, (hW T).map_endCount hT c t]

/-- Every surface without boundary has a ∗-representation for `ħ > 0`. -/
theorem exists_moduliRepresentation (hħ : 0 < ħ)
    (hin : ∀ (T : IdealTriangulation G p κ ι) i, T.IsInnerEdge i)
    (hW : ∀ T : NondegenerateTriangulation G p κ ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T)) : Nonempty (ModuliRepresentation hW) :=
  nonempty_moduliRepresentation hħ hin hW

/-- The Schwartz spaces are not zero. -/
theorem exists_ne_zero (R : ModuliRepresentation hW) (T : NondegenerateTriangulation G p κ ι) :
    ∃ z : R.schwartzSpace T, (z : V T) ≠ 0 := by
  obtain ⟨x, F, hx, hF⟩ := (hW T).exists_isEntireOrbit
  exact ⟨⟨x, R.entireVectors_le T ⟨F, hF⟩⟩, hx⟩

/-- Failure: with the two copies of the functions exchanged it is no representation, unless the two
values of `q` agree. -/
theorem not_exists_swap [Nonempty (NondegenerateTriangulation G p κ ι)]
    (hħ : Complex.exp (Real.pi * ħ * Complex.I) ≠ Complex.exp (Real.pi / ħ * Complex.I))
    (R : ModuliRepresentation hW) : ¬ ∃ R' : ModuliRepresentation hW,
      ∀ (T) (x : V T) (hx : x ∈ R.schwartzSpace T) (hx' : x ∈ R'.schwartzSpace T) (A B),
        (R'.action T (A ⊗ₜ B) ⟨x, hx'⟩ : V T) = R.action T (B ⊗ₜ A) ⟨x, hx⟩ := by
  rintro ⟨R', h⟩
  obtain ⟨T⟩ := ‹Nonempty (NondegenerateTriangulation G p κ ι)›
  obtain ⟨x, F, hx, hF⟩ := (hW T).exists_isEntireOrbit
  have h1 := h T x (R.entireVectors_le T ⟨F, hF⟩) (R'.entireVectors_le T ⟨F, hF⟩)
    QuantumFunctions.parameter 1
  rw [(apply_parameter R T rfl).2, (apply_parameter R' T rfl).1] at h1
  exact hħ (smul_left_injective ℂ hx h1)

end General

section Torus

open FareySet.Modular MappingClassOperatorTests

/-- The triangulations of the torus with one puncture. -/
abbrev TorusTriangulation : Type :=
  NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
    (modelCusp torusGroup Cusp (Fin 3)) (Fin 3)

/-- The functions on the quantum moduli space of the torus with one puncture. -/
abbrev TorusFunctions : Type :=
  QuantumFunctions torusGroup (modelProj torusGroup Cusp (Fin 3))
    (modelCusp torusGroup Cusp (Fin 3)) (Fin 3)

/-- Example: on the torus with one puncture, for every `ħ` and every central character `a`, there is
a ∗-representation on the Hilbert space `L²(ℝ)`.  In the two copies of the functions the parameter
`q` is `exp (π i ħ)` and `exp (π i / ħ)`, and the function of the puncture is `exp (-a)` and
`exp (-a / ħ)`. -/
theorem torus_exists {ħ : ℝ} (hħ : 0 < ħ) (a : ℝ) :
    ∃ (W : TorusTriangulation → (Fin 3 → ℝ) →
          Schrodinger.L2 (Fin 1) →L[ℂ] Schrodinger.L2 (Fin 1))
      (hW : ∀ T : TorusTriangulation, T.1.IsHeisenbergRepresentation ħ (fun _ => a) (W T))
      (R : ModuliRepresentation hW) (T : TorusTriangulation) (A B : TorusFunctions),
      A.1 = (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • 1 ∧
        B.1.1 T.1 = T.1.cuspFraction formalParameter infty ∧
        R.action T (A ⊗ₜ 1) = Complex.exp (Real.pi * ħ * Complex.I) • 1 ∧
        R.action T (1 ⊗ₜ A) = Complex.exp (Real.pi / ħ * Complex.I) • 1 ∧
        R.action T (B ⊗ₜ 1) = Complex.exp (-a) • 1 ∧
        R.action T (1 ⊗ₜ B) = Complex.exp (-a / ħ) • 1 := by
  obtain ⟨W, hW⟩ := torus_exists_representations hħ.ne' a
  have hW' := fun T => (isHeisenbergRepresentation_hilbert_iff.1 (hW T)).2
  have R := (nonempty_moduliRepresentation hħ torus_inner hW').some
  let T : TorusTriangulation := ⟨puncturedTorus, torus_isNondegenerate⟩
  obtain ⟨B, hB, -⟩ := QuantumFunctionsTests.exists_cuspFunction (ι := Fin 3) torus_inner infty
  have h1 := apply_parameter R T (A := QuantumFunctions.parameter) rfl
  have h2 := apply_cuspFraction R T (torus_inner _) infty (hB T.1)
  exact ⟨W, hW', R, T, QuantumFunctions.parameter, B, rfl, hB T.1, h1.1, h1.2, h2.1, h2.2⟩

end Torus

end Published5.ModuliRepresentationTests

end
