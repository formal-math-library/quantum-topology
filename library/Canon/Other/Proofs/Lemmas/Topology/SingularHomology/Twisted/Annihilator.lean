import Canon.Other.Proofs.Lemmas.Algebra.Laurent.TorsionModule
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.CoefficientSequence
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Convex
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistOfCocycle

/-!
# Surjectivity of `T - 1` on twisted homology

For the twist of an integral cocycle with `T` as unit, `T - 1` is surjective on the twisted
homology of a set whose rational homology vanishes in that degree, and in degree one as soon as
the rational cycles on which the cocycle vanishes bound; integral hypotheses suffice. It passes
to the pair with a path-connected subset that has a path of value one, and then the homology
groups are killed by one palindromic polynomial.
-/

noncomputable section

open scoped LaurentPolynomial
open Finsupp LaurentPolynomial

namespace Canon

namespace EdgeTwist

variable {X : Type} [TopologicalSpace X]

/-- Twists with the same units are equal. -/
lemma eq_of_val_eq {R : Type} [CommRing R] {θ η : EdgeTwist X R} (h : ∀ σ, θ.val σ = η.val σ) :
    θ = η := by
  cases θ; cases η
  simp only [EdgeTwist.mk.injEq]
  exact funext h

/-- The trivial twist read in another ring is trivial. -/
lemma trivial_mapRing {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') :
    (EdgeTwist.trivial X R).mapRing f = EdgeTwist.trivial X R' :=
  eq_of_val_eq fun _ ↦ map_one _

end EdgeTwist

/-- The variable as a unit of the Laurent polynomials. -/
def laurentTUnit (R : Type) [CommRing R] : R[T;T⁻¹]ˣ := (isUnit_T (R := R) 1).unit

/-- The powers of the variable as units. -/
lemma val_laurentTUnit_zpow (R : Type) [CommRing R] (n : ℤ) :
    ((laurentTUnit R ^ n : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, T_add]; rfl
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add]
    congr 1
    refine ((laurentTUnit R).eq_inv_of_mul_eq_one_left ?_).symm
    show T 1 * T (-1) = (1 : R[T;T⁻¹])
    rw [← T_add]; simp

/-- The value at `1` of a rational Laurent polynomial. -/
def evalOne : ℚ[T;T⁻¹] →+* ℚ := eval₂ (RingHom.id ℚ) (1 : ℚˣ)

lemma evalOne_T (n : ℤ) : evalOne (T n) = 1 := by simp [evalOne]

lemma evalOne_C (r : ℚ) : evalOne (C r) = r := by simp [evalOne]

/-- A Laurent polynomial is its value at `1` up to a multiple of `T - 1`. -/
lemma T_sub_one_dvd_sub_evalOne (r : ℚ[T;T⁻¹]) : (T 1 - 1 : ℚ[T;T⁻¹]) ∣ r - C (evalOne r) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (C (evalOne p) + C (evalOne q)) =
      (p - C (evalOne p)) + (q - C (evalOne q)) by ring]
    exact dvd_add hp hq
  | C_mul_T n a =>
    rw [map_mul, evalOne_T, evalOne_C, mul_one, show C a * T n - C a = C a * (T n - 1) by ring]
    refine dvd_mul_of_dvd_right ?_ _
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show (T ((k : ℤ) + 1) - 1 : ℚ[T;T⁻¹]) = T k * (T 1 - 1) + (T k - 1) by rw [T_add]; ring]
      exact dvd_add (dvd_mul_left _ _) ih
    | pred k ih =>
      rw [show (T (-(k : ℤ) - 1) - 1 : ℚ[T;T⁻¹]) =
          -(T (-(k : ℤ) - 1) * (T 1 - 1)) + (T (-(k : ℤ)) - 1) by
        rw [mul_sub, ← T_add, mul_one, sub_add_cancel]; ring]
      exact dvd_add (dvd_mul_left _ _).neg_right ih

/-- The Laurent polynomials vanishing at `1` are the multiples of `T - 1`. -/
lemma ker_evalOne : RingHom.ker evalOne = Ideal.span {(T 1 - 1 : ℚ[T;T⁻¹])} := by
  refine le_antisymm (fun r hr ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  · rw [Ideal.mem_span_singleton]
    simpa [RingHom.mem_ker.1 hr] using T_sub_one_dvd_sub_evalOne r
  · simp [evalOne_T]

lemma evalOne_surjective : Function.Surjective evalOne := fun r ↦ ⟨C r, evalOne_C r⟩

lemma T_one_sub_one_ne_zero : (T 1 - 1 : ℚ[T;T⁻¹]) ≠ 0 := fun h ↦ by
  rw [sub_eq_zero, ← T_zero] at h
  have h' : (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) : ℚ[T;T⁻¹]) =
      AddMonoidAlgebra.single 0 1 := h
  simpa using AddMonoidAlgebra.single_left_injective one_ne_zero h'

/-- The derivative at `1` of a rational Laurent polynomial. -/
def derivOne : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ :=
  (linearCombination ℚ fun n : ℤ ↦ (n : ℚ)).comp (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

lemma derivOne_C_mul_T (r : ℚ) (n : ℤ) : derivOne (C r * T n) = r * n := by
  rw [← single_eq_C_mul_T]
  show linearCombination ℚ (fun n : ℤ ↦ (n : ℚ)) (Finsupp.single n r) = r * n
  simp

/-- The derivative at `1` of a product with `T ^ n - 1`. -/
lemma derivOne_mul_T_sub_one (a : ℚ[T;T⁻¹]) (n : ℤ) :
    derivOne (a * (T n - 1)) = evalOne a * n := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | C_mul_T m r =>
    rw [mul_sub, mul_one, mul_assoc, ← T_add, map_sub, derivOne_C_mul_T, derivOne_C_mul_T, map_mul,
      evalOne_C, evalOne_T]
    push_cast
    ring

namespace EdgeTwist

variable {X : Type} [TopologicalSpace X] {φ : SingularSimplex X 1 → ℤ}
  (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0)

/-- The twist of a cocycle read in another ring is that of the image of the unit. -/
lemma ofCocycle_mapRing {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : Rˣ) :
    (EdgeTwist.ofCocycle u φ hφ).mapRing f = EdgeTwist.ofCocycle (Units.map f.toMonoidHom u) φ hφ :=
  eq_of_val_eq fun σ ↦ map_zpow (Units.map f.toMonoidHom) u (φ σ)

/-- At `T = 1` the twist of a cocycle is trivial. -/
lemma ofCocycle_mapRing_evalOne :
    (EdgeTwist.ofCocycle (laurentTUnit ℚ) φ hφ).mapRing evalOne = EdgeTwist.trivial X ℚ := by
  refine eq_of_val_eq fun σ ↦ Units.ext ?_
  show evalOne ((laurentTUnit ℚ ^ φ σ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = 1
  rw [val_laurentTUnit_zpow, evalOne_T]

/-- At `T = 1` a twisted one-cycle has value zero under the cocycle. -/
lemma linearCombination_mapCoeffs_evalOne {c : TwistedChains X ℚ[T;T⁻¹] 1}
    (hc : (EdgeTwist.ofCocycle (laurentTUnit ℚ) φ hφ).boundary 0 c = 0) :
    linearCombination ℚ (fun σ ↦ (φ σ : ℚ)) (mapCoeffs evalOne 1 c) = 0 := by
  set θ := EdgeTwist.ofCocycle (laurentTUnit ℚ) φ hφ
  let aug : TwistedChains X ℚ[T;T⁻¹] 0 →ₗ[ℚ[T;T⁻¹]] ℚ[T;T⁻¹] := linearCombination _ fun _ ↦ 1
  have key : ∀ z : TwistedChains X ℚ[T;T⁻¹] 1,
      linearCombination ℚ (fun σ ↦ (φ σ : ℚ)) (mapCoeffs evalOne 1 z) =
        derivOne (aug (θ.boundary 0 z)) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single σ a =>
      conv_rhs => rw [← smul_single_one σ a, map_smul (θ.boundary 0), map_smul aug]
      rw [mapCoeffs_single, linearCombination_single, θ.boundary_single_one, θ.height_vertex_one]
      simp only [aug, map_sub, map_smul, linearCombination_single, smul_eq_mul, mul_one]
      rw [show ((θ.val σ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = T (φ σ) from val_laurentTUnit_zpow ℚ _,
        derivOne_mul_T_sub_one]
  rw [key, hc, map_zero, map_zero]

variable {A : Set X} {k : ℕ}

/-- `T - 1` is surjective on classes as soon as every cycle bounds at `T = 1`. -/
theorem surjective_T_sub_one_smul_of_forall
    (h : ∀ z ∈ relCycles (EdgeTwist.ofCocycle (laurentTUnit ℚ) φ hφ).boundary
        (twistedWithin ℚ[T;T⁻¹] A) (fun _ ↦ ⊥) k,
      ∃ w ∈ twistedWithin ℚ A (k + 1),
        (EdgeTwist.trivial X ℚ).boundary k w = mapCoeffs evalOne k z) :
    Function.Surjective fun z : (EdgeTwist.ofCocycle (laurentTUnit ℚ) φ hφ).Homology A k ↦
      (T 1 - 1 : ℚ[T;T⁻¹]) • z := by
  set θ := EdgeTwist.ofCocycle (laurentTUnit ℚ) φ hφ
  intro z
  have h0 : θ.changeRing evalOne A ∅ k (θ.homologyEquivEmpty A k z) = 0 := by
    obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective z
    obtain ⟨w, hw, hdw⟩ := h c hc
    refine relClass_eq_zero.2 ⟨w, hw, ?_⟩
    rw [← ofCocycle_mapRing_evalOne hφ] at hdw
    show mapCoeffs evalOne k c - (θ.mapRing evalOne).boundary k w ∈ twistedWithin ℚ ∅ k
    rw [hdw, sub_self]
    exact zero_mem _
  obtain ⟨w, hw⟩ := ((θ.exists_coefficient_connecting evalOne_surjective ker_evalOne
    T_one_sub_one_ne_zero (Set.empty_subset A) k).1 _).1 h0
  exact ⟨(θ.homologyEquivEmpty A k).symm w, (θ.homologyEquivEmpty A k).injective
    (by simpa using hw)⟩

/-- Where the rational homology vanishes, `T - 1` is surjective on twisted homology. -/
theorem surjective_T_sub_one_smul_of_subsingleton
    (h : Subsingleton ((EdgeTwist.trivial X ℚ).Homology A k)) :
    Function.Surjective fun z : (EdgeTwist.ofCocycle (laurentTUnit ℚ) φ hφ).Homology A k ↦
      (T 1 - 1 : ℚ[T;T⁻¹]) • z := by
  refine surjective_T_sub_one_smul_of_forall hφ fun z hz ↦ ?_
  have hmem : mapCoeffs evalOne k z ∈ relCycles (EdgeTwist.trivial X ℚ).boundary
      (twistedWithin ℚ A) (fun _ ↦ ⊥) k := by
    rw [← ofCocycle_mapRing_evalOne hφ]
    exact mapsTo_relCycles (mapCoeffs evalOne) (fun _ _ hc ↦ mapCoeffs_mem_within evalOne hc)
      (fun _ c hc ↦ by rw [(Submodule.mem_bot _).1 hc, map_zero]; exact zero_mem _)
      (boundary_mapCoeffs _ evalOne) hz
  obtain ⟨w, hw, hw'⟩ := relClass_eq_zero.1
    (h.elim (relClass _ _ _ k ⟨_, hmem⟩) 0)
  exact ⟨w, hw, (sub_eq_zero.1 ((Submodule.mem_bot ℚ).1 hw')).symm⟩

/-- In degree one `T - 1` is surjective as soon as the rational cycles on which the cocycle
vanishes bound. -/
theorem surjective_T_sub_one_smul_one
    (h : ∀ z ∈ twistedWithin ℚ A 1, (EdgeTwist.trivial X ℚ).boundary 0 z = 0 →
      linearCombination ℚ (fun σ ↦ (φ σ : ℚ)) z = 0 →
      ∃ w ∈ twistedWithin ℚ A 2, (EdgeTwist.trivial X ℚ).boundary 1 w = z) :
    Function.Surjective fun z : (EdgeTwist.ofCocycle (laurentTUnit ℚ) φ hφ).Homology A 1 ↦
      (T 1 - 1 : ℚ[T;T⁻¹]) • z := by
  refine surjective_T_sub_one_smul_of_forall hφ fun z hz ↦ ?_
  have hd := (Submodule.mem_bot ℚ[T;T⁻¹]).1 hz.2
  refine h _ (mapCoeffs_mem_within _ hz.1) ?_ (linearCombination_mapCoeffs_evalOne hφ hd)
  rw [← ofCocycle_mapRing_evalOne hφ, ← boundary_mapCoeffs, hd, map_zero]

omit hφ in
/-- Where the integral homology vanishes, so does the rational. -/
theorem subsingleton_rat_homology (h : Subsingleton ((EdgeTwist.trivial X ℤ).Homology A k)) :
    Subsingleton ((EdgeTwist.trivial X ℚ).Homology A k) := by
  have key : ∀ y : ((EdgeTwist.trivial X ℤ).mapRing (algebraMap ℤ ℚ)).PairHomology A ∅ k,
      y = 0 := fun y ↦ by
    obtain ⟨s, z, hs, hz⟩ :=
      (EdgeTwist.trivial X ℤ).exists_changeRing_eq_smul (nonZeroDivisors ℤ) y
    rw [show z = 0 from ((EdgeTwist.trivial X ℤ).homologyEquivEmpty A k).symm.injective
      (h.elim _ _), map_zero] at hz
    exact (smul_eq_zero.1 hz.symm).resolve_left
      (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hs))
  rw [← trivial_mapRing (algebraMap ℤ ℚ)]
  exact ⟨fun a b ↦ ((EdgeTwist.trivial X ℤ).mapRing (algebraMap ℤ ℚ)).homologyEquivEmpty A k
    |>.injective ((key _).trans (key _).symm)⟩

omit hφ in
/-- Rational cycles on which the cocycle vanishes bound when the integral ones do. -/
theorem exists_boundary_of_int
    (h : ∀ z ∈ twistedWithin ℤ A 1, (EdgeTwist.trivial X ℤ).boundary 0 z = 0 →
      linearCombination ℤ φ z = 0 →
      ∃ w ∈ twistedWithin ℤ A 2, (EdgeTwist.trivial X ℤ).boundary 1 w = z)
    {z : TwistedChains X ℚ 1} (hz : z ∈ twistedWithin ℚ A 1)
    (hd : (EdgeTwist.trivial X ℚ).boundary 0 z = 0)
    (hv : linearCombination ℚ (fun σ ↦ (φ σ : ℚ)) z = 0) :
    ∃ w ∈ twistedWithin ℚ A 2, (EdgeTwist.trivial X ℚ).boundary 1 w = z := by
  obtain ⟨s, z₀, hs, hsupp, heq⟩ :=
    exists_mapCoeffs_eq_smul (R := ℤ) (R' := ℚ) (nonZeroDivisors ℤ) z
  have hinj : ∀ {n : ℕ}, Function.Injective (mapCoeffs (X := X) (algebraMap ℤ ℚ) n) :=
    fun {n} a b hab ↦ Finsupp.ext fun σ ↦ Int.cast_injective (α := ℚ)
      (DFunLike.congr_fun hab σ)
  have hd0 : (EdgeTwist.trivial X ℤ).boundary 0 z₀ = 0 := hinj (by
    rw [boundary_mapCoeffs, heq, map_zero, trivial_mapRing, map_smul, hd, smul_zero])
  have hlc : ∀ c : TwistedChains X ℤ 1, ((linearCombination ℤ φ c : ℤ) : ℚ) =
      linearCombination ℚ (fun σ ↦ (φ σ : ℚ)) (mapCoeffs (algebraMap ℤ ℚ) 1 c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, Int.cast_add, hx, hy]
    | single σ a =>
      rw [mapCoeffs_single, linearCombination_single, linearCombination_single]
      simp
  have hv0 : linearCombination ℤ φ z₀ = 0 := Int.cast_injective (α := ℚ) (by
    rw [hlc, heq, map_smul, hv, smul_zero, Int.cast_zero])
  obtain ⟨w, hw, hdw⟩ := h z₀ (fun σ hσ ↦ hz (hsupp hσ)) hd0 hv0
  refine ⟨((s : ℚ)⁻¹) • mapCoeffs (algebraMap ℤ ℚ) 2 w,
    Submodule.smul_mem _ _ (mapCoeffs_mem_within _ hw), ?_⟩
  rw [map_smul, ← trivial_mapRing (algebraMap ℤ ℚ), ← boundary_mapCoeffs, hdw, heq]
  exact inv_smul_smul₀ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hs)) z

end EdgeTwist

end Canon

end
