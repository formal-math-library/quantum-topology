import Canon.Topology.Knot.FiniteType.KnotAlgebra
import Canon.Topology.Knot.FiniteType.LieWeightSystem
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open LaurentPolynomial
open scoped TensorProduct

noncomputable section

namespace KnotAlgebraSanity

/-- Degenerate case: if `A` is nontrivial then so is the algebra `I` of invariants, since the
unknot exists and tells the constants `1` and `0` apart. -/
theorem knotInvariantAlgebra_nontrivial
    {A : Type*} [CommRing A] [Nontrivial A] : Nontrivial (KnotInvariantAlgebra A) := by
  refine ⟨1, 0, fun e => ?_⟩
  have atUnknot : (1 : A) = 0 := congrFun e KnotType.unknot
  exact one_ne_zero atUnknot

/-- Sending an invariant `v` to its value `v(O)` on the unknot defines an `A`-algebra map
`I →ₐ[A] A`, and this map is onto. -/
theorem knotInvariantAlgebra_evalUnknot
    {A : Type*} [CommRing A] : ∃ e : KnotInvariantAlgebra A →ₐ[A] A,
      (∀ v, e v = v KnotType.unknot) ∧ Function.Surjective e :=
  ⟨Pi.evalAlgHom A (fun _ : KnotType => A) KnotType.unknot, fun _ => rfl,
    fun a => ⟨fun _ => a, rfl⟩⟩

/-- Invariants multiply value by value, and the unit of `I` takes the value `1` on all knots. -/
theorem knotInvariantAlgebra_mul_apply {A : Type*} [CommRing A]
    (u v : KnotInvariantAlgebra A) (J : KnotType) :
    (u * v) J = u J * v J ∧ (1 : KnotInvariantAlgebra A) J = 1 :=
  ⟨rfl, rfl⟩

/-- Seen inside `I`, a scalar `a ∈ A` is the invariant equal to `a` on every knot. -/
theorem knotInvariantAlgebra_algebraMap_apply
    {A : Type*} [CommRing A] (a : A) (J : KnotType) :
    algebraMap A (KnotInvariantAlgebra A) a J = a := by
  rfl

variable {F : Type*} [CommRing F]

/-- Dualising `δ` gives the pointwise product of functionals; on a knot `K` this reads
`(α ⊗ β)(δ K) = α(K) β(K)`. -/
theorem comul_dual_eq_mul
    (α β : Module.Dual F (MonoidAlgebra F KnotMonoid)) (k : KnotMonoid) :
    TensorProduct.dualDistrib F _ _ (α ⊗ₜ β)
        (KnotAlgebra.comul F (MonoidAlgebra.single k 1)) =
      α (MonoidAlgebra.single k 1) *
        β (MonoidAlgebra.single k 1) := by
  simp only [KnotAlgebra.comul, MonoidAlgebra.comul_single,
    CommSemiring.comul_apply, TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply, TensorProduct.dualDistrib_apply]

/-- Exchanging the two tensor factors fixes `δ(K) = K ⊗ K`. -/
theorem comul_comm (k : KnotMonoid) : TensorProduct.comm F _ _
      (KnotAlgebra.comul F (MonoidAlgebra.single k 1))
    = KnotAlgebra.comul F (MonoidAlgebra.single k 1) := by
  simp only [KnotAlgebra.comul, MonoidAlgebra.comul_single,
    CommSemiring.comul_apply, TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply, TensorProduct.comm_tmul]

/-- The coproduct of a functional evaluates it on products, `δ(f)(a ⊗ b) = f(ab)`; for knots
this is `δ(f)(K₁ ⊗ K₂) = f(K₁ # K₂)`. -/
theorem mulDualMap_tmul
    (α : Module.Dual F (MonoidAlgebra F KnotMonoid)) (a b : MonoidAlgebra F KnotMonoid) :
    KnotAlgebra.mulDualMap F α (a ⊗ₜ b) = α (a * b) := by
  simp only [KnotAlgebra.mulDualMap, LinearMap.dualMap_apply]
  rw [LinearMap.mul'_apply]

/-- In `KnotMonoid` the class of the unknot is the neutral element. -/
theorem unknot_eq_one : ((FreeMonoid.of KnotType.unknot :
    FreeMonoid KnotType) : KnotMonoid) = 1 :=
  Quotient.sound (ConGen.Rel.of _ _ (Or.inr ⟨rfl, rfl⟩))

/-- Degenerate case of the coproduct on `F𝒦`: as `O = 1`, we get `δ(O) = O ⊗ O = 1 ⊗ 1`. -/
theorem comul_unknot : KnotAlgebra.comul F
    (MonoidAlgebra.single ((FreeMonoid.of KnotType.unknot :
      FreeMonoid KnotType) : KnotMonoid) (1 : F)) = 1 ⊗ₜ 1 := by
  rw [unknot_eq_one]
  simp only [KnotAlgebra.comul, MonoidAlgebra.comul_single,
    CommSemiring.comul_apply, TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply, MonoidAlgebra.one_def]

/-- A multiplicative invariant `θ` is group-like: `δ(θ) = θ ⊗ θ`, an element of `I ⊗ I`. -/
theorem mulDualMap_algHom
    (θ : MonoidAlgebra F KnotMonoid →ₐ[F] F) :
    KnotAlgebra.mulDualMap F θ.toLinearMap = TensorProduct.dualDistrib F _ _
      (θ.toLinearMap ⊗ₜ θ.toLinearMap) := by
  refine TensorProduct.ext' fun p q => ?_
  refine (mulDualMap_tmul θ.toLinearMap p q).trans ?_
  simp only [TensorProduct.dualDistrib_apply, AlgHom.toLinearMap_apply, map_mul]

/-- Degenerate case of the coproduct on invariants: since the unknot is neutral,
`δ(α)(O ⊗ K) = α(K)`. -/
theorem mulDualMap_unknot_tmul
    (α : Module.Dual F (MonoidAlgebra F KnotMonoid)) (a : MonoidAlgebra F KnotMonoid) :
    KnotAlgebra.mulDualMap F α
      (MonoidAlgebra.single ((FreeMonoid.of KnotType.unknot :
        FreeMonoid KnotType) : KnotMonoid) 1 ⊗ₜ a) = α a := by
  rw [mulDualMap_tmul, unknot_eq_one, ← MonoidAlgebra.one_def, one_mul]

/-- The Conway coefficients are a specialisation `∇_k = P(1, ·)_k` of HOMFLY, so HOMFLY
dominates them. -/
theorem homfly_dominates_conwayCoeff : Function.FactorsThrough
    (fun (E : Khovanov.PlaneDiagram) (n : ℕ) => E.conwayCoeff n)
    Khovanov.PlaneDiagram.homflyPolynomial := by
  intro E E' same
  refine funext fun n => ?_
  simp only [Khovanov.PlaneDiagram.conwayCoeff, same]

/-- Degenerate case: a constant invariant is dominated by every invariant `ν`, while it dominates
`ν` only when `ν` is itself constant. -/
theorem factorsThrough_const {A B : Type*}
    (ν : KnotType → A) (b : B) : Function.FactorsThrough (fun _ : KnotType => b) ν ∧
      (Function.FactorsThrough ν (fun _ : KnotType => b) ↔ ∀ J J', ν J = ν J') := by
  refine ⟨fun _ _ _ => rfl, fun fac J J' => ?_, fun const J J' _ => ?_⟩
  · exact fac rfl
  · exact const J J'

/-- The parameter `y` vanishes exactly at `a = 1`. -/
theorem expansionParam_eq_zero_iff (z : ℂ) :
    VolumeConjecture.expansionParam z = 0 ↔ z = 1 := by
  unfold VolumeConjecture.expansionParam
  simp [sub_eq_zero, Real.pi_ne_zero]

/-- In terms of `y`, the quantity `m = -e^{iπz}` is `e^{iy}`. -/
theorem neg_exp_eq_exp_expansionParam (z : ℂ) : -Complex.exp (Real.pi * Complex.I * z)
    = Complex.exp (Complex.I * VolumeConjecture.expansionParam z) := by
  have shift : Complex.I * VolumeConjecture.expansionParam z =
      Real.pi * Complex.I * z - Real.pi * Complex.I := by
    unfold VolumeConjecture.expansionParam
    ring
  rw [shift, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

/-- For the unknot, where `V = 1`, only `j₀ = 1` survives: `j_n = 0` whenever `n > 0`. -/
theorem jonesHCoeff_unknot
    (E : Khovanov.PlaneDiagram) (hV : E.jonesPolynomial = 1) :
    E.jonesHCoeff 0 = 1 ∧
      ∀ k, 0 < k → E.jonesHCoeff k = 0 := by
  simp only [Khovanov.PlaneDiagram.jonesHCoeff, hV,
    map_one, PowerSeries.coeff_one]
  refine ⟨rfl, fun m hm => ?_⟩
  exact if_neg hm.ne'

/-- The skein relation of the Jones polynomial. Writing `t = T 2`, it says
`t⁻¹ V(D₊) - t V(D₋) = (t^{1/2} - t^{-1/2}) V(D₀)`, that is
`T(-2) V(D₊) - T 2 V(D₋) = (T 1 - T(-1)) V(D₀)`. The three diagrams coincide away from one
crossing `c`, which is positive in `D₊`, negative in `D₋` and smoothed along the orientation in
`D₀`. The local picture enters through the resolutions: the crossings are `insert c S` for `D₊`
and `D₋`, and `S` for `D₀`. Resolving `c` by `0` in `D₊`, or by `1` in `D₋`, is the oriented
smoothing and yields the circles of `D₀`; the two remaining resolutions of `c` both give the
unoriented smoothing. -/
theorem jonesPolynomial_skein
    (Kp Km K0 : Khovanov.PlaneDiagram) (c : ℝ × ℝ) (S : Finset (ℝ × ℝ))
    (hc : c ∉ S)
    (crossp : Kp.crossingFinset = insert c S)
    (crossm : Km.crossingFinset = insert c S)
    (cross0 : K0.crossingFinset = S)
    (posp : Kp.numPos = K0.numPos + 1)
    (negp : Kp.numNeg = K0.numNeg)
    (posm : Km.numPos = K0.numPos)
    (negm : Km.numNeg = K0.numNeg + 1)
    (oriented : ∀ s ⊆ S, Kp.numCircles s = K0.numCircles s ∧
      Km.numCircles (insert c s) = K0.numCircles s)
    (unoriented : ∀ s ⊆ S,
      Kp.numCircles (insert c s) = Km.numCircles s) :
    T (-2) * Kp.jonesPolynomial - T 2 * Km.jonesPolynomial
      = (T 1 - T (-1)) * K0.jonesPolynomial := by
  have size : ∀ s ∈ S.powerset, (((insert c s).card : ℕ) : ℤ) = s.card + 1 := by
    intro s hs
    have hcs : c ∉ s := fun h => hc (Finset.mem_powerset.1 hs h)
    rw [Finset.card_insert_of_notMem hcs]
    exact Nat.cast_succ s.card
  -- monomials with equal exponents may be exchanged in front of a common factor
  have swap : ∀ (m n : ℤ) (r : ℤ[T;T⁻¹]), m = n →
      (T m : ℤ[T;T⁻¹]) * r = (T n : ℤ[T;T⁻¹]) * r := by
    intro m n r hmn
    rw [hmn]
  -- `P` sums over the oriented smoothing of `c`, `Q` over the unoriented one
  obtain ⟨P, hP⟩ : ∃ P : ℤ[T;T⁻¹], P = ∑ s ∈ S.powerset, T (s.card : ℤ) *
      (-T 1 - T (-1)) ^ (K0.numCircles s - 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ[T;T⁻¹], Q = ∑ s ∈ S.powerset, T (s.card : ℤ) *
      (-T 1 - T (-1)) ^ (Km.numCircles s - 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℤ[T;T⁻¹], W = T ((K0.numPos : ℤ) - 2 * K0.numNeg) := ⟨_, rfl⟩
  have v0 : K0.jonesPolynomial = (-1) ^ (K0.numPos + K0.numNeg) * (W * P) := by
    rw [hP, Finset.mul_sum, Khovanov.PlaneDiagram.jonesPolynomial, cross0]
    refine congrArg _ <| Finset.sum_congr rfl fun s _ => ?_
    rw [hW, ← mul_assoc, ← T_add]
  have vp : Kp.jonesPolynomial =
      (-1) ^ (K0.numPos + 1 + K0.numNeg) * (W * T 1 * P + W * T 2 * Q) := by
    rw [hP, hQ, Finset.mul_sum, Finset.mul_sum, Khovanov.PlaneDiagram.jonesPolynomial,
      crossp, Finset.sum_powerset_insert hc,
      posp, negp]
    refine congrArg₂ _ rfl <| congrArg₂ _
      (Finset.sum_congr rfl fun s hs => ?_) (Finset.sum_congr rfl fun s hs => ?_)
    · have hsS := Finset.mem_powerset.1 hs
      rw [(oriented s hsS).1, hW, ← mul_assoc, ← T_add, ← T_add]
      refine swap _ _ _ ?_
      push_cast
      ring
    · have hsS := Finset.mem_powerset.1 hs
      rw [unoriented s hsS, size s hs, hW, ← mul_assoc, ← T_add, ← T_add]
      refine swap _ _ _ ?_
      push_cast
      ring
  have vm : Km.jonesPolynomial =
      (-1) ^ (K0.numPos + (K0.numNeg + 1)) * (W * T (-2) * Q + W * T (-1) * P) := by
    rw [hP, hQ, Finset.mul_sum, Finset.mul_sum, Khovanov.PlaneDiagram.jonesPolynomial,
      crossm, Finset.sum_powerset_insert hc,
      posm, negm]
    refine congrArg₂ _ rfl <| congrArg₂ _
      (Finset.sum_congr rfl fun s hs => ?_) (Finset.sum_congr rfl fun s hs => ?_)
    · rw [hW, ← mul_assoc, ← T_add, ← T_add]
      refine swap _ _ _ ?_
      push_cast
      ring
    · have hsS := Finset.mem_powerset.1 hs
      rw [(oriented s hsS).2, size s hs, hW, ← mul_assoc, ← T_add, ← T_add]
      refine swap _ _ _ ?_
      push_cast
      ring
  have t1 : (T (-2) * T 1 : ℤ[T;T⁻¹]) = T (-1) := by
    rw [← T_add]
    norm_num
  have t2 : (T 2 * T (-1) : ℤ[T;T⁻¹]) = T 1 := by
    rw [← T_add]
    norm_num
  rw [vp, vm, v0]
  linear_combination (-(-1 : ℤ[T;T⁻¹]) ^ (K0.numPos + K0.numNeg) * W * P) * (t1 - t2)

/-- Comparison of the Jones polynomial with the bracket: substituting `T 1 = A⁻²` in `V` and
multiplying by `-A² - A⁻²` gives `(-A³)^{-w} ⟨D⟩`. Here `w = n₊ - n₋` and
`⟨D⟩ = Khovanov.PlaneDiagram.kauffmanBracket`, normalised by `⟨○⟩ = -A² - A⁻²`. It is assumed that
each crossing carries a sign and that no resolution is free of circles. -/
theorem jonesPolynomial_bracket_dictionary
    (E : Khovanov.PlaneDiagram) (signed : E.crossingFinset.card = E.numPos + E.numNeg)
    (circled : ∀ s ∈ E.crossingFinset.powerset, 1 ≤ E.numCircles s) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
        (LaurentPolynomial.isUnit_T (-2)).unit E.jonesPolynomial *
          (-T 2 - T (-2)) =
      (-1) ^ (E.numPos + E.numNeg) * (T (-3 * ((E.numPos : ℤ) - E.numNeg)) *
        E.kauffmanBracket) := by
  -- integer powers of the unit `T (-2)`
  have unitPow : ∀ z : ℤ,
      ((((LaurentPolynomial.isUnit_T (-2)).unit : ℤ[T;T⁻¹]ˣ) ^ z : ℤ[T;T⁻¹]ˣ) :
        ℤ[T;T⁻¹]) = T (-2 * z) := by
    intro z
    obtain ⟨j, rfl | rfl⟩ := z.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_comm]
    · have cancel : (j : ℤ) * -2 + -2 * -(j : ℤ) = 0 := by ring
      rw [zpow_neg, zpow_natCast]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, ← T_add, cancel, T_zero]
  simp only [Khovanov.PlaneDiagram.jonesPolynomial,
    Khovanov.PlaneDiagram.kauffmanBracket, map_mul, map_pow, map_neg, map_one,
    map_sum, map_sub, eval₂_T, unitPow, Finset.sum_mul, Finset.mul_sum, signed]
  -- compare the two state sums term by term
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (circled s hs)
  rw [hr, Nat.add_sub_cancel_left]
  simp only [← mul_assoc, ← T_add]
  push_cast
  ring_nf

/-- Why the dictionary asks for a circle in each resolution: if `D` has no crossing and its only
resolution has no circle (the empty diagram), the total definitions give `V = 1` and `⟨D⟩ = 1`,
whereas `V(A⁻²) (-A² - A⁻²) ≠ ⟨D⟩`. So that hypothesis is needed. -/
theorem jonesPolynomial_bracket_dictionary_edge
    (E : Khovanov.PlaneDiagram) (flat : E.crossingFinset = ∅)
    (bare : E.numCircles ∅ = 0) :
    E.jonesPolynomial = 1 ∧
      E.kauffmanBracket = 1 ∧
      LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
          (LaurentPolynomial.isUnit_T (-2)).unit E.jonesPolynomial *
            (-T 2 - T (-2)) ≠
        (-1) ^ (E.numPos + E.numNeg) * (T (-3 * ((E.numPos : ℤ) - E.numNeg)) *
          E.kauffmanBracket) := by
  have noPos : E.numPos = 0 := by
    simp only [Khovanov.PlaneDiagram.numPos, flat, Finset.filter_empty, Finset.card_empty]
  have noNeg : E.numNeg = 0 := by
    simp only [Khovanov.PlaneDiagram.numNeg, flat, Finset.filter_empty, Finset.card_empty]
  have jones : E.jonesPolynomial = 1 := by
    rw [Khovanov.PlaneDiagram.jonesPolynomial, flat, noPos, noNeg,
      Finset.powerset_empty, Finset.sum_singleton, bare,
      Finset.card_empty]
    norm_num [T_zero]
  have bracket : E.kauffmanBracket = 1 := by
    rw [Khovanov.PlaneDiagram.kauffmanBracket, flat,
      Finset.powerset_empty, Finset.sum_singleton, bare,
      Finset.card_empty]
    norm_num [T_zero]
  refine ⟨jones, bracket, fun bad => ?_⟩
  rw [jones, bracket, noPos, noNeg, map_one, one_mul] at bad
  -- at `T = 1` the equation would read `-2 = 1`
  have atOne := congrArg (fun p : ℤ[T;T⁻¹] => eval₂ (RingHom.id ℤ) (1 : ℤˣ) p) bad
  norm_num [eval₂_T] at atOne

/-- The two substitutions `T^m ↦ e^{amh}` coincide: `expSubstitution ℤ ℚ a` equals `expSubst a`
from `Canon.Topology.Knot.FiniteType.Singular`. -/
theorem expSubstitution_eq_expSubst
    (a : ℚ) (p : ℤ[T;T⁻¹]) :
    LaurentPolynomial.expSubstitution ℤ ℚ a p =
      LaurentPolynomial.expSubst a p := by
  have expPow : ∀ (b : ℚ) (j : ℕ), PowerSeries.rescale b (PowerSeries.exp ℚ) ^ j =
      PowerSeries.rescale (b * j) (PowerSeries.exp ℚ) := by
    intro b j
    calc PowerSeries.rescale b (PowerSeries.exp ℚ) ^ j
        = PowerSeries.rescale b (PowerSeries.exp ℚ ^ j) := by rw [map_pow]
      _ = PowerSeries.rescale b (PowerSeries.rescale (j : ℚ) (PowerSeries.exp ℚ)) := by
          rw [PowerSeries.exp_pow_eq_rescale_exp]
      _ = PowerSeries.rescale (b * j) (PowerSeries.exp ℚ) := by
          rw [PowerSeries.rescale_rescale, mul_comm]
  have sameHom : (LaurentPolynomial.expSubstitution ℤ ℚ a).toRingHom =
      LaurentPolynomial.expSubst a := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro b
      simp [LaurentPolynomial.expSubstitution, LaurentPolynomial.expSubst]
    · intro z
      change _ = eval₂ _ _ (T z)
      rw [eval₂_T]
      simp only [LaurentPolynomial.expSubstitution,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single,
        MonoidHom.coe_mk, OneHom.coe_mk, Algebra.algebraMap_self,
        RingHom.id_apply, toAdd_ofAdd]
      erw [one_smul]
      rcases z with j | j
      · simp only [Int.ofNat_eq_natCast, Int.cast_natCast,
          zpow_natCast, Units.val_pow_eq_pow_val]
        exact (expPow a j).symm
      · rw [zpow_negSucc, ← inv_pow,
          Units.val_pow_eq_pow_val]
        change _ = PowerSeries.rescale (-a) (PowerSeries.exp ℚ) ^ (j + 1)
        rw [expPow (-a), Int.cast_negSucc]
        push_cast
        ring_nf
  exact congrArg (fun g : ℤ[T;T⁻¹] →+* PowerSeries ℚ => g p) sameHom

/-- Normalisation of `h`: the invariant `θ = q` has `θ₁ = 1` and `θ₂ = 1/2`, and `θ = q⁻¹` has
`θ₁ = -1`. Thus `q` is `e^h`, and neither `e^{-h}` nor `e^{h/2}`. -/
theorem hCoeff_q
    {Y : Type*} (x : Y) :
    QuantumInvariant.hCoeff ℚ
        (fun _ : Y => (T 1 : ℤ[T;T⁻¹])) 1 x = 1 ∧
      QuantumInvariant.hCoeff ℚ
        (fun _ : Y => (T 1 : ℤ[T;T⁻¹])) 2 x = 1 / 2 ∧
      QuantumInvariant.hCoeff ℚ
        (fun _ : Y => (T (-1) : ℤ[T;T⁻¹])) 1 x = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [QuantumInvariant.hCoeff,
      LaurentPolynomial.expSubstitution, LaurentPolynomial.T,
      AddMonoidAlgebra.lift_single, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, Algebra.algebraMap_self, RingHom.id_apply] <;>
    norm_num [Nat.factorial]

/-- For the constant invariant `θ = 1` the expansion is `θ₀ = 1`, with `θ_n = 0` in every positive
degree `n`. -/
theorem hCoeff_one
    {Y : Type*} (x : Y) :
    QuantumInvariant.hCoeff ℚ
        (fun _ : Y => (1 : ℤ[T;T⁻¹])) 0 x = 1 ∧
      ∀ m, 0 < m →
        QuantumInvariant.hCoeff ℚ (fun _ : Y => (1 : ℤ[T;T⁻¹])) m x = 0 := by
  refine ⟨?_, fun m hm => ?_⟩
  · simp [QuantumInvariant.hCoeff]
  · simp [QuantumInvariant.hCoeff, PowerSeries.coeff_one, hm.ne']

/-- If a polynomial `Q` takes the value `θ_m(λ) / dim V_λ` at each highest weight `λ`, then its
homogeneous part of degree `m` is the coefficient of `h^m` in `BNG`. -/
theorem barNatanGaroufalidis_coeff
    {σ : Type*} {L : Type*} [Field L] [CharZero L]
    (φ : (σ → ℕ) → PowerSeries L) (dims : (σ → ℕ) → ℕ)
    (m : ℕ) (Q : MvPolynomial σ L)
    (hQ : ∀ w : σ → ℕ, MvPolynomial.eval (fun i => (w i : L)) Q =
      PowerSeries.coeff m (φ w) / dims w) :
    PowerSeries.coeff m
        (QuantumInvariant.barNatanGaroufalidis φ dims) =
      MvPolynomial.homogeneousComponent m Q := by
  have interp : ∃ R : MvPolynomial σ L, ∀ w : σ → ℕ,
      MvPolynomial.eval (fun i => (w i : L)) R =
        PowerSeries.coeff m (φ w) / dims w := ⟨Q, hQ⟩
  -- polynomials agreeing on all of `ℕ^σ` are equal
  have chosen : interp.choose = Q := by
    have many : ∀ _ : σ, (Set.range (Nat.cast : ℕ → L)).Infinite :=
      fun _ => Set.infinite_range_of_injective Nat.cast_injective
    refine MvPolynomial.funext_set
      (fun _ : σ => Set.range (Nat.cast : ℕ → L)) many fun x hx => ?_
    have isNat : ∀ i, ∃ j : ℕ, (j : L) = x i := fun i => hx i (Set.mem_univ i)
    choose w hw using isNat
    obtain rfl : (fun i => (w i : L)) = x := funext hw
    exact (interp.choose_spec w).trans (hQ w).symm
  simp only [PowerSeries.coeff_mk, QuantumInvariant.barNatanGaroufalidis]
  rw [dif_pos interp]
  exact congrArg (fun R : MvPolynomial σ L => MvPolynomial.homogeneousComponent m R) chosen

/-- An example shaped like `sl₂`: take `dim V_λ = λ + 1` and `θ^λ_n = (λ + 1)(λⁿ + λ)`. Dividing
`θ^λ_2` by the dimension leaves `λ² + λ`, and the part of degree 2 is `λ²`. -/
theorem barNatanGaroufalidis_coeff_two : PowerSeries.coeff 2
      (QuantumInvariant.barNatanGaroufalidis
        (fun w : Unit → ℕ => PowerSeries.mk fun j =>
          ((w () : ℚ) + 1) * ((w () : ℚ) ^ j + w ()))
        (fun w => w () + 1)) =
    MvPolynomial.X () ^ 2 := by
  have linear := MvPolynomial.isHomogeneous_X ℚ ()
  have square := (MvPolynomial.isHomogeneous_X ℚ ()).pow 2
  rw [barNatanGaroufalidis_coeff _ _ 2
    (MvPolynomial.X () ^ 2 + MvPolynomial.X ()) fun w => by
      have nonzero : (w () : ℚ) + 1 ≠ 0 := by positivity
      simp only [map_add, map_pow, MvPolynomial.eval_X,
        PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_one]
      exact (mul_div_cancel_left₀ _ nonzero).symm]
  rw [map_add, MvPolynomial.homogeneousComponent_of_mem square,
    MvPolynomial.homogeneousComponent_of_mem linear]
  simp

/-- Degenerate case: when `θ^λ(K)` is the nonzero constant `dim V_λ` for all `λ`, so that the
normalised value is `1`, the series `BNG(K)` is `1`. -/
theorem barNatanGaroufalidis_const
    {σ : Type*} (dims : (σ → ℕ) → ℕ)
    (nonzero : ∀ w, dims w ≠ 0) :
    QuantumInvariant.barNatanGaroufalidis (fun w => PowerSeries.mk fun j =>
      if j = 0 then (dims w : ℚ) else 0) dims = 1 := by
  ext1 m
  obtain rfl | hm := eq_or_ne m 0
  · rw [barNatanGaroufalidis_coeff _ _ 0 1
      fun w => by
        have castNe : (dims w : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (nonzero w)
        simp [PowerSeries.coeff_mk, div_self castNe],
      MvPolynomial.homogeneousComponent_zero]
    simp
  · rw [barNatanGaroufalidis_coeff _ _ m 0 fun w => by simp [PowerSeries.coeff_mk, hm]]
    simp [PowerSeries.coeff_one, hm]

/-- Test in the case `g = sl₂`. Let `θ^λ` be the expansion in `h` of the unframed coloured Jones
polynomial `J^{λ+1}` (with `A = e^{-h/4}`), and `dim V_λ = λ + 1`. Then `BNG` has `h^n`-coefficient
`b_{n,n} λ^n`: it is the Melvin–Morton series `MM` in the variable `λh`. The hypothesis is that the
`h^n`-coefficients admit the interpolation `J^k / k = Σ_{j ≤ n} b_{n,j} k^j` defining `b_{n,j}`. -/
theorem barNatanGaroufalidis_sl2
    (col : ℕ → ℤ[T;T⁻¹]) (m : ℕ)
    (interp : ∃ p : Polynomial ℚ, p.natDegree ≤ m ∧
      ∀ r : ℕ, 0 < r → (r : ℚ) * p.eval (r : ℚ) =
        PowerSeries.coeff m (expSubst (-1 / 4) (col r))) :
    PowerSeries.coeff m
        (QuantumInvariant.barNatanGaroufalidis
          (fun w : Unit → ℕ => expSubst (-1 / 4) (col (w () + 1)))
          (fun w => w () + 1)) =
      MvPolynomial.monomial
        (Finsupp.single () m) (LaurentPolynomial.coloredJonesExpansionCoeff col m m) := by
  obtain ⟨p, hdeg, values, top⟩ : ∃ p : Polynomial ℚ, p.natDegree ≤ m ∧
      (∀ r : ℕ, 0 < r → (r : ℚ) * p.eval (r : ℚ) =
        PowerSeries.coeff m (expSubst (-1 / 4) (col r))) ∧
      LaurentPolynomial.coloredJonesExpansionCoeff col m m = p.coeff m :=
    ⟨interp.choose, interp.choose_spec.1, interp.choose_spec.2, by
      rw [LaurentPolynomial.coloredJonesExpansionCoeff, dif_pos interp]⟩
  -- the shift `k = λ + 1` does not change the coefficient in top degree
  have shifted : (Polynomial.taylor 1 p).coeff m = p.coeff m := by
    obtain below | equal := hdeg.lt_or_eq
    · have below' : (Polynomial.taylor 1 p).natDegree < m := by
        rwa [Polynomial.natDegree_taylor]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt below,
        Polynomial.coeff_eq_zero_of_natDegree_lt below']
    · rw [← equal, Polynomial.coeff_taylor_natDegree, Polynomial.leadingCoeff]
  rw [barNatanGaroufalidis_coeff _ _ m ((MvPolynomial.uniqueAlgEquiv ℚ Unit).symm
    (Polynomial.taylor 1 p)) fun w => ?_, top]
  · ext e
    rw [MvPolynomial.coeff_homogeneousComponent,
      MvPolynomial.coeff_uniqueAlgEquiv_symm, MvPolynomial.coeff_monomial,
      Finsupp.unique_single e]
    simp only [Finsupp.single_eq_same, Finsupp.degree_single]
    generalize e default = r
    rcases eq_or_ne r m with rfl | hrm
    · simp [shifted]
    · simp [hrm, hrm.symm]
  · have value := values (w () + 1) (Nat.succ_pos _)
    have nonzero : ((w () + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_uniqueAlgEquiv_symm, ← Polynomial.eval,
      Polynomial.taylor_eval, ← value]
    rw [mul_div_cancel_left₀ _ nonzero]
    push_cast
    rfl

/-- If a polynomial `Q` takes the value `θ^λ_m / θ^λ_0` at each highest weight `λ`, then its
homogeneous part of degree `m` is the coefficient of `h^m` in `bngFunction θ`. -/
theorem bngFunction_coeff
    {σ : Type*} {L : Type*} [Field L] [CharZero L]
    (φ : (σ → ℕ) → PowerSeries L)
    (m : ℕ) (Q : MvPolynomial σ L)
    (hQ : ∀ w : σ → ℕ,
      MvPolynomial.eval (fun i => (w i : L)) Q =
        PowerSeries.coeff m (φ w) / PowerSeries.coeff 0 (φ w)) :
    PowerSeries.coeff m (QuantumInvariant.bngFunction φ) =
      MvPolynomial.homogeneousComponent m Q := by
  have interp : ∃ R : MvPolynomial σ L, ∀ w : σ → ℕ,
      MvPolynomial.eval (fun i => (w i : L)) R =
        PowerSeries.coeff m (φ w) / PowerSeries.coeff 0 (φ w) := ⟨Q, hQ⟩
  have chosen : interp.choose = Q := by
    have many : ∀ _ : σ, (Set.range (Nat.cast : ℕ → L)).Infinite :=
      fun _ => Set.infinite_range_of_injective Nat.cast_injective
    refine MvPolynomial.funext_set
      (fun _ : σ => Set.range (Nat.cast : ℕ → L)) many fun x hx => ?_
    have isNat : ∀ i, ∃ j : ℕ, (j : L) = x i := fun i => hx i (Set.mem_univ i)
    choose w hw using isNat
    obtain rfl : (fun i => (w i : L)) = x := funext hw
    exact (interp.choose_spec w).trans (hQ w).symm
  simp only [PowerSeries.coeff_mk, QuantumInvariant.bngFunction]
  rw [dif_pos interp]
  exact congrArg (fun R : MvPolynomial σ L => MvPolynomial.homogeneousComponent m R) chosen

/-- The two series agree: if `θ^λ_0 = dim λ` for all `λ`, then `bngFunction θ` coincides with the
series attached to the pair `(θ, dim)`. -/
theorem bngFunction_eq_barNatanGaroufalidis
    {σ : Type*} {L : Type*} [Field L] [CharZero L]
    (φ : (σ → ℕ) → PowerSeries L)
    (dims : (σ → ℕ) → ℕ)
    (constant : ∀ w, (dims w : L) = PowerSeries.coeff 0 (φ w)) :
    QuantumInvariant.bngFunction φ =
      QuantumInvariant.barNatanGaroufalidis φ dims := by
  ext1 m
  by_cases interp : ∃ Q : MvPolynomial σ L, ∀ w : σ → ℕ,
      MvPolynomial.eval (fun i => (w i : L)) Q =
        PowerSeries.coeff m (φ w) / dims w
  · obtain ⟨Q, hQ⟩ := interp
    exact (bngFunction_coeff φ m Q fun w => (hQ w).trans (by rw [constant w])).trans
      (barNatanGaroufalidis_coeff φ dims m Q hQ).symm
  · -- neither quotient can be interpolated, and both coefficients take the default value
    have interp' : ¬ ∃ Q : MvPolynomial σ L, ∀ w : σ → ℕ,
        MvPolynomial.eval (fun i => (w i : L)) Q =
          PowerSeries.coeff m (φ w) / PowerSeries.coeff 0 (φ w) := by
      rintro ⟨Q, hQ⟩
      exact interp ⟨Q, fun w => (hQ w).trans (by rw [constant w])⟩
    simp only [PowerSeries.coeff_mk, QuantumInvariant.barNatanGaroufalidis,
      QuantumInvariant.bngFunction, dif_neg interp, dif_neg interp']

/-- An example where the division matters: `θ^λ = (λ + 1)(1 + (λ + 1) h)`, whose constant term
`θ^λ_0 = λ + 1` is `dim V_λ` for `sl₂`. The quotient `θ^λ_1 / θ^λ_0 = λ + 1` has degree-1 part `λ`,
with coefficient `1`; the undivided `θ^λ_1 = (λ + 1)²` would give coefficient `2`. -/
theorem bngFunction_coeff_one_shifted : PowerSeries.coeff 1
      (QuantumInvariant.bngFunction fun w : Unit → ℕ => PowerSeries.mk fun j =>
        if j = 0 then (w () : ℚ) + 1
        else if j = 1 then ((w () : ℚ) + 1) ^ 2 else 0) =
    MvPolynomial.X () := by
  have linear := MvPolynomial.isHomogeneous_X ℚ ()
  have unit := MvPolynomial.isHomogeneous_one Unit ℚ
  rw [bngFunction_coeff _ 1
    (MvPolynomial.X () + 1) fun w => by
      have nonzero : (w () : ℚ) + 1 ≠ 0 := by positivity
      simp only [map_add, map_one, MvPolynomial.eval_X,
        PowerSeries.coeff_mk, one_ne_zero, if_false, if_true]
      refine (eq_div_iff nonzero).2 ?_
      ring]
  rw [map_add, MvPolynomial.homogeneousComponent_of_mem linear,
    MvPolynomial.homogeneousComponent_of_mem unit]
  simp

/-- Near miss: take the toy family of `barNatanGaroufalidis_coeff_two` but drop its separate
`dim = λ + 1`. Its own constant term is `θ^λ_0 = (λ + 1)²`, so `θ^λ_2 / θ^λ_0 = λ`, and the
degree-2 part of that is `0`; with the free `dim` the answer was `λ²`. -/
theorem bngFunction_coeff_two_untied : PowerSeries.coeff 2
      (QuantumInvariant.bngFunction fun w : Unit → ℕ => PowerSeries.mk fun j =>
        ((w () : ℚ) + 1) * ((w () : ℚ) ^ j + w ())) = 0 := by
  have linear := MvPolynomial.isHomogeneous_X ℚ ()
  rw [bngFunction_coeff _ 2 (MvPolynomial.X ()) fun w => ?_,
    MvPolynomial.homogeneousComponent_of_mem linear]
  · exact if_neg (by norm_num)
  · simp only [MvPolynomial.eval_X, PowerSeries.coeff_mk, pow_zero]
    rw [eq_div_iff (by positivity)]
    ring

/-- Test for `g = sl₂`, the dimension now being the constant term of the family. Take the
unframed coloured Jones `J^{λ+1}` at `A = e^{-h/4}`, with `h^0`-coefficient equal to the colour
`k = dim V_{k-1}`. Then `bngFunction` has `h^n`-coefficient `b_{n,n} λ^n`, which is the
Melvin–Morton series `MM` in `λh`. Assumed: the interpolation by the `b_{n,j}` exists, and `J^k`
takes the value `k` at `h = 0`. -/
theorem bngFunction_sl2
    (col : ℕ → ℤ[T;T⁻¹]) (m : ℕ)
    (interp : ∃ p : Polynomial ℚ, p.natDegree ≤ m ∧
      ∀ r : ℕ, 0 < r → (r : ℚ) * p.eval (r : ℚ) =
        PowerSeries.coeff m (expSubst (-1 / 4) (col r)))
    (atZero : ∀ r : ℕ, 0 < r →
      PowerSeries.coeff 0 (expSubst (-1 / 4) (col r)) = r) :
    PowerSeries.coeff m
        (QuantumInvariant.bngFunction
          (fun w : Unit → ℕ => expSubst (-1 / 4) (col (w () + 1)))) =
      MvPolynomial.monomial
        (Finsupp.single () m) (LaurentPolynomial.coloredJonesExpansionCoeff col m m) := by
  have constant : ∀ w : Unit → ℕ, ((w () + 1 : ℕ) : ℚ) =
      PowerSeries.coeff 0 (expSubst (-1 / 4) (col (w () + 1))) :=
    fun w => (atZero (w () + 1) (Nat.succ_pos _)).symm
  rw [bngFunction_eq_barNatanGaroufalidis _ (fun w => w () + 1) constant]
  exact barNatanGaroufalidis_sl2 col m interp

end KnotAlgebraSanity

namespace AliasAgreement.Domination

/-- Domination of knot invariants, as the source has it, is Mathlib's `Function.FactorsThrough`
with the dominated invariant in first place. That is, `u` dominates `v` if and only if every
pair of knots with `u(J) = u(K)` also has `v(J) = v(K)`. As `v` takes values in a
nonempty type, this is also equivalent to `v = f ∘ u` for some map `f`.

Of the two characterizations, the source defines domination by the first.

Catalogue: qt-def-domination-relation-between-knot-invariants. -/
theorem dominates_iff_factorsThrough
    {A B : Type*} [Nonempty B]
    (u : KnotType → A) (v : KnotType → B) :
    (Function.FactorsThrough v u ↔
        ∀ J K : KnotType, u J = u K → v J = v K) ∧
      (Function.FactorsThrough v u ↔ ∃ f : A → B, v = f ∘ u) :=
  ⟨⟨fun h _ _ e => h e, fun h J K e => h J K e⟩, Function.factorsThrough_iff v⟩

end AliasAgreement.Domination

namespace KnotAlgebraSanity

/-- A value of `δ` in `ℤ𝒦`: writing `t` for the left trefoil and `1` for the unknot,
`δ(2 t + 3) = 2 (t ⊗ t) + 3 (1 ⊗ 1)`, since `δ` is linear and `δ(K) = K ⊗ K` on knots. This
excludes the zero map, with value `0`, and `x ↦ x ⊗ 1`, with value `2 (t ⊗ 1) + 3 (1 ⊗ 1)`.
Catalogue: qt-def-coproduct-on-the-algebra-of-knots. -/
theorem comul_trefoil_add_unknot : KnotAlgebra.comul ℤ
      (2 • KnotAlgebra.of (KnotType.mk ParametrizedKnot.trefoil) + 3 • 1) =
    2 • (KnotAlgebra.of (KnotType.mk ParametrizedKnot.trefoil)
        ⊗ₜ[ℤ] KnotAlgebra.of (KnotType.mk ParametrizedKnot.trefoil))
      + 3 • ((1 : KnotAlgebra)
        ⊗ₜ[ℤ] (1 : KnotAlgebra)) := by
  -- write every knot as a basis vector, then apply `δ` term by term
  simp only [KnotAlgebra.of, MonoidAlgebra.of_apply, MonoidAlgebra.one_def]
  simp only [KnotAlgebra.comul, map_add, map_nsmul, MonoidAlgebra.comul_single,
    CommSemiring.comul_apply, TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]

/-- A value of the dual of the product in `ℤ𝒦`: let `t` be the left trefoil and let `φ` read off
the coefficient of `t`. On `2 t ⊗ 3`, where `3` means three times the unit (the unknot),
`δ(φ)((2 t) ⊗ 3) = φ((2 t) · 3) = φ(6 t) = 6`. The zero map would return `0`.
Catalogue: qt-def-dual-map-on-knot-invariants. -/
theorem mulDualMap_trefoil_coeff : KnotAlgebra.mulDualMap ℤ
      ((Finsupp.lapply
          ((FreeMonoid.of (KnotType.mk ParametrizedKnot.trefoil) : FreeMonoid KnotType) :
            KnotMonoid)).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap)
      ((2 • KnotAlgebra.of (KnotType.mk ParametrizedKnot.trefoil))
        ⊗ₜ[ℤ] (3 : KnotAlgebra)) = 6 := by
  -- first evaluate the functional on the product, then compute the product
  simp only [KnotAlgebra.mulDualMap, LinearMap.dualMap_apply,
    LinearMap.mul'_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, MonoidAlgebra.coeffLinearEquiv_apply]
  simp only [KnotAlgebra.of, MonoidAlgebra.of_apply, MonoidAlgebra.ofNat_def,
    MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_single, Finsupp.lapply_apply, Finsupp.single_eq_same]
  norm_num

/-- Two values of the expansion parameter `y = π(a - 1)`: `2π` for `a = 3` and `-π/2` for
`a = 1/2`. At `a = 3` the zero map would give `0`, the identity `3`, and the opposite sign
`π(1 - a)` would give `-2π`.
Catalogue: qt-not-expansion-parameter-y-near-a-1. -/
theorem expansionParam_three : VolumeConjecture.expansionParam 3 =
      2 * (Real.pi : ℂ) ∧ VolumeConjecture.expansionParam (1 / 2) =
      -((Real.pi : ℂ) / 2) := by
  unfold VolumeConjecture.expansionParam
  refine ⟨?_, ?_⟩ <;> ring

/-- The substitution `f ↦ f(e^{ch})` for `c = 2` sends `f = T³ - T⁻¹` to `e^{6h} - e^{-2h}`. Its
coefficient at `h` is `6 - (-2) = 8`, and at `h²` it is `36/2 - 4/2 = 16`. The zero map would give
`0`, and the substitution `T^m ↦ e^{-cmh}` of opposite sign would give `-8` at `h`.
Catalogue: qt-def-jones-polynomial-power-series-coefficients-vassiliev-invaria. -/
theorem expSubstitution_two_sub : PowerSeries.coeff 1
      (LaurentPolynomial.expSubstitution ℤ ℚ 2 (T 3 - T (-1))) = 8 ∧ PowerSeries.coeff 2
      (LaurentPolynomial.expSubstitution ℤ ℚ 2 (T 3 - T (-1))) = 16 := by
  refine ⟨?_, ?_⟩ <;>
    simp only [map_sub, LaurentPolynomial.expSubstitution,
      LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
      MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, Algebra.algebraMap_self, RingHom.id_apply] <;>
    norm_num [Nat.factorial]

/-- Let `θ(m) = q^m` for integers `m`, expanded at `q = e^h`. The `h²`-coefficient of
`θ(3) = e^{3h}` is `3²/2 = 9/2` and the `h`-coefficient of `θ(-2) = e^{-2h}` is `-2`. The zero map
would give `0` for both; reading `q` as `e^{h/2}` would give `9/8` and `-1`.
Catalogue: qt-def-coefficients-theta-n-k-of-the-h-expansion-of-a-quantum-invar. -/
theorem hCoeff_power_family :
    QuantumInvariant.hCoeff ℚ (fun z : ℤ => (T z : ℤ[T;T⁻¹])) 2 3 = 9 / 2 ∧
      QuantumInvariant.hCoeff ℚ (fun z : ℤ => (T z : ℤ[T;T⁻¹])) 1 (-2) = -2 := by
  refine ⟨?_, ?_⟩ <;>
    simp only [QuantumInvariant.hCoeff, LaurentPolynomial.expSubstitution,
      LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
      MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, Algebra.algebraMap_self, RingHom.id_apply] <;>
    norm_num [Nat.factorial]

/-- An example with two Dynkin labels `λ = (λ₁, λ₂)`: put `dim λ = (λ₁ + 1)(λ₂ + 1)` and
`θ^λ_n = dim λ · (λ₁ⁿ + λ₂)`. Then `θ^λ_2 / dim λ` is interpolated by `λ₁² + λ₂`, and only its
degree-2 part `λ₁²` survives. Keeping the full interpolant would give `λ₁² + λ₂`, omitting the
division by `dim λ` would give `λ₁² + λ₁ λ₂ + λ₂²`, and the zero map would give `0`.
Catalogue: qt-def-bar-natan-garoufalidis-function. -/
theorem barNatanGaroufalidis_two_labels : PowerSeries.coeff 2
      (QuantumInvariant.barNatanGaroufalidis
        (fun w : Fin 2 → ℕ => PowerSeries.mk fun j =>
          ((w 0 : ℚ) + 1) * ((w 1 : ℚ) + 1) * ((w 0 : ℚ) ^ j + w 1))
        (fun w => (w 0 + 1) * (w 1 + 1))) =
    MvPolynomial.X 0 ^ 2 := by
  have linear := MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)
  have square := (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2
  rw [barNatanGaroufalidis_coeff _ _ 2
    (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2)) fun w => by
      have nonzero : ((w 0 : ℚ) + 1) * ((w 1 : ℚ) + 1) ≠ 0 := by positivity
      simp only [map_add, map_pow, MvPolynomial.eval_X,
        PowerSeries.coeff_mk, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact (mul_div_cancel_left₀ _ nonzero).symm]
  rw [map_add, MvPolynomial.homogeneousComponent_of_mem square,
    MvPolynomial.homogeneousComponent_of_mem linear]
  simp

/-- What the series of a family `(θ, dim)` is outside its intended domain. If the normalised
values `θ^λ_n / dim λ` have no interpolating polynomial, the `h^n`-coefficient is `0` by
convention. If `dim λ = 0` for all weights, which no representation has, then each normalised
value is `θ^λ_n / 0 = 0` and the whole series vanishes for any `θ`.
Catalogue: qt-def-bar-natan-garoufalidis-function. -/
theorem barNatanGaroufalidis_dim_zero
    {σ : Type*} {L : Type*} [Field L] [CharZero L]
    (φ : (σ → ℕ) → PowerSeries L)
    (dims : (σ → ℕ) → ℕ) :
    (∀ m, (¬ ∃ Q : MvPolynomial σ L, ∀ w : σ → ℕ,
          MvPolynomial.eval (fun i => (w i : L)) Q =
            PowerSeries.coeff m (φ w) / dims w) →
        PowerSeries.coeff m
          (QuantumInvariant.barNatanGaroufalidis φ dims) = 0) ∧
      QuantumInvariant.barNatanGaroufalidis φ (fun _ => 0) = 0 := by
  refine ⟨fun m none => ?_, ?_⟩
  · simp only [QuantumInvariant.barNatanGaroufalidis, PowerSeries.coeff_mk, dif_neg none]
  · ext1 m
    rw [barNatanGaroufalidis_coeff φ _ m 0 fun w => by simp]
    simp

/-- Applying `T ↦ T⁻¹` (`LaurentPolynomial.invert`) before the substitution `T^k ↦ e^{skh}` has
the effect of `h ↦ -h` on the result, so the `h^m`-coefficient picks up the factor `(-1)^m`. -/
theorem expSubstitution_invert_coeff
    (s : ℚ) (g : ℤ[T;T⁻¹]) (m : ℕ) :
    PowerSeries.coeff m
        (LaurentPolynomial.expSubstitution ℤ ℚ s (LaurentPolynomial.invert g)) =
      (-1) ^ m * PowerSeries.coeff m (LaurentPolynomial.expSubstitution ℤ ℚ s g) := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | C_mul_T e a =>
    -- pull out the integer coefficient, leaving a power of `T`
    rw [← smul_eq_C_mul]
    rw [map_zsmul, LaurentPolynomial.invert_T]
    simp only [map_zsmul]
    simp only [LaurentPolynomial.expSubstitution,
      LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
      MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, Algebra.algebraMap_self,
      RingHom.id_apply, zsmul_eq_mul]
    push_cast
    erw [one_smul, one_smul]
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    rw [mul_neg, neg_pow]
    ring

/-- How `j_n` changes under the mirror. Suppose `V(E')` arises from `V(E)` by `t ↦ t⁻¹`, that is
`T 1 = t^{1/2} ↦ t^{-1/2}`, as happens for the mirror image of a knot. Then
`j_n(E') = (-1)^n j_n(E)`: the sign flips for odd `n` and nothing changes for even `n`. -/
theorem jonesHCoeff_invert
    (E E' : Khovanov.PlaneDiagram)
    (inverted : E'.jonesPolynomial = LaurentPolynomial.invert E.jonesPolynomial)
    (m : ℕ) : E'.jonesHCoeff m = (-1) ^ m * E.jonesHCoeff m := by
  unfold Khovanov.PlaneDiagram.jonesHCoeff
  rw [inverted]
  exact expSubstitution_invert_coeff (1 / 2) E.jonesPolynomial m

/-- Boundary cases of the mirror rule: if `t ↦ t⁻¹` leaves `V` unchanged then `j_n` vanishes for
all odd `n`; and `j₀` is always the same for both diagrams, the sign there being `(-1)^0 = 1`. -/
theorem jonesHCoeff_odd_eq_zero_of_invert
    (E : Khovanov.PlaneDiagram)
    (symmetric : LaurentPolynomial.invert E.jonesPolynomial = E.jonesPolynomial) :
    (∀ m, Odd m → E.jonesHCoeff m = 0) ∧
      ∀ E' : Khovanov.PlaneDiagram,
        E'.jonesPolynomial = LaurentPolynomial.invert E.jonesPolynomial →
          E'.jonesHCoeff 0 = E.jonesHCoeff 0 := by
  constructor
  · intro m odd
    have self := jonesHCoeff_invert E E symmetric.symm m
    rw [odd.neg_one_pow] at self
    linarith
  · intro E' inverted
    exact (jonesHCoeff_invert E E' inverted 0).trans (by rw [pow_zero, one_mul])

/-- Taking coefficients is additive: `θ + θ'` has as `n`-th coefficient the sum of the `n`-th
coefficients of `θ` and of `θ'`. -/
theorem hCoeff_add
    {Y B S : Type*} [CommRing B] [CommRing S]
    [Algebra ℚ S] [Algebra B S]
    (φ ψ : Y → B[T;T⁻¹]) (m : ℕ) (y : Y) :
    QuantumInvariant.hCoeff S (fun z => φ z + ψ z) m y =
      QuantumInvariant.hCoeff S φ m y + QuantumInvariant.hCoeff S ψ m y := by
  simp only [QuantumInvariant.hCoeff]
  rw [map_add, map_add]

/-- Coefficients of a product: the `n`-th one of `θ θ'` is the Cauchy product
`∑_{i + j = n} θ_i θ'_j`, since the two power series in `h` are multiplied. -/
theorem hCoeff_mul
    {Y B S : Type*} [CommRing B] [CommRing S]
    [Algebra ℚ S] [Algebra B S]
    (φ ψ : Y → B[T;T⁻¹]) (m : ℕ) (y : Y) :
    QuantumInvariant.hCoeff S (fun z => φ z * ψ z) m y =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        QuantumInvariant.hCoeff S φ p.1 y * QuantumInvariant.hCoeff S ψ p.2 y := by
  simp only [QuantumInvariant.hCoeff]
  rw [map_mul, PowerSeries.coeff_mul]

/-- The case of a single monomial: `a qᵐ` has `hⁿ`-coefficient `a mⁿ / n!`. -/
theorem hCoeff_C_mul_T
    {X : Type*} (b e : ℤ) (j : ℕ) (x : X) :
    QuantumInvariant.hCoeff ℚ
        (fun _ : X => (C b * T e : ℤ[T;T⁻¹])) j x =
      b * (e : ℚ) ^ j / j.factorial := by
  rw [QuantumInvariant.hCoeff]
  rw [← single_eq_C_mul_T]
  simp only [LaurentPolynomial.expSubstitution,
    AddMonoidAlgebra.lift_single,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    one_mul, Algebra.algebraMap_self, RingHom.id_apply]
  -- the integer scalar acts as a constant power series
  rw [Algebra.smul_def, eq_intCast]
  rw [← map_intCast (PowerSeries.C (R := ℚ))]
  rw [PowerSeries.coeff_C_mul]
  -- what remains is the `j`-th coefficient of `e^{eh}`
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- All Laurent polynomials at once: if `θ(K) = ∑ a_m qᵐ`, then `θ_n(K) = ∑ a_m mⁿ / n!`. -/
theorem hCoeff_eq_sum
    {Y : Type*} (φ : Y → ℤ[T;T⁻¹]) (j : ℕ) (y : Y) :
    QuantumInvariant.hCoeff ℚ φ j y =
      ∑ e ∈ (φ y).coeff.support,
        ((φ y).coeff e : ℚ) * (e : ℚ) ^ j / j.factorial := by
  rw [QuantumInvariant.hCoeff]
  change _ = (φ y).coeff.sum fun k b => (b : ℚ) * (k : ℚ) ^ j / j.factorial
  generalize φ y = p
  induction p using LaurentPolynomial.induction_on' with
  | add f g ihf ihg =>
    rw [map_add, map_add, ihf, ihg, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · exact fun k => by simp
    · intro k b c
      push_cast
      ring
  | C_mul_T k b =>
    have monomial := hCoeff_C_mul_T (X := Unit) b k j ()
    rw [QuantumInvariant.hCoeff] at monomial
    rw [monomial, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
    simp

/-- Back to the reading of the source: for integer Laurent polynomials and rational values,
`θ_n(K)` is the `hⁿ`-coefficient of `θ(K)` evaluated at the unit `e^h` of `ℚ⟦h⟧`. The evaluation
is Mathlib's `LaurentPolynomial.eval₂`, by way of `LaurentPolynomial.expSubst 1`. -/
theorem hCoeff_eq_coeff_expSubst
    {Y : Type*} (φ : Y → ℤ[T;T⁻¹]) (j : ℕ) (y : Y) :
    QuantumInvariant.hCoeff ℚ φ j y = PowerSeries.coeff j
      (LaurentPolynomial.expSubst 1 (φ y)) := by
  unfold QuantumInvariant.hCoeff
  rw [expSubstitution_eq_expSubst]

/-- Agreement with `LaurentPolynomial.expSubstB`, the substitution `q = e^h` appearing in the
statements on Vassiliev invariants: for integer Laurent polynomials and rational values, `θ_n(K)`
is the `hⁿ`-coefficient of the image of `θ(K)` under it. -/
theorem hCoeff_eq_coeff_expSubstB
    {Y : Type*} (φ : Y → ℤ[T;T⁻¹]) (j : ℕ) (y : Y) :
    QuantumInvariant.hCoeff ℚ φ j y = PowerSeries.coeff j
      (LaurentPolynomial.expSubstB (φ y)) := by
  have same : LaurentPolynomial.expSubst 1 = LaurentPolynomial.expSubstB :=
    congrArg
      (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)))
      (Units.ext rfl)
  rw [← same]
  exact hCoeff_eq_coeff_expSubst φ j y

/-- A test on an invariant computed from diagrams in the library, the Jones polynomial of a plane
diagram in the variable `T = q^{1/2}`. Expanding at `T = e^h` gives the coefficients `θ_n`, while
`Khovanov.PlaneDiagram.jonesHCoeff` expands at `q = e^h`, i.e. `T = e^{h/2}`, and gives `j_n`;
the two are related by `θ_n = 2ⁿ j_n`. -/
theorem hCoeff_jonesPolynomial
    (E : Khovanov.PlaneDiagram) (m : ℕ) :
    QuantumInvariant.hCoeff ℚ
        (fun G : Khovanov.PlaneDiagram => G.jonesPolynomial) m E =
      2 ^ m * E.jonesHCoeff m := by
  have same : LaurentPolynomial.expSubst (1 / 2) = LaurentPolynomial.expExpansion (1 / 2) :=
    congrArg
      (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)))
      (Units.ext rfl)
  rw [hCoeff_eq_coeff_expSubstB]
  rw [Khovanov.PlaneDiagram.jonesHCoeff, expSubstitution_eq_expSubst, same,
    ← LaurentPolynomial.rescale_expSubst, PowerSeries.coeff_rescale]
  -- the factors `2ᵐ` and `(1/2)ᵐ` cancel
  rw [← mul_assoc, ← mul_pow]
  norm_num

end KnotAlgebraSanity
