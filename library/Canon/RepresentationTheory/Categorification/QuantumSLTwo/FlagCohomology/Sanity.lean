import Canon.RepresentationTheory.Categorification.QuantumSLTwo.FlagCohomology
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open Bundle MvPolynomial Grassmannian FlagCohomology

namespace FlagCohomologySanity

theorem chernPoly_of_eq_one {σ : Type} {r : ℕ} (f : Fin r → σ) (hr : r = 1) :
    chernPoly f = 1 + Polynomial.C (X (f ⟨0, by omega⟩)) * Polynomial.X := by
  subst hr
  simp [chernPoly]

theorem chernPoly_of_eq_zero {σ : Type} {r : ℕ} (f : Fin r → σ) (hr : r = 0) :
    chernPoly f = 1 := by
  subst hr
  simp [chernPoly]

theorem pair_eq {R : Type} [CommRing R] (a b : R) :
    (1 + Polynomial.C a * Polynomial.X) * (1 + Polynomial.C b * Polynomial.X) =
      Polynomial.C (a * b) * Polynomial.X ^ 2 + Polynomial.C (a + b) * Polynomial.X + 1 := by
  simp only [map_add, map_mul]
  ring

theorem coeff_pair_one {R : Type} [CommRing R] (a b : R) :
    ((1 + Polynomial.C a * Polynomial.X) * (1 + Polynomial.C b * Polynomial.X)).coeff 1 =
      a + b := by
  rw [pair_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  simp

theorem coeff_pair_two {R : Type} [CommRing R] (a b : R) :
    ((1 + Polynomial.C a * Polynomial.X) * (1 + Polynomial.C b * Polynomial.X)).coeff 2 =
      a * b := by
  rw [pair_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  simp

theorem aeval_eq_zero_of_mem {σ A : Type} [CommRing A] [Algebra ℚ A]
    (P : Polynomial (MvPolynomial σ ℚ)) (f : σ → A)
    (hP : P.map (aeval (R := ℚ) f).toRingHom = 1) {a : MvPolynomial σ ℚ}
    (ha : a ∈ whitneyIdeal P) : aeval f a = 0 := by
  refine (Ideal.span_le (I := RingHom.ker (aeval (R := ℚ) f).toRingHom)).2 ?_ ha
  rintro _ ⟨g, hg, rfl⟩
  have h := congrArg (fun Q => Polynomial.coeff Q g) hP
  simp only [Polynomial.coeff_map, Polynomial.coeff_one, if_neg hg.ne'] at h
  exact RingHom.mem_ker.2 h

theorem sq_mem_whitneyIdeal_pair {σ : Type} (a b : MvPolynomial σ ℚ) :
    a ^ 2 ∈ whitneyIdeal
      ((1 + Polynomial.C a * Polynomial.X) * (1 + Polynomial.C b * Polynomial.X)) := by
  have h1 : a + b ∈ whitneyIdeal
      ((1 + Polynomial.C a * Polynomial.X) * (1 + Polynomial.C b * Polynomial.X)) :=
    Ideal.subset_span ⟨1, one_pos, (coeff_pair_one a b).symm⟩
  have h2 : a * b ∈ whitneyIdeal
      ((1 + Polynomial.C a * Polynomial.X) * (1 + Polynomial.C b * Polynomial.X)) :=
    Ideal.subset_span ⟨2, two_pos, (coeff_pair_two a b).symm⟩
  have := Ideal.sub_mem _ (Ideal.mul_mem_left _ a h1) h2
  rwa [show a * (a + b) - a * b = a ^ 2 by ring] at this

theorem eps_ne_zero : (DualNumber.eps : DualNumber ℚ) ≠ 0 := fun h => by
  simpa using congrArg TrivSqZeroExt.snd h

theorem C_eps_mul_C_eps :
    (Polynomial.C (DualNumber.eps : DualNumber ℚ)) * Polynomial.C DualNumber.eps = 0 := by
  rw [← Polynomial.C_mul, DualNumber.eps_mul_eps, Polynomial.C_0]

/-- The fibre `Vᗮ` of `U_{N-k,N}` over `V ∈ Gr(k, W)` has dimension `N - k`.
Catalogue: qt-con-chern-classes-of-the-tautological-bundle-on-a-grassmannian. -/
theorem finrank_orthogonalBundle {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {k : ℕ} (V : Grassmannian ℂ W k) :
    Module.finrank ℂ (orthogonalBundle W k V) = Module.finrank ℂ W - k := by
  have h := Submodule.finrank_add_finrank_orthogonal V.1
  rw [Module.finrank_eq_of_rank_eq V.2] at h
  show Module.finrank ℂ (V.1)ᗮ = _
  omega

attribute [local instance] orthogonalBundle.TotalSpace.topologicalSpace

/-- The inclusion of the total space of `U_{N-k,N}` into `W` is continuous.
Catalogue: qt-con-chern-classes-of-the-tautological-bundle-on-a-grassmannian. -/
theorem continuous_orthogonalBundle_snd {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {k : ℕ} {F : Type} :
    Continuous fun p : TotalSpace F (orthogonalBundle W k) => (p.snd : W) := by
  show Continuous (Prod.snd ∘ fun p : TotalSpace F (orthogonalBundle W k) => (p.proj, (p.snd : W)))
  exact continuous_snd.comp continuous_induced_dom

/-- The zero section `V ↦ (V, 0)` of `U_{N-k,N}` is continuous. This fails for any strictly finer
total-space topology, such as `⊥`, whenever `Gr(k, W)` is not discrete (e.g. `Gr(1, ℂ²) = P¹`).
Catalogue: qt-con-chern-classes-of-the-tautological-bundle-on-a-grassmannian. -/
theorem continuous_orthogonalBundle_zeroSection {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {k : ℕ} {F : Type} :
    Continuous fun V : Grassmannian ℂ W k =>
      (TotalSpace.mk V (0 : orthogonalBundle W k V) : TotalSpace F (orthogonalBundle W k)) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, ZeroMemClass.coe_zero]
  exact continuous_id.prodMk continuous_const

/-- `x_i = 0` for `i > k`.
Catalogue: qt-con-chern-classes-of-the-tautological-bundle-on-a-grassmannian. -/
theorem tautologicalChernClass_eq_zero {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {k : ℕ} {T : OrdinaryCohomologyWithCup.{0} ℤ} (c : ChernClasses T)
    [FiberBundle (EuclideanSpace ℂ (Fin k)) (Tautological ℂ W k)]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin k)) (Tautological ℂ W k)] {i : ℕ} (hi : k < i) :
    tautologicalChernClass W k c i = 0 :=
  c.chernClass_of_lt i k hi _

/-- For `k = N` the bundle `U_{N-k,N}` is zero, so `y_j = 0` for `j > 0`.
Catalogue: qt-con-chern-classes-of-the-tautological-bundle-on-a-grassmannian. -/
theorem orthogonalChernClass_eq_zero_of_top {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {k : ℕ} {T : OrdinaryCohomologyWithCup.{0} ℤ}
    (c : ChernClasses T)
    [FiberBundle (EuclideanSpace ℂ (Fin (Module.finrank ℂ W - k))) (orthogonalBundle W k)]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ W - k))) (orthogonalBundle W k)]
    (hk : Module.finrank ℂ W = k) {j : ℕ} (hj : 0 < j) :
    orthogonalChernClass W k c j = 0 :=
  c.chernClass_of_lt j _ (by omega) _

/-- The top class `x_k` is the Euler class of the rank-`k` bundle `U_{k,N}`.
Catalogue: qt-con-chern-classes-of-the-tautological-bundle-on-a-grassmannian. -/
theorem tautologicalChernClass_self {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {k : ℕ} {T : OrdinaryCohomologyWithCup.{0} ℤ} (c : ChernClasses T)
    [FiberBundle (EuclideanSpace ℂ (Fin k)) (Tautological ℂ W k)]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin k)) (Tautological ℂ W k)] :
    tautologicalChernClass W k c k =
      ((T.A _).map (TopPair.incl.map (TopCat.ofHom
        ⟨zeroSection (EuclideanSpace ℂ (Fin k)) (Tautological ℂ W k),
          Trivialization.continuous_zeroSection ℂ⟩)).op).hom
        (((T.A _).map (TopPair.j (thomPair (EuclideanSpace ℂ (Fin k)) (Tautological ℂ W k))).op).hom (c.thomClass k (Tautological ℂ W k))) :=
  c.chernClass_self k _

/-- The top class `y_{N-k}` is the Euler class of the rank-`(N - k)` bundle `U_{N-k,N}`.
Catalogue: qt-con-chern-classes-of-the-tautological-bundle-on-a-grassmannian. -/
theorem orthogonalChernClass_self {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {k : ℕ}
    {T : OrdinaryCohomologyWithCup.{0} ℤ} (c : ChernClasses T)
    [FiberBundle (EuclideanSpace ℂ (Fin (Module.finrank ℂ W - k))) (orthogonalBundle W k)]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ W - k))) (orthogonalBundle W k)] :
    orthogonalChernClass W k c (Module.finrank ℂ W - k) =
      ((T.A _).map (TopPair.incl.map (TopCat.ofHom
        ⟨zeroSection (EuclideanSpace ℂ (Fin (Module.finrank ℂ W - k))) (orthogonalBundle W k),
          Trivialization.continuous_zeroSection ℂ⟩)).op).hom
        (((T.A _).map (TopPair.j (thomPair (EuclideanSpace ℂ (Fin (Module.finrank ℂ W - k))) (orthogonalBundle W k))).op).hom (c.thomClass (Module.finrank ℂ W - k) (orthogonalBundle W k))) :=
  c.chernClass_self _ _

/-- In `H*(Gr(1, 1)) = ℚ` relation (6.1) forces `x_1 = 0`.
Catalogue: qt-con-chern-classes-of-the-tautological-bundle-on-a-grassmannian. -/
theorem cohomology_x_point : Cohomology.x 1 1 1 = 0 := by
  rw [Cohomology.x, dif_neg one_ne_zero, dif_pos le_rfl, Ideal.Quotient.eq_zero_iff_mem,
    if_pos le_rfl]
  refine Ideal.subset_span ⟨1, one_pos, ?_⟩
  rw [chernPoly_of_eq_one (r := 1) _ rfl, chernPoly_of_eq_zero (r := 1 - 1) _ rfl]
  simp [Polynomial.coeff_one]

/-- `Gr(2, 1) = ∅`, so `H_2 = 0` for `N = 1`.
Catalogue: qt-not-reparametrized-generators-xj-n-yj-n-of-hk-by-n-2k-n. -/
theorem cohomology_subsingleton : Subsingleton (Cohomology 1 2) :=
  Ideal.Quotient.subsingleton_iff.2 (if_neg (by norm_num))

/-- In `H*(P¹) = H_1` (`N = 2`), `x_1² = 0`.
Catalogue: qt-not-reparametrized-generators-xj-n-yj-n-of-hk-by-n-2k-n. -/
theorem cohomology_x_sq : Cohomology.x 2 1 1 ^ 2 = 0 := by
  rw [Cohomology.x, dif_neg one_ne_zero, dif_pos le_rfl, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem, if_pos (show 1 ≤ 2 by norm_num),
    chernPoly_of_eq_one (r := 1) _ rfl, chernPoly_of_eq_one (r := 2 - 1) _ rfl]
  exact sq_mem_whitneyIdeal_pair _ _

/-- In `H*(P¹) = H_1` (`N = 2`), `x_1 ≠ 0`.
Catalogue: qt-not-reparametrized-generators-xj-n-yj-n-of-hk-by-n-2k-n. -/
theorem cohomology_x_ne_zero : Cohomology.x 2 1 1 ≠ 0 := by
  let f : Fin 1 ⊕ Fin (2 - 1) → DualNumber ℚ :=
    Sum.elim (fun _ => DualNumber.eps) fun _ => -DualNumber.eps
  let ψ : Cohomology 2 1 →+* DualNumber ℚ :=
    Ideal.Quotient.lift _ (aeval (R := ℚ) f).toRingHom fun a ha => by
      rw [if_pos (show 1 ≤ 2 by norm_num)] at ha
      refine aeval_eq_zero_of_mem _ f ?_ ha
      rw [chernPoly_of_eq_one (r := 1) _ rfl, chernPoly_of_eq_one (r := 2 - 1) _ rfl]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_C,
        Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, f, Sum.elim_inl,
        Sum.elim_inr, Polynomial.C_neg]
      linear_combination (-Polynomial.X ^ 2) * C_eps_mul_C_eps
  intro h
  have h' := congrArg ψ h
  rw [map_zero, Cohomology.x, dif_neg one_ne_zero, dif_pos le_rfl] at h'
  simp only [ψ, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, f,
    Sum.elim_inl] at h'
  exact eps_ne_zero h'

/-- The weight `n = 2k - N`: `Gr(0, 2)` has weight `-2` and `Gr(2, 3)` weight `1`.
Catalogue: qt-not-reparametrized-generators-xj-n-yj-n-of-hk-by-n-2k-n. -/
theorem weight_eq : weight 2 0 = -2 ∧ weight 3 2 = 1 := by decide

/-- `y_{0,n} = 1`, the convention used by the formulas (6.5).
Catalogue: qt-not-reparametrized-generators-xj-n-yj-n-of-hk-by-n-2k-n. -/
theorem cohomology_y_zero (N k : ℕ) : Cohomology.y N k 0 = 1 := by
  rw [Cohomology.y, dif_pos rfl]

/-- `G_{1,0}` (a line inside the zero space) is empty.
Catalogue: qt-def-partial-flag-variety-3. -/
theorem partialFlag_isEmpty (K V : Type) [DivisionRing K] [AddCommGroup V] [Module K V] :
    IsEmpty (PartialFlag K V 1 0) :=
  ⟨fun p => by
    have h := Submodule.rank_mono p.2
    rw [p.1.1.2, p.1.2.2] at h
    have : (1 : ℕ) ≤ 0 := by exact_mod_cast h
    omega⟩

/-- `G_{0,1}` in `ℚ` contains the flag `0 ⊊ ℚ`, whose two subspaces are comparable but distinct.
Catalogue: qt-def-partial-flag-variety-3. -/
theorem partialFlag_bot_top :
    ∃ p : PartialFlag ℚ ℚ 0 1, p.1.1.1 = ⊥ ∧ p.1.2.1 = ⊤ ∧ p.1.1.1 ≠ p.1.2.1 :=
  ⟨⟨(⟨⊥, by simp⟩, ⟨⊤, by simp [rank_top, Module.rank_self]⟩), bot_le⟩, rfl, rfl, bot_ne_top⟩

/-- `G_{1,0}` in `ℚ`, with decreasing dimensions, contains `(ℚ, 0)`.
Catalogue: qt-def-iterated-partial-flag-variety-2. -/
theorem iteratedFlag_nonempty_decreasing : Nonempty (IteratedFlag ℚ ℚ ![1, 0]) :=
  ⟨⟨fun i => match i with
      | 0 => ⟨⊤, by simp [rank_top, Module.rank_self]⟩
      | 1 => ⟨⊥, by simp⟩,
    fun i => by
      obtain rfl := Subsingleton.elim i 0
      exact Or.inr bot_le⟩⟩

/-- Equal consecutive ranks force equal subspaces: two distinct lines in `ℚ²` are not a flag of
type `(1, 1)`.
Catalogue: qt-def-iterated-partial-flag-variety-2. -/
theorem iteratedFlag_eq_of_rank_eq (F : IteratedFlag ℚ (ℚ × ℚ) ![1, 1]) :
    (F.1 0).1 = (F.1 1).1 := by
  have h0 := Module.finrank_eq_of_rank_eq (F.1 0).2
  have h1 := Module.finrank_eq_of_rank_eq (F.1 1).2
  rcases F.2 0 with h | h
  · exact Submodule.eq_of_le_of_finrank_eq h (h0.trans h1.symm)
  · exact (Submodule.eq_of_le_of_finrank_eq h (h1.trans h0.symm)).symm

/-- `G_{0,2}` in `ℂ¹` is empty, so `H_{0,2} = 0` for `N = 1`.
Catalogue: qt-def-partial-flag-variety-3. -/
theorem flagCohomology_subsingleton : Subsingleton (FlagCohomology 1 0 2) :=
  Ideal.Quotient.subsingleton_iff.2 (if_neg (by norm_num))

/-- `G_{0,1}` in `ℂ¹` is a point, so `H_{0,1} ≠ 0` for `N = 1`.
Catalogue: qt-def-partial-flag-variety-3. -/
theorem flagCohomology_nontrivial_point : Nontrivial (FlagCohomology 1 0 1) := by
  let ψ : FlagCohomology 1 0 1 →+* ℚ :=
    Ideal.Quotient.lift _ (aeval (R := ℚ) fun _ => (0 : ℚ)).toRingHom fun a ha => by
      rw [if_pos (show 0 ≤ 1 ∧ 1 ≤ 1 by omega)] at ha
      refine aeval_eq_zero_of_mem _ _ ?_ ha
      simp [chernPoly]
  exact nontrivial_of_ne 1 0 fun h => by simpa using congrArg ψ h

/-- `H_{1,0} = H_{0,1}` (`N = 1`) is the ring of a point, not zero: `G_{1,0} = G_{0,1}`.
Catalogue: qt-con-iterated-tensor-bimodule-hk1-km. -/
theorem bimodule_nontrivial_decreasing : Nontrivial (FlagCohomology.bimodule 1 1 0).1 := by
  show Nontrivial (FlagCohomology 1 0 1)
  exact flagCohomology_nontrivial_point

/-- The iterated bimodule of a one-term sequence `[k]` is `H_k` itself.
Catalogue: qt-con-iterated-tensor-bimodule-hk1-km. -/
theorem iterated_nil (N k : ℕ) :
    (FlagCohomology.iterated N k []).1 = CommRingCat.of (Cohomology N k) := rfl

/-- For `a > b` the actions are swapped: `H_1` acts on `H_{1,0} = H_{0,1}` (`N = 2`) through `p₂*`,
which sends `x_{1}` to `ξ`.
Catalogue: qt-con-iterated-tensor-bimodule-hk1-km. -/
theorem bimodule_decreasing_x_one :
    (FlagCohomology.bimodule 2 1 0).2.1 (Cohomology.x 2 1 1) = xi 2 0 := by
  show fromLarge 2 0 1 (Cohomology.x 2 1 1) = xi 2 0
  rw [Cohomology.x, dif_neg one_ne_zero, dif_pos le_rfl, xi]
  simp only [fromLarge, structureMaps, Ideal.Quotient.lift_mk, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inl, chernPoly_of_eq_one,
    chernPoly_of_eq_zero, one_mul, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X, Nat.reduceSub, Nat.reduceAdd, if_true, one_ne_zero, if_false,
    zero_add]

/-- The tensor step for `[0, 1]` (`N = 2`): `H_{0,1} ⊗_{H_1} H_1 ≅ H_{0,1}`, carrying the action
of `H_0` to `p₁*` and that of `H_1` to `p₂*`.
Catalogue: qt-con-iterated-tensor-bimodule-hk1-km. -/
theorem iterated_pair :
    ∃ e : (FlagCohomology.iterated 2 0 [1]).1 ≃+* FlagCohomology 2 0 1,
      (∀ a, e ((FlagCohomology.iterated 2 0 [1]).2.1 a) = fromSmall 2 0 1 a) ∧
      ∀ b : Cohomology 2 1, e ((FlagCohomology.iterated 2 0 [1]).2.2 b) = fromLarge 2 0 1 b := by
  let _ := (fromLarge 2 0 1).toAlgebra
  have _ : IsScalarTower (Cohomology 2 1) (Cohomology 2 1) (FlagCohomology 2 0 1) :=
    ⟨fun a b c => by rw [smul_eq_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      map_mul, mul_assoc]⟩
  refine ⟨(Algebra.TensorProduct.rid (Cohomology 2 1) (Cohomology 2 1)
    (FlagCohomology 2 0 1)).toRingEquiv, fun a => ?_, fun b => ?_⟩
  · exact one_smul (Cohomology 2 1) (fromSmall 2 0 1 a)
  · show b • (1 : FlagCohomology 2 0 1) = _
    rw [Algebra.smul_def, mul_one]
    rfl

/-- `G_{0,1}` in `ℂ¹` is a point, so `ξ = 0`.
Catalogue: qt-con-chern-class-presentation-of-hk-k-1-and-the-generator. -/
theorem xi_point : FlagCohomology.xi 1 0 = 0 := by
  rw [FlagCohomology.xi, Ideal.Quotient.eq_zero_iff_mem,
    if_pos (show 0 ≤ 0 + 1 ∧ 0 + 1 ≤ 1 by omega)]
  refine Ideal.subset_span ⟨1, one_pos, ?_⟩
  rw [chernPoly_of_eq_zero (r := 0) _ rfl, chernPoly_of_eq_one (r := 0 + 1 - 0) _ rfl,
    chernPoly_of_eq_zero (r := 1 - (0 + 1)) _ rfl]
  simp [Polynomial.coeff_one]

/-- `G_{0,1}` in `ℂ²` is `P¹`, and `ξ ≠ 0` there.
Catalogue: qt-con-chern-class-presentation-of-hk-k-1-and-the-generator. -/
theorem xi_ne_zero : FlagCohomology.xi 2 0 ≠ 0 := by
  let f : Fin 0 ⊕ Fin (0 + 1 - 0) ⊕ Fin (2 - (0 + 1)) → DualNumber ℚ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => DualNumber.eps) fun _ => -DualNumber.eps)
  let ψ : FlagCohomology 2 0 (0 + 1) →+* DualNumber ℚ :=
    Ideal.Quotient.lift _ (aeval (R := ℚ) f).toRingHom fun a ha => by
      rw [if_pos (show 0 ≤ 0 + 1 ∧ 0 + 1 ≤ 2 by omega)] at ha
      refine aeval_eq_zero_of_mem _ f ?_ ha
      rw [chernPoly_of_eq_zero (r := 0) _ rfl, chernPoly_of_eq_one (r := 0 + 1 - 0) _ rfl,
        chernPoly_of_eq_one (r := 2 - (0 + 1)) _ rfl]
      simp only [one_mul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, f,
        Sum.elim_inr, Sum.elim_inl, Polynomial.C_neg]
      linear_combination (-Polynomial.X ^ 2) * C_eps_mul_C_eps
  intro h
  have h' := congrArg ψ h
  rw [map_zero, FlagCohomology.xi] at h'
  simp only [ψ, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, f,
    Sum.elim_inl, Sum.elim_inr] at h'
  exact eps_ne_zero h'

/-- (6.5) for `N = 3`, `k = 1`: `p₁*(y_{1,n}) = ξ + y_1`.
Catalogue: qt-con-explicit-hk-hk-1-bimodule-structure-maps-on-hk-k-1. -/
theorem fromSmall_y_one : fromSmall 3 1 (1 + 1) (Cohomology.y 3 1 1) =
    xi 3 1 + Ideal.Quotient.mk _ (X (.inr (.inr ⟨0, by decide⟩))) := by
  rw [Cohomology.y, dif_neg one_ne_zero, dif_pos (show 1 ≤ 3 - 1 by decide), xi, ← map_add]
  simp only [fromSmall, structureMaps, Ideal.Quotient.lift_mk, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inr, chernPoly_of_eq_one,
    Nat.reduceSub, Nat.reduceAdd, coeff_pair_one]

/-- (6.5) for `N = 3`, `k = 1`: `p₁*(y_{N-k,n}) = ξ y_{N-k-1}`.
Catalogue: qt-con-explicit-hk-hk-1-bimodule-structure-maps-on-hk-k-1. -/
theorem fromSmall_y_two : fromSmall 3 1 (1 + 1) (Cohomology.y 3 1 2) =
    xi 3 1 * Ideal.Quotient.mk _ (X (.inr (.inr ⟨0, by decide⟩))) := by
  rw [Cohomology.y, dif_neg two_ne_zero, dif_pos (show 2 ≤ 3 - 1 by decide), xi, ← map_mul]
  simp only [fromSmall, structureMaps, Ideal.Quotient.lift_mk, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inr, chernPoly_of_eq_one,
    Nat.reduceSub, Nat.reduceAdd, coeff_pair_two]

/-- (6.5) for `N = 3`, `k = 1`: `p₂*(x_{1,n+2}) = x_1 + ξ`.
Catalogue: qt-con-explicit-hk-hk-1-bimodule-structure-maps-on-hk-k-1. -/
theorem fromLarge_x_one : fromLarge 3 1 (1 + 1) (Cohomology.x 3 (1 + 1) 1) =
    Ideal.Quotient.mk _ (X (.inl ⟨0, by decide⟩)) + xi 3 1 := by
  rw [Cohomology.x, dif_neg one_ne_zero, dif_pos (show 1 ≤ 1 + 1 by decide), xi, ← map_add]
  simp only [fromLarge, structureMaps, Ideal.Quotient.lift_mk, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inl, chernPoly_of_eq_one,
    Nat.reduceSub, Nat.reduceAdd, coeff_pair_one]

/-- (6.5) for `N = 3`, `k = 1`: `p₂*(x_{k+1,n+2}) = x_k ξ`.
Catalogue: qt-con-explicit-hk-hk-1-bimodule-structure-maps-on-hk-k-1. -/
theorem fromLarge_x_two : fromLarge 3 1 (1 + 1) (Cohomology.x 3 (1 + 1) 2) =
    Ideal.Quotient.mk _ (X (.inl ⟨0, by decide⟩)) * xi 3 1 := by
  rw [Cohomology.x, dif_neg two_ne_zero, dif_pos (show 2 ≤ 1 + 1 by decide), xi, ← map_mul]
  simp only [fromLarge, structureMaps, Ideal.Quotient.lift_mk, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inl, chernPoly_of_eq_one,
    Nat.reduceSub, Nat.reduceAdd, coeff_pair_two]

/-- The library's `Grassmannian ℂ W k` agrees with the source's `G_k`: for a finite-dimensional
complex vector space `W`, the subspaces it parametrises are exactly the complex `k`-dimensional
linear subspaces of `W`.
Catalogue: qt-def-grassmannian. -/
theorem grassmannian_mathlib_agreement {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (k : ℕ) (U : Submodule ℂ W) :
    U ∈ Set.range (Subtype.val : Grassmannian ℂ W k → Submodule ℂ W) ↔
      Module.finrank ℂ U = k := by
  constructor
  · rintro ⟨G, rfl⟩
    exact Module.finrank_eq_of_rank_eq G.2
  · intro h
    exact ⟨⟨U, by rw [← Module.finrank_eq_rank, h]⟩, rfl⟩

end FlagCohomologySanity
