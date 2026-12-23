import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundVanishing
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Faithful
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator
import Canon.Other.Proofs.Lemmas.Skein.Torus.FreePresentation
import Canon.Other.Proofs.Lemmas.Skein.Torus.LinearAutomorphism
import Canon.Other.Proofs.Lemmas.Skein.Threading.TwistPolynomial
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TorusTwistPeriodicity

/-!
# The round tube with the twist polynomial on it

In space a skein of the shell round the tube has the value it has with `S_(r-1)` of any curve
replaced by zero, and a longitude has the value of a trivial circle. So the twist polynomial on
the tube has the value one after the skein beside it is sheared along the longitude: this is the
blow-down of a circle with framing one, in the colours.

## Main results

* `Canon.SkeinModule.map_mul_colour_mul_eq_zero`: `S_(r-1)` of a curve vanishes between skeins in
  space;
* `Canon.RoundTube.skein_twistPolynomial_mul`: the twist polynomial shears.
-/

noncomputable section

open Polynomial Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

/-- Threading the stack of two links gives the product of the threaded skeins. -/
theorem SkeinAlgebra.threadEach_stack (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (P : Fin L.numComponents → R[X]) (Q : Fin K.numComponents → R[X]) :
    SkeinModule.threadEach (Skein.thickeningOrientation o) A (L.stack K) (Fin.append P Q) =
      (show SkeinAlgebra o R A from
        (show SkeinAlgebra o R A from
            SkeinModule.threadEach (Skein.thickeningOrientation o) A L P) *
          (show SkeinAlgebra o R A from
            SkeinModule.threadEach (Skein.thickeningOrientation o) A K Q)) :=
  SkeinModule.threadEach_union_map L K P Q Skein.contMDiff_raise Skein.raise_injective
    (Skein.isOrientationPreserving_raise o) Skein.contMDiff_lower Skein.lower_injective
    (Skein.isOrientationPreserving_lower o) Skein.disjoint_range_raise_lower _

/-- At a `4r`-th root of unity at which `A² - A⁻²` and `r` are regular, `S_(r-1)` of a curve
between any two skeins of a thickened surface vanishes under every embedding in space. -/
theorem SkeinModule.map_mul_colour_mul_eq_zero
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0)
    {f : F × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3) f)
    (γ : SimpleClosedCurve I F) (a b : SkeinAlgebra o R A) :
    SkeinModule.map R A hf hinj ho
      (a * aeval (SkeinAlgebra.mk o R A γ.flatLift) (Chebyshev.S R ((r : ℤ) - 1)) * b) = 0 := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (SkeinModule (standardOrientation 3) R A)
    exact Subsingleton.elim _ _
  let Φ : SkeinAlgebra o R A →ₗ[R] SkeinModule (standardOrientation 3) R A :=
    SkeinModule.map R A hf hinj ho
  show Φ _ = 0
  induction a using SkeinAlgebra.induction_on with
  | h0 => rw [zero_mul, zero_mul, map_zero]
  | hadd a a' ha ha' => rw [add_mul, add_mul, map_add, ha, ha', add_zero]
  | hmk s L =>
    rw [smul_mul_assoc, smul_mul_assoc, map_smul]
    refine smul_eq_zero_of_right _ ?_
    induction b using SkeinAlgebra.induction_on with
    | h0 => rw [mul_zero, map_zero]
    | hadd b b' hb hb' => rw [mul_add, map_add, hb, hb', add_zero]
    | hmk t K =>
      rw [mul_smul_comm, map_smul]
      refine smul_eq_zero_of_right _ (Skein.SpaceBracket.eq_zero_of_spaceBracket_eq_zero ?_)
      let t : ∀ N : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
          (Fin N.numComponents → R[X]) → SkeinAlgebra o R A :=
        SkeinModule.threadEach (Skein.thickeningOrientation o) A
      have hL : SkeinAlgebra.mk o R A L = t L fun _ => X := (SkeinModule.threadEach_X L).symm
      have hK : SkeinAlgebra.mk o R A K = t K fun _ => X := (SkeinModule.threadEach_X K).symm
      have hγ : aeval (SkeinAlgebra.mk o R A γ.flatLift) (Chebyshev.S R ((r : ℤ) - 1)) =
          t γ.flatLift fun _ => Chebyshev.S R ((r : ℤ) - 1) :=
        SkeinModule.isThreading_iff_eq_threadEach.1 (SkeinAlgebra.isThreading_flatLift γ)
      have hmul : ∀ N N' P Q, t N P * t N' Q = t (N.stack N') (Fin.append P Q) :=
        fun N N' P Q => (SkeinAlgebra.threadEach_stack N N' P Q).symm
      rw [hL, hK, hγ, hmul]
      erw [hmul]
      show Skein.SpaceBracket.spaceBracket A (SkeinModule.map R A hf hinj ho _) = 0
      refine (congrArg _ (SkeinModule.threadEach_map ((L.stack γ.flatLift).stack K) _ hf hinj
        ho).symm).trans ?_
      refine Skein.SpaceBracket.spaceBracket_threadEach_colour_eq_zero hreg hr hA hrr _
        (Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1))) _ ?_
      exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)

namespace RoundTube

open Skein.Torus (threaded skeinLinearMap)

section CommRing

/-- The longitude on the right of a skein of the shell is a scalar. -/
theorem skein_mul_aeval_longitude (y : SkeinAlgebra Skein.Torus.orientation R A) (p : R[X]) :
    skein R A (y * aeval (threaded A 1 0) p) =
      p.eval (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • skein R A y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, eval_add, add_smul]
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, map_smul, eval_monomial, ← smul_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, skein_mul_longitude, ih, smul_smul]
      congr 1
      exact (pow_succ' _ _).symm

/-- The meridian and the longitude generate the skein algebra of the torus, where `A² - A⁻²` is
invertible. -/
theorem adjoin_threaded_axes (hd : IsUnit ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) :
    Algebra.adjoin R ({threaded A 1 0, threaded A 0 1} :
      Set (SkeinAlgebra Skein.Torus.orientation R A)) = ⊤ := by
  obtain ⟨e₁, e₂, e₃⟩ := Skein.Torus.capping_standardCurves (R := R) A
  set S := Algebra.adjoin R ({threaded A 1 0, threaded A 0 1} :
    Set (SkeinAlgebra Skein.Torus.orientation R A))
  have h1 : threaded A 1 0 ∈ S := Algebra.subset_adjoin (by simp)
  have h2 : threaded A 0 1 ∈ S := Algebra.subset_adjoin (by simp)
  have h3 : threaded A 1 1 ∈ S := by
    have h := congrArg (Skein.Torus.capping A) (Skein.Torus.commutator_relations (R := R) A).1
    rw [map_sub, map_smul, map_smul, map_smul, map_mul, map_mul, e₁, e₂, e₃] at h
    obtain ⟨u, hu⟩ := hd
    rw [← hu] at h
    rw [← inv_smul_smul u (threaded A 1 1), Units.smul_def u, ← h]
    exact S.smul_mem (sub_mem (S.smul_mem (mul_mem h1 h2) _) (S.smul_mem (mul_mem h2 h1) _)) _
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨z, rfl⟩ := Skein.Torus.cappedLift_surjective A y
  induction z using FreeAlgebra.induction with
  | grade0 s => rw [AlgHom.commutes]; exact S.algebraMap_mem s
  | grade1 i =>
    fin_cases i <;> simp [Skein.Torus.cappedLift, e₁, e₂, e₃, h1, h2, h3]
  | mul a b ha hb => rw [map_mul]; exact mul_mem (ha trivial) (hb trivial)
  | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)

end CommRing

variable {K : Type*} [Field K] {B : Kˣ} {r : ℕ}

open Skein.Torus (orientation)

private theorem det_shear (k : ℤ) : (1 : ℤ) * 1 - k * 0 = 1 := by norm_num

/-- The shear `k` times along the longitude. -/
def shear (B : Kˣ) (k : ℤ) : SkeinAlgebra orientation K B →ₐ[K] SkeinAlgebra orientation K B :=
  skeinLinearMap B (det_shear k)

/-- The shears move threaded curves. -/
theorem shear_threaded (k p q : ℤ) : shear B k (threaded B p q) = threaded B (p + k * q) q := by
  rw [shear, TwistPeriodicity.skeinLinearMap_threaded]
  simp

/-- The skeins of the shell that vanish in space under every product from the left. -/
private def shellKernel (B : Kˣ) : Ideal (SkeinAlgebra orientation K B) where
  carrier := {a | ∀ b, skein K B (b * a) = 0}
  add_mem' := fun ha ha' b => by rw [mul_add, map_add, ha b, ha' b, add_zero]
  zero_mem' := fun b => by rw [mul_zero, map_zero]
  smul_mem' := fun c a ha b => by rw [smul_eq_mul, ← mul_assoc]; exact ha _

/-- The action of the skeins of the shell on those seen in space. -/
private def shellAction (B : Kˣ) : SkeinAlgebra orientation K B →ₐ[K]
    Module.End K (SkeinAlgebra orientation K B ⧸ shellKernel B) :=
  Algebra.lsmul K K _

private theorem skein_eq_of_shellAction {a b : SkeinAlgebra orientation K B}
    (h : shellAction B a = shellAction B b) : skein K B a = skein K B b := by
  have h1 := (Submodule.Quotient.eq (shellKernel B)).1
    (LinearMap.congr_fun h (Submodule.Quotient.mk 1)) 1
  simpa [sub_eq_zero] using h1

variable (hA : IsPrimitiveRoot B (4 * r)) (hr : 2 ≤ r)
include hA hr

private theorem sq_sub_ne_zero : (B : K) ^ 2 - (↑B⁻¹ : K) ^ 2 ≠ 0 := fun h => by
  have h4 : B ^ 4 = 1 := Units.ext <| by
    rw [Units.val_inv_eq_inv_val] at h
    field_simp at h
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination h
  have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 4 h4)
  omega

private theorem shear_add_apply (j k : ℤ) (y : SkeinAlgebra orientation K B) :
    shear B j (shear B k y) = shear B (j + k) y := by
  have h : (shear B j).comp (shear B k) = shear B (j + k) :=
    AlgHom.ext_of_adjoin_eq_top (adjoin_threaded_axes (sq_sub_ne_zero hA hr).isUnit) <| by
      rintro _ (rfl | rfl) <;> simp [shear_threaded, add_comm]
  exact AlgHom.congr_fun h y

private theorem shear_zero_apply (y : SkeinAlgebra orientation K B) : shear B 0 y = y := by
  have h : shear B 0 = AlgHom.id K _ :=
    AlgHom.ext_of_adjoin_eq_top (adjoin_threaded_axes (sq_sub_ne_zero hA hr).isUnit) <| by
      rintro _ (rfl | rfl) <;> simp [shear_threaded]
  exact AlgHom.congr_fun h y

variable (hrr : (r : K) ≠ 0)
include hrr

private theorem aeval_shellAction_colour :
    aeval (shellAction B (threaded B 1 0)) (Chebyshev.S K ((r : ℤ) - 1)) = 0 := by
  rw [aeval_algHom_apply]
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine (Submodule.Quotient.mk_eq_zero _).2 fun b => ?_
  show skein K B (b * (aeval (threaded B 1 0) (Chebyshev.S K ((r : ℤ) - 1)) * a)) = 0
  rw [← mul_assoc, Skein.Torus.threaded_of_isCoprime B 1 0 isCoprime_one_left]
  refine SkeinModule.map_mul_colour_mul_eq_zero (fun z hz => ?_) (by omega) hA.pow_eq_one
    (fun z hz => (mul_eq_zero.1 hz).resolve_left hrr) contMDiff_shell shell_injective
    isOrientationPreserving_shell _ b a
  refine (mul_eq_zero.1 hz).resolve_left ?_
  have h := sq_sub_ne_zero hA hr
  rwa [zpow_neg, ← inv_zpow, zpow_two, zpow_two, Units.val_mul, Units.val_mul, ← pow_two,
    ← pow_two]

omit hrr in
/-- Where the longitude is killed by `S_(r-1)`, the twist polynomial of it carries every skein of
the torus to its shear, and its power `4r - 1` to the inverse shear. -/
private theorem twist_mul_map {C : Type*} [Ring C] [Algebra K C]
    (π : SkeinAlgebra orientation K B →ₐ[K] C)
    (hx : aeval (π (threaded B 1 0)) (Chebyshev.S K ((r : ℤ) - 1)) = 0)
    (y : SkeinAlgebra orientation K B) :
    π (aeval (threaded B 1 0) (Skein.twistPolynomial B r) * y) =
        π (shear B 1 y * aeval (threaded B 1 0) (Skein.twistPolynomial B r)) ∧
      π (aeval (threaded B 1 0) (Skein.twistPolynomial B r ^ (4 * r - 1)) * y) =
        π (shear B (-1) y *
          aeval (threaded B 1 0) (Skein.twistPolynomial B r ^ (4 * r - 1))) := by
  set T := aeval (π (threaded B 1 0)) (Skein.twistPolynomial B r) with hT
  simp only [map_mul, map_pow, ← aeval_algHom_apply, ← hT]
  have key : ∀ y, T * π y = π (shear B 1 y) * T := fun y => by
    refine Skein.mul_map_eq_map_mul_of_mem_adjoin π (π.comp (shear B 1)) ?_
      ((adjoin_threaded_axes (sq_sub_ne_zero hA hr).isUnit).ge Algebra.mem_top : y ∈ _)
    rintro _ (rfl | rfl)
    · rw [AlgHom.comp_apply, shear_threaded]
      simp only [mul_zero, add_zero]
      have h : aeval (π (threaded B 1 0)) (Skein.twistPolynomial B r * X) =
          aeval (π (threaded B 1 0)) (X * Skein.twistPolynomial B r) := by rw [mul_comm]
      simpa [hT] using h
    · rw [AlgHom.comp_apply, shear_threaded]
      simp only [zero_add, mul_one]
      obtain ⟨e₁, e₂, e₃⟩ := Skein.Torus.capping_standardCurves (R := K) B
      obtain ⟨c₁, -, c₃⟩ := Skein.Torus.commutator_relations (R := K) B
      have d₁ := congrArg (π.comp (Skein.Torus.capping B)) c₁
      have d₃ := congrArg (π.comp (Skein.Torus.capping B)) c₃
      simp only [AlgHom.comp_apply, map_sub, map_smul, map_mul, e₁, e₂, e₃] at d₁ d₃
      exact Skein.aeval_twistPolynomial_mul hA hr hx d₁ d₃
  have hpow : T ^ (4 * r) = 1 := Skein.aeval_twistPolynomial_pow hA (by omega) hx
  have hn : 4 * r - 1 + 1 = 4 * r := by omega
  have hy : y = shear B 1 (shear B (-1) y) := by
    rw [shear_add_apply hA hr, add_neg_cancel, shear_zero_apply hA hr]
  refine ⟨key y, ?_⟩
  calc T ^ (4 * r - 1) * π y
      = T ^ (4 * r - 1) * (π (shear B 1 (shear B (-1) y)) * T) * T ^ (4 * r - 1) := by
        rw [← hy, mul_assoc (T ^ (4 * r - 1)), mul_assoc (π y), ← pow_succ', hn, hpow, mul_one]
    _ = π (shear B (-1) y) * T ^ (4 * r - 1) := by
        rw [← key, ← mul_assoc (T ^ (4 * r - 1)), ← pow_succ, hn, hpow, one_mul]

omit hrr in
/-- The twist polynomial has the value one at the value of a trivial circle. -/
private theorem eval_twistPolynomial_circle :
    (Skein.twistPolynomial B r).eval (-((B : K) ^ 2 + (↑B⁻¹ : K) ^ 2)) = 1 := by
  have h := Skein.eval_twistPolynomial_zero hA hr
  rw [Skein.Encircling.loopEigen] at h
  convert h using 2
  ring

/-- At a primitive `4r`-th root of unity the twist polynomial on the tube has, beside a skein of
the shell, the value of no tube beside the skein sheared once along the longitude. -/
theorem skein_twistPolynomial_mul (y : SkeinAlgebra orientation K B) :
    skein K B (aeval (threaded B 1 0) (Skein.twistPolynomial B r) * y) =
      skein K B (shear B 1 y) := by
  rw [skein_eq_of_shellAction
      (twist_mul_map hA hr (shellAction B) (aeval_shellAction_colour hA hr hrr) y).1,
    skein_mul_aeval_longitude, eval_twistPolynomial_circle hA hr, one_smul]

end RoundTube

end Canon
