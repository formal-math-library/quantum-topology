import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.SlopeOperators
import Mathlib.Algebra.Polynomial.Basis

/-!
# Slope curves on a cyclic module

Let the base curves of the four-punctured sphere act on a module with a vector `v₀` so that `Y`
generates it from `v₀`, `G v₀ = -(q + q⁻¹) v₀`, `Z v₀ = -q² Y v₀ + β v₀` and the constants are
scalars, those of `Y` and `Z` equal. Then the action lifts to operators of polynomials in `Y`,
which satisfy the three relations, so a curve of height `b` that acts as a scalar up to a given
subspace reduces the module to the span of the powers below `b`.

## Main results

* `Canon.Skein.span_pow_apply_sup_eq_top`
-/

noncomputable section

open Polynomial

namespace Canon.Skein

open SlopeTriangle

variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K]

/-- The values of `G` and `Z` at the powers of `X`, by the two relations that lower the power. -/
def slopeValues (q : Rˣ) (c₀ c β : K) : ℕ → K[X] × K[X]
  | 0 => (C (algebraMap R K (-((q : R) + ↑q⁻¹))),
      C (algebraMap R K (-(q : R) ^ 2)) * X + C β)
  | n + 1 =>
    let a := algebraMap R K q
    let a' := algebraMap R K ↑q⁻¹
    (C a' * (C a' * (X * (slopeValues q c₀ c β n).1) +
        (C a ^ 2 - C a' ^ 2) * (slopeValues q c₀ c β n).2 + (C a - C a') * (C c * X ^ n)),
      C a * (C a * (X * (slopeValues q c₀ c β n).2) -
        (C a ^ 2 - C a' ^ 2) * (slopeValues q c₀ c β n).1 - (C a - C a') * (C c₀ * X ^ n)))

/-- The operators of the base triangle on polynomials. -/
def slopeModel (q : Rˣ) (c₀ c β : K) : SlopeTriangle (Module.End K K[X]) :=
  (⟨(basisMonomials K).constr K fun n => (slopeValues q c₀ c β n).1,
      algebraMap K _ c₀, (1, 0, 0)⟩,
    ⟨LinearMap.mulLeft K X, algebraMap K _ c, (0, 0, 1)⟩,
    ⟨(basisMonomials K).constr K fun n => (slopeValues q c₀ c β n).2,
      algebraMap K _ c, (1, 1, 1)⟩)

variable {q : Rˣ} {c₀ c β : K}

lemma slopeModel_apply_pow (n : ℕ) :
    (slopeModel q c₀ c β).1.elem (X ^ n) = (slopeValues q c₀ c β n).1 ∧
      (slopeModel q c₀ c β).2.2.elem (X ^ n) = (slopeValues q c₀ c β n).2 := by
  rw [← monomial_one_right_eq_X_pow, ← congrFun (coe_basisMonomials K) n]
  exact ⟨Module.Basis.constr_basis .., Module.Basis.constr_basis ..⟩

lemma end_ext_pow {M : Type*} [AddCommGroup M] [Module K M] {f g : K[X] →ₗ[K] M}
    (h : ∀ n, f (X ^ n) = g (X ^ n)) : f = g :=
  (basisMonomials K).ext fun n => by
    rw [congrFun (coe_basisMonomials K) n, monomial_one_right_eq_X_pow]
    exact h n

/-- The model satisfies the three relations. -/
lemma isTriangle_slopeModel : IsTriangle q (slopeModel q c₀ c β) := by
  set a := algebraMap R K q with ha
  set a' := algebraMap R K ↑q⁻¹ with ha'
  set G := (slopeModel q c₀ c β).1.elem with hG
  set Y := (slopeModel q c₀ c β).2.1.elem with hY
  set Z := (slopeModel q c₀ c β).2.2.elem with hZ
  have inv : a * a' = 1 := by rw [ha, ha', ← map_mul, Units.mul_inv, map_one]
  have inv' : (C a : K[X]) * C a' = 1 := by rw [← C_mul, inv, C_1]
  have hs : ∀ (r : R) (p : K[X]), r • p = C (algebraMap R K r) * p := smul_eq_C_algebraMap_mul
  have hk : ∀ (k : K) (p : K[X]), k • p = C k * p := fun k p => smul_eq_C_mul k
  have h₀ : ∀ n, (q : R) • G (Y (X ^ n)) - (↑q⁻¹ : R) • Y (G (X ^ n)) =
      ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2) • Z (X ^ n) + ((q : R) - ↑q⁻¹) • (c • X ^ n) := by
    intro n
    simp only [hY, slopeModel, LinearMap.mulLeft_apply, ← pow_succ']
    show (q : R) • G (X ^ (n + 1)) - _ = _
    rw [hG, hZ, (slopeModel_apply_pow (n + 1)).1, (slopeModel_apply_pow n).1,
      (slopeModel_apply_pow n).2, slopeValues]
    simp only [hs, hk, map_sub, map_pow, ← ha, ← ha']
    linear_combination ((C a') * (X * (slopeValues q c₀ c β n).1) +
      (C a ^ 2 - C a' ^ 2) * (slopeValues q c₀ c β n).2 + (C a - C a') * (C c * X ^ n)) * inv'
  have h₁ : ∀ n, (q : R) • Y (Z (X ^ n)) - (↑q⁻¹ : R) • Z (Y (X ^ n)) =
      ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2) • G (X ^ n) + ((q : R) - ↑q⁻¹) • (c₀ • X ^ n) := by
    intro n
    simp only [hY, slopeModel, LinearMap.mulLeft_apply, ← pow_succ']
    show _ - (↑q⁻¹ : R) • Z (X ^ (n + 1)) = _
    rw [hG, hZ, (slopeModel_apply_pow (n + 1)).2, (slopeModel_apply_pow n).1,
      (slopeModel_apply_pow n).2, slopeValues]
    simp only [hs, hk, map_sub, map_pow, ← ha, ← ha']
    linear_combination -(C a * (X * (slopeValues q c₀ c β n).2) -
      (C a ^ 2 - C a' ^ 2) * (slopeValues q c₀ c β n).1 - (C a - C a') * (C c₀ * X ^ n)) * inv'
  have e₀ : (q : R) • (G * Y) - (↑q⁻¹ : R) • (Y * G) =
      ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2) • Z + ((q : R) - ↑q⁻¹) • algebraMap K (Module.End K K[X]) c :=
    end_ext_pow fun n => by simpa using h₀ n
  have e₁ : (q : R) • (Y * Z) - (↑q⁻¹ : R) • (Z * Y) =
      ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2) • G +
        ((q : R) - ↑q⁻¹) • algebraMap K (Module.End K K[X]) c₀ :=
    end_ext_pow fun n => by simpa using h₁ n
  set cE := algebraMap K (Module.End K K[X]) c
  set D := (q : R) • (Z * G) - (↑q⁻¹ : R) • (G * Z) -
    (((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2) • Y + ((q : R) - ↑q⁻¹) • cE) with hD
  have hcomm : D * Y = Y * D := by
    have hGY : G * Y = ((↑q⁻¹ : R) ^ 2) • (Y * G) +
        (↑q⁻¹ * ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2)) • Z + (↑q⁻¹ * ((q : R) - ↑q⁻¹)) • cE := by
      have h := congrArg (fun z => (↑q⁻¹ : R) • z) e₀
      simp only [smul_sub, smul_add, smul_smul, Units.inv_mul, one_smul] at h
      linear_combination (norm := module) h
    have hZY : Z * Y = ((q : R) ^ 2) • (Y * Z) -
        ((q : R) * ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2)) • G -
          ((q : R) * ((q : R) - ↑q⁻¹)) • algebraMap K (Module.End K K[X]) c₀ := by
      have h := congrArg (fun z => (q : R) • z) e₁
      simp only [smul_sub, smul_add, smul_smul, Units.mul_inv, one_smul] at h
      linear_combination (norm := module) -h
    have hc : ∀ (k : K) (f : Module.End K K[X]),
        f * algebraMap K _ k = algebraMap K _ k * f := fun k f => (Algebra.commutes k f).symm
    have hcE : ∀ f : Module.End K K[X], f * cE = cE * f := hc c
    have hu : (q : R) * ↑q⁻¹ = 1 := Units.mul_inv q
    have hZGY : Z * G * Y = ((↑q⁻¹ : R) ^ 2) • (Z * Y * G) +
        (↑q⁻¹ * ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2)) • (Z * Z) +
          (↑q⁻¹ * ((q : R) - ↑q⁻¹)) • (cE * Z) := by
      rw [mul_assoc, hGY, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        ← mul_assoc, hc]
    have hGZY : G * Z * Y = ((q : R) ^ 2) • (G * Y * Z) -
        ((q : R) * ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2)) • (G * G) -
          ((q : R) * ((q : R) - ↑q⁻¹)) • (algebraMap K (Module.End K K[X]) c₀ * G) := by
      rw [mul_assoc, hZY, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        ← mul_assoc, hc]
    rw [hD, sub_mul, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, hZGY, hGZY, hZY, hGY]
    simp only [mul_sub, mul_add, sub_mul, add_mul, smul_sub, smul_add, mul_smul_comm,
      smul_mul_assoc, mul_assoc, smul_smul, hcE]
    match_scalars <;> grind
  have hD1 : D 1 = 0 := by
    have g0 : G 1 = C (algebraMap R K (-((q : R) + ↑q⁻¹))) := by
      rw [← pow_zero X, hG, (slopeModel_apply_pow 0).1, slopeValues]
    have z0 : Z 1 = C (algebraMap R K (-(q : R) ^ 2)) * X + C β := by
      rw [← pow_zero X, hZ, (slopeModel_apply_pow 0).2, slopeValues]
    have g1 : G X = (slopeValues q c₀ c β 1).1 := by
      rw [← (slopeModel_apply_pow 1).1, hG, pow_one]
    have hlin : ∀ (f : Module.End K K[X]) (k : K) (p : K[X]), f (C k * p) = C k * f p :=
      fun f k p => by rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    have hC : ∀ (f : Module.End K K[X]) (k : K), f (C k) = C k * f 1 := fun f k => by
      rw [← hlin, mul_one]
    simp only [hD, cE, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply, g0, z0, map_add, hlin, hC, g1, hY,
      slopeModel, LinearMap.mulLeft_apply, mul_one]
    simp only [slopeValues, hs, hk, map_sub, map_pow, map_neg, map_add,
      ← ha, ← ha', pow_zero, mul_one]
    clear_value a a'
    grind
  have e₂ : D = 0 := end_ext_pow fun n => by
    rw [LinearMap.zero_apply]
    induction n with
    | zero => rw [pow_zero, hD1]
    | succ n ih =>
      rw [pow_succ', show (X : K[X]) * X ^ n = Y (X ^ n) from rfl,
        ← Module.End.mul_apply, hcomm, Module.End.mul_apply, ih, map_zero]
  refine ⟨e₀, e₁, sub_eq_zero.1 (hD.symm.trans e₂), fun x => ⟨?_, ?_, ?_⟩⟩ <;>
    exact Algebra.commutes _ x

/-- The model satisfies the hypotheses of a base triangle. -/
lemma isBase_slopeModel :
    IsBase (AlgHom.id R (Module.End K K[X])) q (slopeModel q c₀ c β) where
  isTriangle := isTriangle_slopeModel
  form₀ := rfl
  form₁ := rfl
  form₂ := rfl
  apply_Y _ := rfl
  apply_G := by
    show (slopeModel q c₀ c β).1.elem 1 = _
    rw [← pow_zero X, (slopeModel_apply_pow 0).1, slopeValues, pow_zero, smul_eq_C_mul, mul_one]
  apply_Z := by
    show ((slopeModel q c₀ c β).2.2.elem 1).natDegree ≤ 1
    rw [← pow_zero X, (slopeModel_apply_pow 0).2, slopeValues]
    exact natDegree_linear_le
  coeff_Z := by
    show ((slopeModel q c₀ c β).2.2.elem 1).coeff 1 = _
    rw [← pow_zero X, (slopeModel_apply_pow 0).2, slopeValues]
    rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C, if_neg one_ne_zero, add_zero]
  const₀ n := (natDegree_smul_le c₀ (X ^ n)).trans (natDegree_X_pow_le n)
  const₁ n := (natDegree_smul_le c (X ^ n)).trans (natDegree_X_pow_le n)
  const₂ n := (natDegree_smul_le c (X ^ n)).trans (natDegree_X_pow_le n)

variable {𝒜 : Type*} [Ring 𝒜] [Algebra R 𝒜] {S : Type*} [AddCommGroup S] [Module K S]
  [Module R S] [IsScalarTower R K S] {T₀ T : SlopeTriangle 𝒜}

/-- The values of the model go to the values of `G` and `Z` on the module. -/
lemma map_slopeValues (act : 𝒜 →ₐ[R] Module.End K S) (v₀ : S) (hT₀ : IsTriangle q T₀)
    (hG : act T₀.1.elem v₀ = algebraMap R K (-((q : R) + ↑q⁻¹)) • v₀)
    (hZ : act T₀.2.2.elem v₀ = algebraMap R K (-(q : R) ^ 2) • act T₀.2.1.elem v₀ + β • v₀)
    (hc₀ : ∀ s, act T₀.1.const s = c₀ • s) (hc₂ : ∀ s, act T₀.2.2.const s = c • s)
    (π : K[X] →ₗ[K] S) (hπ : ∀ n, π (X ^ n) = (act T₀.2.1.elem ^ n) v₀) (n : ℕ) :
    π (slopeValues q c₀ c β n).1 = act T₀.1.elem (π (X ^ n)) ∧
      π (slopeValues q c₀ c β n).2 = act T₀.2.2.elem (π (X ^ n)) := by
  set Y := act T₀.2.1.elem
  have hX : ∀ p, π (X * p) = Y (π p) := LinearMap.congr_fun
    (end_ext_pow (f := π.comp (LinearMap.mulLeft K X)) (g := Y.comp π) fun n => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_succ', hπ]
      rw [pow_succ', Module.End.mul_apply])
  have hCc : ∀ (k : K) (p : K[X]), π (C k * p) = k • π p := fun k p => by
    rw [← smul_eq_C_mul, map_smul]
  induction n with
  | zero =>
    rw [slopeValues]
    have hπ1 : π (X ^ 0) = v₀ := by rw [hπ, pow_zero, Module.End.one_apply]
    have hπC : ∀ k : K, π (C k) = k • v₀ := fun k => by
      rw [← mul_one (C k), hCc, ← pow_zero X, hπ1]
    refine ⟨?_, ?_⟩
    · rw [hπC, hπ1, hG]
    · have hπX : π X = Y v₀ := by rw [← pow_one X, hπ, pow_one]
      rw [map_add, hπC, hCc, hπX, hπ1, hZ]
  | succ n ih =>
    rw [slopeValues]
    set p := π (X ^ n)
    have hsucc : π (X ^ (n + 1)) = Y p := by rw [pow_succ', hX]
    have e₀ := congrArg (fun z => act z p) hT₀.rel
    have e₁ := congrArg (fun z => act z p) hT₀.rel₁
    simp only [rotate, map_sub, map_add, map_smul, map_mul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, hc₀, hc₂] at e₀ e₁
    have inv : algebraMap R K q * algebraMap R K ↑q⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [← C_pow, ← C_sub]
    simp only [map_add π, map_sub π, hCc, hX, ih.1, ih.2, hsucc]
    simp only [← algebraMap_smul K (_ : R), map_sub, map_pow] at e₀ e₁
    refine ⟨?_, ?_⟩
    · linear_combination (norm := skip) -(algebraMap R K ↑q⁻¹) • e₀
      match_scalars <;> grind
    · linear_combination (norm := skip) (algebraMap R K q) • e₁
      match_scalars <;> grind

/-- **Reduction by a slope curve.** If the base curves act on a module generated from `v₀` by `Y`
as in the model and a curve of height `b` reached from them acts as the scalar `r` modulo `N`,
then the powers of `Y` below `b` span the module modulo `N`. -/
theorem span_pow_apply_sup_eq_top (act : 𝒜 →ₐ[R] Module.End K S) (v₀ : S)
    (hT₀ : IsTriangle q T₀) (hform₀ : T₀.1.form = (1, 0, 0)) (hform₁ : T₀.2.1.form = (0, 0, 1))
    (hform₂ : T₀.2.2.form = (1, 1, 1))
    (hG : act T₀.1.elem v₀ = algebraMap R K (-((q : R) + ↑q⁻¹)) • v₀)
    (hZ : act T₀.2.2.elem v₀ = algebraMap R K (-(q : R) ^ 2) • act T₀.2.1.elem v₀ + β • v₀)
    (hc₀ : ∀ s, act T₀.1.const s = c₀ • s) (hc₁ : ∀ s, act T₀.2.1.const s = c • s)
    (hc₂ : ∀ s, act T₀.2.2.const s = c • s)
    (hgen : Submodule.span K (Set.range fun n : ℕ => (act T₀.2.1.elem ^ n) v₀) = ⊤)
    (hT : Reaches q T₀ T) {b : ℕ} (hb : 0 < b) (hform : T.1.form.2.2 = (b : ℤ) ^ 2) (r : K)
    (N : Submodule K S) (hN : ∀ s, act T.1.elem s - r • s ∈ N) :
    Submodule.span K ((fun j => (act T₀.2.1.elem ^ j) v₀) '' Set.Iio b) ⊔ N = ⊤ := by
  set Y := act T₀.2.1.elem
  set π : K[X] →ₗ[K] S := (basisMonomials K).constr K fun n => (Y ^ n) v₀
  have hπ : ∀ n, π (X ^ n) = (Y ^ n) v₀ := fun n => by
    rw [← monomial_one_right_eq_X_pow, ← congrFun (coe_basisMonomials K) n]
    exact Module.Basis.constr_basis ..
  have hsurj : LinearMap.range π = ⊤ := eq_top_iff.2 <| hgen.ge.trans <| Submodule.span_le.2 <| by
    rintro _ ⟨n, rfl⟩
    exact ⟨X ^ n, hπ n⟩
  have hπR : ∀ (t : R) (p : K[X]), π (t • p) = t • π p := fun t p => π.map_smul_of_tower t p
  let rel : Module.End K K[X] → 𝒜 → Prop := fun u x => ∀ p, π (u p) = act x (π p)
  have hmul : ∀ {u u' x x'}, rel u x → rel u' x' → rel (u * u') (x * x') := fun hu hu' p => by
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, ← hu', ← hu]
  set M := slopeModel q c₀ c β
  have hX : ∀ p, π (X * p) = Y (π p) := LinearMap.congr_fun
    (end_ext_pow (f := π.comp (LinearMap.mulLeft K X)) (g := Y.comp π) fun n => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_succ', hπ]
      rw [pow_succ', Module.End.mul_apply])
  have hbase : ∀ n, π (M.1.elem (X ^ n)) = act T₀.1.elem (π (X ^ n)) ∧
      π (M.2.2.elem (X ^ n)) = act T₀.2.2.elem (π (X ^ n)) := fun n => by
    rw [(slopeModel_apply_pow n).1, (slopeModel_apply_pow n).2]
    exact map_slopeValues act v₀ hT₀ hG hZ hc₀ hc₂ π hπ n
  have hrel : ∀ {T}, Reaches q T₀ T → ∃ T' : SlopeTriangle (Module.End K K[X]),
      Reaches q M T' ∧
      (T'.1.form = T.1.form ∧ rel T'.1.elem T.1.elem ∧ rel T'.1.const T.1.const) ∧
      (T'.2.1.form = T.2.1.form ∧ rel T'.2.1.elem T.2.1.elem ∧ rel T'.2.1.const T.2.1.const) ∧
      (T'.2.2.form = T.2.2.form ∧ rel T'.2.2.elem T.2.2.elem ∧
        rel T'.2.2.const T.2.2.const) := by
    intro T hT
    induction hT with
    | refl =>
      refine ⟨M, .refl, ⟨hform₀.symm, LinearMap.congr_fun (end_ext_pow
          (f := π.comp M.1.elem) (g := (act T₀.1.elem).comp π) fun n => (hbase n).1),
        fun p => ?_⟩, ⟨hform₁.symm, hX, fun p => ?_⟩,
        ⟨hform₂.symm, LinearMap.congr_fun (end_ext_pow (f := π.comp M.2.2.elem)
          (g := (act T₀.2.2.elem).comp π) fun n => (hbase n).2), fun p => ?_⟩⟩
      · rw [hc₀]; exact map_smul π c₀ p
      · rw [hc₁]; exact map_smul π c p
      · rw [hc₂]; exact map_smul π c p
    | rotate _ ih =>
      obtain ⟨T', h, h₁, h₂, h₃⟩ := ih
      exact ⟨_, h.rotate, h₂, h₃, h₁⟩
    | flip _ ih =>
      obtain ⟨T', h, h₁, h₂, h₃⟩ := ih
      refine ⟨_, h.flip, h₂, h₁, ?_, fun p => ?_, h₃.2.2⟩
      · simp only [SlopeTriangle.flip, h₁.1, h₂.1, h₃.1]
      · simp only [SlopeTriangle.flip, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, hπR,
          map_smul, hmul h₁.2.1 h₂.2.1 p, h₃.2.1 p, h₃.2.2 p]
  obtain ⟨T', hT', ⟨hf', hel, -⟩, -, -⟩ := hrel hT
  have h := span_pow_sup_eq_top (f := T'.1.elem) (g := r • LinearMap.id)
    (exists_raises_of_reaches isBase_slopeModel hT' hb (hf' ▸ hform)).1
    (fun n => by
      rw [LinearMap.smul_apply, LinearMap.id_apply, Nat.add_zero]
      exact (natDegree_smul_le r (X ^ n)).trans (natDegree_X_pow_le n)) hb (N.comap π) fun k => by
      rw [Submodule.mem_comap, map_sub, hel, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      exact hN _
  have h' := congrArg (Submodule.map π) h
  rw [Submodule.map_sup, Submodule.map_span, Submodule.map_top, hsurj, ← Set.image_comp,
    show π ∘ (fun j => X ^ j) = fun j => (Y ^ j) v₀ from funext hπ] at h'
  exact eq_top_iff.2 (h'.ge.trans (sup_le_sup_left (Submodule.map_comap_le _ _) _))

end Canon.Skein

end
