import Canon.RepresentationTheory.Smooth.Tempered
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.GaussSum

noncomputable section

namespace TemperedSanity

open CategoryTheory Filter Topology Representation Matrix MatrixGroups

theorem rangeTrace_smul_one (c : ℂ) : LinearMap.rangeTrace (c • (1 : Module.End ℂ ℂ)) = c := by
  have h : (c • (1 : Module.End ℂ ℂ)).rangeRestrict ∘ₗ
      (LinearMap.range (c • (1 : Module.End ℂ ℂ))).subtype = c • LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (by simp)
  rw [LinearMap.rangeTrace, h, map_smul, LinearMap.trace_id, smul_eq_mul]
  by_cases hc : c = 0
  · simp [hc]
  · rw [(LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 fun y =>
      ⟨c⁻¹ * y, by simp [hc]⟩)).finrank_eq, Module.finrank_self, Nat.cast_one, mul_one]

theorem rangeTrace_one : LinearMap.rangeTrace (1 : Module.End ℂ ℂ) = 1 := by
  simpa using rangeTrace_smul_one 1

theorem inverse_two_smul : Ring.inverse ((2 : ℂ) • (1 : Module.End ℂ ℂ)) = (2⁻¹ : ℂ) • 1 := by
  have hu : (2 : ℂ) • (1 : Module.End ℂ ℂ) * ((2⁻¹ : ℂ) • 1) = 1 := by ext; norm_num
  have hu' : (2⁻¹ : ℂ) • (1 : Module.End ℂ ℂ) * ((2 : ℂ) • 1) = 1 := by ext; norm_num
  exact Ring.inverse_unit ⟨_, _, hu, hu'⟩

theorem span_one_eq_top : Submodule.span ℂ {(1 : Module.End ℂ ℂ)} = ⊤ :=
  eq_top_iff.2 fun f _ => Submodule.mem_span_singleton.2
    ⟨f 1, LinearMap.ext_ring (by simp)⟩

theorem invariants_linHom_trivial :
    ((Representation.trivial ℂ Unit ℂ).linHom (Representation.trivial ℂ Unit ℂ)).invariants = ⊤ :=
  eq_top_iff.2 fun f _ => (mem_invariants _ f).2 fun g => by
    rw [linHom_apply]; ext; simp

/-- `J_{q|P}(π_λ) = (λ - c)⁻¹`: a single pole at `λ = c`. -/
def Jpole (c : ℂ) : Unit → (Unit → ℂ) → Module.End ℂ ℂ := fun _ ν => (ν () - c)⁻¹ • 1

/-- `J_{P|P} = 1`, `J_{P̄|P}(π_λ) = 2 + 4λ`. -/
def Jt : Bool → (Unit → ℂ) → Module.End ℂ ℂ
  | true, _ => 1
  | false, ν => (2 + 4 * ν ()) • 1

/-- `µ_{P|P} = 1`, `µ_{P̄|P}(π_λ) = 1 + λ`. -/
def μt : Bool → (Unit → ℂ) → ℂ
  | true, _ => 1
  | false, ν => 1 + ν ()

/-- `θ_P(Λ) = Λ`, `θ_{P̄}(Λ) = -Λ`. -/
def θt : Bool → (Unit → ℂ) → ℂ
  | true, Λ => Λ ()
  | false, Λ => -Λ ()

theorem zero_mem_closure :
    (0 : Unit → ℂ) ∈ closure {Λ : Unit → ℂ | (∀ i, (Λ i).re = 0) ∧ ∀ q, θt q Λ ≠ 0} := by
  have hpos (n : ℕ) : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun (n : ℕ) (_ : Unit) => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
    (tendsto_pi_nhds.2 fun _ => ?_) (Eventually.of_forall fun n => ?_)
  · simpa using ((Complex.continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I
  · refine ⟨fun _ => by simp, fun q => ?_⟩
    have h : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos n)) Complex.I_ne_zero
    cases q
    · exact neg_ne_zero.2 h
    · exact h

/-- `t ↦ e^t (1 t; 0 1)` on `ℂ²`. -/
def jordanMap (t : ℂ) : Module.End ℂ (ℂ × ℂ) where
  toFun v := (Complex.exp t * (v.1 + t * v.2), Complex.exp t * v.2)
  map_add' v w := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' c v := Prod.ext (by simp; ring) (by simp; ring)

/-- The representation `t ↦ e^t (1 t; 0 1)` of the additive group `ℂ` on `ℂ²`. -/
def ρJ : Representation ℂ (Multiplicative ℂ) (ℂ × ℂ) where
  toFun g := jordanMap g.toAdd
  map_one' := LinearMap.ext fun v => Prod.ext (by simp [jordanMap]) (by simp [jordanMap])
  map_mul' g h := LinearMap.ext fun v => Prod.ext
    (by simp [jordanMap, Complex.exp_add]; ring) (by simp [jordanMap, Complex.exp_add]; ring)

theorem ρJ_apply (g : Multiplicative ℂ) (v : ℂ × ℂ) :
    ρJ g v = (Complex.exp g.toAdd * (v.1 + g.toAdd * v.2), Complex.exp g.toAdd * v.2) := rfl

/-- The character `t ↦ e^t` of the additive group `ℂ` on `ℂ`. -/
def χexp : Representation ℂ (Multiplicative ℂ) ℂ where
  toFun g := Complex.exp g.toAdd • LinearMap.id
  map_one' := LinearMap.ext fun v => by simp
  map_mul' g h := LinearMap.ext fun v => by simp [Complex.exp_add, mul_smul]; ring

theorem ker_snd_invariant (g : Multiplicative ℂ) :
    LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) ≤ (LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)).comap (ρJ g) :=
  fun v hv => by
    simp only [LinearMap.mem_ker, LinearMap.snd_apply, Submodule.mem_comap] at hv ⊢
    simp [ρJ_apply, hv]

/-- `ℤˣ = {±1}` acting on `{1, -1} ⊆ ℤ`: one Levi class. -/
abbrev LU := LeviOrbitUnion (fun _ : Unit => ℤˣ) (fun _ => ℤ) (fun _ => ({1, -1} : Set ℤ))

/-- The class of `n` in `LU`. -/
def cls (n : ({1, -1} : Set ℤ)) : LU :=
  (⟨(), Quot.mk _ n⟩ : Σ _ : Unit, Quot fun x y : ({1, -1} : Set ℤ) => ∃ w : ℤˣ, w • (x : ℤ) = y)

/-- A class with trivial stabilizer in `W(L)` has trivial R-group. -/
theorem rGroup_eq_bot_of_stabilizer {G V W X : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [Group W] [MulAction W X] (ρ : Representation ℂ G V) (R : W → Module.End ℂ V) (σ : X)
    (Rσ : Subgroup W) (hσ : MulAction.stabilizer W σ = ⊥) (h : IsKnappSteinRGroup ρ R σ Rσ) :
    Rσ = ⊥ :=
  le_bot_iff.1 (hσ ▸ h.1)

/-- For the trivial group on `ℂ`, `⊥ ≤ ℤ/2` with `R 1 = 1` is an R-group (`End_G(ℂ) = ℂ · 1`). -/
theorem rGroup_bot_trivial : IsKnappSteinRGroup (Representation.trivial ℂ Unit ℂ)
    (fun _ : Multiplicative (ZMod 2) => (1 : Module.End ℂ ℂ)) () ⊥ := by
  refine ⟨bot_le, linearIndependent_unique_iff.2 one_ne_zero, ?_⟩
  rw [invariants_linHom_trivial, Set.range_const, span_one_eq_top]

/-- With `R w = 1` for both `w ∈ ℤ/2`, the whole stabilizer `⊤` is not an R-group. -/
theorem not_rGroup_top : ¬ IsKnappSteinRGroup (Representation.trivial ℂ Unit ℂ)
    (fun _ : Multiplicative (ZMod 2) => (1 : Module.End ℂ ℂ)) () ⊤ := fun h => by
  have := h.2.1.injective (a₁ := ⟨1, Subgroup.mem_top _⟩)
    (a₂ := ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩) rfl
  exact absurd (congrArg Subtype.val this) (by decide)

/-- A pole at the real point `λ = 1` leaves `π` in general position. -/
theorem generalPosition_pole_one : IsInGeneralPosition (Jpole 1) := by
  intro q ν hν v w
  have hne : ν () - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [hν ()] at this
  have hev : AnalyticAt ℂ (fun ν' : Unit → ℂ => ν' () - 1) ν :=
    ((ContinuousLinearMap.proj () : (Unit → ℂ) →L[ℂ] ℂ).analyticAt ν).sub analyticAt_const
  show AnalyticAt ℂ (fun ν' => w ((ν' () - 1)⁻¹ • v)) ν
  simp_rw [map_smul, smul_eq_mul]
  exact (hev.inv hne).mul analyticAt_const

/-- A pole at `λ = 0 ∈ i a_M^*` does not. -/
theorem not_generalPosition_pole_zero : ¬ IsInGeneralPosition (Jpole 0) := fun h => by
  have ha := h () 0 (fun _ => by simp) 1 LinearMap.id
  have hc := ha.continuousAt.comp (f := fun z : ℂ => fun _ : Unit => z)
    (continuous_pi fun _ => continuous_id).continuousAt
  simp [Jpole, Function.comp_def] at hc
  exact hc (Complex.ext (by simp) (by simp))

/-- `L(s) = (3 - s)⁻¹`, `ε(s) = s + 2`: `r = L(0) / (ε(0) L(1)) = (1/3) / (2 · (1/2)) = 1/3`. -/
theorem normalizingFactor_toy :
    normalizingFactor (fun (_ : Unit → ℂ) s => (3 - s)⁻¹) (fun _ s => s + 2) 0 = 1 / 3 := by
  norm_num [normalizingFactor]

/-- Degenerate: `ρ_{P|P} = 0`, so `L ≡ ε ≡ 1` and `r_{P|P} = 1`. -/
theorem normalizingFactor_trivial (ν : Unit → ℂ) :
    normalizingFactor (fun _ _ => 1) (fun _ _ => 1) ν = 1 := by
  simp [normalizingFactor]

/-- The unramified principal series of `SL₂` over a field with `q` residue classes: `L(s) =
(1 - q^{-(s+ν)})⁻¹`, `ε = 1`. The factor is the intertwining integral `∫ φ(w n(x)) dx` of the
spherical `φ`, `φ(1) = 1`: `1` from `|x| ≤ 1`, and from `|x| = q^{n+1}`, a set of volume
`q^{n+1} - q^n`, the value `|x|^{-(1+ν)}`. -/
theorem hasSum_normalizingFactor_unramified {q : ℕ} (hq : 1 < q) {ν : Unit → ℂ}
    (hν : 0 < (ν ()).re) :
    HasSum (fun n : ℕ => ((q : ℂ) ^ (n + 1) - (q : ℂ) ^ n) * ((q : ℂ) ^ (-(1 + ν ()))) ^ (n + 1))
      (normalizingFactor (fun ν s => (1 - (q : ℂ) ^ (-(s + ν ())))⁻¹) (fun _ _ => 1) ν - 1) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set z : ℂ := (q : ℂ) ^ (-ν ()) with hz
  have hz1 : ‖z‖ < 1 := by
    rw [hz, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) (by linarith)
  have h1 : (q : ℂ) ^ (-(1 + ν ())) = (q : ℂ)⁻¹ * z := by
    rw [hz, neg_add, Complex.cpow_add _ _ hq0, Complex.cpow_neg_one]
  have hz' : 1 - z ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hz1
    exact lt_irrefl _ hz1
  have hf : (fun n : ℕ => ((q : ℂ) ^ (n + 1) - (q : ℂ) ^ n) *
      ((q : ℂ) ^ (-(1 + ν ()))) ^ (n + 1)) = fun n => (1 - (q : ℂ)⁻¹) * z * z ^ n := by
    funext n
    rw [h1, mul_pow, inv_pow]
    field_simp
    ring
  have hr : normalizingFactor (fun ν s => (1 - (q : ℂ) ^ (-(s + ν ())))⁻¹) (fun _ _ => 1) ν - 1 =
      (1 - (q : ℂ)⁻¹) * z * (1 - z)⁻¹ := by
    simp only [normalizingFactor, zero_add, one_mul, inv_inv, h1, ← hz]
    field_simp
    ring
  rw [hf, hr]
  exact (hasSum_geometric_of_norm_lt_one hz1).mul_left _

section DepthZero

variable {k : Type*} [Field k]

/-- The upper triangular matrix `(a b; 0 a⁻¹)`. -/
def borelElt (a : kˣ) (b : k) : SL(2, k) :=
  ⟨!![(a : k), b; 0, (a⁻¹ : kˣ)], by simp [det_fin_two_of]⟩

/-- `w n(x) = (0 1; -1 0) (1 x; 0 1) = (0 1; -1 -x)`. -/
def weylUnipotent (x : k) : SL(2, k) :=
  ⟨!![0, 1; -1, -x], by simp [det_fin_two_of]⟩

lemma weylUnipotent_zero_mul (y : k) :
    weylUnipotent 0 * weylUnipotent y = borelElt (-1) (-y) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul]
  simp [weylUnipotent, borelElt]

lemma weylUnipotent_mul (x : kˣ) (y : k) :
    weylUnipotent (x : k) * weylUnipotent y =
      borelElt (-x⁻¹) 1 * weylUnipotent (y - (x⁻¹ : kˣ)) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  simp [weylUnipotent, borelElt, mul_sub]
  constructor <;> ring

variable [Fintype k]

/-- The intertwining operator `J f(g) = ∫ f(w n(x) g) dx` of `SL₂` on the vectors of depth zero of
the principal series of a tamely ramified character: functions of `g mod 𝔭 ∈ SL₂(k)`, `k` the
residue field with `q` elements, on which only `x ∈ 𝒪` contributes: `q⁻¹ ∑_{x ∈ k} f(w n(x) g)`. -/
def depthZeroOperator (f : SL(2, k) → ℂ) (g : SL(2, k)) : ℂ :=
  (Fintype.card k : ℂ)⁻¹ * ∑ x, f (weylUnipotent x * g)

/-- `J_{P|P̄} J_{P̄|P} = χ(-1) q⁻¹` on the vectors of depth zero, for a ramified `χ`. -/
theorem depthZeroOperator_comp {χ : MulChar k ℂ} (hχ : χ ≠ 1) {f : SL(2, k) → ℂ}
    (hf : ∀ (a : kˣ) (b : k) (g : SL(2, k)), f (borelElt a b * g) = χ a * f g) (g : SL(2, k)) :
    depthZeroOperator (depthZeroOperator f) g = χ (-1) / Fintype.card k * f g := by
  classical
  have hq : (Fintype.card k : ℂ) ≠ 0 := by simp
  have hx (x : k) : ∑ y, f (weylUnipotent x * (weylUnipotent y * g)) =
      χ (-x⁻¹) * ∑ y, f (weylUnipotent y * g) +
        if x = 0 then (Fintype.card k : ℂ) * (χ (-1) * f g) else 0 := by
    by_cases h : x = 0
    · have (y : k) : f (weylUnipotent 0 * (weylUnipotent y * g)) = χ (-1) * f g := by
        rw [← mul_assoc, weylUnipotent_zero_mul, hf]; simp
      simp [h, this, MulChar.map_zero]
    · have (y : k) : f (weylUnipotent x * (weylUnipotent y * g)) =
          χ (-x⁻¹) * f (weylUnipotent (y - x⁻¹) * g) := by
        have := weylUnipotent_mul (Units.mk0 x h) y
        rw [Units.val_mk0] at this
        rw [← mul_assoc, this, mul_assoc, hf]; simp
      simp only [this, ← Finset.mul_sum, if_neg h, add_zero]
      congr 1
      exact (Equiv.subRight x⁻¹).sum_comp fun y => f (weylUnipotent y * g)
  have hχ0 : ∑ x : k, χ (-x⁻¹) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hχ]
    exact Equiv.sum_comp (Function.Involutive.toPerm (fun x : k => -x⁻¹) fun x => by simp)
      fun x => χ x
  simp only [depthZeroOperator, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hx, Finset.sum_add_distrib, ← Finset.sum_mul, hχ0, zero_mul, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp

/-- Real example (Langlands' conjecture for a tamely ramified character `χ` of the torus of `SL₂`):
the operators `R_{Q|P} = r_{Q|P}⁻¹ J_{Q|P}` satisfy `R_{P|P̄} R_{P̄|P} = 1`. Here `L = 1` and the
`ε`-factors `c q^{-ν-s} G(χ⁻¹, ψ)`, `c⁻¹ q^{ν-s} G(χ, ψ)` are Gauss sums of absolute value `q^{1/2}`
at `ν = s = 0` (`c` is the value of `χ` at a uniformiser), so that `r_{P|P̄} r_{P̄|P} = χ(-1) q⁻¹`:
with `ε` as a numerator the product would be `χ(-1) q`. -/
theorem normalized_depthZeroOperator_comp {χ : MulChar k ℂ} (hχ : χ ≠ 1) {ψ : AddChar k ℂ}
    (hψ : ψ.IsPrimitive) {f : SL(2, k) → ℂ}
    (hf : ∀ (a : kˣ) (b : k) (g : SL(2, k)), f (borelElt a b * g) = χ a * f g) (c : ℂˣ)
    (ν : Unit → ℂ) (g : SL(2, k)) :
    (normalizingFactor (fun _ _ => 1)
        (fun ν s => (c⁻¹ : ℂˣ) * (Fintype.card k : ℂ) ^ (ν () - s) * gaussSum χ ψ) ν)⁻¹ *
      depthZeroOperator (fun h => (normalizingFactor (fun _ _ => 1)
        (fun ν s => c * (Fintype.card k : ℂ) ^ (-ν () - s) * gaussSum χ⁻¹ ψ) ν)⁻¹ *
          depthZeroOperator f h) g = f g := by
  have hq : (Fintype.card k : ℂ) ≠ 0 := by simp
  have h1 : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  have hG : gaussSum χ ψ * gaussSum χ⁻¹ ψ = χ (-1) * Fintype.card k := by
    rw [← mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ, ← gaussSum_mul_gaussSum_eq_card hχ hψ,
      MulChar.inv_apply_eq_inv', ← eq_inv_of_mul_eq_one_left h1]
    ring
  have hlin (a : ℂ) (F : SL(2, k) → ℂ) :
      depthZeroOperator (fun h => a * F h) g = a * depthZeroOperator F g := by
    simp only [depthZeroOperator, ← Finset.mul_sum]
    ring
  have hpow : (Fintype.card k : ℂ) ^ (ν ()) * (Fintype.card k : ℂ) ^ (-ν ()) = 1 := by
    rw [← Complex.cpow_add _ _ hq, add_neg_cancel, Complex.cpow_zero]
  rw [hlin, depthZeroOperator_comp hχ hf]
  simp only [normalizingFactor, sub_zero, one_mul, mul_one, inv_inv]
  calc _ = ((c⁻¹ : ℂˣ) * c : ℂ) * ((Fintype.card k : ℂ) ^ (ν ()) * (Fintype.card k : ℂ) ^ (-ν ())) *
        (gaussSum χ ψ * gaussSum χ⁻¹ ψ) * (χ (-1) / Fintype.card k) * f g := by ring
    _ = χ (-1) * χ (-1) * (Fintype.card k / Fintype.card k) * f g := by
        rw [hpow, hG, Units.inv_mul]; ring
    _ = f g := by rw [h1, div_self hq, one_mul, one_mul]

end DepthZero

theorem muFamily_true (Λ : Unit → ℂ) : muFamily Jt μt true Λ = 1 := by
  simp [muFamily, Jt, μt]

/-- `M_{P̄}(Λ) = µ_{P̄|P}(π)⁻¹ µ_{P̄|P}(π_{Λ/2}) J_{P̄|P}(π)⁻¹ J_{P̄|P}(π_Λ)
= (1 + Λ/2)(1 + 2Λ)`. -/
theorem muFamily_false (Λ : Unit → ℂ) :
    muFamily Jt μt false Λ = ((1 + Λ () / 2) * (1 + 2 * Λ ())) • (1 : Module.End ℂ ℂ) := by
  have h0 : Jt false 0 = (2 : ℂ) • 1 := by simp [Jt]
  simp only [muFamily, h0, inverse_two_smul]
  ext
  simp [μt, Jt]
  ring

/-- `J_M^µ(π, f) = lim_{Λ → 0} (1 - (1 + Λ/2)(1 + 2Λ))/Λ = -5/2`. -/
theorem muWeightedCharacter_toy : muWeightedCharacter Jt μt θt 1 = -5 / 2 := by
  refine @Tendsto.limUnder_eq _ _ _ _ _ _
    (mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure) _ ?_
  have hg : Tendsto (fun Λ : Unit → ℂ => -5 / 2 - Λ ())
      (𝓝[{Λ : Unit → ℂ | (∀ i, (Λ i).re = 0) ∧ ∀ q, θt q Λ ≠ 0}] 0) (𝓝 (-5 / 2)) := by
    have hc : Continuous fun Λ : Unit → ℂ => -5 / 2 - Λ () :=
      continuous_const.sub (continuous_apply ())
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hg.congr' (eventually_nhdsWithin_of_forall fun Λ hΛ => ?_)
  have h0 : Λ () ≠ 0 := hΛ.2 true
  simp only [Fintype.sum_bool, muFamily_true, muFamily_false, mul_one, rangeTrace_one,
    rangeTrace_smul_one]
  rw [show θt true Λ = Λ () from rfl, show θt false Λ = -Λ () from rfl]
  field_simp
  ring

/-- Test, `M = G`: `P(G) = {G}`, `θ_G = 1`, `J = µ = 1`, so `J_G(π, f) = tr π(f)`. -/
theorem muWeightedCharacter_levi_eq_group (A : Module.End ℂ ℂ) :
    muWeightedCharacter (fun (_ : Unit) (_ : Empty → ℂ) => (1 : Module.End ℂ ℂ)) (fun _ _ => 1)
      (fun _ _ => 1) A = LinearMap.rangeTrace A := by
  refine @Tendsto.limUnder_eq _ _ _ _ _ _ ?_ _ ?_
  · exact mem_closure_iff_nhdsWithin_neBot.1
      (subset_closure ⟨fun i => i.elim, fun _ => one_ne_zero⟩)
  exact tendsto_const_nhds.congr fun Λ => by simp [muFamily, Ring.inverse_one]

/-- The radical of `t ↦ e^t (1 t; 0 1)` is the line `ℂ × 0` (not `⊤`: the quotient is `≠ 0`). -/
theorem langlandsRadical_jordan : langlandsRadical ρJ = LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by
  apply le_antisymm
  · refine sSup_le fun W ⟨hinv, hne⟩ v hv => ?_
    simp only [LinearMap.mem_ker, LinearMap.snd_apply]
    by_contra hb
    apply hne
    have h1 : ((1 : ℂ), (0 : ℂ)) ∈ W := by
      have h2 : ρJ (Multiplicative.ofAdd 1) v - Complex.exp 1 • v ∈ W :=
        W.sub_mem (hinv (Multiplicative.ofAdd 1) hv) (W.smul_mem _ hv)
      have h3 : ρJ (Multiplicative.ofAdd 1) v - Complex.exp 1 • v =
          (Complex.exp 1 * v.2) • ((1 : ℂ), (0 : ℂ)) := by
        ext <;> (simp [ρJ_apply]; try ring)
      rw [h3] at h2
      exact (W.smul_mem_iff (mul_ne_zero (Complex.exp_ne_zero 1) hb)).1 h2
    have h2 : ((0 : ℂ), (1 : ℂ)) ∈ W := by
      have h3 : v - v.1 • ((1 : ℂ), (0 : ℂ)) = v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      exact (W.smul_mem_iff hb).1 (h3 ▸ W.sub_mem hv (W.smul_mem _ h1))
    refine eq_top_iff.2 fun w _ => ?_
    have h3 : w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    rw [h3]
    exact W.add_mem (W.smul_mem _ h1) (W.smul_mem _ h2)
  · refine le_sSup ⟨ker_snd_invariant, fun h => ?_⟩
    have : ((0 : ℂ), (1 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := h ▸ Submodule.mem_top
    simp at this

/-- The Langlands quotient of `t ↦ e^t (1 t; 0 1)` is the character `e^t`. -/
theorem langlandsQuotient_jordan (g : Multiplicative ℂ) (v : ℂ × ℂ) :
    langlandsQuotient ρJ g (Submodule.Quotient.mk v) =
      Complex.exp g.toAdd • Submodule.Quotient.mk v := by
  show Submodule.Quotient.mk (ρJ g v) = _
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, langlandsRadical_jordan]
  simp [ρJ_apply]

/-- Agreement: through `V ⧸ rad = V ⧸ (ℂ × 0)`, the Langlands quotient is Mathlib's quotient
representation by the line `ℂ × 0`. -/
theorem langlandsQuotient_eq_quotient (g : Multiplicative ℂ) (x : (ℂ × ℂ) ⧸ langlandsRadical ρJ) :
    Submodule.quotEquivOfEq _ _ langlandsRadical_jordan (langlandsQuotient ρJ g x) =
      Representation.quotient ρJ (LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)) ker_snd_invariant g
        (Submodule.quotEquivOfEq _ _ langlandsRadical_jordan x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v => rfl

/-- Degenerate case: for the trivial representation on `ℂ²` the proper invariant
subspaces (the two axes among them) sum to `ℂ²`, so the radical is `⊤` and the quotient is `0`. -/
theorem langlandsRadical_trivial_plane (G : Type*) [Group G] :
    langlandsRadical (Representation.trivial ℂ G (ℂ × ℂ)) = ⊤ := by
  have hinv (U : Submodule ℂ (ℂ × ℂ)) (g : G) :
      U ≤ U.comap (Representation.trivial ℂ G (ℂ × ℂ) g) := fun x hx => by simpa using hx
  refine eq_top_iff.2 ((LinearMap.sup_range_inl_inr (R := ℂ) (M := ℂ) (M₂ := ℂ)).symm.le.trans
    (sup_le (le_sSup ⟨hinv _, fun h => ?_⟩) (le_sSup ⟨hinv _, fun h => ?_⟩)))
  · obtain ⟨x, hx⟩ : ((0 : ℂ), (1 : ℂ)) ∈ LinearMap.range (LinearMap.inl ℂ ℂ ℂ) :=
      h ▸ Submodule.mem_top
    simp [Prod.ext_iff] at hx
  · obtain ⟨x, hx⟩ : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.range (LinearMap.inr ℂ ℂ ℂ) :=
      h ▸ Submodule.mem_top
    simp [Prod.ext_iff] at hx

/-- `(ℂ × ℂ) ⧸ rad = (ℂ × ℂ) ⧸ (ℂ × 0) ≃ ℂ` by the second coordinate: an isomorphism from the
Langlands quotient of `t ↦ e^t (1 t; 0 1)` to the character `e^t` on `ℂ`. -/
def langlandsQuotientEquivExp : (langlandsQuotient ρJ).Equiv χexp :=
  Representation.Equiv.mk ((Submodule.quotEquivOfEq _ _ langlandsRadical_jordan).trans
      (LinearMap.quotKerEquivOfSurjective _ LinearMap.snd_surjective)) fun g => by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      have h : langlandsQuotient ρJ g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρJ g v) :=
        rfl
      simp [h, ρJ_apply, χexp]

/-- The packet of the one-element `Π_{φ_M}` with `I = t ↦ e^t (1 t; 0 1)` consists, up to
isomorphism in `Rep ℂ G`, of its Langlands quotient (not of `I` itself). -/
theorem langlandsPacket_jordan (π : Rep ℂ (Multiplicative ℂ)) :
    π ∈ langlandsPacket (fun _ : Unit => Rep.of ρJ) Set.univ ↔
      Nonempty (π ≅ Rep.of (langlandsQuotient ρJ)) := by
  simp [langlandsPacket]

/-- An isomorphic copy on another carrier is in the packet: the character `t ↦ e^t` on `ℂ`. -/
theorem langlandsPacket_jordan_exp_mem :
    Rep.of χexp ∈ langlandsPacket (fun _ : Unit => Rep.of ρJ) Set.univ :=
  ⟨(), Set.mem_univ _, ⟨(Rep.mkIso langlandsQuotientEquivExp).symm⟩⟩

/-- The members of that packet are one-dimensional (the character `e^t`), not `ℂ²`: an
isomorphism-invariant property. -/
theorem langlandsPacket_jordan_finrank :
    ∀ π ∈ langlandsPacket (fun _ : Unit => Rep.of ρJ) Set.univ, Module.finrank ℂ π = 1 := by
  rintro π ⟨_, -, ⟨e⟩⟩
  rw [(Representation.equivOfIso e).toLinearEquiv.finrank_eq]
  show Module.finrank ℂ ((ℂ × ℂ) ⧸ langlandsRadical ρJ) = 1
  rw [(Submodule.quotEquivOfEq _ _ langlandsRadical_jordan).finrank_eq,
    (LinearMap.quotKerEquivOfSurjective _ LinearMap.snd_surjective).finrank_eq,
    Module.finrank_self]

/-- The standard module `I = t ↦ e^t (1 t; 0 1)` itself is not in its packet, nor is anything
isomorphic to it: it is two-dimensional. -/
theorem standardModule_not_mem_langlandsPacket_jordan :
    Rep.of ρJ ∉ langlandsPacket (fun _ : Unit => Rep.of ρJ) Set.univ := fun h => by
  have h1 := langlandsPacket_jordan_finrank _ h
  change Module.finrank ℂ (ℂ × ℂ) = 1 at h1
  rw [Module.finrank_prod, Module.finrank_self] at h1
  omega

/-- Pairs: `Π_φ = {true}`, `R_true = 1`, `R_false = ℤ/2`: `(true, 1)` is a pair, but neither
`(true, w)` for the nontrivial `w` nor `(false, 1)` is. -/
theorem rGroupPairs_toy :
    (true, 1) ∈ rGroupPairs {true}
        (fun σ => if σ then ⊥ else (⊤ : Subgroup (Multiplicative (ZMod 2)))) ∧
      (true, Multiplicative.ofAdd (1 : ZMod 2)) ∉ rGroupPairs {true}
        (fun σ => if σ then ⊥ else (⊤ : Subgroup (Multiplicative (ZMod 2)))) ∧
      (false, 1) ∉ rGroupPairs {true}
        (fun σ => if σ then ⊥ else (⊤ : Subgroup (Multiplicative (ZMod 2)))) := by
  refine ⟨by simp [rGroupPairs], ?_, by simp [rGroupPairs]⟩
  simp only [rGroupPairs, Set.mem_ofPred_eq, Set.mem_singleton_iff, if_true, Subgroup.mem_bot]
  decide

/-- When every `R_σ` is trivial, `T_φ` is the classes of `Π_φ × {1}`. -/
theorem rGroupPacket_trivial_R {X W : Type*} [Group W] [MulAction W X] (packet : Set X) :
    rGroupPacket packet (fun _ => (⊥ : Subgroup W)) = (fun σ => Quot.mk _ (σ, 1)) '' packet := by
  ext q
  constructor
  · rintro ⟨⟨σ, r⟩, ⟨hσ, hr⟩, rfl⟩
    obtain rfl : r = 1 := (Subgroup.mem_bot).1 hr
    exact ⟨σ, hσ, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨(σ, 1), ⟨hσ, Subgroup.one_mem _⟩, rfl⟩

/-- Conjugate pairs are identified: `(σ, r)` and `(w • σ, w r w⁻¹)` give one element of `T_φ`,
even when `w • σ ∉ Π_{φ_M}`. -/
theorem rGroupPacket_conj {X W : Type*} [Group W] [MulAction W X] {packet : Set X}
    {R : X → Subgroup W} {σ : X} {r : W} (hσ : σ ∈ packet) (hr : r ∈ R σ) (w : W) :
    Quot.mk _ (w • σ, w * r * w⁻¹) ∈ rGroupPacket packet R :=
  ⟨(σ, r), ⟨hσ, hr⟩, Quot.sound ⟨w, rfl⟩⟩

/-- `W = Perm Bool` swaps `Π_{φ_M} ∋ true` with `false`; `R_true = 1`: the class of `(false, 1)`
lies in `T_φ` (it is that of `(true, 1)`), the class of `(true, swap)` does not. -/
theorem rGroupPacket_toy :
    Quot.mk _ (false, 1) ∈ rGroupPacket {true}
        (fun σ => if σ then ⊥ else (⊤ : Subgroup (Equiv.Perm Bool))) ∧
      Quot.mk _ (true, Equiv.swap true false) ∉ rGroupPacket {true}
        (fun σ => if σ then ⊥ else (⊤ : Subgroup (Equiv.Perm Bool))) := by
  refine ⟨⟨(true, 1), ⟨rfl, by simp⟩, Quot.sound ⟨Equiv.swap true false, by simp⟩⟩, ?_⟩
  rintro ⟨⟨σ, r⟩, ⟨hσ, hr⟩, h⟩
  rw [Set.mem_singleton_iff] at hσ
  subst hσ
  obtain rfl : r = 1 := by simpa using hr
  have := congrArg (Quot.lift (fun τ : Bool × Equiv.Perm Bool => decide (τ.2 = 1))
    (by rintro _ _ ⟨w, rfl⟩; simp)) h
  simp at this

/-- `G = ℤ`, `H_G(n) = n`, `λ = 1`: the twist of the trivial character at `n = 1` is `e`. -/
theorem twistCharacter_value :
    twistCharacter (fun (γ : Multiplicative ℤ) (_ : Unit) => ((Multiplicative.toAdd γ : ℤ) : ℝ))
      (fun _ => 1) (fun _ => 1) (Multiplicative.ofAdd 1) = Complex.exp 1 := by
  simp [twistCharacter]

/-- Twisting is additive in `λ`: `(τ_λ')_λ = τ_{λ + λ'}`. -/
theorem twistCharacter_twistCharacter {G ι : Type*} [Group G] [Fintype ι] (H : G → ι → ℝ)
    (ν ν' : ι → ℂ) (Θ : G → ℂ) :
    twistCharacter H ν (twistCharacter H ν' Θ) = twistCharacter H (ν + ν') Θ := by
  funext γ
  simp only [twistCharacter, Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.exp_add]
  ring

/-- `T_{temp,ell}(G) = ⋃_ζ T_ell(G, ζ)`. -/
theorem temperedEllipticSet_eq_iUnion {Z X : Type*} (T : Z → Set X) :
    temperedEllipticSet T = ⋃ ζ, T ζ := by
  ext
  simp [temperedEllipticSet]

/-- `T_ell(G, ζ₀) = {0}`, `T_ell(G, ζ₁) = {1}`: the union is `{0, 1}`. -/
theorem temperedEllipticSet_toy :
    temperedEllipticSet (fun ζ : Bool => if ζ then ({0} : Set ℕ) else {1}) = {0, 1} := by
  ext n
  simp [temperedEllipticSet, Bool.exists_bool, or_comm]

/-- The twists of the trivial character of `ℤ` include `n ↦ e^n` but not the constant `2`. -/
theorem ellipticTwistSet_exp_mem :
    (fun γ : Multiplicative ℤ => Complex.exp ((Multiplicative.toAdd γ : ℤ) : ℂ)) ∈
        ellipticTwistSet (fun γ (_ : Unit) => ((Multiplicative.toAdd γ : ℤ) : ℝ)) {fun _ => 1} ∧
      (fun _ => 2) ∉
        ellipticTwistSet (fun γ (_ : Unit) => ((Multiplicative.toAdd γ : ℤ) : ℝ)) {fun _ => 1} := by
  refine ⟨⟨fun _ => 1, rfl, fun _ => 1, funext fun γ => by simp [twistCharacter]⟩, ?_⟩
  rintro ⟨Θ, hΘ, ν, h⟩
  rw [Set.mem_singleton_iff] at hΘ
  subst hΘ
  have := congrFun h 1
  norm_num [twistCharacter] at this

/-- `T_{temp,ell}(G) ⊆ T_ell(G)` (the twist by `λ = 0`). -/
theorem subset_ellipticTwistSet {G ι : Type*} [Group G] [Fintype ι] (H : G → ι → ℝ)
    (T : Set (G → ℂ)) : T ⊆ ellipticTwistSet H T :=
  fun Θ hΘ => ⟨Θ, hΘ, 0, funext fun γ => by simp [twistCharacter]⟩

/-- `1` and `-1` are `W(M)`-conjugate, so they give one point of `⊔_M S(M)/W(M)`. -/
theorem leviOrbitUnion_identifies : cls ⟨1, by simp⟩ = cls ⟨-1, by simp⟩ :=
  Sigma.ext rfl (heq_of_eq (Quot.sound ⟨-1, by simp [Units.smul_def]⟩))

/-- Degenerate: with every `S(M)` empty the disjoint union is empty. -/
theorem leviOrbitUnion_empty :
    IsEmpty (LeviOrbitUnion (fun _ : Unit => ℤˣ) (fun _ => ℤ) (fun _ => (∅ : Set ℤ))) :=
  ⟨fun ⟨_, q⟩ => Quot.induction_on q fun x => x.2⟩

/-- Two Levi classes, induction `n ↦ n` from `G` and `n ↦ n + 10` from `M`, `T_ell(G) = {0}`,
`T_ell(M) = {1}`: `T(G, ζ) = {0, 11}`. -/
theorem inducedEllipticSet_toy :
    inducedEllipticSet (X := fun _ : Bool => ℕ) (fun M n => if M then n else n + 10)
      (fun M => if M then {0} else {1}) = {0, 11} := by
  ext n
  simp only [inducedEllipticSet, Set.mem_iUnion, Set.mem_image, Bool.exists_bool,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff, exists_eq_left]
  omega

/-- `T_ell(G, ζ) ⊆ T(G, ζ)` (the Levi `M = G`, induction the identity). -/
theorem inducedEllipticSet_self {ℳ D : Type*} {X : ℳ → Type*} (ind : ∀ M, X M → D)
    (T : ∀ M, Set (X M)) (M : ℳ) : ind M '' T M ⊆ inducedEllipticSet ind T :=
  Set.subset_iUnion (fun M => ind M '' T M) M

/-- `R_Q(r, σ) = -1`, `I_Q(σ, f) = 3` on `ℂ`: `f_G(τ) = -3`. -/
theorem ellipticDistribution_toy :
    ellipticDistribution (fun _ : Unit => (-1 : ℂ) • (1 : Module.End ℂ ℂ))
      (fun _ : Unit => (3 : ℂ) • 1) () () = -3 := by
  rw [ellipticDistribution, show (-1 : ℂ) • (1 : Module.End ℂ ℂ) * ((3 : ℂ) • 1) =
    (-3 : ℂ) • 1 by ext; norm_num]
  exact rangeTrace_smul_one _

/-- `r = 1`, `R_Q(1, σ) = 1`: `f_G(τ) = tr I_Q(σ, f)`, the character of `I_Q(σ)`. -/
theorem ellipticDistribution_one {V W H : Type*} [AddCommGroup V] [Module ℂ V]
    (I : H → Module.End ℂ V) (r : W) (f : H) :
    ellipticDistribution (fun _ => 1) I r f = LinearMap.rangeTrace (I f) := by
  simp [ellipticDistribution]

end TemperedSanity

end
