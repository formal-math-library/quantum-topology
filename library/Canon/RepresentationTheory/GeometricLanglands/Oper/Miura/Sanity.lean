import Canon.RepresentationTheory.GeometricLanglands.Oper.Miura
import Mathlib.Algebra.Polynomial.Derivation

noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry Polynomial

namespace MiuraSanity

/-- The affine line `Spec ℚ[t]` with coordinate `t` and `∂ = d/dt`. -/
def lineCoord : CurveCoordinate ℚ ℚ[X] where
  coord := X
  deriv := derivative'
  deriv_coord := by simp
  eq_smul_deriv ξ := derivation_ext (by simp)

/-- `½ ∈ ℚ`. -/
instance invertibleTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- `½ ∈ ℚ[t]`. -/
instance invertibleTwoPoly : Invertible (2 : ℚ[X]) :=
  (invertibleTwoRat.map (algebraMap ℚ ℚ[X])).copy 2 (map_ofNat _ 2).symm

/-- `½ ∈ ℚ⟦t⟧`. -/
instance invertibleTwoPowerSeries : Invertible (2 : ℚ⟦X⟧) :=
  (invertibleTwoRat.map (algebraMap ℚ ℚ⟦X⟧)).copy 2 (map_ofNat _ 2).symm

/-- A line `A v`, `v₁ = 1`, is a complement of `A e₀` in `A²`. -/
theorem isCompl_span_of_one {A : Type*} [CommRing A] (v : Fin 2 → A) (hv : v 1 = 1) :
    IsCompl (Submodule.span A {v}) (Submodule.span A {(Pi.single 0 1 : Fin 2 → A)}) := by
  refine ⟨Submodule.disjoint_def.2 fun w hw hw' => ?_, codisjoint_iff.2 <| eq_top_iff.2
    fun w _ => Submodule.mem_sup.2 ⟨w 1 • v, Submodule.mem_span_singleton.2 ⟨w 1, rfl⟩,
      (w 0 - w 1 * v 0) • Pi.single 0 1, Submodule.mem_span_singleton.2 ⟨_, rfl⟩, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hw'
    have h1 := congrFun hb 1
    simp only [Pi.smul_apply, smul_eq_mul, hv, mul_one, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne, mul_zero] at h1
    rw [← h1, zero_smul]
  · ext i; fin_cases i <;> simp [hv]

/-- The projection of `e₁` to a complement `L ∋ v` (`v₁ = 1`) of `A e₀` along `A e₀` is `v`. -/
theorem projectionOnto_single_one {A : Type*} [CommRing A] (v : Fin 2 → A) (hv : v 1 = 1)
    (L : Submodule A (Fin 2 → A)) (hvL : v ∈ L)
    (h : IsCompl L (Submodule.span A {(Pi.single 0 1 : Fin 2 → A)})) :
    (Submodule.projectionOnto _ _ h (Pi.single 1 1) : Fin 2 → A) = v := by
  have e : (Pi.single 1 1 : Fin 2 → A) = v + (-v 0) • Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [hv]
  rw [e, map_add, Submodule.projectionOnto_apply_of_mem_right h
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)), add_zero]
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_left h ⟨v, hvL⟩)

/-- `∇ = ∂ + (0, t² - 1; 1, 0)` on `ℚ[t]²` preserves the line `ℚ[t] (t, 1)`:
`∇(a (t, 1)) = (∂a + t a) (t, 1)`. -/
theorem airy_horizontal (w : Fin 2 → ℚ[X]) (hw : w ∈ Submodule.span ℚ[X] {![X, 1]}) :
    (fun i => lineCoord.deriv (w i)) + Matrix.mulVec !![0, X ^ 2 - 1; 1, 0] w ∈
      Submodule.span ℚ[X] {![X, 1]} := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  refine Submodule.mem_span_singleton.2 ⟨derivative a + a * X, funext fun i => ?_⟩
  fin_cases i <;> (simp [lineCoord]; try ring_nf)

/-- The Miura oper `∂ + (0, t² - 1; 1, 0)` (`∂² - (t² - 1)`) on `Spec ℚ[t]` with the
horizontal line `ℚ[t] (t, 1)`: `∇(a (t, 1)) = (∂a + t a) (t, 1)`. -/
def airyMiura : SlTwoMiuraOper lineCoord where
  oper := ⟨!![0, X ^ 2 - 1; 1, 0], by simp [Matrix.trace_fin_two], by simp⟩
  line := Submodule.span ℚ[X] {![X, 1]}
  exists_generator := ⟨![X, 1], by simpa using isCoprime_one_right, rfl⟩
  horizontal := airy_horizontal

/-- The Miura oper `∂ + (t, 2; 1, -t)` on `Spec ℚ[t]` with the horizontal line
`ℚ[t] (1, -t)`, which meets `F_B = ℚ[t] e₀` at `t = 0`. -/
def nongenericMiura : SlTwoMiuraOper lineCoord where
  oper := ⟨!![X, 2; 1, -X], by simp [Matrix.trace_fin_two], by simp⟩
  line := Submodule.span ℚ[X] {![1, -X]}
  exists_generator := ⟨![1, -X], by simpa using isCoprime_one_left, rfl⟩
  horizontal w hw := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    refine Submodule.mem_span_singleton.2 ⟨derivative a - a * X, funext fun i => ?_⟩
    fin_cases i <;> (simp [lineCoord]; try ring_nf)

/-- The Miura oper `∂ₜ + (1 + t) p₋₁` on the disc `Spec ℚ⟦t⟧` with `F_{B⁻} = ℚ⟦t⟧ e₁`;
here `M₁₀ = 1 + t ≠ 1`, so `F_B`'s frame is not the one of `ω^ρ̌`. -/
def scaledMiura : SlTwoMiuraOper (discCoordinate ℚ) where
  oper := ⟨!![0, 0; 1 + PowerSeries.X, 0], by simp [Matrix.trace_fin_two],
    by simp [PowerSeries.isUnit_iff_constantCoeff]⟩
  line := Submodule.span ℚ⟦X⟧ {(Pi.single 1 1 : Fin 2 → ℚ⟦X⟧)}
  exists_generator := ⟨Pi.single 1 1, by simpa using isCoprime_one_right, rfl⟩
  horizontal w hw := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    refine Submodule.mem_span_singleton.2 ⟨PowerSeries.derivative ℚ a, funext fun i => ?_⟩
    fin_cases i <;> simp [discCoordinate]

/-- The gauge transform of `ofCartan u` by `n = (1, a; 0, 1) ∈ N(ℚ[t])`:
`∇ = ∂ + (u + a, -a² - 2au - ∂a; 1, -(u + a))` with the line `n (ℚ[t] e₁) = ℚ[t] (a, 1)`;
`∇(b (a, 1)) = (∂b - b u) (a, 1)`. -/
def unipotentGauged (u a : ℚ[X]) : SlTwoMiuraOper lineCoord where
  oper := ⟨!![u + a, -a ^ 2 - 2 * a * u - derivative a; 1, -(u + a)],
    by simp [Matrix.trace_fin_two], by simp⟩
  line := Submodule.span ℚ[X] {![a, 1]}
  exists_generator := ⟨![a, 1], by simpa using isCoprime_one_right, rfl⟩
  horizontal w hw := by
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hw
    refine Submodule.mem_span_singleton.2 ⟨derivative b - b * u, funext fun i => ?_⟩
    fin_cases i <;> (simp [lineCoord]; try ring)

/-- The gauge `n = (1, a; 0, 1)` (scalar `0`) from `ofCartan u` to `unipotentGauged u a`. -/
def unipotentGauge (u a : ℚ[X]) :
    SlTwoMiuraOper.Gauge (SlTwoMiuraOper.ofCartan lineCoord u) (unipotentGauged u a) where
  toAdGauge :=
    { mat := !![1, a; 0, 1]
      mat_one_zero := rfl
      isUnit_det := by simp [Matrix.det_fin_two]
      scal := 0
      conj := by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          (simp [unipotentGauged, SlTwoMiuraOper.ofCartan, lineCoord, Matrix.mul_apply,
            Fin.sum_univ_two]; try ring) }
  map_line := by
    change Submodule.span ℚ[X] {![a, 1]} =
      (Submodule.span ℚ[X] {(Pi.single 1 1 : Fin 2 → ℚ[X])}).map (Matrix.mulVecLin !![1, a; 0, 1])
    rw [Submodule.map_span, Set.image_singleton, Matrix.mulVecLin_apply]
    congr 2
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The gauge `(1, t; 0, 1)` from `ofCartan 1` to `unipotentGauged 1 t`, an
`N(A)`-gauge isomorphism of Miura opers (FL §8.2.1, pp. 234-235). -/
def unipotentGaugeOneX :
    SlTwoMiuraOper.Gauge (SlTwoMiuraOper.ofCartan lineCoord 1) (unipotentGauged 1 X) :=
  unipotentGauge 1 X

/-- The generic Miura oper of the `H`-connection `∂ + t` on `Spec ℚ[t]` (FL §8.2.1, (8.2-3)):
`∇ = ∂ + p₋₁ + t`, `M = (t, 0; 1, -t)`, `F_{B⁻} = ℚ[t] e₁`. -/
def ofCartanMiuraX : SlTwoMiuraOper lineCoord :=
  SlTwoMiuraOper.ofCartan lineCoord X

/-- The canonical form `∂ₜ + p₋₁ + v p₁`, `M = (0, v; 1, 0)`, of an oper on `D°`. -/
def laurentCanonical {k : Type} [CommRing k] (v : k⸨X⸩) : SlTwoOperForm k⸨X⸩ :=
  ⟨!![0, v; 1, 0], by simp [Matrix.trace_fin_two], by simp⟩

/-- A Miura oper whose `B⁻`-line is `∇`-stable but not `M`-stable: `∂ + (0, t² - 1; 1, 0)` with
the line `ℚ[t] (t, 1)` on `Spec ℚ[t]`. -/
theorem exists_airyMiura : ∃ m : SlTwoMiuraOper lineCoord,
    m.oper.form = !![0, X ^ 2 - 1; 1, 0] ∧ m.line = Submodule.span ℚ[X] {![X, 1]} :=
  ⟨⟨⟨!![0, X ^ 2 - 1; 1, 0], by simp [Matrix.trace_fin_two], by simp⟩,
    Submodule.span ℚ[X] {![X, 1]}, ⟨![X, 1], by simpa using isCoprime_one_right, rfl⟩,
    airy_horizontal⟩, rfl, rfl⟩

/-- Non-instance: `F_B` itself is never a horizontal `B⁻`-reduction (`∇ e₀ = (M₀₀, M₁₀)`). -/
theorem line_ne_borel (m : SlTwoMiuraOper lineCoord) :
    m.line ≠ Submodule.span ℚ[X] {(Pi.single 0 1 : Fin 2 → ℚ[X])} := by
  intro h
  have hmem := m.horizontal (Pi.single 0 1) (by rw [h]; exact Submodule.mem_span_singleton_self _)
  rw [h] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have h2 : m.oper.form 1 0 = 0 := by simpa [lineCoord] using (congrFun ha 1).symm
  have hu := m.oper.isUnit_form
  rw [h2] at hu
  exact not_isUnit_zero hu

/-- Non-instance: `ofCartan 0` and `ofCartan t` are not gauge equivalent (a gauge fixing `A e₁` is
diagonal `diag(d, d)`, and `∇` forces `2 t d = 0`). -/
theorem not_gaugeRel_ofCartan_zero_X :
    ¬ (SlTwoMiuraOper.gaugeSetoid lineCoord).r (SlTwoMiuraOper.ofCartan lineCoord 0)
      (SlTwoMiuraOper.ofCartan lineCoord X) := by
  rintro ⟨⟨⟨g, h10, hdet, s, hconj⟩, hline⟩⟩
  have hmem : Matrix.mulVecLin g (Pi.single 1 1) ∈ (SlTwoMiuraOper.ofCartan lineCoord X).line := by
    rw [hline]; exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
  have h01 : g 0 1 = 0 := by
    have := congrFun hr 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this.symm
  have e00 := congrFun (congrFun hconj 0) 0
  have e10 := congrFun (congrFun hconj 1) 0
  have e11 := congrFun (congrFun hconj 1) 1
  simp [SlTwoMiuraOper.ofCartan, Matrix.mul_apply, Fin.sum_univ_two, h10, h01, lineCoord]
    at e00 e10 e11
  have hd : g 0 0 ≠ 0 := by
    intro h0
    rw [Matrix.det_fin_two, h0, h01] at hdet
    simp at hdet
  rw [← e10] at e11
  have h2 : (2 * X) * g 0 0 = 0 := by linear_combination e00 - e11
  simp [hd, X_ne_zero] at h2

/-- The gauge classes of `ofCartan 0` and `ofCartan t` in `MOp(𝔸¹)` are distinct. -/
theorem mk_ofCartan_zero_ne_X :
    (Quotient.mk (SlTwoMiuraOper.gaugeSetoid lineCoord) (SlTwoMiuraOper.ofCartan lineCoord 0) :
      PGLTwoMiuraOpers lineCoord) ≠
      Quotient.mk (SlTwoMiuraOper.gaugeSetoid lineCoord) (SlTwoMiuraOper.ofCartan lineCoord X) :=
  fun h => not_gaugeRel_ofCartan_zero_X (Quotient.exact h)

/-- `airyMiura` is generic: `ℚ[t] (t, 1) ⊕ ℚ[t] e₀ = ℚ[t]²`. -/
theorem airyMiura_isGeneric : airyMiura.IsGeneric :=
  isCompl_span_of_one _ (by simp)

/-- The Miura oper of an `H`-connection is generic: `A e₁ ⊕ A e₀ = A²`. -/
theorem ofCartan_isGeneric (u : ℚ[X]) : (SlTwoMiuraOper.ofCartan lineCoord u).IsGeneric :=
  isCompl_span_of_one _ (by simp)

/-- Non-instance: `nongenericMiura` is not generic (its line meets `F_B` at `t = 0`), although its
line and `F_B` meet only in `0`. -/
theorem nongenericMiura_not_isGeneric : ¬ nongenericMiura.IsGeneric := by
  intro h
  have hmem : (Pi.single 1 1 : Fin 2 → ℚ[X]) ∈ nongenericMiura.line ⊔
      Submodule.span ℚ[X] {(Pi.single 0 1 : Fin 2 → ℚ[X])} := h.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have h1 := congrArg (Polynomial.eval 0) (congrFun hyz 1)
  simp at h1

/-- `airyMiura ↦ u = -t` (so `MT(-t) = ∂ + p₋₁ + (t² - 1) p₁`, `(-t)² + ∂(-t)`). -/
theorem airyMiura_toCartanConnection :
    airyMiura.toCartanConnection airyMiura_isGeneric = -X := by
  rw [SlTwoMiuraOper.toCartanConnection, projectionOnto_single_one ![X, 1] (by simp)
    airyMiura.line (Submodule.mem_span_singleton_self _) airyMiura_isGeneric]
  simp [airyMiura, lineCoord]

/-- `Conn_H → MOp_gen → Conn_H` is the identity on `ofCartan u`. -/
theorem toCartanConnection_ofCartan (u : ℚ[X]) :
    (SlTwoMiuraOper.ofCartan lineCoord u).toCartanConnection (ofCartan_isGeneric u) = u := by
  rw [SlTwoMiuraOper.toCartanConnection, projectionOnto_single_one (Pi.single 1 1) (by simp)
    (SlTwoMiuraOper.ofCartan lineCoord u).line (Submodule.mem_span_singleton_self _)
    (ofCartan_isGeneric u)]
  simp [SlTwoMiuraOper.ofCartan, lineCoord]

/-- The generic Miura oper of `∂ + t` goes back to `u = t`. -/
theorem toCartanConnection_ofCartan_X :
    (SlTwoMiuraOper.ofCartan lineCoord X).toCartanConnection (ofCartan_isGeneric X) = X :=
  toCartanConnection_ofCartan X

/-- The gauge transform of `ofCartan u` by `(1, a; 0, 1)` is generic. -/
theorem unipotentGauged_isGeneric (u a : ℚ[X]) : (unipotentGauged u a).IsGeneric :=
  isCompl_span_of_one _ (by simp)

/-- Gauge invariance of `toCartanConnection` on the `N(ℚ[t])`-orbit of `ofCartan u`:
`(1, a; 0, 1) · ofCartan u` is gauge equivalent to `ofCartan u` and has the same `H`-connection
`u` (the diagonal `u + a` and the projection `(a, 1)` cancel). -/
theorem toCartanConnection_gauge_unipotent (u a : ℚ[X]) :
    (SlTwoMiuraOper.gaugeSetoid lineCoord).r (SlTwoMiuraOper.ofCartan lineCoord u)
        (unipotentGauged u a) ∧
      (unipotentGauged u a).toCartanConnection (unipotentGauged_isGeneric u a) =
        (SlTwoMiuraOper.ofCartan lineCoord u).toCartanConnection (ofCartan_isGeneric u) := by
  refine ⟨⟨unipotentGauge u a⟩, ?_⟩
  rw [toCartanConnection_ofCartan, SlTwoMiuraOper.toCartanConnection,
    projectionOnto_single_one ![a, 1] (by simp) (unipotentGauged u a).line
      (Submodule.mem_span_singleton_self _) (unipotentGauged_isGeneric u a)]
  simp [unipotentGauged, lineCoord]

/-- `scaledMiura` is generic. -/
theorem scaledMiura_isGeneric : scaledMiura.IsGeneric :=
  isCompl_span_of_one _ (by simp)

/-- The `ρ̌`-normalisation `F_H ≅ ω^ρ̌`: `scaledMiura ↦ u = -½ ∂(1 + t)/(1 + t)`. -/
theorem scaledMiura_toCartanConnection :
    scaledMiura.toCartanConnection scaledMiura_isGeneric * (1 + PowerSeries.X) = -⅟2 := by
  have hv : (↑scaledMiura.oper.isUnit_form.unit⁻¹ : ℚ⟦X⟧) * scaledMiura.oper.form 1 0 = 1 :=
    IsUnit.val_inv_mul _
  have h00 : scaledMiura.oper.form 0 0 = 0 := by simp [scaledMiura]
  have hd : (discCoordinate ℚ).deriv (scaledMiura.oper.form 1 0) = 1 := by
    simp [scaledMiura, discCoordinate]
  have hs : (Pi.single 1 1 : Fin 2 → ℚ⟦X⟧) 0 = 0 := by simp
  rw [SlTwoMiuraOper.toCartanConnection, projectionOnto_single_one (Pi.single 1 1) (by simp)
    scaledMiura.line (Submodule.mem_span_singleton_self _) scaledMiura_isGeneric, h00, hd, hs,
    show (1 + PowerSeries.X : ℚ⟦X⟧) = scaledMiura.oper.form 1 0 by simp [scaledMiura]]
  linear_combination (-⅟2 : ℚ⟦X⟧) * hv

/-- The Miura transformation in canonical form: `MT(u) = [∂ₜ + p₋₁ + (u² + ∂ₜu) p₁]`. -/
theorem miuraTransformation_eq {k : Type} [CommRing k] (u : k⟦X⟧) :
    miuraTransformation u =
      PoleOrderOpers.mk (PoleOperForm.canonical 0 (u ^ 2 + PowerSeries.derivative k u)) := by
  unfold miuraTransformation PoleOrderOpers.mk
  refine (Quotient.sound (AddAction.orbitRel_apply.2 ⟨-u, ?_⟩)).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [SlTwoMiuraOper.ofCartan, PoleOperForm.canonical]
     try ring_nf)

/-- `MT(t) = [∂ₜ + p₋₁ + (t² + 1) p₁]`, i.e. `∂ₜ² - (t² + 1)`. -/
theorem miuraTransformation_X :
    miuraTransformation (PowerSeries.X : ℚ⟦X⟧) =
      PoleOrderOpers.mk (PoleOperForm.canonical 0 (PowerSeries.X ^ 2 + 1)) := by
  rw [miuraTransformation_eq, PowerSeries.derivative_X]

/-- The Miura transformation on `D°` in canonical form: `MT(u) = [∂ₜ + p₋₁ + (u² + ∂ₜu) p₁]`,
by the gauge `(1, -u; 0, 1) ∈ N(k⸨t⸩)`. -/
theorem miuraTransformationLaurent_eq {k : Type} [CommRing k] (u : k⸨X⸩) :
    miuraTransformationLaurent u =
      Quotient.mk _ (laurentCanonical (u ^ 2 + LaurentSeries.derivative k u)) := by
  have hD1 : LaurentSeries.hasseDeriv k 1 (1 : k⸨X⸩) = 0 := by
    ext n
    rw [LaurentSeries.hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right, zsmul_eq_mul,
      HahnSeries.coeff_one, HahnSeries.coeff_zero]
    split_ifs with h
    · rw [h, Int.cast_zero, zero_mul]
    · rw [mul_zero]
  refine Quotient.sound ⟨!![1, -u; 0, 1], 0, rfl, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]; exact isUnit_one
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      (simp [laurentCanonical, Matrix.mul_apply, Fin.sum_univ_two, hD1]; try ring)

/-- `MT(t⁻¹) = MT(0) = [∂ₜ + p₋₁]` (`t⁻² + ∂ₜ t⁻¹ = 0`): `MT` on `D°` is not injective. -/
theorem miuraTransformationLaurent_invT :
    miuraTransformationLaurent (HahnSeries.single (-1) 1 : ℚ⸨X⸩) =
      miuraTransformationLaurent 0 := by
  have hd : LaurentSeries.derivative ℚ (HahnSeries.single (-1 : ℤ) (1 : ℚ)) =
      HahnSeries.single (-2) (-1) := by
    ext n
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
      Ring.choose_one_right, zsmul_eq_mul, HahnSeries.coeff_single, HahnSeries.coeff_single]
    by_cases hn : n = -2
    · subst hn; norm_num
    · rw [if_neg (by omega), if_neg hn, mul_zero]
  rw [miuraTransformationLaurent_eq, miuraTransformationLaurent_eq, hd, HahnSeries.single_pow,
    one_pow, show (2 • (-1 : ℤ)) = -2 by norm_num, ← HahnSeries.single_add, add_neg_cancel,
    HahnSeries.single_eq_zero, map_zero, add_zero, zero_pow two_ne_zero]

/-- The diagram (9.3-5): `Res ∘ μ^RS = ϖ ∘ (· - ρ̌) ∘ res_𝔥`. -/
theorem residue_miuraTransformationRegSing {k : Type} [CommRing k] [Invertible (2 : k)]
    (u : regSingCartanConnections k k) :
    (miuraTransformationRegSing u).residue =
      cartanQuotientMap (cartanConnectionResidue u - ⅟2) := by
  show PoleOperForm.residue _ = _
  simp [PoleOperForm.residue, slTwoCasimir, cartanQuotientMap, cartanConnectionResidue,
    Matrix.det_fin_two, PowerSeries.constantCoeff_mk]

/-- `t⁻¹ ∈ Conn^RS`, the connection `∂ₜ + t⁻¹`. -/
def invT : regSingCartanConnections ℚ ℚ :=
  ⟨HahnSeries.single (-1) 1, fun i hi => HahnSeries.coeff_single_of_ne (by omega)⟩

/-- `μ^RS(∂ₜ + t⁻¹)` has residue `ϖ(1 - ½) = ¼`. -/
theorem miuraTransformationRegSing_invT : (miuraTransformationRegSing invT).residue = 1 / 4 := by
  rw [residue_miuraTransformationRegSing]
  simp [cartanQuotientMap, slTwoCasimir, cartanConnectionResidue, invT, invOf_eq_inv]
  norm_num

/-- Under `t = 2s`, `∂ₜ + t` becomes `∂ₛ + 4s` (`ũ = φ' u(φ)`, `φ'' = 0`). -/
theorem coordChange_double :
    cartanConnectionCoordChange ⟨PowerSeries.X + PowerSeries.X, by simp, by norm_num⟩
      (PowerSeries.X : ℚ⟦X⟧) = 4 * PowerSeries.X := by
  have ha : PowerSeries.HasSubst (PowerSeries.X + PowerSeries.X : ℚ⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hd1 : PowerSeries.derivative ℚ (PowerSeries.X + PowerSeries.X) = 1 + 1 := by
    rw [map_add, PowerSeries.derivative_X]
  have hd2 : PowerSeries.derivative ℚ (1 + 1 : ℚ⟦X⟧) = 0 := by
    rw [map_add, Derivation.map_one_eq_zero, add_zero]
  dsimp only [cartanConnectionCoordChange]
  rw [hd1, hd2, zero_mul, smul_zero, zero_add, PowerSeries.subst_X ha]
  ring

/-- Under `t = s + s²`, the trivial connection `∂ₜ` becomes `∂ₛ - ρ̌·2/(1 + 2s)`. -/
theorem coordChange_quadratic :
    cartanConnectionCoordChange ⟨PowerSeries.X + PowerSeries.X ^ 2, by simp,
      by simp [PowerSeries.coeff_X_pow]⟩ (0 : ℚ⟦X⟧) * (1 + (PowerSeries.X + PowerSeries.X)) =
      -1 := by
  have ha : PowerSeries.HasSubst (PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have h0 : PowerSeries.subst (PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) (0 : ℚ⟦X⟧) = 0 := by
    rw [← PowerSeries.coe_substAlgHom ha, map_zero]
  have hd1 : PowerSeries.derivative ℚ (PowerSeries.X + PowerSeries.X ^ 2) =
      1 + (PowerSeries.X + PowerSeries.X) := by
    rw [map_add, pow_two, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, mul_one]
  have hd2 : PowerSeries.derivative ℚ (1 + (PowerSeries.X + PowerSeries.X) : ℚ⟦X⟧) = 2 := by
    rw [map_add, map_add, Derivation.map_one_eq_zero, PowerSeries.derivative_X, zero_add,
      one_add_one_eq_two]
  have hinv : (1 + (PowerSeries.X + PowerSeries.X) : ℚ⟦X⟧)⁻¹ *
      (1 + (PowerSeries.X + PowerSeries.X)) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  dsimp only [cartanConnectionCoordChange]
  rw [hd1, hd2, h0, mul_zero, add_zero, smul_mul_assoc, mul_assoc, hinv, mul_one, neg_smul,
    show (2 : ℚ⟦X⟧) = (2 : ℚ) • (1 : ℚ⟦X⟧) by rw [two_smul, one_add_one_eq_two], smul_smul,
    invOf_mul_self, one_smul]

/-- `t² ∂ₜ` sends `∂ₜ + t` to `∂ₜ(t³) - ρ̌ ∂ₜ²(t²) = 3t² - 1`. -/
theorem derOAction_sq_X :
    cartanConnectionDerOAction (PowerSeries.X ^ 2) (PowerSeries.X : ℚ⟦X⟧) =
      3 * PowerSeries.X ^ 2 - 1 := by
  have h3 : PowerSeries.derivative ℚ (PowerSeries.X ^ 2 * PowerSeries.X : ℚ⟦X⟧) =
      3 * PowerSeries.X ^ 2 := by
    rw [← pow_succ, Derivation.leibniz_pow, PowerSeries.derivative_X, smul_eq_mul, mul_one,
      nsmul_eq_mul]
    norm_num
  have h2 : PowerSeries.derivative ℚ (PowerSeries.derivative ℚ (PowerSeries.X ^ 2 : ℚ⟦X⟧)) = 2 := by
    rw [pow_two, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, mul_one, map_add,
      PowerSeries.derivative_X, one_add_one_eq_two]
  rw [cartanConnectionDerOAction, h3, h2,
    show (2 : ℚ⟦X⟧) = (2 : ℚ) • (1 : ℚ⟦X⟧) by rw [two_smul, one_add_one_eq_two], smul_smul,
    invOf_mul_self, one_smul]

/-- The two actions agree along `φ_a = s + a s²` on the trivial connection: the `Aut O`
action (8.2-2) gives `ũ · φ_a' = a · (s² ∂ₛ · 0)`, `a` times the `Der O` action of `s² ∂ₛ`. -/
theorem coordChange_eq_derOAction (a : ℚ) :
    cartanConnectionCoordChange ⟨PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2, by simp,
      by simp [PowerSeries.coeff_X_pow]⟩ (0 : ℚ⟦X⟧) *
        (1 + PowerSeries.C a * (PowerSeries.X + PowerSeries.X)) =
      PowerSeries.C a * cartanConnectionDerOAction (PowerSeries.X ^ 2) 0 := by
  have ha' : PowerSeries.HasSubst (PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2 : ℚ⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have h0 : PowerSeries.subst (PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2 : ℚ⟦X⟧)
      (0 : ℚ⟦X⟧) = 0 := by
    rw [← PowerSeries.coe_substAlgHom ha', map_zero]
  have hsq : PowerSeries.derivative ℚ (PowerSeries.X ^ 2 : ℚ⟦X⟧) =
      PowerSeries.X + PowerSeries.X := by
    rw [pow_two, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, mul_one]
  have hd1 : PowerSeries.derivative ℚ (PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2) =
      1 + PowerSeries.C a * (PowerSeries.X + PowerSeries.X) := by
    rw [map_add, PowerSeries.derivative_X, Derivation.leibniz, PowerSeries.derivative_C,
      smul_zero, add_zero, hsq, smul_eq_mul]
  have hd2 : PowerSeries.derivative ℚ (1 + PowerSeries.C a * (PowerSeries.X + PowerSeries.X) :
      ℚ⟦X⟧) = PowerSeries.C a * 2 := by
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, map_add, PowerSeries.derivative_X,
      smul_eq_mul, one_add_one_eq_two]
  have hinv : (1 + PowerSeries.C a * (PowerSeries.X + PowerSeries.X) : ℚ⟦X⟧)⁻¹ *
      (1 + PowerSeries.C a * (PowerSeries.X + PowerSeries.X)) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  have hdd :
      PowerSeries.derivative ℚ (PowerSeries.derivative ℚ (PowerSeries.X ^ 2 : ℚ⟦X⟧)) = 2 := by
    rw [hsq, map_add, PowerSeries.derivative_X, one_add_one_eq_two]
  dsimp only [cartanConnectionCoordChange, cartanConnectionDerOAction]
  rw [hd1, hd2, h0, mul_zero, add_zero, mul_zero, map_zero, zero_sub, hdd, smul_mul_assoc,
    mul_assoc, hinv, mul_one, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_neg]
  ring

/-- For the oper `∂ + p₋₁` and `F_B = A e₀` the discriminant is `M₁₀ = 1`. -/
theorem operDiscriminant_borel :
    operDiscriminant lineCoord !![0, 0; 1, 0] (Pi.single 0 1) = 1 := by
  simp [operDiscriminant, lineCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For `∇ = ∂` and the reduction of the function `f = t²`, the discriminant is `-2t`. -/
theorem operDiscriminant_sq : operDiscriminant lineCoord 0 ![X ^ 2, 1] = -(2 * X) := by
  simp [operDiscriminant, lineCoord]

/-- Example: the non-constant function `t²` gives a generic Borel (oper) reduction of the
trivial local system, spanned by `(t², 1)`; the relevant point is `t = 0`. -/
theorem isGenericOperReduction_sq :
    IsGenericOperReduction lineCoord 0 (Submodule.span ℚ[X] {![X ^ 2, 1]}) :=
  ⟨_, by simpa using isCoprime_one_right, rfl, by
    rw [operDiscriminant_sq]
    exact mem_nonZeroDivisors_of_ne_zero (by simp)⟩

/-- ... but not everywhere: the oper condition fails at `t = 0`. -/
theorem not_isUnit_operDiscriminant_sq : ¬ IsUnit (operDiscriminant lineCoord 0 ![X ^ 2, 1]) := by
  rw [operDiscriminant_sq]
  intro h
  simpa using h.map (Polynomial.evalRingHom 0)

/-- Non-instance: a constant function (the line `e₀`) is nowhere an oper reduction of `∂`. -/
theorem not_isGenericOperReduction_const :
    ¬ IsGenericOperReduction lineCoord 0
      (Submodule.span ℚ[X] {(Pi.single 0 1 : Fin 2 → ℚ[X])}) := by
  rintro ⟨v, -, hL, hv⟩
  have hv' : v ∈ Submodule.span ℚ[X] {(Pi.single 0 1 : Fin 2 → ℚ[X])} := by
    rw [hL]; exact Submodule.mem_span_singleton_self v
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hv'
  simp [operDiscriminant, lineCoord] at hv

end MiuraSanity
