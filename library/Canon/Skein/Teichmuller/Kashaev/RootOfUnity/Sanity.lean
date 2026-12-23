import Canon.Skein.Teichmuller.Kashaev.RootOfUnity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

open Complex ClockShiftAlgebra
local notation "ℝ₊" => {x : ℝ // 0 < x}

namespace ClockShiftSanity

variable {X : Type} {ω : ℂ} {N : ℕ}

/-- The defining relations hold in `M(X)`: `ť₁ ť₂ = ω ť₂ ť₁`, generators of distinct triangles
commute, `ťᵢ^N = 1`.
Catalogue: qt-con-quantum-torus-clock-and-shift-algebra-at-a-root-of-unity. -/
theorem clockShift_relations :
    (∀ t : X, (gen (t, 0) * gen (t, 1) : ClockShiftAlgebra X ω N) =
      ω • (gen (t, 1) * gen (t, 0))) ∧
    (∀ (t t' : X) (i j : Fin 2), t ≠ t' →
      (gen (t, i) * gen (t', j) : ClockShiftAlgebra X ω N) = gen (t', j) * gen (t, i)) ∧
    ∀ p : X × Fin 2, (gen p : ClockShiftAlgebra X ω N) ^ N = 1 := by
  refine ⟨fun t => ?_, fun t t' i j h => ?_, fun p => ?_⟩
  · have key := RingQuot.mkAlgHom_rel ℂ (s := clockShiftRel X ω N) (Or.inl ⟨t, rfl, rfl⟩)
    rw [map_mul, map_smul, map_mul] at key
    exact key
  · have key := RingQuot.mkAlgHom_rel ℂ (s := clockShiftRel X ω N)
      (Or.inr (Or.inl ⟨t, t', i, j, h, rfl, rfl⟩))
    rw [map_mul, map_mul] at key
    exact key
  · have key := RingQuot.mkAlgHom_rel ℂ (s := clockShiftRel X ω N) (Or.inr (Or.inr ⟨p, rfl, rfl⟩))
    rw [map_pow, map_one] at key
    exact key

theorem pow_mod_eq (hN : ω ^ N = 1) (m : ℕ) : ω ^ (m % N) = ω ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m N, pow_add, pow_mul, hN, one_pow, mul_one]

variable (N) in
/-- The shift `F ↦ F(· + 1)` on `ℂ^{ℤ/N}`. -/
def shiftOp : Module.End ℂ (ZMod N → ℂ) := LinearMap.funLeft ℂ ℂ fun k => k + 1

variable (ω N) in
/-- The clock `F ↦ (k ↦ ω^k F(k))` on `ℂ^{ℤ/N}`. -/
def clockOp : Module.End ℂ (ZMod N → ℂ) where
  toFun F k := ω ^ k.val * F k
  map_add' F G := funext fun k => by simp only [Pi.add_apply]; ring
  map_smul' c F := funext fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem shiftOp_pow_apply (n : ℕ) (F : ZMod N → ℂ) (k : ZMod N) :
    (shiftOp N ^ n) F k = F (k + n) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [shiftOp, LinearMap.funLeft_apply, add_assoc]

theorem clockOp_pow_apply (n : ℕ) (F : ZMod N → ℂ) (k : ZMod N) :
    (clockOp ω N ^ n) F k = ω ^ (n * k.val) * F k := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp only [clockOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_mul, one_mul, pow_add]; ring

theorem shift_mul_clock [NeZero N] (hN : ω ^ N = 1) :
    shiftOp N * clockOp ω N = ω • (clockOp ω N * shiftOp N) := by
  refine LinearMap.ext fun F => funext fun k => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, shiftOp,
    clockOp, LinearMap.funLeft_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ZMod.val_add, pow_mod_eq hN, pow_add, ZMod.val_one_eq_one_mod, pow_mod_eq hN, pow_one]
  ring

variable (ω N) in
/-- The clock-and-shift representation of `M(Unit)` on `ℂ^{ℤ/N}`, `ť₁ ↦ shift`,
`ť₂ ↦ clock`. -/
def clockShiftRep [NeZero N] (hN : ω ^ N = 1) :
    ClockShiftAlgebra Unit ω N →ₐ[ℂ] Module.End ℂ (ZMod N → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun p => ![shiftOp N, clockOp ω N] p.2, by
    rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩ | ⟨⟨u, i⟩, rfl, rfl⟩)
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact shift_mul_clock hN
    · exact absurd (Subsingleton.elim t t') htt
    · rw [map_pow, map_one, FreeAlgebra.lift_ι_apply]
      fin_cases i <;> refine LinearMap.ext fun F => funext fun k => ?_
      · simp [shiftOp_pow_apply]
      · simp [clockOp_pow_apply, pow_mul, hN]⟩

theorem clockShiftRep_gen [NeZero N] (hN : ω ^ N = 1) (p : Unit × Fin 2) :
    clockShiftRep ω N hN (gen p) = ![shiftOp N, clockOp ω N] p.2 := by
  simp only [clockShiftRep, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- For an `N`-th root of unity `ω ≠ 1` the two generators of a triangle do not commute, so
`M(τ)` is neither zero nor commutative (seen in the clock-and-shift representation).
Catalogue: qt-con-quantum-torus-clock-and-shift-algebra-at-a-root-of-unity. -/
theorem clockShift_not_commute [NeZero N] (hN : ω ^ N = 1) (hω : ω ≠ 1) :
    (gen ((), 0) * gen ((), 1) : ClockShiftAlgebra Unit ω N) ≠ gen ((), 1) * gen ((), 0) := by
  intro h
  have := congrArg (fun a => clockShiftRep ω N hN a (fun _ => 1) 0) h
  simp only [map_mul, clockShiftRep_gen, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Module.End.mul_apply, shiftOp, clockOp, LinearMap.funLeft_apply,
    LinearMap.coe_mk, AddHom.coe_mk, zero_add, ZMod.val_zero, pow_zero,
    mul_one, ZMod.val_one_eq_one_mod, pow_mod_eq hN, pow_one] at this
  exact hω this

/-- In a `*`-structure `ťᵢ^*` is the two-sided inverse of `ťᵢ` (so `ťᵢ^* = ťᵢ^{N-1}`).
Catalogue: qt-def-the-algebra-structure-on-m-tau. -/
theorem StarStructure.gen_mul_star [NeZero N] (σ : StarStructure X ω N) (p : X × Fin 2) :
    gen p * (σ.toRingHom (gen p)).unop = 1 := by
  have hp' : gen p * gen p ^ (N - 1) = (1 : ClockShiftAlgebra X ω N) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))]
    exact clockShift_relations.2.2 p
  have : (σ.toRingHom (gen p)).unop = gen p ^ (N - 1) := by
    calc (σ.toRingHom (gen p)).unop = (σ.toRingHom (gen p)).unop * (gen p * gen p ^ (N - 1)) := by
          rw [hp', mul_one]
      _ = gen p ^ (N - 1) := by rw [← mul_assoc, σ.map_gen, one_mul]
  rw [this]; exact hp'

/-- A `*`-structure is a `StarRing` structure on `M(X)`: `x^* = (σ x)ᵒᵖ`.
Catalogue: qt-def-the-algebra-structure-on-m-tau. -/
abbrev starRingOfStarStructure (σ : StarStructure X ω N) : StarRing (ClockShiftAlgebra X ω N) where
  star x := (σ.toRingHom x).unop
  star_involutive := σ.star_star
  star_mul x y := by simp only [map_mul, MulOpposite.unop_mul]
  star_add x y := by simp only [map_add, MulOpposite.unop_add]

/-- The `StarRing` of a `*`-structure is a `StarModule ℂ` (antilinear).
Catalogue: qt-def-the-algebra-structure-on-m-tau. -/
theorem starModule_of_starStructure (σ : StarStructure X ω N) :
    letI := starRingOfStarStructure σ
    StarModule ℂ (ClockShiftAlgebra X ω N) :=
  letI := starRingOfStarStructure σ
  ⟨fun c x => (σ.map_smul c x).trans (by rw [starRingEnd_apply]; rfl)⟩

/-- The `StarRing` of a `*`-structure inverts the generators: `ťᵢ^* ťᵢ = 1`.
Catalogue: qt-def-the-algebra-structure-on-m-tau. -/
theorem star_gen_mul_gen_of_starStructure (σ : StarStructure X ω N) (p : X × Fin 2) :
    letI := starRingOfStarStructure σ
    star (gen p : ClockShiftAlgebra X ω N) * gen p = 1 :=
  σ.map_gen p

/-- Conversely, a `StarRing` and `StarModule ℂ` structure on `M(X)` with `ťᵢ^* ťᵢ = 1` is a
`*`-structure, `x ↦ (x^*)ᵒᵖ`.
Catalogue: qt-def-the-algebra-structure-on-m-tau. -/
def starStructureOfStarRing [StarRing (ClockShiftAlgebra X ω N)]
    [StarModule ℂ (ClockShiftAlgebra X ω N)]
    (h : ∀ p : X × Fin 2, star (gen p : ClockShiftAlgebra X ω N) * gen p = 1) :
    StarStructure X ω N where
  toRingHom :=
    (starRingEquiv : ClockShiftAlgebra X ω N ≃+* (ClockShiftAlgebra X ω N)ᵐᵒᵖ).toRingHom
  map_smul c x := by
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, starRingEquiv_apply,
      MulOpposite.unop_op, star_smul, starRingEnd_apply]
  star_star x := star_star x
  map_gen := h

/-- The two constructions are inverse: `StarStructure → StarRing → StarStructure` is the identity.
Catalogue: qt-def-the-algebra-structure-on-m-tau. -/
theorem starStructureOfStarRing_starRingOfStarStructure (σ : StarStructure X ω N) :
    @starStructureOfStarRing X ω N (starRingOfStarStructure σ) (starModule_of_starStructure σ)
      (star_gen_mul_gen_of_starStructure σ) = σ := by
  cases σ
  rfl

/-- The two constructions are inverse: `StarRing → StarStructure → StarRing` keeps `star`.
Catalogue: qt-def-the-algebra-structure-on-m-tau. -/
theorem star_starRingOfStarStructure [StarRing (ClockShiftAlgebra X ω N)]
    [StarModule ℂ (ClockShiftAlgebra X ω N)]
    (h : ∀ p : X × Fin 2, star (gen p : ClockShiftAlgebra X ω N) * gen p = 1)
    (x : ClockShiftAlgebra X ω N) :
    (starRingOfStarStructure (starStructureOfStarRing h)).star x = star x :=
  rfl

theorem algebraMap_counit (f : ClockShiftAlgebra Empty ω N →ₐ[ℂ] ℂ)
    (x : ClockShiftAlgebra Empty ω N) : algebraMap ℂ _ (f x) = x := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (clockShiftRel Empty ω N) x
  induction a using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  | grade1 p => exact p.1.elim
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The degenerate case `τ̇ = ∅`: `M(∅) = ℂ` carries a `*`-structure, complex conjugation.
Catalogue: qt-def-the-algebra-structure-on-m-tau. -/
theorem starStructure_empty : Nonempty (StarStructure Empty ω N) := by
  let f : ClockShiftAlgebra Empty ω N →ₐ[ℂ] ℂ := RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ fun p => p.1.elim, by
      rintro _ _ (⟨t, _⟩ | ⟨t, _⟩ | ⟨p, _⟩)
      · exact t.elim
      · exact t.elim
      · exact p.1.elim⟩
  refine ⟨⟨RingHom.toOpposite ((algebraMap ℂ (ClockShiftAlgebra Empty ω N)).comp
    ((starRingEnd ℂ).comp f.toRingHom)) fun x y => Algebra.commutes (starRingEnd ℂ (f x))
      (algebraMap ℂ (ClockShiftAlgebra Empty ω N) (starRingEnd ℂ (f y))), fun c x => ?_,
    fun x => ?_, fun p => p.1.elim⟩⟩
  · change algebraMap ℂ _ (starRingEnd ℂ (f (c • x))) =
      starRingEnd ℂ c • algebraMap ℂ _ (starRingEnd ℂ (f x))
    rw [map_smul, smul_eq_mul, map_mul, map_mul, Algebra.smul_def]
  · change algebraMap ℂ _ (starRingEnd ℂ (f (algebraMap ℂ _ (starRingEnd ℂ (f x))))) = x
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, starRingEnd_self_apply,
      algebraMap_counit]

/-- `(ω^{1/2})² = ω`.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
theorem halfPower_sq : halfPower ω N ^ 2 = ω := by
  have h : (ω ^ (2⁻¹ : ℂ)) ^ 2 = ω := by simp
  unfold halfPower
  split_ifs
  · exact h
  · rw [neg_sq, h]

theorem pow_half_eq_neg_one {k : ℕ} (hω : IsPrimitiveRoot ω (2 * k)) (hk : k ≠ 0) :
    ω ^ k = -1 :=
  (mul_self_eq_one_iff.mp (by rw [← pow_two, ← pow_mul, mul_comm, hω.pow_eq_one])).resolve_left
    (hω.pow_ne_one_of_pos_of_lt hk (by omega))

/-- For a primitive `N`-th root `ω`, `(ω^{1/2})^N = (-1)^{N-1}`, Kashaev's choice of `ω^{1/2}`.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
theorem halfPower_pow (hω : IsPrimitiveRoot ω N) : halfPower ω N ^ N = (-1) ^ (N - 1) := by
  have hs : (ω ^ (2⁻¹ : ℂ)) ^ 2 = ω := by simp
  have hpm : (ω ^ (2⁻¹ : ℂ)) ^ N = 1 ∨ (ω ^ (2⁻¹ : ℂ)) ^ N = -1 := mul_self_eq_one_iff.mp (by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul, hs, hω.pow_eq_one])
  unfold halfPower
  split_ifs with h
  · exact h
  · rw [neg_pow]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h
      · exfalso; apply h
        rw [pow_mul, hs, pow_half_eq_neg_one hω hk.ne', Odd.neg_one_pow ⟨k - 1, by omega⟩]
    · have h1 : (-1 : ℂ) ^ (2 * k + 1 - 1) = 1 := by rw [Nat.add_sub_cancel, pow_mul]; norm_num
      rw [hpm.resolve_left (by rwa [h1] at h), h1, Odd.neg_one_pow ⟨k, rfl⟩]; norm_num

/-- In `M_h(τ_t · τ)`, the image `ť₁⁻¹` of `ť'₂` is a two-sided inverse of `ť₁`.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
theorem DecorationChange.map_snd_mul [NeZero N] {s : ℂ} {t : X} (φ : DecorationChange X ω N s t) :
    φ.toAlgHom (gen (t, 1)) * gen (t, 0) = 1 := by
  rw [φ.map_snd, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))]
  exact clockShift_relations.2.2 _

/-- `ť₁ · M_h(τ_t · τ)(ť'₁) = s ť₂` for the root `s` (Kashaev's `ω^{1/2}`), the compact form of
`t̂₁ A(t̂'₁) = q t̂₂` at `s = q`: it pins the order `ť₁⁻¹ ť₂` (with `ť₂ ť₁⁻¹` the left side is
`ω s ť₂`).
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
theorem DecorationChange.gen_mul_map_fst [NeZero N] {s : ℂ} {t : X}
    (φ : DecorationChange X ω N s t) : gen (t, 0) * φ.toAlgHom (gen (t, 0)) = s • gen (t, 1) := by
  rw [φ.map_fst, mul_smul_comm, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)), clockShift_relations.2.2,
    one_mul]

/-- `h_{x,y}^N = x₁ y₂ / x₂`: the flip parameter is the positive `N`-th root of `x₁ y₂ / x₂`.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
theorem flipParameter_pow [NeZero N] (c : X × Fin 2 → ℝ₊) (x y : X) :
    flipParameter N c x y ^ N = (c (x, 0) : ℝ) * c (y, 1) / c (x, 1) :=
  Real.rpow_inv_natCast_pow
    (div_pos (mul_pos (c (x, 0)).2 (c (y, 1)).2) (c (x, 1)).2).le (NeZero.ne N)

local notation "𝔤₀" => (gen ((), 0) : ClockShiftAlgebra Unit (-1) 2)
local notation "𝔤₁" => (gen ((), 1) : ClockShiftAlgebra Unit (-1) 2)

/-- At `N = 2`, `ω = -1`, `M(τ_t · τ)` exists for a single triangle and for either root `s = ±i`
(both satisfy `s^N = (-1)^{N-1}`): `ť' ↦ (s ť₁⁻¹ ť₂, ť₁⁻¹)` respects the relations (this needs
`s² = -1`).
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
theorem decorationChange_exists_two (s : ℂ) (hs : s ^ 2 = -1) :
    Nonempty (DecorationChange Unit (-1) 2 s ()) := by
  obtain ⟨r1, -, r3⟩ := clockShift_relations (X := Unit) (ω := -1) (N := 2)
  have h10 : 𝔤₁ * 𝔤₀ = (-1 : ℂ) • (𝔤₀ * 𝔤₁) := by rw [r1, smul_smul]; norm_num
  have p0 : 𝔤₀ * 𝔤₀ = 1 := by rw [← pow_two]; exact r3 _
  have p1 : 𝔤₁ * 𝔤₁ = 1 := by rw [← pow_two]; exact r3 _
  have e1 : 𝔤₀ * 𝔤₁ * 𝔤₀ = (-1 : ℂ) • 𝔤₁ := by
    rw [mul_assoc, h10, mul_smul_comm, ← mul_assoc, p0, one_mul]
  have e2 : 𝔤₀ * (𝔤₀ * 𝔤₁) = 𝔤₁ := by rw [← mul_assoc, p0, one_mul]
  refine ⟨⟨RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun p =>
    ![s • (𝔤₀ * 𝔤₁), 𝔤₀] p.2, ?_⟩, fun x hx => absurd (Subsingleton.elim x ()) hx,
    ?_, ?_⟩⟩
  · rintro _ _ (⟨⟨⟩, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩ | ⟨⟨⟨⟩, i⟩, rfl, rfl⟩)
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [smul_mul_assoc, e1, mul_smul_comm, e2, smul_smul, smul_smul, mul_comm]
    · exact absurd (Subsingleton.elim t t') htt
    · rw [map_pow, map_one, FreeAlgebra.lift_ι_apply]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [pow_two, smul_mul_smul_comm, ← mul_assoc, e1, smul_mul_assoc, p1, smul_smul,
          ← pow_two, hs]
        norm_num
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact r3 _
  · simp [gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  · simp [gen, RingQuot.liftAlgHom_mkAlgHom_apply]

section Surface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : PuncturedSurface 𝓝 F}

/-- `M_h(τ^e · τ)(ŷ'₂) = y̌₂ (x̌ •_h y̌)₂⁻¹` with the inverse on the right: `y̌₂ M_h(x̌'₂)^{N-1}`.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
theorem CompactElementaryMove.map_y'_snd_eq [NeZero N] {τ τ' : S.DecoratedIdealTriangulation}
    {x y : τ.triangulation.1.Face} {x' y' : τ'.triangulation.1.Face}
    {h : τ.IsDecoratedFlip τ' x y x' y'} (φ : τ.CompactElementaryMove ω N h)
    (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) :
    φ.toAlgHom c (gen (y', 1)) = gen (y, 1) * φ.toAlgHom c (gen (x', 1)) ^ (N - 1) := by
  rw [← φ.map_y'_snd c, mul_assoc, ← pow_succ',
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)), ← map_pow,
    clockShift_relations.2.2, map_one, mul_one]

end Surface

/-- `C(·)` is contravariant: `C(τ' · τ) ∘ C(τ'' · τ')` is the pullback along the composite of
`S(·)` with the composite `M_h(τ' · τ) ∘ M_{S(h)}(τ'' · τ')`.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
theorem compactPullback_comp {Y Z : Type} (s : (X × Fin 2 → ℝ₊) → Y × Fin 2 → ℝ₊)
    (s' : (Y × Fin 2 → ℝ₊) → Z × Fin 2 → ℝ₊)
    (m : (X × Fin 2 → ℝ₊) → ClockShiftAlgebra Y ω N →ₐ[ℂ] ClockShiftAlgebra X ω N)
    (m' : (Y × Fin 2 → ℝ₊) → ClockShiftAlgebra Z ω N →ₐ[ℂ] ClockShiftAlgebra Y ω N) :
    (compactPullback s m).comp (compactPullback s' m') =
      compactPullback (s' ∘ s) fun c => (m c).comp (m' (s c)) :=
  AlgHom.ext fun _ => funext fun _ => rfl

/-- `c(t̂ᵢ)(h)^N = tᵢ(h)`: the `N`-th power of the image of a generator is its coordinate.
Catalogue: qt-con-the-representation-c-tau-a-tau-c-tau. -/
theorem compactRepresentation_gen_pow [NeZero N] (ℏ : ℝ) (p : X × Fin 2)
    (c : X × Fin 2 → ℝ₊) :
    compactRepresentation X N ℏ (KashaevSkewPolynomial.gen ℏ p) c ^ N = ((c p : ℝ) : ℂ) • 1 := by
  simp only [compactRepresentation, KashaevSkewPolynomial.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  rw [smul_pow, clockShift_relations.2.2, ← Complex.ofReal_pow,
    Real.rpow_inv_natCast_pow (c p).2.le (NeZero.ne N)]

theorem smul_gen_not_commute [NeZero N] (hN : ω ^ N = 1) (hω : ω ≠ 1) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) : (a • gen ((), 0) * b • gen ((), 1) : ClockShiftAlgebra Unit ω N) ≠
      b • gen ((), 1) * a • gen ((), 0) := by
  intro h
  apply clockShift_not_commute hN hω
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm b a] at h
  have := congrArg (fun z => (a * b)⁻¹ • z) h
  simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero ha hb), one_smul] at this
  exact this

/-- At `q² = ω ≠ 1` a primitive root, `c(t̂₁)(h)` and `c(t̂₂)(h)` do not commute.
Catalogue: qt-con-the-representation-c-tau-a-tau-c-tau. -/
theorem compactRepresentation_not_commute [NeZero N] (ℏ : ℝ) (hN : (kashaevQ ℏ ^ 2) ^ N = 1)
    (hω : kashaevQ ℏ ^ 2 ≠ 1) (c : Unit × Fin 2 → ℝ₊) :
    compactRepresentation Unit N ℏ (KashaevSkewPolynomial.gen ℏ ((), 0)) c *
        compactRepresentation Unit N ℏ (KashaevSkewPolynomial.gen ℏ ((), 1)) c ≠
      compactRepresentation Unit N ℏ (KashaevSkewPolynomial.gen ℏ ((), 1)) c *
        compactRepresentation Unit N ℏ (KashaevSkewPolynomial.gen ℏ ((), 0)) c := by
  have hr : ∀ p, ((((c p : ℝ) ^ ((N : ℝ)⁻¹) : ℝ)) : ℂ) ≠ 0 := fun p =>
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (c p).2 _).ne'
  simp only [compactRepresentation, KashaevSkewPolynomial.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  exact smul_gen_not_commute hN hω (hr _) (hr _)

/-- `c(τ)` does not extend to the skew field `A(τ)`: at a point with `t₁(h) = 1`, `c(t̂₁ - 1)(h)`
is not invertible (`(ť₁ - 1)(1 + ť₁ + ⋯ + ť₁^{N-1}) = 0`).
Catalogue: qt-con-the-representation-c-tau-a-tau-c-tau. -/
theorem compactRepresentation_sub_one_not_isUnit [NeZero N] (ℏ : ℝ)
    (hN : (kashaevQ ℏ ^ 2) ^ N = 1) (c : Unit × Fin 2 → ℝ₊) (hc : (c ((), 0) : ℝ) = 1) :
    ¬ IsUnit (compactRepresentation Unit N ℏ (KashaevSkewPolynomial.gen ℏ ((), 0) - 1) c) := by
  rw [map_sub, map_one, Pi.sub_apply, Pi.one_apply]
  simp only [compactRepresentation, KashaevSkewPolynomial.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  rw [hc, Real.one_rpow, Complex.ofReal_one, one_smul]
  intro hu
  have hz : (gen ((), 0) - 1 : ClockShiftAlgebra Unit (kashaevQ ℏ ^ 2) N) *
      ∑ i ∈ Finset.range N, gen ((), 0) ^ i = 0 := by
    rw [mul_geom_sum, clockShift_relations.2.2, sub_self]
  have h0 := congrArg (fun a => clockShiftRep _ N hN a (fun _ => 1) 0) (hu.mul_right_eq_zero.mp hz)
  simp [clockShiftRep_gen, shiftOp_pow_apply, LinearMap.sum_apply, Finset.sum_apply] at h0
  exact (NeZero.ne N) (by exact_mod_cast h0)

section Naturality

open PuncturedSurface.DecoratedIdealTriangulation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : PuncturedSurface 𝓝 F}

/-- The coordinate `x'₂` of `S(τ^e · τ)(h)` is `x₁ y₂ + x₂`. -/
theorem elementaryMoveMap_x'_snd {τ τ' : S.DecoratedIdealTriangulation}
    {x y : τ.triangulation.1.Face} {x' y' : τ'.triangulation.1.Face}
    (h : τ.IsDecoratedFlip τ' x y x' y') (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) :
    (τ.elementaryMoveMap h c (x', 1) : ℝ) = c (x, 0) * c (y, 1) + c (x, 1) := by
  simp [elementaryMoveMap, flipPair, triangleCoord]

/-- `C(τ^e · τ)(c(x̂'₁)) = c(x̂₁ ŷ₁)`: naturality of `c` at `x̂'₁` (characterisation 4 at one
generator).
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
theorem CompactElementaryMove.compactMorphism_compactRepresentation_x'_fst (ℏ : ℝ)
    {τ τ' : S.DecoratedIdealTriangulation}
    {x y : τ.triangulation.1.Face} {x' y' : τ'.triangulation.1.Face}
    {h : τ.IsDecoratedFlip τ' x y x' y'} (φ : τ.CompactElementaryMove (kashaevQ ℏ ^ 2) N h) :
    φ.compactMorphism (compactRepresentation _ N ℏ (KashaevSkewPolynomial.gen ℏ (x', 0))) =
      compactRepresentation _ N ℏ (KashaevSkewPolynomial.gen ℏ (x, 0) *
        KashaevSkewPolynomial.gen ℏ (y, 0)) := by
  funext c
  have he : (τ.elementaryMoveMap h c (x', 0) : ℝ) = c (x, 0) * c (y, 0) := by
    simp [elementaryMoveMap, flipPair, triangleCoord]
  simp only [CompactElementaryMove.compactMorphism, compactPullback, AlgHom.pi_apply,
    AlgHom.comp_apply, Pi.evalAlgHom_apply, map_mul, Pi.mul_apply,
    compactRepresentation, KashaevSkewPolynomial.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, map_smul, φ.map_x'_fst]
  rw [he, Real.mul_rpow (c (x, 0)).2.le (c (y, 0)).2.le, smul_mul_smul_comm, Complex.ofReal_mul]

/-- `C(τ^e · τ)(c(x̂'₂)) = c(x̂₁ ŷ₂ + x̂₂)`: naturality of `c` at `x̂'₂` (characterisation 4 at one
generator). It pins the placement of `h_{x,y}` on `x̌₁ y̌₂` and the normalisation
`ⁿ√(1 + h_{x,y}^N)⁻¹` in `M_h(τ^e · τ)(x̌'₂)`.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
theorem CompactElementaryMove.compactMorphism_compactRepresentation_x'_snd [NeZero N] (ℏ : ℝ)
    {τ τ' : S.DecoratedIdealTriangulation}
    {x y : τ.triangulation.1.Face} {x' y' : τ'.triangulation.1.Face}
    {h : τ.IsDecoratedFlip τ' x y x' y'} (φ : τ.CompactElementaryMove (kashaevQ ℏ ^ 2) N h) :
    φ.compactMorphism (compactRepresentation _ N ℏ (KashaevSkewPolynomial.gen ℏ (x', 1))) =
      compactRepresentation _ N ℏ (KashaevSkewPolynomial.gen ℏ (x, 0) *
        KashaevSkewPolynomial.gen ℏ (y, 1) + KashaevSkewPolynomial.gen ℏ (x, 1)) := by
  funext c
  have hN : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  simp only [CompactElementaryMove.compactMorphism, compactPullback, AlgHom.pi_apply,
    AlgHom.comp_apply, Pi.evalAlgHom_apply, map_add, map_mul, Pi.add_apply, Pi.mul_apply,
    compactRepresentation, KashaevSkewPolynomial.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, map_smul, φ.map_x'_snd, elementaryMoveMap_x'_snd]
  have hp := flipParameter_pow (N := N) c x y
  set a := (c (x, 0) : ℝ); set b := (c (y, 1) : ℝ); set d := (c (x, 1) : ℝ)
  have ha : 0 < a := (c (x, 0)).2
  have hb : 0 < b := (c (y, 1)).2
  have hd : 0 < d := (c (x, 1)).2
  set l := flipParameter N c x y
  have hl : 0 < l := Real.rpow_pos_of_pos (div_pos (mul_pos ha hb) hd) _
  have h1 : 1 + l ^ N = (a * b + d) / d := by rw [hp]; field_simp; ring
  have hr : (1 + l ^ N) ^ (N : ℝ)⁻¹ = (a * b + d) ^ (N : ℝ)⁻¹ / d ^ (N : ℝ)⁻¹ := by
    rw [h1, Real.div_rpow (by positivity) hd.le]
  have hl' : l = (a * b) ^ (N : ℝ)⁻¹ / d ^ (N : ℝ)⁻¹ := by
    simp only [l, flipParameter]; rw [Real.div_rpow (by positivity) hd.le]
  have hpos : 0 < (a * b + d) ^ (N : ℝ)⁻¹ := Real.rpow_pos_of_pos (by positivity) _
  have hdpos : 0 < d ^ (N : ℝ)⁻¹ := Real.rpow_pos_of_pos hd _
  rw [hr, hl', Real.mul_rpow ha.le hb.le, smul_smul, smul_add, smul_smul, smul_mul_smul_comm,
    add_comm]
  congr 2
  all_goals
    generalize (a * b + d) ^ (N : ℝ)⁻¹ = u at hpos ⊢
    generalize d ^ (N : ℝ)⁻¹ = v at hdpos ⊢
    have e1 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have e2 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdpos.ne'
    push_cast
    field_simp

end Naturality

/-- On a scalar `w` with `w^N = -1`, the functional calculus gives `Ψ(w)`.
Catalogue: qt-con-the-intertwining-kernel-t-h-x-y. -/
theorem cyclicEval_algebraMap [NeZero N] (Ψ : ℂ → ℂ) {w : ℂ} (hw : w ^ N = -1) :
    cyclicEval Ψ (algebraMap ℂ (ClockShiftAlgebra X ω N) w) = algebraMap ℂ _ (Ψ w) := by
  rw [cyclicEval, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  congr 1
  exact Lagrange.eval_interpolate_at_node (v := id) Ψ (Set.injOn_id _)
    ((Polynomial.mem_nthRootsFinset (NeZero.pos N) _).2 hw)

theorem mul_pow_of_comm {R : Type*} [Ring R] [Algebra ℂ R] {a b : R} {θ : ℂ}
    (h : b * a = θ • (a * b)) (k : ℕ) : b * a ^ k = θ ^ k • (a ^ k * b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc b * a ^ (k + 1) = (b * a ^ k) * a := by rw [pow_succ, mul_assoc]
      _ = θ ^ k • (a ^ k * (b * a)) := by rw [ih, smul_mul_assoc, mul_assoc]
      _ = θ ^ (k + 1) • (a ^ (k + 1) * b) := by
        rw [h, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]

theorem pow_mul_of_comm {R : Type*} [Ring R] [Algebra ℂ R] {a b : R} {θ : ℂ}
    (h : b * a = θ • (a * b)) (k : ℕ) : b ^ k * a = θ ^ k • (a * b ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc b ^ (k + 1) * a = b ^ k * (b * a) := by rw [pow_succ, mul_assoc]
      _ = θ • ((b ^ k * a) * b) := by rw [h, mul_smul_comm, ← mul_assoc]
      _ = θ ^ (k + 1) • (a * b ^ (k + 1)) := by
        rw [ih, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ, ← pow_succ']

theorem mul_pow_eq_of_comm {R : Type*} [Ring R] [Algebra ℂ R] {a b : R} {θ : ℂ}
    (h : b * a = θ • (a * b)) (n : ℕ) : (a * b) ^ n = θ ^ n.choose 2 • (a ^ n * b ^ n) := by
  induction n with
  | zero => show (a * b) ^ 0 = θ ^ 0 • (a ^ 0 * b ^ 0); simp
  | succ n ih =>
    calc (a * b) ^ (n + 1) = (a * b) ^ n * (a * b) := pow_succ _ _
      _ = θ ^ n.choose 2 • (a ^ n * (b ^ n * a) * b) := by
        rw [ih, smul_mul_assoc]; simp only [mul_assoc]
      _ = θ ^ (n + 1).choose 2 • (a ^ (n + 1) * b ^ (n + 1)) := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm n (n.choose 2),
          pow_mul_of_comm h n, mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add,
          pow_succ a n, pow_succ b n]
        simp only [mul_assoc]

theorem neg_one_pow_mul_choose (hω : IsPrimitiveRoot ω N) (hN : N ≠ 0) :
    (-1 : ℂ) ^ N * ω ^ ((N - 1) * N.choose 2) = -1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · have hk : k ≠ 0 := by rintro rfl; simp at hN
    have hc : (2 * k).choose 2 = k * (2 * k - 1) := by
      rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    have ho : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    rw [hc, Even.neg_one_pow ⟨k, two_mul k⟩, one_mul, mul_left_comm, pow_mul,
      pow_half_eq_neg_one hω hk, Odd.neg_one_pow (ho.mul ho)]
  · have hc : (2 * k + 1).choose 2 = (2 * k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_left_comm,
        Nat.mul_div_cancel_left _ two_pos]
    rw [hc, Nat.add_sub_cancel, Odd.neg_one_pow ⟨k, rfl⟩,
      show 2 * k * ((2 * k + 1) * k) = (2 * k + 1) * (2 * k * k) by ring, pow_mul,
      hω.pow_eq_one, one_pow, mul_one]

/-- For a primitive `N`-th root `ω` and `x ≠ y`, the argument `-x̌₂⁻¹ x̌₁ y̌₂` of `Ψ` satisfies
`w^N = -1`: it lies where `Ψ` is defined.
Catalogue: qt-con-the-intertwining-kernel-t-h-x-y. -/
theorem flipArgument_pow [NeZero N] (hω : IsPrimitiveRoot ω N) {x y : X} (hxy : x ≠ y) :
    (flipArgument x y : ClockShiftAlgebra X ω N) ^ N = -1 := by
  obtain ⟨r1, r2, r3⟩ := clockShift_relations (X := X) (ω := ω) (N := N)
  have hUV : (gen (x, 0) : ClockShiftAlgebra X ω N) * gen (x, 1) ^ (N - 1) =
      ω ^ (N - 1) • (gen (x, 1) ^ (N - 1) * gen (x, 0)) := mul_pow_of_comm (r1 x) _
  have hU : ((gen (x, 1) : ClockShiftAlgebra X ω N) ^ (N - 1)) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, r3, one_pow]
  have hc : Commute ((gen (x, 1) : ClockShiftAlgebra X ω N) ^ (N - 1) * gen (x, 0)) (gen (y, 1)) :=
    ((Commute.pow_left (r2 x y 1 1 hxy) _).mul_left (r2 x y 0 1 hxy))
  have e : (flipArgument x y : ClockShiftAlgebra X ω N) =
      (-1 : ℂ) • (gen (x, 1) ^ (N - 1) * gen (x, 0) * gen (y, 1)) := by
    rw [flipArgument]; exact (neg_one_smul ℂ _).symm
  rw [e, smul_pow, hc.mul_pow, mul_pow_eq_of_comm hUV, hU, r3, r3, mul_one, mul_one, smul_smul,
    ← pow_mul, neg_one_pow_mul_choose hω (NeZero.ne N)]
  exact neg_one_smul ℂ _

/-- `x̌₂ (-x̌₂⁻¹ x̌₁ y̌₂) = -x̌₁ y̌₂`: in the argument of `Ψ` the inverse `x̌₂⁻¹` stands on the left
of `x̌₁` (the side on which Proposition 10 depends).
Catalogue: qt-con-the-intertwining-kernel-t-h-x-y. -/
theorem gen_mul_flipArgument [NeZero N] (x y : X) :
    (gen (x, 1) * flipArgument x y : ClockShiftAlgebra X ω N) = -(gen (x, 0) * gen (y, 1)) := by
  have h : (gen (x, 1) * (gen (x, 1) ^ (N - 1) * gen (x, 0) * gen (y, 1)) :
      ClockShiftAlgebra X ω N) = gen (x, 0) * gen (y, 1) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)), clockShift_relations.2.2,
      one_mul]
  rw [flipArgument]
  exact (mul_neg _ _).trans (congrArg Neg.neg h)

/-- `∑_j ω^{-ij} x̌₂^j` is an eigenvector of `x̌₂` for `ω^i` (`N` times the spectral projection).
Catalogue: qt-con-the-intertwining-kernel-t-h-x-y. -/
theorem mul_fourierSum [NeZero N] (hN : ω ^ N = 1) (i : ℕ) (t : X) :
    (gen (t, 1) : ClockShiftAlgebra X ω N) * fourierSum i (gen (t, 1)) =
      ω ^ i • fourierSum i (gen (t, 1)) := by
  have hω0 : ω ≠ 0 := fun h => by simp [h, NeZero.ne N] at hN
  have hfN : (ω ^ (i * N))⁻¹ • (gen (t, 1) : ClockShiftAlgebra X ω N) ^ N = 1 := by
    rw [mul_comm, pow_mul, hN, one_pow, inv_one, one_smul]; exact clockShift_relations.2.2 _
  have hshift : ∑ j ∈ Finset.range N,
      (ω ^ (i * (j + 1)))⁻¹ • (gen (t, 1) : ClockShiftAlgebra X ω N) ^ (j + 1) =
      ∑ j ∈ Finset.range N, (ω ^ (i * j))⁻¹ • (gen (t, 1) : ClockShiftAlgebra X ω N) ^ j := by
    have h1 := Finset.sum_range_succ'
      (fun j => (ω ^ (i * j))⁻¹ • (gen (t, 1) : ClockShiftAlgebra X ω N) ^ j) N
    simp only [Finset.sum_range_succ, hfN, mul_zero, pow_zero, inv_one, one_smul] at h1
    exact (add_right_cancel h1).symm
  rw [fourierSum]
  conv_rhs => rw [← hshift]
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, ← pow_succ', smul_smul, mul_add, mul_one, pow_add ω, mul_inv,
    mul_comm (ω ^ i), inv_mul_cancel_right₀ (pow_ne_zero _ hω0)]

/-- At `N = 2`, `Ψ(W) = α + β W` with `α ± β i = Ψ(±i)` (interpolation at `±i`). -/
theorem cyclicEval_two (Ψ : ℂ → ℂ) (W : ClockShiftAlgebra X ω 2) :
    ∃ α β : ℂ, α + β * I = Ψ I ∧ α - β * I = Ψ (-I) ∧
      cyclicEval Ψ W = α • 1 + β • W := by
  set p := Lagrange.interpolate (Polynomial.nthRootsFinset 2 (-1 : ℂ)) id Ψ with hp
  have hc : (Polynomial.nthRootsFinset 2 (-1 : ℂ)).card ≤ 2 := by
    classical
    rw [Polynomial.nthRootsFinset_def]
    exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots 2 _)
  have hdeg : p.degree ≤ 1 := by
    have h := Lagrange.degree_interpolate_lt (r := Ψ)
      (Set.injOn_id (Polynomial.nthRootsFinset 2 (-1 : ℂ) : Set ℂ))
    have h2 : p.degree < 2 := h.trans_le (by exact_mod_cast hc)
    exact Order.le_of_lt_succ h2
  have hX := Polynomial.eq_X_add_C_of_degree_le_one hdeg
  have hnode : ∀ w : ℂ, w ^ 2 = -1 → p.eval w = Ψ w := fun w hw =>
    Lagrange.eval_interpolate_at_node (v := id) Ψ (Set.injOn_id _)
      ((Polynomial.mem_nthRootsFinset two_pos _).2 hw)
  refine ⟨p.coeff 0, p.coeff 1, ?_, ?_, ?_⟩
  · rw [← hnode I (by simp), hX]; simp; ring
  · rw [← hnode (-I) (by simp), hX]; simp; ring
  · conv_lhs => rw [cyclicEval, ← hp, hX]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def,
      mul_one]
    exact add_comm _ _

/-- For two anticommuting pairs `a, b` and `c, d` of involutions, each commuting with the
other pair, and `α - β l = r α`, `α l + β = -r β`, the element
`T = ((1 + b) + c (1 - b)) (α + β (-b a d))` satisfies the four identities of Proposition 10. -/
theorem pauli_intertwine {R : Type*} [Ring R] [Algebra ℂ R] {a b c d : R}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1)
    (hba : b * a = -(a * b)) (hdc : d * c = -(c * d)) (hca : c * a = a * c)
    (hcb : c * b = b * c) (hda : d * a = a * d) (hdb : d * b = b * d)
    {α β r l : ℂ} (h1 : α - β * l = r * α) (h2 : α * l + β = -(r * β)) :
    let T := ((1 + b) + c * (1 - b)) * (α • 1 + β • -(b * a * d))
    T * (a * c) = a * T ∧ T * (b + l • (a * d)) = r • (b * T) ∧
      T * (c * b * (b + l • (a * d))) = r • (c * T) ∧
      T * (d * (b + l • (a * d))) = r • (d * T) := by
  have ha' : ∀ z, a * (a * z) = z := fun z => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ z, b * (b * z) = z := fun z => by rw [← mul_assoc, hb, one_mul]
  have hc' : ∀ z, c * (c * z) = z := fun z => by rw [← mul_assoc, hc, one_mul]
  have hba' : ∀ z, b * (a * z) = -(a * (b * z)) := fun z => by
    rw [← mul_assoc, hba, neg_mul, mul_assoc]
  have hdc' : ∀ z, d * (c * z) = -(c * (d * z)) := fun z => by
    rw [← mul_assoc, hdc, neg_mul, mul_assoc]
  have hca' : ∀ z, c * (a * z) = a * (c * z) := fun z => by rw [← mul_assoc, hca, mul_assoc]
  have hcb' : ∀ z, c * (b * z) = b * (c * z) := fun z => by rw [← mul_assoc, hcb, mul_assoc]
  have hda' : ∀ z, d * (a * z) = a * (d * z) := fun z => by rw [← mul_assoc, hda, mul_assoc]
  have hdb' : ∀ z, d * (b * z) = b * (d * z) := fun z => by rw [← mul_assoc, hdb, mul_assoc]
  intro T
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [T, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, mul_assoc, ha, hb, hc, hd, hba, hdc, hca, hcb, hda, hdb,
      ha', hb', hc', hba', hdc', hca', hcb', hda', hdb', neg_neg, smul_neg, smul_add,
      smul_sub, smul_smul]
    match_scalars <;>
      first | ring1 | linear_combination h1 | linear_combination -h1 | linear_combination h2 |
        linear_combination -h2

/-- Proposition 10 at `N = 2`, `ω = -1`, `x ≠ y`: if `Ψ_λ(-w)(1 - w λ)/√(1 + λ²) = Ψ_λ(w)` at
`w = ±i` ((21) with `λ' = √(1 + λ²)`), then `T = T_{h,x,y}` intertwines `x̌ •_h y̌` with `x̌` and
`x̌ ∗_h y̌` with `y̌`: `T (x̌₁ y̌₁) = x̌₁ T`, `T s = x̌₂ T`, `T (y̌₁ x̌₂ s⁻¹) = y̌₁ T` and
`T (y̌₂ s⁻¹) = y̌₂ T`, for `s = (x̌ •_h y̌)₂` (`s⁻¹ = s^{N-1} = s`).
Catalogue: qt-con-the-intertwining-kernel-t-h-x-y. -/
theorem intertwiner_intertwines_two {x y : X} (hxy : x ≠ y) (Ψ : ℝ → ℂ → ℂ)
    (hΨ : ∀ l : ℝ, 0 < l → ∀ w : ℂ, w ^ 2 = -1 →
      Ψ l (-w) * (1 - w * l) / (((1 + l ^ 2) ^ (2⁻¹ : ℝ) : ℝ) : ℂ) = Ψ l w)
    (c : X × Fin 2 → ℝ₊) :
    let T : ClockShiftAlgebra X (-1) 2 := intertwiner Ψ c x y
    let s : ClockShiftAlgebra X (-1) 2 :=
      ((((1 + flipParameter 2 c x y ^ 2) ^ (2⁻¹ : ℝ))⁻¹ : ℝ) : ℂ) •
        (gen (x, 1) + (flipParameter 2 c x y : ℂ) • (gen (x, 0) * gen (y, 1)))
    T * (gen (x, 0) * gen (y, 0)) = gen (x, 0) * T ∧ T * s = gen (x, 1) * T ∧
      T * (gen (y, 0) * gen (x, 1) * s) = gen (y, 0) * T ∧
      T * (gen (y, 1) * s) = gen (y, 1) * T := by
  intro T s
  obtain ⟨r1, r2, r3⟩ := clockShift_relations (X := X) (ω := -1) (N := 2)
  have sq : ∀ p : X × Fin 2, (gen p : ClockShiftAlgebra X (-1) 2) * gen p = 1 := fun p => by
    rw [← pow_two]; exact r3 p
  have anti : ∀ t : X, (gen (t, 1) : ClockShiftAlgebra X (-1) 2) * gen (t, 0) =
      -(gen (t, 0) * gen (t, 1)) := fun t => by
    rw [r1 t]; module
  have hl : 0 < flipParameter 2 c x y := Real.rpow_pos_of_pos
    (div_pos (mul_pos (c (x, 0)).2 (c (y, 1)).2) (c (x, 1)).2) _
  set l := flipParameter 2 c x y with hl_def
  have hr : 0 < (1 + l ^ 2) ^ (2⁻¹ : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  set r := (1 + l ^ 2) ^ (2⁻¹ : ℝ) with hr_def
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨α, β, hP, hQ, hE⟩ :=
    cyclicEval_two (Ψ l) (flipArgument x y : ClockShiftAlgebra X (-1) 2)
  have e1 := hΨ l hl I I_sq
  have e2 := hΨ l hl (-I) (by rw [neg_sq, I_sq])
  rw [neg_neg] at e2
  rw [← hr_def, div_eq_iff hr'] at e1 e2
  rw [← hP, ← hQ] at e1 e2
  have h1 : α - β * l = r * α := by linear_combination (e1 + e2) / 2 - β * l * I_sq
  have h2 : α * l + β = -(r * β) := by
    linear_combination (-I / 2) * (e2 - e1) + (α * l + β + β * r) * I_sq
  have hS : ∑ i ∈ Finset.range 2, (gen (y, 0) : ClockShiftAlgebra X (-1) 2) ^ i *
      fourierSum i (gen (x, 1)) = (1 + gen (x, 1)) + gen (y, 0) * (1 - gen (x, 1)) := by
    simp [fourierSum, Finset.sum_range_succ]
    congr 1; module
  have hW : (flipArgument x y : ClockShiftAlgebra X (-1) 2) =
      -(gen (x, 1) * gen (x, 0) * gen (y, 1)) := by
    rw [flipArgument, show 2 - 1 = 1 from rfl, pow_one]
  have key := pauli_intertwine (sq _) (sq _) (sq _) (sq _) (anti x) (anti y)
    (r2 y x 0 0 hxy.symm) (r2 y x 0 1 hxy.symm) (r2 y x 1 0 hxy.symm) (r2 y x 1 1 hxy.symm)
    h1 h2
  have hT : T = ((1 + gen (x, 1)) + gen (y, 0) * (1 - gen (x, 1))) *
      (α • 1 + β • -(gen (x, 1) * gen (x, 0) * gen (y, 1))) := by
    simp only [T, intertwiner, hS, ← hl_def]
    rw [hE, hW]
  simp only [← hT] at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  have hs : s = (r : ℂ)⁻¹ • (gen (x, 1) + (l : ℂ) • (gen (x, 0) * gen (y, 1))) := by
    simp only [s, ← hl_def, ← hr_def, Complex.ofReal_inv]
  refine ⟨k1, ?_, ?_, ?_⟩
  · rw [hs, mul_smul_comm, k2, smul_smul, inv_mul_cancel₀ hr', one_smul]
  · rw [hs, mul_smul_comm, mul_smul_comm, k3, smul_smul, inv_mul_cancel₀ hr', one_smul]
  · rw [hs, mul_smul_comm, mul_smul_comm, k4, smul_smul, inv_mul_cancel₀ hr', one_smul]

end ClockShiftSanity

namespace ClockShiftSanity.PrepWitness

section

open Set unitInterval CombinatorialTriangulation Real Topology
open scoped Manifold

/-- The torus. -/
abbrev Torus : Type := Circle × Circle

/-- The once-punctured torus `S¹ × S¹ ∖ {(1, 1)}`. -/
def torusPunctured : PuncturedSurface ((𝓡 1).prod (𝓡 1)) Torus where
  punctures := {(1, 1)}
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

theorem torusΔ_card_side (e : Fin 3) : Nat.card {p : Fin 2 × Fin 3 // p.2 = e} ∈ [1, 2] := by
  rw [Nat.card_eq_fintype_card]
  revert e
  decide

/-- The once-punctured torus: two faces, side `i` of each carrying the edge `i`. -/
abbrev torusΔ : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := torusΔ_card_side e

/-- `s ↦ e^{2πis}`. -/
def ang (s : ℝ) : Circle := Circle.exp (2 * π * s)

theorem continuous_ang : Continuous ang := Circle.exp.continuous.comp (by fun_prop)

theorem ang_zero : ang 0 = 1 := by simp [ang]

theorem ang_one : ang 1 = 1 := by simp [ang]

theorem ang_eq_iff {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    ang s = ang s' ↔ s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have e : s = s' + m := by nlinarith [pi_pos]
    have h1 : (m : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
    have h2 : -1 ≤ (m : ℝ) := by linarith [hs.1, hs'.2]
    have h1' : m ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ m := by exact_mod_cast h2
    interval_cases m
    · right; left; constructor <;> push_cast at e <;> linarith [hs.1, hs'.2]
    · left; simpa using e
    · right; right; constructor <;> push_cast at e <;> linarith [hs.2, hs'.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [ang_zero, ang_one]
    · rw [ang_zero, ang_one]

theorem ang_eq_one_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ang s = 1 ↔ s = 0 ∨ s = 1 := by
  rw [← ang_zero, ang_eq_iff hs ⟨le_rfl, zero_le_one⟩]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact absurd h zero_ne_one
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

theorem exists_ang (a : Circle) : ∃ s ∈ Ico (0 : ℝ) 1, ang s = a := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
  refine ⟨Int.fract (θ / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩⟩
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- The point of the square hit by the point `x` of face `f`. -/
def sq (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  if f = 0 then (x.1 1 + x.1 2, x.1 2) else (x.1 0, 1 - x.1 2)

theorem sq_zero (x : stdSimplex ℝ (Fin 3)) : sq 0 x = (x.1 1 + x.1 2, x.1 2) := rfl

theorem sq_one (x : stdSimplex ℝ (Fin 3)) : sq 1 x = (x.1 0, 1 - x.1 2) := rfl

theorem sum_three (x : stdSimplex ℝ (Fin 3)) : x.1 0 + x.1 1 + x.1 2 = 1 := by
  have := x.2.2
  rwa [Fin.sum_univ_three] at this

/-- The gluing of the two faces onto the torus, vertices included. -/
def torusMap : C(Σ _ : Fin 2, stdSimplex ℝ (Fin 3), Torus) where
  toFun p := (ang (sq p.1 p.2).1, ang (sq p.1 p.2).2)
  continuous_toFun := by
    refine continuous_sigma fun f => ?_
    have hc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    fin_cases f
    · exact (continuous_ang.comp ((hc 1).add (hc 2))).prodMk (continuous_ang.comp (hc 2))
    · exact (continuous_ang.comp (hc 0)).prodMk
        (continuous_ang.comp (continuous_const.sub (hc 2)))

theorem torusMap_apply (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    torusMap ⟨f, x⟩ = (ang (sq f x).1, ang (sq f x).2) := rfl

/-- A vertex of a face is sent to the puncture. -/
theorem torusMap_vertex (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) {j : Fin 3} (hj : x.1 j = 1) :
    torusMap ⟨f, x⟩ = (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  fin_cases f <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;>
    simp only [sq_zero, sq_one] <;>
    first
    | (rw [show x.1 1 + x.1 2 = 0 by linarith, show x.1 2 = 0 by linarith, ang_zero])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, show x.1 2 = 0 by linarith, ang_zero, ang_one])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, hj, ang_one])
    | (rw [hj, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_one])
    | (rw [show x.1 0 = 0 by linarith, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_zero, ang_one])
    | (rw [show x.1 0 = 0 by linarith, hj, sub_self, ang_zero])

/-- Only the vertices of the faces are sent to the puncture. -/
theorem torusMap_ne (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) (hx : ∀ j, x.1 j ≠ 1) :
    torusMap ⟨f, x⟩ ≠ (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  intro h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 0 (by linarith)
    · exact hx 2 hb
    · exact hx 1 (by linarith)
    · exact hx 2 hb
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 2 (by linarith)
    · exact hx 1 (by linarith)
    · exact hx 0 ha
    · exact hx 0 ha

theorem ang_eq_of {s s' : ℝ} (h : s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0)) :
    ang s = ang s' := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [ang_zero, ang_one]
  · rw [ang_zero, ang_one]

/-- The point `(a, b, c)` of the triangle. -/
def mk3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    stdSimplex ℝ (Fin 3) :=
  ⟨![a, b, c], fun j => by fin_cases j <;> simpa, by simpa [Fin.sum_univ_three] using h⟩

theorem ext3 {x y : stdSimplex ℝ (Fin 3)} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1)
    (h2 : x.1 2 = y.1 2) : x = y :=
  Subtype.ext (funext fun j => by fin_cases j <;> assumption)

theorem mem_carrier {z : Torus} : z ∈ torusPunctured.carrier ↔ z ≠ (1, 1) := by
  simp [PuncturedSurface.carrier, torusPunctured]

/-- The faces minus their vertices inside the faces. -/
def incl : torusΔ.CutSurface → Σ _ : Fin 2, stdSimplex ℝ (Fin 3) :=
  Sigma.map id fun _ => Subtype.val

theorem isInducing_incl : IsInducing incl :=
  (isInducing_sigmaMap Function.injective_id).2 fun _ => IsInducing.subtypeVal

theorem mem_range_incl {k : Σ _ : Fin 2, stdSimplex ℝ (Fin 3)} (hk : torusMap k ≠ (1, 1)) :
    k ∈ range incl :=
  ⟨⟨k.1, k.2, fun _ hj => hk (torusMap_vertex k.1 k.2 hj)⟩, rfl⟩

/-- The gluing map of the two ideal triangles onto the once-punctured torus. -/
def realMap : C(torusΔ.CutSurface, torusPunctured.carrier) where
  toFun p := ⟨torusMap (incl p), mem_carrier.2 (torusMap_ne p.1 p.2.1 p.2.2)⟩
  continuous_toFun := (torusMap.continuous.comp
    (continuous_sigma_map.2 fun _ => continuous_subtype_val)).subtype_mk _

theorem isClosedMap_realMap : IsClosedMap realMap := by
  intro C hC
  have hCK : C = incl ⁻¹' closure (incl '' C) := by
    rw [← isInducing_incl.closure_eq_preimage_closure_image, hC.closure_eq]
  have e : realMap '' C = Subtype.val ⁻¹' (torusMap '' closure (incl '' C)) := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨incl c, (Set.ext_iff.1 hCK c).1 hc, rfl⟩
    · rintro ⟨k, hk, hkz⟩
      obtain ⟨c, rfl⟩ := mem_range_incl (hkz ▸ mem_carrier.1 z.2)
      exact ⟨c, (Set.ext_iff.1 hCK c).2 hk, Subtype.ext hkz⟩
  rw [e]
  exact (isClosed_closure.isCompact.image torusMap.continuous).isClosed.preimage
    continuous_subtype_val

theorem realMap_surjective : Function.Surjective realMap := by
  rintro ⟨⟨a, b⟩, hz⟩
  rw [mem_carrier] at hz
  obtain ⟨s, hs, rfl⟩ := exists_ang a
  obtain ⟨t, ht, rfl⟩ := exists_ang b
  have hst : ¬ (s = 0 ∧ t = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hz (by rw [ang_zero])
  rcases le_or_gt t s with h | h
  · refine ⟨⟨0, mk3 (1 - s) (s - t) t (by linarith [hs.2]) (by linarith) ht.1 (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · exact hst ⟨by linarith, by linarith [ht.1]⟩
      · linarith [hs.2, ht.1]
      · linarith [ht.2]
    · refine Subtype.ext ?_
      change torusMap ⟨0, _⟩ = _
      rw [torusMap_apply, sq_zero]
      simp [mk3]
  · refine ⟨⟨1, mk3 s (t - s) (1 - t) hs.1 (by linarith) (by linarith [ht.2]) (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · linarith [hs.2]
      · linarith [ht.2, hs.1]
      · linarith [hs.1]
    · refine Subtype.ext ?_
      change torusMap ⟨1, _⟩ = _
      rw [torusMap_apply, sq_one]
      simp [mk3]

theorem eq_of_torusMap_eq {f : Fin 2} {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (hy : ∀ j, y.1 j ≠ 1) (h : torusMap ⟨f, x⟩ = torusMap ⟨f, y⟩) : x = y := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨ha, -⟩ | ⟨-, ha⟩
    · rcases hb with hb | ⟨-, hb⟩ | ⟨hb, -⟩
      · exact ext3 (by linarith) (by linarith) hb
      · exact absurd hb (hy 2)
      · exact absurd hb (hx 2)
    · exact absurd (by linarith) (hx 0)
    · exact absurd (by linarith) (hy 0)
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨-, ha⟩ | ⟨ha, -⟩
    · rcases hb with hb | ⟨hb, -⟩ | ⟨-, hb⟩
      · exact ext3 ha (by linarith) (by linarith)
      · exact absurd (by linarith) (hx 2)
      · exact absurd (by linarith) (hy 2)
    · exact absurd ha (hy 0)
    · exact absurd ha (hx 0)

theorem glue_of_torusMap_eq {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (h : torusMap ⟨0, x⟩ = torusMap ⟨1, y⟩) :
    ∃ i t, x = triangleEdge i t ∧ y = triangleEdge i (σ t) := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
  rcases ha with ha | ⟨ha, -⟩ | ⟨ha, ha'⟩
  · rcases hb with hb | ⟨hb, hb'⟩ | ⟨hb, -⟩
    · refine ⟨2, ⟨x.1 0, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · refine ⟨0, ⟨x.1 1, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd hb (hx 2)
  · exact absurd (by linarith) (hx 0)
  · rcases hb with hb | ⟨hb, -⟩ | ⟨hb, -⟩
    · refine ⟨1, ⟨x.1 2, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd (by linarith) (hx 1)
    · exact absurd hb (hx 2)

/-- Glued sides have one image on the torus. -/
theorem torusMap_triangleEdge (i : Fin 3) (t : unitInterval) :
    torusMap ⟨0, triangleEdge i t⟩ = torusMap ⟨1, triangleEdge i (σ t)⟩ := by
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one, Prod.mk.injEq]
  refine ⟨ang_eq_of ?_, ang_eq_of ?_⟩ <;> fin_cases i <;> simp [triangleEdge]

/-- The once-punctured torus is glued from two ideal triangles along three edges. -/
def torusRealization : torusΔ.IdealRealization torusPunctured.carrier where
  toFun := realMap
  isQuotientMap := isClosedMap_realMap.isQuotientMap realMap.continuous realMap_surjective
  apply_eq_iff p q := by
    constructor
    · intro h
      have h' : torusMap (incl p) = torusMap (incl q) := congrArg Subtype.val h
      obtain ⟨f, x, hx⟩ := p
      obtain ⟨g, y, hy⟩ := q
      change torusMap ⟨f, x⟩ = torusMap ⟨g, y⟩ at h'
      fin_cases f <;> fin_cases g
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
      · obtain ⟨i, t, hxi, hyi⟩ := glue_of_torusMap_eq hx h'
        exact .rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e), rfl,
          rfl, hxi, rfl, hyi⟩
      · obtain ⟨i, t, hyi, hxi⟩ := glue_of_torusMap_eq hy h'.symm
        exact .symm _ _ (.rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e),
          rfl, rfl, hyi, rfl, hxi⟩)
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
    · intro h
      induction h with
      | rel a b hab =>
        obtain ⟨f, g, i, j, t, hne, hs, ha, hta, hb, htb⟩ := hab
        change i = j at hs
        subst hs
        obtain ⟨f', a⟩ := a
        obtain ⟨g', b⟩ := b
        obtain rfl : f' = f := ha
        obtain rfl : g' = g := hb
        refine Subtype.ext ?_
        change torusMap ⟨f', a.1⟩ = torusMap ⟨g', b.1⟩
        rw [hta, htb]
        fin_cases f' <;> fin_cases g'
        · exact absurd rfl hne
        · exact torusMap_triangleEdge i t
        · rw [← symm_symm t, symm_symm (σ t)]
          exact (torusMap_triangleEdge i (σ t)).symm
        · exact absurd rfl hne
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The ideal triangulation of the once-punctured torus by two triangles and three edges. -/
def torusIdealTriangulation : torusPunctured.IdealTriangulation := ⟨torusΔ, torusRealization⟩

end

section

open Set
open CombinatorialTriangulation (triangleEdge)

/-- The quarter turn `(a, b) ↦ (b, a⁻¹)` of the torus. -/
def rotTorus : Torus ≃ₜ Torus where
  toFun z := (z.2, z.1⁻¹)
  invFun z := (z.2⁻¹, z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The quarter turn of the once-punctured torus. -/
def rot : torusPunctured.carrier ≃ₜ torusPunctured.carrier :=
  rotTorus.subtype fun z => by
    simp only [mem_carrier, Ne, rotTorus, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Prod.ext_iff, inv_eq_one]
    tauto

/-- The edges of the torus triangulation: `z₂ = 1`, `z₁ = 1`, `z₁ = z₂`. -/
def line : Fin 3 → Set Torus
  | 0 => {z | z.2 = 1}
  | 1 => {z | z.1 = 1}
  | 2 => {z | z.1 = z.2}

/-- The point `e_i(t)` of the side `i`, away from the vertices for `0 < t < 1`. -/
theorem triangleEdge_ne (i : Fin 3) (t : unitInterval) (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    ∀ j, (triangleEdge i t).1 j ≠ 1 := by
  intro j
  fin_cases i <;> fin_cases j <;> simp [triangleEdge] <;> first
    | linarith
    | (intro h; subst h; simp at h0 h1)

theorem torusMap_triangleEdge_mem (f : Fin 2) (i : Fin 3) (t : unitInterval) :
    torusMap ⟨f, triangleEdge i t⟩ ∈ line i := by
  rw [torusMap_apply]
  fin_cases f <;> fin_cases i <;> simp [line, sq, triangleEdge, ang_zero, ang_one]

theorem edge_eq (e : Fin 3) :
    torusIdealTriangulation.2.edge e = Subtype.val ⁻¹' line e := by
  ext z
  constructor
  · rintro ⟨⟨f, x, hx⟩, rfl, i, t, hi, hxt⟩
    change i = e at hi
    subst hi
    change torusMap ⟨f, x⟩ ∈ line i
    simp only at hxt
    subst hxt
    exact torusMap_triangleEdge_mem f i t
  · intro hz
    obtain ⟨⟨a, b⟩, hab⟩ := z
    have hne := mem_carrier.1 hab
    obtain ⟨s, hs, rfl⟩ := exists_ang a
    obtain ⟨u, hu, rfl⟩ := exists_ang b
    have key : ∀ (v : ℝ) (hv : v ∈ Ico (0 : ℝ) 1), ang v ≠ 1 → 0 < v := fun v hv h =>
      lt_of_le_of_ne hv.1 fun h' => h (by rw [← h', ang_zero])
    fin_cases e
    · change ang u = 1 at hz
      have hs0 : 0 < s := key s hs fun h => hne (by rw [h, hz])
      refine ⟨⟨(0 : Fin 2), triangleEdge 0 ⟨s, hs.1, hs.2.le⟩,
        triangleEdge_ne 0 ⟨s, hs.1, hs.2.le⟩ hs0 hs.2⟩, ?_, 0, ⟨s, hs.1, hs.2.le⟩, rfl, rfl⟩
      refine Subtype.ext ?_
      change (ang (sq 0 _).1, ang (sq 0 _).2) = (ang s, ang u)
      rw [hz]
      simp [incl, Sigma.map, sq, triangleEdge, ang_zero]
    · change ang s = 1 at hz
      have hu0 : 0 < u := key u hu fun h => hne (by rw [h, hz])
      refine ⟨⟨(0 : Fin 2), triangleEdge 1 ⟨u, hu.1, hu.2.le⟩,
        triangleEdge_ne 1 ⟨u, hu.1, hu.2.le⟩ hu0 hu.2⟩, ?_, 1, ⟨u, hu.1, hu.2.le⟩, rfl, rfl⟩
      refine Subtype.ext ?_
      change (ang (sq 0 _).1, ang (sq 0 _).2) = (ang s, ang u)
      rw [hz]
      simp [incl, Sigma.map, sq, triangleEdge, ang_one]
    · change ang s = ang u at hz
      have hs0 : 0 < s := key s hs fun h => hne (by rw [← hz, h])
      refine ⟨⟨(1 : Fin 2), triangleEdge 2 ⟨s, hs.1, hs.2.le⟩,
        triangleEdge_ne 2 ⟨s, hs.1, hs.2.le⟩ hs0 hs.2⟩, ?_, 2, ⟨s, hs.1, hs.2.le⟩, rfl, rfl⟩
      refine Subtype.ext ?_
      change (ang (sq 1 _).1, ang (sq 1 _).2) = (ang s, ang u)
      rw [← hz]
      simp [incl, Sigma.map, sq, triangleEdge]

/-- The once-punctured torus decorated for the flip of the diagonal: `x = 0` at `v₀`, `y = 1` at
`v₂`, so the diagonal (edge `2`) is `1^x = 2^y`. -/
def flipSource : torusPunctured.DecoratedIdealTriangulation :=
  ⟨torusIdealTriangulation, ![0, 2]⟩

/-- The flipped triangulation: the quarter turn of `flipSource`, whose diagonal is the
antidiagonal, decorated so that it is `0^{x'} = 1^{y'}`. -/
def flipTarget : torusPunctured.DecoratedIdealTriangulation :=
  ⟨(rot • flipSource).triangulation, ![1, 0]⟩

theorem flipTarget_edge (e : Fin 3) :
    flipTarget.triangulation.2.edge e = Subtype.val ⁻¹' (rotTorus.symm ⁻¹' line e) := by
  have h : flipTarget.triangulation.2.edge e = rot '' torusIdealTriangulation.2.edge e := by
    ext z
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨_, ⟨x, rfl, hx⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl, hx⟩, rfl⟩
      exact ⟨x, rfl, hx⟩
  rw [h, edge_eq]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change rotTorus.symm (rotTorus w.1) ∈ line e
    rwa [Homeomorph.symm_apply_apply]
  · intro hz
    exact ⟨rot.symm z, hz, rot.apply_symm_apply z⟩

/-- In `Fin 2`, a face other than `0` is `1`. -/
theorem fin_two_not_ne_one (f : Fin 2) (h : f ≠ 0) : ¬ f ≠ 1 := by
  fin_cases f
  · exact absurd rfl h
  · exact fun h' => h' rfl

theorem flip_isDecoratedFlip :
    flipSource.IsDecoratedFlip flipTarget (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) := by
  have eS := edge_eq
  have eT := flipTarget_edge
  have cover : ∀ (τ : torusPunctured.DecoratedIdealTriangulation) (a b : τ.triangulation.1.Face),
      (∀ f, f = a ∨ f = b) → range (τ.decoratedFace a) ∪ range (τ.decoratedFace b) = univ := by
    intro τ a b hab
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨⟨f, w⟩, hw⟩ := τ.triangulation.2.isQuotientMap.surjective z
    have e : τ.decoratedFace f ⟨⟨fun k => w.1.1 (k + τ.corner f), fun _ => w.1.2.1 _,
        (Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl).trans w.1.2.2⟩,
        fun k => w.2 (k + τ.corner f)⟩ = z := by
      rw [← hw]
      unfold PuncturedSurface.DecoratedIdealTriangulation.decoratedFace
      congr 2
      refine Subtype.ext (Subtype.ext (funext fun j => ?_))
      simp
    rcases hab f with rfl | rfl
    exacts [Or.inl ⟨_, e⟩, Or.inr ⟨_, e⟩]
  have inv1 : ∀ s : ℝ, (ang (1 - s))⁻¹ = ang s := fun s => (eq_inv_of_mul_eq_one_left (by
    have e : ang s * ang (1 - s) = ang 1 := by simp only [ang, ← Circle.exp_add]; congr 1; ring
    rw [e, ang_one])).symm
  have v0 : ∀ p : ↥CombinatorialTriangulation.idealTriangle,
      (flipSource.decoratedFace (0 : Fin 2) p).1 = (ang (p.1.1 1 + p.1.1 2), ang (p.1.1 2)) :=
    fun _ => rfl
  have v0' : ∀ q : ↥CombinatorialTriangulation.idealTriangle,
      (flipTarget.decoratedFace (0 : Fin 2) q).1 = (ang (q.1.1 1), (ang (q.1.1 0 + q.1.1 1))⁻¹) :=
    fun _ => rfl
  have v1' : ∀ q : ↥CombinatorialTriangulation.idealTriangle,
      (flipTarget.decoratedFace (1 : Fin 2) q).1 = (ang (1 - q.1.1 2), (ang (q.1.1 0))⁻¹) :=
    fun _ => rfl
  have mk : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → a ≠ 1 → b ≠ 1 → c ≠ 1 →
      ∃ p : ↥CombinatorialTriangulation.idealTriangle, p.1.1 0 = a ∧ p.1.1 1 = b ∧ p.1.1 2 = c :=
    fun a b c ha hb hc hs h0 h1 h2 => ⟨⟨mk3 a b c ha hb hc hs, fun j => by
      fin_cases j <;> simpa [mk3]⟩, by simp [mk3]⟩
  have bd : ∀ p : ↥CombinatorialTriangulation.idealTriangle,
      p.1.1 0 + p.1.1 1 + p.1.1 2 = 1 ∧ (∀ j, 0 ≤ p.1.1 j) ∧ ∀ j, p.1.1 j < 1 := fun p =>
    ⟨sum_three p.1, fun j => p.1.2.1 j, fun j => lt_of_le_of_ne (by
      have := sum_three p.1; have := p.1.2.1 0; have := p.1.2.1 1; have := p.1.2.1 2
      fin_cases j <;> simp <;> linarith) (p.2 j)⟩
  refine ⟨(by decide : (0 : Fin 2) ≠ 1), (by decide : (0 : Fin 2) ≠ 1), rfl, rfl, ?_, ?_, ?_, ?_,
    ?_, ⟨Equiv.refl _, fun f => absurd f.2.2 (fin_two_not_ne_one f.1 f.2.1)⟩, ?_, ?_, ?_⟩
  · rintro (a : Fin 3) ha
    obtain ⟨q, hq, hsq⟩ : ∃ q : Circle, q ≠ 1 ∧ q * q ≠ 1 := by
      refine ⟨ang (1 / 4), ?_, ?_⟩
      · rw [Ne, ang_eq_one_iff (s := 1 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
      · have e : ang (1 / 4) * ang (1 / 4) = ang (1 / 2) := by
          simp only [ang, ← Circle.exp_add]; congr 1; ring
        rw [e, Ne, ang_eq_one_iff (s := 1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
    have hp : (q, q⁻¹) ∈ torusPunctured.carrier :=
      mem_carrier.2 fun h => hq (congrArg Prod.fst h)
    have hm := congrArg (⟨_, hp⟩ ∈ ·) ha
    simp only [PuncturedSurface.DecoratedIdealTriangulation.arcSet] at hm
    change (_ ∈ torusIdealTriangulation.2.edge a) =
      (_ ∈ flipTarget.triangulation.2.edge (2 : Fin 3)) at hm
    rw [eS, eT] at hm
    fin_cases a <;> simp [line, rotTorus, hq] at hm
    exact hsq (mul_eq_one_iff_eq_inv.2 hm)
  · change flipTarget.triangulation.2.edge (0 : Fin 3) = torusIdealTriangulation.2.edge (1 : Fin 3)
    rw [eS, eT]; ext z; simp [line, rotTorus]
  · change flipTarget.triangulation.2.edge (1 : Fin 3) = torusIdealTriangulation.2.edge (0 : Fin 3)
    rw [eS, eT]; ext z; simp [line, rotTorus, inv_eq_one]
  · change flipTarget.triangulation.2.edge (1 : Fin 3) = torusIdealTriangulation.2.edge (0 : Fin 3)
    rw [eS, eT]; ext z; simp [line, rotTorus, inv_eq_one]
  · change flipTarget.triangulation.2.edge (0 : Fin 3) = torusIdealTriangulation.2.edge (1 : Fin 3)
    rw [eS, eT]; ext z; simp [line, rotTorus]
  · exact (cover flipTarget (0 : Fin 2) (1 : Fin 2)
      (show ∀ f : Fin 2, f = 0 ∨ f = 1 by decide)).trans
      (cover flipSource (0 : Fin 2) (1 : Fin 2) (show ∀ f : Fin 2, f = 0 ∨ f = 1 by decide)).symm
  · intro ε hε
    refine ⟨min (ε / 2) (1 / 2), ⟨by positivity,
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun p hp => ?_⟩
    obtain ⟨hs, hn, hl⟩ := bd p
    have h1 := min_le_left (ε / 2) (1 / 2)
    have h2 := min_le_right (ε / 2) (1 / 2)
    have := hn 0; have := hn 1; have := hn 2; have := hl 0; have := hl 2
    obtain ⟨q, e0, e1, e2⟩ := mk (p.1.1 0 - p.1.1 2) (p.1.1 1 + p.1.1 2) (p.1.1 2)
      (by linarith) (by linarith) (hn 2) (by linarith) (by linarith) (by linarith) (hl 2).ne
    refine ⟨q, by rw [e0]; linarith, Subtype.ext ?_⟩
    rw [v0', v0, e0, e1, show p.1.1 0 - p.1.1 2 + (p.1.1 1 + p.1.1 2) = 1 - p.1.1 2 by linarith,
      inv1]
  · intro ε hε
    refine ⟨min (ε / 2) (1 / 2), ⟨by positivity,
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun q hq => ?_⟩
    obtain ⟨hs, hn, hl⟩ := bd q
    have h1 := min_le_left (ε / 2) (1 / 2)
    have h2 := min_le_right (ε / 2) (1 / 2)
    have := hn 0; have := hn 1; have := hn 2; have := hl 0
    obtain ⟨p, e0, e1, e2⟩ := mk (q.1.1 2) (q.1.1 0 - q.1.1 2) (q.1.1 1 + q.1.1 2)
      (hn 2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨p, by rw [e1]; linarith, Subtype.ext ?_⟩
    rw [v1', v0, e1, e2, show q.1.1 1 + q.1.1 2 = 1 - q.1.1 0 by linarith, ← inv1 (q.1.1 0),
      inv_inv]
    exact Prod.ext (congrArg ang (by linarith)) rfl

end

section Pauli

open ClockShiftAlgebra MulOpposite

/-- `M(τ)` of the two triangles of the once-punctured torus at `N = 2`, `ω = -1`. -/
abbrev M2 : Type := ClockShiftAlgebra (Fin 2) (-1) 2

local notation "g" t:max i:max => (gen ((t : Fin 2), (i : Fin 2)) : M2)

theorem g_sq (t i : Fin 2) : g t i * g t i = 1 := by
  rw [← pow_two]; exact clockShift_relations.2.2 _

theorem g_sq' (t i : Fin 2) (z : M2) : g t i * (g t i * z) = z := by
  rw [← mul_assoc, g_sq, one_mul]

theorem g_anti (t : Fin 2) : g t 1 * g t 0 = (-1 : ℂ) • (g t 0 * g t 1) := by
  rw [clockShift_relations.1 t, smul_smul]; norm_num

theorem g_anti' (t : Fin 2) (z : M2) :
    g t 1 * (g t 0 * z) = (-1 : ℂ) • (g t 0 * (g t 1 * z)) := by
  rw [← mul_assoc, g_anti, smul_mul_assoc, mul_assoc]

theorem g_cross (i j : Fin 2) : g 1 i * g 0 j = g 0 j * g 1 i :=
  clockShift_relations.2.1 1 0 i j (by decide)

theorem g_cross' (i j : Fin 2) (z : M2) : g 1 i * (g 0 j * z) = g 0 j * (g 1 i * z) := by
  rw [← mul_assoc, g_cross, mul_assoc]

/-- `Aᵐᵒᵖ` with `ℂ` acting through complex conjugation: an antilinear anti-homomorphism out of
`A` is a `ℂ`-algebra map into it. -/
def ConjOp (A : Type) : Type := Aᵐᵒᵖ

/-- The ring structure of `ConjOp A`, that of `Aᵐᵒᵖ`. -/
instance instRingConjOp (A : Type) [Ring A] : Ring (ConjOp A) := inferInstanceAs (Ring Aᵐᵒᵖ)

/-- `ℂ` acts on `ConjOp A` through complex conjugation. -/
instance instAlgebraConjOp (A : Type) [Ring A] [Algebra ℂ A] : Algebra ℂ (ConjOp A) :=
  RingHom.toAlgebra' ((algebraMap ℂ Aᵐᵒᵖ).comp (starRingEnd ℂ)) fun c x =>
    Algebra.commutes (R := ℂ) (A := Aᵐᵒᵖ) (starRingEnd ℂ c) x

/-- `a ↦ aᵒᵖ` into `ConjOp A`. -/
def toConjOp {A : Type} (a : A) : ConjOp A := op a

/-- `zᵒᵖ ↦ z` out of `ConjOp A`. -/
def ofConjOp {A : Type} (z : ConjOp A) : A := unop z

theorem unop_toConjOp {A : Type} (a : A) : ofConjOp (toConjOp a) = a := rfl

theorem conjOp_unop_mul {A : Type} [Ring A] (z w : ConjOp A) :
    ofConjOp (z * w : ConjOp A) = ofConjOp w * ofConjOp z := rfl

theorem conjOp_unop_add {A : Type} [Ring A] (z w : ConjOp A) :
    ofConjOp (z + w : ConjOp A) = ofConjOp z + ofConjOp w := rfl

theorem conjOp_unop_one {A : Type} [Ring A] : ofConjOp (1 : ConjOp A) = 1 := rfl

theorem conjOp_unop_smul {A : Type} [Ring A] [Algebra ℂ A] (c : ℂ) (z : ConjOp A) :
    ofConjOp (c • z : ConjOp A) = starRingEnd ℂ c • ofConjOp z := by
  change unop z * algebraMap ℂ A (starRingEnd ℂ c) = _
  rw [← Algebra.commutes, ← Algebra.smul_def]; rfl

theorem conjOp_unop_algebraMap {A : Type} [Ring A] [Algebra ℂ A] (c : ℂ) :
    ofConjOp (algebraMap ℂ (ConjOp A) c) = algebraMap ℂ A (starRingEnd ℂ c) := rfl

theorem conjOp_unop_injective {A : Type} : Function.Injective (ofConjOp : ConjOp A → A) :=
  unop_injective

/-- `ťᵢ ↦ ťᵢ`, as a `ℂ`-algebra map `M(τ) → M(τ)ᵐᵒᵖ` antilinear in `ℂ`. -/
def starHom : M2 →ₐ[ℂ] ConjOp M2 :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun p => toConjOp (gen p : M2), by
    rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩ | ⟨p, rfl, rfl⟩) <;>
      apply conjOp_unop_injective <;>
      simp only [map_mul, map_smul, map_pow, map_one, FreeAlgebra.lift_ι_apply, conjOp_unop_mul,
        conjOp_unop_smul, conjOp_unop_one, unop_toConjOp]
    · rw [show starRingEnd ℂ (-1) = -1 by simp]
      fin_cases t
      · exact g_anti 0
      · exact g_anti 1
    · exact clockShift_relations.2.1 t' t j i htt.symm
    · rw [pow_two, conjOp_unop_mul, unop_toConjOp, ← pow_two]; exact clockShift_relations.2.2 p⟩

theorem starHom_gen (p : Fin 2 × Fin 2) : starHom (gen p) = toConjOp (gen p : M2) := by
  simp only [starHom, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem halfPower_mul_self : halfPower (-1) 2 * halfPower (-1) 2 = -1 := by
  rw [← pow_two]; exact halfPower_sq

/-- The images of the generators under `M(τ_t · τ)`, `t = 1`. -/
def decImg (p : Fin 2 × Fin 2) : M2 :=
  ![![g 0 0, g 0 1], ![halfPower (-1) 2 • (g 1 0 ^ (2 - 1) * g 1 1), g 1 0 ^ (2 - 1)]] p.1 p.2

/-- `decImg` respects the relations of `M(τ_t)`. -/
theorem decImg_rel : ∀ ⦃a b : FreeAlgebra ℂ (Fin 2 × Fin 2)⦄, clockShiftRel (Fin 2) (-1) 2 a b →
    FreeAlgebra.lift ℂ decImg a = FreeAlgebra.lift ℂ decImg b := by
  rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩ | ⟨p, rfl, rfl⟩) <;>
    simp only [map_mul, map_smul, map_pow, map_one, FreeAlgebra.lift_ι_apply]
  · fin_cases t <;> simp [decImg] <;>
      (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
        mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul]) <;> module
  · fin_cases t <;> fin_cases t' <;> fin_cases i <;> fin_cases j <;>
      simp (config := { decide := true }) at htt ⊢ <;> simp [decImg] <;>
      (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
        mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul])
  · obtain ⟨t, i⟩ := p
    fin_cases t <;> fin_cases i <;> simp [decImg, pow_two] <;>
      (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
        mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul])
    rw [← mul_assoc, halfPower_mul_self]; norm_num

/-- `s = a x̌₂ + b x̌₁ y̌₂`, the image of `x̌'₂` (`a = 1/√(1 + h²)`, `b = h/√(1 + h²)`). -/
def sAB (a b : ℂ) : M2 := a • g 0 1 + b • (g 0 0 * g 1 1)

theorem sAB_mul_self {a b : ℂ} (hab : a * a + b * b = 1) : sAB a b * sAB a b = 1 := by
  rw [sAB]
  simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
    mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul]
  calc _ = (a * a + b * b) • (1 : M2) := by module
    _ = 1 := by rw [hab, one_smul]

theorem sAB_mul_self' {a b : ℂ} (hab : a * a + b * b = 1) (z : M2) :
    sAB a b * (sAB a b * z) = z := by
  rw [← mul_assoc, sAB_mul_self hab, one_mul]

/-- The images of the generators of `M(τ^e)` under `M_h(τ^e · τ)`: `x̌' ↦ (x̌₁ y̌₁, s)`,
`y̌' ↦ (y̌₁ x̌₂ s⁻¹, y̌₂ s⁻¹)`, `s⁻¹ = s`. -/
def flipImg (a b : ℂ) (p : Fin 2 × Fin 2) : M2 :=
  ![![g 0 0 * g 1 0, sAB a b], ![g 1 0 * g 0 1 * sAB a b, g 1 1 * sAB a b]] p.1 p.2

/-- `flipImg` respects the relations of `M(τ^e)` when `a² + b² = 1`. -/
theorem flipImg_rel {a b : ℂ} (hab : a * a + b * b = 1) :
    ∀ ⦃x y : FreeAlgebra ℂ (Fin 2 × Fin 2)⦄, clockShiftRel (Fin 2) (-1) 2 x y →
      FreeAlgebra.lift ℂ (flipImg a b) x = FreeAlgebra.lift ℂ (flipImg a b) y := by
  have h1 := sAB_mul_self hab
  rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩ | ⟨p, rfl, rfl⟩) <;>
    simp only [map_mul, map_smul, map_pow, map_one, FreeAlgebra.lift_ι_apply]
  · fin_cases t <;> simp [flipImg, sAB] <;>
      (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
        mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul]) <;> module
  · fin_cases t <;> fin_cases t' <;> fin_cases i <;> fin_cases j <;>
      simp (config := { decide := true }) at htt ⊢ <;> simp [flipImg, sAB] <;>
      (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
        mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul]) <;> module
  · obtain ⟨t, i⟩ := p
    fin_cases t <;> fin_cases i <;> simp [flipImg, pow_two]
    all_goals try simp only [mul_assoc, h1]
    all_goals (try simp only [sAB]); (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_add, mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross,
      g_cross', smul_smul])
    all_goals exact (show _ = (a * a + b * b) • (1 : M2) by module).trans (by rw [hab, one_smul])

/-- `M_h(τ^e · τ)` as an algebra map, for `a² + b² = 1`. -/
def flipAlg {a b : ℂ} (hab : a * a + b * b = 1) : M2 →ₐ[ℂ] M2 :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (flipImg a b), flipImg_rel hab⟩

theorem flipAlg_gen {a b : ℂ} (hab : a * a + b * b = 1) (p : Fin 2 × Fin 2) :
    flipAlg hab (gen p) = flipImg a b p := by
  simp only [flipAlg, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `h_{x,y}` of the flip at `N = 2`. -/
def flipH (c : Fin 2 × Fin 2 → ℝ₊) : ℝ := flipParameter 2 c 0 1

/-- `1/√(1 + h_{x,y}²)`. -/
def flipR (c : Fin 2 × Fin 2 → ℝ₊) : ℝ := ((1 + flipH c ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹)⁻¹

theorem flip_hab (c : Fin 2 × Fin 2 → ℝ₊) :
    (flipR c : ℂ) * flipR c + (flipR c * flipH c : ℂ) * (flipR c * flipH c) = 1 := by
  have hpos : 0 < 1 + flipH c ^ 2 := by positivity
  have hu : ((1 + flipH c ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹) ^ 2 = 1 + flipH c ^ 2 :=
    Real.rpow_inv_natCast_pow hpos.le two_ne_zero
  have hu0 : (1 + flipH c ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have key : flipR c * flipR c + (flipR c * flipH c) * (flipR c * flipH c) = 1 := by
    rw [flipR]
    generalize (1 + flipH c ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹ = u at hu hu0 ⊢
    field_simp
    linear_combination -hu
  exact_mod_cast key

end Pauli

end ClockShiftSanity.PrepWitness

namespace ClockShiftSanity

section PauliWitnesses

open ClockShiftAlgebra ClockShiftSanity.PrepWitness

local notation "g" t:max i:max => (gen ((t : Fin 2), (i : Fin 2)) : M2)

/-- Kashaev's `*`-structure on `M(τ)` of the two triangles of the once-punctured torus at `N = 2`,
`ω = -1`: the antilinear anti-automorphism `ťᵢ^* = ťᵢ⁻¹ = ťᵢ` (on the Pauli pairs, the Hermitian
adjoint).
Catalogue: qt-def-the-algebra-structure-on-m-tau. -/
def pauliStar_prepWitness : StarStructure (Fin 2) (-1) 2 where
  toRingHom := starHom.toRingHom
  map_smul c x := by
    change ofConjOp (starHom (c • x)) = starRingEnd ℂ c • ofConjOp (starHom x)
    rw [map_smul, conjOp_unop_smul]
  star_star x := by
    change ofConjOp (starHom (ofConjOp (starHom x))) = x
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (clockShiftRel (Fin 2) (-1) 2) x
    induction a using FreeAlgebra.induction with
    | grade0 c =>
      rw [AlgHom.commutes, AlgHom.commutes, conjOp_unop_algebraMap, AlgHom.commutes,
        conjOp_unop_algebraMap, starRingEnd_self_apply]
    | grade1 p =>
      change ofConjOp (starHom (ofConjOp (starHom (gen p)))) = gen p
      rw [starHom_gen, unop_toConjOp, starHom_gen, unop_toConjOp]
    | mul a b ha hb =>
      rw [map_mul, map_mul, conjOp_unop_mul, map_mul, conjOp_unop_mul, ha, hb]
    | add a b ha hb =>
      rw [map_add, map_add, conjOp_unop_add, map_add, conjOp_unop_add, ha, hb]
  map_gen p := by
    change ofConjOp (starHom (gen p)) * gen p = 1
    rw [starHom_gen, unop_toConjOp, ← pow_two]; exact clockShift_relations.2.2 p

/-- `M(τ_t · τ)` on the two triangles of the once-punctured torus at `N = 2`, `ω = -1`, for the
change of decoration in the triangle `t = 1`: `ť' ↦ (ω^{1/2} ť₁⁻¹ ť₂, ť₁⁻¹)`,
`ω^{1/2} = ±i`, the other triangle kept.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
def pauliDecorationChange_prepWitness : DecorationChange (Fin 2) (-1) 2 (halfPower (-1) 2) 1 where
  toAlgHom := RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ decImg, decImg_rel⟩
  map_other x hx i := by
    fin_cases x
    · fin_cases i <;> simp [gen, decImg, RingQuot.liftAlgHom_mkAlgHom_apply]
    · exact absurd rfl hx
  map_fst := by simp [gen, decImg, RingQuot.liftAlgHom_mkAlgHom_apply]
  map_snd := by simp [gen, decImg, RingQuot.liftAlgHom_mkAlgHom_apply]

open PuncturedSurface.DecoratedIdealTriangulation in
/-- Kashaev's `M_h(τ^e · τ)` at `N = 2`, `ω = -1` for the flip of the diagonal of the decorated
once-punctured torus: `x̌' ↦ (x̌₁ y̌₁, s)`, `y̌' ↦ (y̌₁ x̌₂ s⁻¹, y̌₂ s⁻¹)`,
`s = (x̌₂ + h x̌₁ y̌₂)/√(1 + h²)`, `h = h_{x,y}`; `s² = 1` since `x̌₂` and `x̌₁ y̌₂` anticommute.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
def pauliCompactFlip_prepWitness :
    flipSource.CompactElementaryMove (-1) 2 flip_isDecoratedFlip where
  toAlgHom c := flipAlg (flip_hab c)
  map_other _ f := absurd f.2.2 (fin_two_not_ne_one f.1 f.2.1)
  map_x'_fst c := flipAlg_gen (flip_hab c) (0, 0)
  map_x'_snd c := by
    refine (flipAlg_gen (flip_hab c) (0, 1)).trans ?_
    change sAB _ _ = _
    rw [sAB, smul_add, smul_smul]
    rfl
  map_y'_fst c := by
    refine (congrArg₂ (· * ·) (flipAlg_gen (flip_hab c) (1, 0))
      (flipAlg_gen (flip_hab c) (0, 1))).trans ?_
    change g 1 0 * g 0 1 * sAB _ _ * sAB _ _ = g 1 0 * g 0 1
    rw [mul_assoc _ (sAB _ _), sAB_mul_self (flip_hab c), mul_one]
  map_y'_snd c := by
    refine (congrArg₂ (· * ·) (flipAlg_gen (flip_hab c) (1, 1))
      (flipAlg_gen (flip_hab c) (0, 1))).trans ?_
    change g 1 1 * sAB _ _ * sAB _ _ = g 1 1
    rw [mul_assoc, sAB_mul_self (flip_hab c), mul_one]

end PauliWitnesses

end ClockShiftSanity

namespace ClockShiftSanity

section ValueFacts

variable {X : Type} [DecidableEq X] {ω : ℂ} {N : ℕ}

variable (N) in
/-- The shift `F ↦ F(· + e_t)` on `ℂ^{(ℤ/N)^X}`. -/
def shiftAt (t : X) : Module.End ℂ ((X → ZMod N) → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun k => k + Pi.single t 1

variable (ω N) in
/-- The clock `F ↦ (k ↦ ω^{k_t} F(k))` on `ℂ^{(ℤ/N)^X}`. -/
def clockAt (t : X) : Module.End ℂ ((X → ZMod N) → ℂ) where
  toFun F k := ω ^ (k t).val * F k
  map_add' F G := funext fun k => by simp only [Pi.add_apply]; ring
  map_smul' c F := funext fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem shiftAt_pow_apply (t : X) (n : ℕ) (F : (X → ZMod N) → ℂ) (k : X → ZMod N) :
    (shiftAt N t ^ n) F k = F (k + Pi.single t (n : ZMod N)) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [shiftAt, LinearMap.funLeft_apply, add_assoc, Nat.cast_succ, Pi.single_add]

omit [DecidableEq X] in
theorem clockAt_pow_apply (t : X) (n : ℕ) (F : (X → ZMod N) → ℂ) (k : X → ZMod N) :
    (clockAt ω N t ^ n) F k = ω ^ (n * (k t).val) * F k := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp only [clockAt, LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_mul, one_mul, pow_add]; ring

variable (ω N) in
/-- The clock-and-shift representation of `M(X)` on `ℂ^{(ℤ/N)^X}`, `ť₁ ↦ shift` and
`ť₂ ↦ clock` in the coordinate `t`. -/
def clockShiftRepAt [NeZero N] (hN : ω ^ N = 1) :
    ClockShiftAlgebra X ω N →ₐ[ℂ] Module.End ℂ ((X → ZMod N) → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun p => ![shiftAt N p.1, clockAt ω N p.1] p.2, by
    rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩ | ⟨⟨t, i⟩, rfl, rfl⟩)
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine LinearMap.ext fun F => funext fun k => ?_
      simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, shiftAt,
        clockAt, LinearMap.funLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
        Pi.single_eq_same]
      rw [ZMod.val_add, pow_mod_eq hN, pow_add, ZMod.val_one_eq_one_mod, pow_mod_eq hN, pow_one]
      ring
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]
      refine LinearMap.ext fun F => funext fun k => ?_
      fin_cases i <;> fin_cases j <;>
        simp [Module.End.mul_apply, shiftAt, clockAt, LinearMap.funLeft_apply,
          Pi.single_eq_of_ne htt, Pi.single_eq_of_ne htt.symm, add_right_comm] <;> try ring
    · rw [map_pow, map_one, FreeAlgebra.lift_ι_apply]
      fin_cases i <;> refine LinearMap.ext fun F => funext fun k => ?_
      · simp [shiftAt_pow_apply]
      · simp [clockAt_pow_apply, pow_mul, hN]⟩

theorem clockShiftRepAt_gen [NeZero N] (hN : ω ^ N = 1) (p : X × Fin 2) :
    clockShiftRepAt ω N hN (gen p) = ![shiftAt N p.1, clockAt ω N p.1] p.2 := by
  simp only [clockShiftRepAt, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

end ValueFacts

/-- `M(τ)` of two triangles at `N = 2`, `ω = -1` is not the zero algebra (it acts on
`ℂ^{(ℤ/2)^2}`).
Catalogue: qt-con-quantum-torus-clock-and-shift-algebra-at-a-root-of-unity. -/
theorem clockShiftAlgebra_fin_two_nontrivial : Nontrivial (ClockShiftAlgebra (Fin 2) (-1) 2) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have := congrArg
    (fun a => clockShiftRepAt (-1) 2 (by norm_num) a (fun _ : Fin 2 → ZMod 2 => (1 : ℂ)) 0) h
  simp at this

/-- The value of `fourierSum` at `N = 2`, `ω = -1`, `i = 1`, `v = ť₂`: `∑_j (-1)^{-j} ť₂^j =
1 - ť₂`, and it is not `0` (the junk value): in the clock-and-shift representation it sends the
constant `1` to `k ↦ 1 - (-1)^k`, which is `2` at `k = 1`.
Catalogue: qt-con-the-intertwining-kernel-t-h-x-y. -/
theorem fourierSum_test_two :
    fourierSum 1 (gen ((), 1) : ClockShiftAlgebra Unit (-1) 2) = 1 - gen ((), 1) ∧
      fourierSum 1 (gen ((), 1) : ClockShiftAlgebra Unit (-1) 2) ≠ 0 := by
  have hv : fourierSum 1 (gen ((), 1) : ClockShiftAlgebra Unit (-1) 2) = 1 - gen ((), 1) := by
    simp [fourierSum, Finset.sum_range_succ, sub_eq_add_neg]
    module
  refine ⟨hv, ?_⟩
  rw [hv]
  intro h
  have := congrArg
    (fun a => clockShiftRep (-1) 2 (by norm_num) a (fun _ : ZMod 2 => (1 : ℂ)) (1 : ZMod 2)) h
  norm_num [clockShiftRep_gen, clockOp, ZMod.val_one_eq_one_mod] at this

/-- The value of `T_{h,x,y}` on the two triangles `x = 0`, `y = 1` at `N = 2`, `ω = -1`, for the
constant family `Ψ = 1` and `h = 1`: `Ψ(W) = 1`, so `T = (1 + x̌₂) + y̌₁ (1 - x̌₂)`, and it is not
`0` (the junk value): on `ℂ^{(ℤ/2)^2}` it sends the constant `1` to `2` at `k = 0`.
Catalogue: qt-con-the-intertwining-kernel-t-h-x-y. -/
theorem intertwiner_test_two :
    (intertwiner (fun _ _ => 1) (fun _ => ⟨1, one_pos⟩) 0 1 : ClockShiftAlgebra (Fin 2) (-1) 2) =
        (1 + gen (0, 1)) + gen (1, 0) * (1 - gen (0, 1)) ∧
      (intertwiner (fun _ _ => 1) (fun _ => ⟨1, one_pos⟩) 0 1 :
        ClockShiftAlgebra (Fin 2) (-1) 2) ≠ 0 := by
  have hΨ : cyclicEval (fun _ => (1 : ℂ))
      (flipArgument 0 1 : ClockShiftAlgebra (Fin 2) (-1) 2) = 1 := by
    obtain ⟨α, β, hP, hQ, hE⟩ := cyclicEval_two (fun _ => (1 : ℂ))
      (flipArgument 0 1 : ClockShiftAlgebra (Fin 2) (-1) 2)
    have hβ : β = 0 := by
      have h2 : β * I = 0 := by linear_combination (hP - hQ) / 2
      simpa [I_ne_zero] using h2
    have hα : α = 1 := by linear_combination hP - hβ * I
    rw [hE, hα, hβ, one_smul, zero_smul, add_zero]
  have hv : (intertwiner (fun _ _ => 1) (fun _ => ⟨1, one_pos⟩) 0 1 :
      ClockShiftAlgebra (Fin 2) (-1) 2) = (1 + gen (0, 1)) + gen (1, 0) * (1 - gen (0, 1)) := by
    simp only [intertwiner]
    rw [hΨ, mul_one]
    simp [fourierSum, Finset.sum_range_succ]
    congr 1; module
  refine ⟨hv, ?_⟩
  rw [hv]
  intro h
  have := congrArg
    (fun a => clockShiftRepAt (-1) 2 (by norm_num) a (fun _ : Fin 2 → ZMod 2 => (1 : ℂ)) 0) h
  norm_num [clockShiftRepAt_gen, shiftAt, clockAt, LinearMap.funLeft_apply, Pi.single_apply] at this

/-- `C(τ)` of the decorated once-punctured torus `flipSource` at `N = 2`, `ω = -1` is neither
empty nor the one-point type (the junk carriers): it is nontrivial, its values `M(τ)` acting
faithfully enough on `ℂ^{(ℤ/2)^2}` to separate `0` and `1`.
Catalogue: qt-con-quantum-torus-clock-and-shift-algebra-at-a-root-of-unity. -/
theorem compactAlgebra_test_flipSource :
    Nontrivial (PrepWitness.flipSource.compactAlgebra (-1) 2) := by
  have := clockShiftAlgebra_fin_two_nontrivial
  have : Nonempty (Fin 2 × Fin 2 → ℝ₊) := ⟨fun _ => ⟨1, one_pos⟩⟩
  show Nontrivial ((Fin 2 × Fin 2 → ℝ₊) → ClockShiftAlgebra (Fin 2) (-1) 2)
  infer_instance

end ClockShiftSanity
