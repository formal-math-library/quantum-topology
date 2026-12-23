import Canon.Skein.Cluster.FockGoncharov.Tropical
import Canon.Skein.Cluster.FockGoncharov.PositiveSpace.Sanity
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.CategoryTheory.CodiscreteCategory

noncomputable section

open CategoryTheory AlgebraicGeometry ClusterAlgebra

namespace TropicalSanity

theorem untrop_add' {A : Type} [LinearOrder A] (x y : MaxPlusTropical A) :
    MaxPlusTropical.untrop (x + y) = max (MaxPlusTropical.untrop x) (MaxPlusTropical.untrop y) := by
  simp only [MaxPlusTropical.untrop, Tropical.untrop_add, ofDual_min]

theorem untrop_mul' {A : Type} [Add A] (x y : MaxPlusTropical A) :
    MaxPlusTropical.untrop (x * y) = MaxPlusTropical.untrop x + MaxPlusTropical.untrop y := rfl

theorem untrop_injective' {A : Type} :
    Function.Injective (MaxPlusTropical.untrop : MaxPlusTropical A → A) := fun _ _ h =>
  Tropical.untrop_injective (OrderDual.ofDual.injective h)

/-- `𝔾_m`, the torus of the lattice `ℤ`. -/
abbrev gm : PositiveTorus := { Λ := ℤ }

/-- The rank-zero torus `Spec ℚ`. -/
abbrev rankZero : PositiveTorus := { Λ := PUnit }

/-- The origin `{0}` of `H(A^t)`. -/
def originPoint (H : PositiveTorus) (A : Type) [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] : H.Point (MaxPlusTropical A) where
  toFun _ := 1
  map_add' _ _ _ _ := (Tropical.add_self 1).symm
  map_mul' _ _ _ _ := (mul_one 1).symm

/-- `ε^n ∈ ℝ((ε))`. -/
def epsilonPow : Multiplicative ℤ →* HahnSeries ℤ ℝ where
  toFun n := HahnSeries.single n.toAdd 1
  map_one' := rfl
  map_mul' m n := by simp [HahnSeries.single_mul_single]

/-- `ℚ[ℤ] → ℝ((ε))`, `X^n ↦ ε^n`. -/
def laurentEmbedding : AddMonoidAlgebra ℚ ℤ →+* HahnSeries ℤ ℝ :=
  (AddMonoidAlgebra.lift ℚ (HahnSeries ℤ ℝ) ℤ epsilonPow).toRingHom

theorem coeff_laurentEmbedding (a : AddMonoidAlgebra ℚ ℤ) (m : ℤ) :
    (laurentEmbedding a).coeff m = (a.coeff m : ℝ) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single n q =>
    change (AddMonoidAlgebra.lift ℚ (HahnSeries ℤ ℝ) ℤ epsilonPow
      (AddMonoidAlgebra.single n q)).coeff m = _
    rw [AddMonoidAlgebra.lift_single, HahnSeries.coeff_smul]
    change q • (HahnSeries.single n (1 : ℝ)).coeff m = _
    rw [HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : m = n
    · rw [if_pos h, if_pos h.symm, Rat.smul_def, mul_one]
    · rw [if_neg h, if_neg (Ne.symm h), smul_zero, Rat.cast_zero]

theorem laurentEmbedding_injective : Function.Injective laurentEmbedding := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  ext m
  simpa using congrArg (fun F => F.coeff m) ha |>.symm.trans (coeff_laurentEmbedding a m) |>.symm

/-- `ℚ(x) → ℝ((ε))`, `x ↦ ε`. -/
def epsilonEmbedding : (torusScheme ℚ ℤ).functionField →+* HahnSeries ℤ ℝ :=
  IsFractionRing.lift (A := AddMonoidAlgebra ℚ ℤ) (K := (torusScheme ℚ ℤ).functionField)
    (L := HahnSeries ℤ ℝ) laurentEmbedding_injective

theorem leadingCoeff_laurentEmbedding_pos {a : AddMonoidAlgebra ℚ ℤ} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) : 0 < (laurentEmbedding a).leadingCoeff := by
  have hne : laurentEmbedding a ≠ 0 := (map_ne_zero_iff _ laurentEmbedding_injective).2 ha
  have h0 := HahnSeries.leadingCoeff_ne_zero.2 hne
  rw [HahnSeries.leadingCoeff_eq, coeff_laurentEmbedding] at h0 ⊢
  exact lt_of_le_of_ne (by exact_mod_cast ha' _) (Ne.symm h0)

theorem leadingCoeff_epsilonEmbedding_pos {f : (torusScheme ℚ ℤ).functionField}
    (hf : f ∈ latticeTorus.positiveRationalFunctions ℤ) :
    0 < (epsilonEmbedding f).leadingCoeff := by
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := hf
  have e := congrArg epsilonEmbedding h
  rw [map_mul, epsilonEmbedding, IsFractionRing.lift_algebraMap,
    IsFractionRing.lift_algebraMap] at e
  have := congrArg HahnSeries.leadingCoeff e
  rw [HahnSeries.leadingCoeff_mul] at this
  have hb0 := leadingCoeff_laurentEmbedding_pos hb hb'
  have ha0 := leadingCoeff_laurentEmbedding_pos ha ha'
  rw [← this] at ha0
  exact (pos_iff_pos_of_mul_pos ha0).2 hb0

theorem coeff_nonneg_of_le_order {F : HahnSeries ℤ ℝ} (hF : 0 < F.leadingCoeff) {m : ℤ}
    (hm : m ≤ F.order) : 0 ≤ F.coeff m := by
  rcases hm.lt_or_eq with h | rfl
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h]
  · rw [← HahnSeries.leadingCoeff_eq]
    exact hF.le

theorem order_add_of_leadingCoeff_pos {F G : HahnSeries ℤ ℝ} (hF : 0 < F.leadingCoeff)
    (hG : 0 < G.leadingCoeff) : (F + G).order = min F.order G.order := by
  have hpos : 0 < (F + G).coeff (min F.order G.order) := by
    rw [HahnSeries.coeff_add]
    rcases le_total F.order G.order with h | h
    · rw [min_eq_left h]
      refine add_pos_of_pos_of_nonneg ?_ (coeff_nonneg_of_le_order hG h)
      rwa [← HahnSeries.leadingCoeff_eq]
    · rw [min_eq_right h]
      refine add_pos_of_nonneg_of_pos (coeff_nonneg_of_le_order hF h) ?_
      rwa [← HahnSeries.leadingCoeff_eq]
  exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hpos.ne')
    (HahnSeries.min_order_le_order_add (HahnSeries.ne_zero_of_coeff_ne_zero hpos.ne'))

theorem epsilonEmbedding_ne_zero (f : gm.positiveFunctions) : epsilonEmbedding f.1 ≠ 0 :=
  HahnSeries.leadingCoeff_ne_zero.1 (leadingCoeff_epsilonEmbedding_pos f.2).ne'

/-- The point `f ↦ −deg f(ε)` of `𝔾_m(ℤ^t)`. -/
def epsilonPoint : gm.Point (MaxPlusTropical ℤ) where
  toFun f := Tropical.trop (OrderDual.toDual (-(epsilonEmbedding f.1).order))
  map_add' f g h e := by
    rw [e, map_add, order_add_of_leadingCoeff_pos (leadingCoeff_epsilonEmbedding_pos f.2)
      (leadingCoeff_epsilonEmbedding_pos g.2), ← Tropical.trop_min, ← max_neg_neg, toDual_max]
  map_mul' f g h e := by
    rw [e, map_mul, HahnSeries.order_mul (epsilonEmbedding_ne_zero f)
      (epsilonEmbedding_ne_zero g), ← Tropical.trop_add, neg_add]
    rfl

theorem epsilonPoint_character_one :
    epsilonPoint.toFun (gm.character (1 : ℤ)) = MaxPlusTropical.trop (-1) := by
  change Tropical.trop (OrderDual.toDual (-(epsilonEmbedding
    (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1))).order)) = _
  have : laurentEmbedding (AddMonoidAlgebra.single 1 1) = HahnSeries.single 1 1 := by
    change AddMonoidAlgebra.lift ℚ (HahnSeries ℤ ℝ) ℤ epsilonPow (AddMonoidAlgebra.single 1 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    rfl
  rw [epsilonEmbedding, IsFractionRing.lift_algebraMap, this, HahnSeries.order_single one_ne_zero]
  rfl

/-- A point of `H(ℤ^t)` read in `H(A^t)` through `ℤ ⊆ A`. -/
def castPoint {H : PositiveTorus} (A : Type) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    (l : H.Point (MaxPlusTropical ℤ)) : H.Point (MaxPlusTropical A) where
  toFun f := MaxPlusTropical.trop ((MaxPlusTropical.untrop (l.toFun f) : ℤ) : A)
  map_add' f g h e := untrop_injective' <| by
    rw [untrop_add']
    change ((MaxPlusTropical.untrop (l.toFun h) : ℤ) : A) =
      max ((MaxPlusTropical.untrop (l.toFun f) : ℤ) : A)
        ((MaxPlusTropical.untrop (l.toFun g) : ℤ) : A)
    rw [l.map_add' f g h e, untrop_add', Int.cast_max]
  map_mul' f g h e := untrop_injective' <| by
    rw [untrop_mul']
    change ((MaxPlusTropical.untrop (l.toFun h) : ℤ) : A) =
      ((MaxPlusTropical.untrop (l.toFun f) : ℤ) : A) +
        ((MaxPlusTropical.untrop (l.toFun g) : ℤ) : A)
    rw [l.map_mul' f g h e, untrop_mul', Int.cast_add]

theorem castPoint_value (A : Type) [Field A] [LinearOrder A] [IsStrictOrderedRing A] :
    MaxPlusTropical.untrop ((castPoint A epsilonPoint).toFun (gm.character (1 : ℤ))) = -1 := by
  change ((MaxPlusTropical.untrop (epsilonPoint.toFun (gm.character (1 : ℤ))) : ℤ) : A) = -1
  rw [epsilonPoint_character_one]
  change ((-1 : ℤ) : A) = -1
  rw [Int.cast_neg, Int.cast_one]

/-- The inversion `x ↦ x⁻¹` of `𝔾_m`. -/
def gmInversion : PositiveBirationalIso gm gm := PositiveTorus.monomialIso (AddEquiv.neg ℤ)

theorem gmInversion_value {A : Type} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    (l : gm.Point (MaxPlusTropical A)) :
    MaxPlusTropical.untrop ((PositiveTorus.Point.map gmInversion l).toFun (gm.character 1)) =
      -MaxPlusTropical.untrop (l.toFun (gm.character 1)) := by
  have hinv : (PositiveTorus.Point.map gmInversion l).toFun (gm.character 1) =
      l.toFun (gm.character (-1)) := by
    change l.toFun ⟨latticeTorus.monomialPullback (AddEquiv.neg ℤ)
      (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1)), _⟩ = _
    congr 1
    refine Subtype.ext ?_
    change latticeTorus.monomialPullback (AddEquiv.neg ℤ)
      (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1)) =
        algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single (-1) 1)
    rw [latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single]
    rfl
  have hmul : ∀ v w : ℤ,
      (gm.character (v + w)).1 = (gm.character v).1 * (gm.character w).1 := fun v w => by
    change algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (AddMonoidAlgebra.single (v + w) 1) = algebraMap (AddMonoidAlgebra ℚ ℤ)
        (torusScheme ℚ ℤ).functionField (AddMonoidAlgebra.single v 1) *
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single w 1)
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  have h0 : l.toFun (gm.character (0 : ℤ)) = 1 := by
    have := l.map_mul' _ _ _ (hmul 0 0)
    rw [add_zero] at this
    exact mul_eq_left.mp this.symm
  have h1 := l.map_mul' _ _ _ (hmul 1 (-1))
  rw [add_neg_cancel, h0] at h1
  rw [hinv, eq_neg_iff_add_eq_zero, add_comm]
  exact (congrArg MaxPlusTropical.untrop h1).symm

/-- The constant `r` on the rank-zero torus. -/
def const (r : ℚ) : (torusScheme ℚ PUnit).functionField :=
  algebraMap (AddMonoidAlgebra ℚ PUnit) _ (AddMonoidAlgebra.single 0 r)

theorem coeff_single_nonneg {r : ℚ} (hr : 0 ≤ r) (v : PUnit) :
    0 ≤ (AddMonoidAlgebra.single (0 : PUnit) r).coeff v := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hr
  · exact le_rfl

theorem const_mem {r : ℚ} (hr : 0 < r) : const r ∈ rankZero.positiveFunctions :=
  ⟨AddMonoidAlgebra.single 0 r, 1, AddMonoidAlgebra.single_ne_zero.2 hr.ne', one_ne_zero,
    coeff_single_nonneg hr.le, fun v => by
      rw [AddMonoidAlgebra.one_def]; exact coeff_single_nonneg zero_le_one v,
    by rw [map_one, mul_one]; rfl⟩

theorem const_mul (r s : ℚ) : const (r * s) = const r * const s := by
  simp only [const, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero]

theorem const_add (r s : ℚ) : const (r + s) = const r + const s := by
  simp only [const, ← map_add, AddMonoidAlgebra.single_add]

theorem eq_single (a : AddMonoidAlgebra ℚ PUnit) : a = AddMonoidAlgebra.single 0 (a.coeff 0) :=
  congrArg AddMonoidAlgebra.ofCoeff (Finsupp.unique_single a.coeff)

variable {A : Type} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]

theorem point_congr (l : rankZero.Point (MaxPlusTropical A)) {f g : rankZero.positiveFunctions}
    (h : (f : (torusScheme ℚ PUnit).functionField) = g) : l.toFun f = l.toFun g :=
  congrArg _ (Subtype.ext h)

theorem rankZero_point_const (l : rankZero.Point (MaxPlusTropical A)) {r : ℚ} (hr : 0 < r) :
    l.toFun ⟨const r, const_mem hr⟩ = 1 := by
  have h1 : l.toFun ⟨const 1, const_mem one_pos⟩ = 1 := by
    have := l.map_mul' ⟨const 1, const_mem one_pos⟩ ⟨const 1, const_mem one_pos⟩
      ⟨const 1, const_mem one_pos⟩
      (by change const 1 = const 1 * const 1; rw [← const_mul, one_mul])
    exact mul_eq_left.mp this.symm
  have hn : ∀ n : ℕ, l.toFun ⟨const (n + 1), const_mem (by positivity)⟩ = 1 := by
    intro n
    induction n with
    | zero => exact (point_congr l (congrArg const (by norm_num))).trans h1
    | succ n ih =>
      refine (l.map_add' ⟨const (n + 1), const_mem (by positivity)⟩
        ⟨const 1, const_mem one_pos⟩ _ ?_).trans ?_
      · change const _ = const _ + const _
        rw [← const_add]; congr 1; push_cast; ring
      · rw [ih, h1, Tropical.add_self]
  have hpos : ∀ (n : ℕ) (hn0 : 0 < n),
      l.toFun ⟨const n, const_mem (by exact_mod_cast hn0)⟩ = 1 := by
    intro n hn0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn0
    exact (point_congr l (congrArg const (by push_cast; ring))).trans (hn m)
  have hnum0 : 0 < r.num := Rat.num_pos.mpr hr
  have key := l.map_mul' ⟨const r, const_mem hr⟩ ⟨const r.den, const_mem (by positivity)⟩
    ⟨const r.num.toNat, const_mem (by exact_mod_cast (show 0 < r.num.toNat by omega))⟩ (by
      change const _ = const _ * const _
      rw [← const_mul, Rat.mul_den_eq_num]; congr 1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum0.le])
  rw [hpos _ (by omega), hpos _ r.den_pos, mul_one] at key
  exact key.symm

theorem rankZero_point_eq (l : rankZero.Point (MaxPlusTropical A))
    (f : rankZero.positiveFunctions) : l.toFun f = 1 := by
  obtain ⟨x, hx⟩ := f
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := id hx
  have pos : ∀ c : AddMonoidAlgebra ℚ PUnit, c ≠ 0 → (∀ v, 0 ≤ c.coeff v) → 0 < c.coeff 0 :=
    fun c hc hc' => lt_of_le_of_ne (hc' 0) fun e => hc (by
      rw [eq_single c, ← e]; exact AddMonoidAlgebra.single_eq_zero.2 rfl)
  have e : const (a.coeff 0) = x * const (b.coeff 0) := by
    rw [eq_single a, eq_single b] at h; exact h.symm
  have key := l.map_mul' ⟨x, hx⟩ ⟨const _, const_mem (pos b hb hb')⟩
    ⟨const _, const_mem (pos a ha ha')⟩ e
  rw [rankZero_point_const l (pos a ha ha'), rankZero_point_const l (pos b hb hb'), mul_one] at key
  exact key.symm

/-- `Unit` is the trivial semifield. -/
instance : CoefficientSemifield Unit :=
  { (inferInstance : CommGroup Unit), (inferInstance : AddCommSemigroup Unit) with
    add_mul := fun _ _ _ => rfl }

/-- `ℤ^t` as an abelian group under `⊗` is `ℤ`. -/
def maxPlusIntEquiv : Additive (MaxPlusTropical ℤ) ≃+ ℤ where
  toFun x := MaxPlusTropical.untrop (Additive.toMul x)
  invFun n := Additive.ofMul (MaxPlusTropical.trop n)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The positive space with one chart `H` and no non-identity transitions. -/
instance : IsConnected (Discrete PUnit.{1}) :=
  IsConnected.of_induct (j₀ := ⟨⟨⟩⟩) fun _ h0 _ j => by obtain ⟨⟨⟩⟩ := j; exact h0

theorem projectivizedTropicalization_id {H : PositiveTorus.Birational} {B : Type} [Field B]
    [LinearOrder B] [IsStrictOrderedRing B] (p : PositiveTorus.projectivizedTropicalPoints H B) :
    PositiveBirationalIso.projectivizedTropicalization (𝟙 H) B p = p :=
  Quotient.inductionOn p fun _ => rfl

theorem projectivizedTropicalization_comp {H₁ H₂ H₃ : PositiveTorus.Birational} (ψ : H₁ ⟶ H₂)
    (φ : H₂ ⟶ H₃) {B : Type} [Field B] [LinearOrder B] [IsStrictOrderedRing B]
    (p : PositiveTorus.projectivizedTropicalPoints H₁ B) :
    PositiveBirationalIso.projectivizedTropicalization (ψ ≫ φ) B p =
      PositiveBirationalIso.projectivizedTropicalization φ B
        (PositiveBirationalIso.projectivizedTropicalization ψ B p) :=
  Quotient.inductionOn p fun _ => rfl

/-- `x = ε` over `ℝ^t` and its inverse `x = ε⁻¹`. -/
abbrev εR : gm.Point (MaxPlusTropical ℝ) := castPoint ℝ epsilonPoint

theorem εR_ne : εR.toFun ≠ fun _ => 1 := fun h => by
  have := congrArg MaxPlusTropical.untrop (congrFun h (gm.character 1))
  rw [castPoint_value] at this
  change (-1 : ℝ) = 0 at this
  norm_num at this

theorem εR_inv_ne : (PositiveTorus.Point.map gmInversion εR).toFun ≠ fun _ => 1 := fun h => by
  have := congrArg MaxPlusTropical.untrop (congrFun h (gm.character 1))
  rw [gmInversion_value, castPoint_value] at this
  change -(-1 : ℝ) = 0 at this
  norm_num at this

/-- The two ends `±∞` of `𝔾_m(ℝ_{>0}) = ℝ`: the classes of `x = ε` and `x = ε⁻¹` in `PH(ℝ^t)`. -/
theorem mk_εR_ne : (Quotient.mk _ ⟨εR, εR_ne⟩ : gm.projectivizedTropicalPoints ℝ) ≠
    Quotient.mk _ ⟨PositiveTorus.Point.map gmInversion εR, εR_inv_ne⟩ := by
  intro h
  obtain ⟨c, hc⟩ := Quotient.exact h
  have := congrArg (fun l : gm.Point (MaxPlusTropical ℝ) =>
    MaxPlusTropical.untrop (l.toFun (gm.character 1))) hc
  change (c : ℝ) * MaxPlusTropical.untrop
    ((PositiveTorus.Point.map gmInversion εR).toFun (gm.character 1)) = _ at this
  rw [gmInversion_value, castPoint_value, neg_neg, mul_one] at this
  linarith [c.2]

/-- One chart `𝔾_m`. -/
abbrev gmSpace : PositiveSpace.{0} := PositiveSpace.tautological (Discrete PUnit.{1}) gm

theorem gmSpace_isThin : Quiver.IsThin gmSpace.G := fun (a b : Discrete PUnit.{1}) =>
  Discrete.instSubsingletonDiscreteHom a b

/-- The constant family at `x ∈ PH(ℝ^t)`. -/
def constFamily (x : gm.projectivizedTropicalPoints ℝ) : gmSpace.thurstonBoundary ⟨⟨⟩⟩ :=
  ⟨fun _ _ => x, fun _ _ => projectivizedTropicalization_id x⟩

/-- `𝔾_m²`, with coordinates `x = X^{e₀}` and `y = X^{e₁}`. -/
abbrev T2 : PositiveTorus := PositiveTorus.standard 2

/-- The coordinate `x` of `𝔾_m²`. -/
abbrev xCoord : (torusScheme ℚ T2.Λ).functionField := (T2.character (Finsupp.single 0 1)).1

/-- The coordinate `y` of `𝔾_m²`. -/
abbrev yCoord : (torusScheme ℚ T2.Λ).functionField := (T2.character (Finsupp.single 1 1)).1

/-- A Laurent polynomial with non-negative coefficients summing to `0` is `0`. -/
theorem eq_zero_of_nonneg_of_lift_eq_zero {Λ : Type} [AddCommGroup Λ]
    (c : AddMonoidAlgebra ℚ Λ) (hc : ∀ v, 0 ≤ c.coeff v)
    (h0 : AddMonoidAlgebra.lift ℚ ℚ Λ 1 c = 0) : c = 0 := by
  rw [AddMonoidAlgebra.lift_apply] at h0
  simp only [MonoidHom.one_apply, smul_eq_mul, mul_one] at h0
  rw [Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hc v)] at h0
  rw [← AddMonoidAlgebra.coeff_eq_zero]
  ext v
  by_cases hv : v ∈ c.coeff.support
  · exact h0 v hv
  · simpa using hv

/-- In `ℤ^t`, `3 ⊕ 5 = 5` and `3 ⊗ 5 = 8`.
Catalogue: qt-def-tropical-semifield-max-plus. -/
theorem maxPlus_test :
    MaxPlusTropical.untrop (MaxPlusTropical.trop (3 : ℤ) + MaxPlusTropical.trop 5) = 5 ∧
      MaxPlusTropical.untrop (MaxPlusTropical.trop (3 : ℤ) * MaxPlusTropical.trop 5) = 8 := by
  decide

/-- The semifield laws of `A^t`, for a linearly ordered abelian group `A` such as `ℤ`, `ℚ` or
`ℝ`: `⊕` is commutative and associative, `(A^t, ⊗)` is an abelian group with the unit `0` and
the inverse `-a` of `a`, and `⊗` distributes over `⊕`. -/
theorem maxPlus_semifield_laws {A : Type} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    (x y z : MaxPlusTropical A) :
    x + y = y + x ∧ x + y + z = x + (y + z) ∧ x * y = y * x ∧ x * y * z = x * (y * z) ∧
      MaxPlusTropical.trop 0 * x = x ∧
      MaxPlusTropical.trop (-MaxPlusTropical.untrop x) * x = MaxPlusTropical.trop 0 ∧
      (x + y) * z = x * z + y * z :=
  ⟨add_comm x y, add_assoc x y z, mul_comm x y, mul_assoc x y z, one_mul x, inv_mul_cancel x,
    add_mul x y z⟩

/-- The laws in the coordinates of `ℤ^t`, `ℚ^t` or `ℝ^t`: the sum of `a` and `b` is `max a b`,
their product is `a + b`, and `(a ⊕ b) ⊗ c = (a ⊗ c) ⊕ (b ⊗ c)` reads
`max a b + c = max (a + c) (b + c)`. -/
theorem untrop_trop_add_mul {A : Type} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    (a b c : A) :
    MaxPlusTropical.untrop (MaxPlusTropical.trop a + MaxPlusTropical.trop b) = max a b ∧
      MaxPlusTropical.untrop (MaxPlusTropical.trop a * MaxPlusTropical.trop b) = a + b ∧
      MaxPlusTropical.untrop ((MaxPlusTropical.trop a + MaxPlusTropical.trop b) *
        MaxPlusTropical.trop c) = max (a + c) (b + c) := by
  refine ⟨?_, rfl, ?_⟩
  · rw [untrop_add']
    rfl
  · rw [add_mul, untrop_add']
    rfl

/-- `a ⊕ a = a` in `A^t`.
Catalogue: qt-def-tropical-semifield-max-plus. -/
theorem maxPlus_add_self {B : Type} [LinearOrder B] (a : MaxPlusTropical B) : a + a = a :=
  Tropical.add_self a

/-- `ℤ^t` has no injective additive map into a field.
Catalogue: qt-def-tropical-semifield-max-plus. -/
theorem maxPlus_not_embeds (K : Type) [Field K] :
    ¬ ∃ f : MaxPlusTropical ℤ → K, Function.Injective f ∧ ∀ a b, f (a + b) = f a + f b := by
  rintro ⟨f, hf, hadd⟩
  have h0 : ∀ a, f a = 0 := fun a => by
    have := hadd a a
    rw [Tropical.add_self] at this
    linear_combination -this
  have := congrArg MaxPlusTropical.untrop
    (hf ((h0 (MaxPlusTropical.trop 0)).trans (h0 (MaxPlusTropical.trop 1)).symm))
  exact absurd this (by decide)

/-- Agreement: `ℝ((ε))_{ℝ_{>0}}` is the library's `ℝ_{>0}((ε))`.
Catalogue: qt-con-semifield-of-laurent-series-with-leading-coefficient-in-a-gi. -/
theorem withLeadingCoeffIn_Ioi :
    HahnSeries.withLeadingCoeffIn (Set.Ioi (0 : ℝ)) = HahnSeries.positiveLaurentSeries := by
  ext f
  exact ⟨fun h => h.2, fun h => ⟨HahnSeries.leadingCoeff_ne_zero.1 (ne_of_gt h), h⟩⟩

/-- `ε ∈ ℚ((ε))_{>0}` (leading coefficient `1`, constant term `0`).
Catalogue: qt-con-semifield-of-laurent-series-with-leading-coefficient-in-a-gi. -/
theorem single_one_mem :
    HahnSeries.single (1 : ℤ) (1 : ℚ) ∈ HahnSeries.withLeadingCoeffIn (Set.Ioi (0 : ℚ)) :=
  ⟨HahnSeries.single_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0), by
    rw [HahnSeries.leadingCoeff_of_single]; exact Set.mem_Ioi.2 zero_lt_one⟩

/-- Non-instance: `−1 ∉ ℚ((ε))_{>0}`; degenerate: `0 ∉ K((ε))_K`.
Catalogue: qt-con-semifield-of-laurent-series-with-leading-coefficient-in-a-gi. -/
theorem neg_one_not_mem_zero_not_mem :
    HahnSeries.single (0 : ℤ) (-1 : ℚ) ∉ HahnSeries.withLeadingCoeffIn (Set.Ioi (0 : ℚ)) ∧
      (0 : HahnSeries ℤ ℚ) ∉ HahnSeries.withLeadingCoeffIn Set.univ := by
  refine ⟨fun h => ?_, fun h => h.1 rfl⟩
  have := h.2
  rw [HahnSeries.leadingCoeff_of_single] at this
  norm_num at this

/-- `H(ℤ^t) = X_*(H)`.
Catalogue: qt-con-p-points-h-p-x-h-p-of-a-split-torus. -/
theorem cocharacterPoints_maxPlusInt (H : PositiveTorus) :
    Nonempty (H.cocharacterPoints (MaxPlusTropical ℤ) ≃+ Module.Dual ℤ H.Λ) :=
  ⟨(TensorProduct.congr (LinearEquiv.refl ℤ _) maxPlusIntEquiv.toIntLinearEquiv ≪≫ₗ
    TensorProduct.rid ℤ _).toAddEquiv⟩

/-- Degenerate: over the trivial semifield `H(P)` is a point.
Catalogue: qt-con-p-points-h-p-x-h-p-of-a-split-torus. -/
theorem subsingleton_cocharacterPoints_unit (H : PositiveTorus) :
    Subsingleton (H.cocharacterPoints Unit) := by
  have h : ∀ z : H.cocharacterPoints Unit, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m q => rw [show q = 0 from rfl, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- Degenerate: the rank-zero torus has one `P`-point.
Catalogue: qt-con-p-points-h-p-x-h-p-of-a-split-torus. -/
theorem subsingleton_cocharacterPoints_rankZero (P : Type) [CoefficientSemifield P] :
    Subsingleton (rankZero.cocharacterPoints P) := by
  have h : ∀ z : rankZero.cocharacterPoints P, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m q =>
      rw [show m = 0 from LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero]; rfl,
        TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- `𝔾_m(P) = P`.
Catalogue: qt-con-p-points-h-p-x-h-p-of-a-split-torus. -/
theorem cocharacterPoints_gm (P : Type) [CoefficientSemifield P] :
    Nonempty (gm.cocharacterPoints P ≃+ Additive P) :=
  ⟨(TensorProduct.congr (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ) (LinearEquiv.refl ℤ _) ≪≫ₗ
    TensorProduct.lid ℤ _).toAddEquiv⟩

/-- Functoriality: `id_* = id`.
Catalogue: qt-con-p-points-h-p-x-h-p-of-a-split-torus. -/
theorem cocharacterPointsMap_id (H : PositiveTorus) (P : Type) [CoefficientSemifield P] :
    PositiveTorus.cocharacterPointsMap (AddMonoidHom.id H.Λ) P = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Functoriality: `(φ ∘ χ)_* = φ_* ∘ χ_*` (on characters `(φ ∘ χ)^* = χ^* ∘ φ^*`).
Catalogue: qt-con-p-points-h-p-x-h-p-of-a-split-torus. -/
theorem cocharacterPointsMap_comp {H₁ H₂ H₃ : PositiveTorus} (f : H₂.Λ →+ H₁.Λ)
    (g : H₃.Λ →+ H₂.Λ) (P : Type) [CoefficientSemifield P] :
    PositiveTorus.cocharacterPointsMap (f.comp g) P =
      (PositiveTorus.cocharacterPointsMap g P).comp (PositiveTorus.cocharacterPointsMap f P) :=
  AddMonoidHom.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Value: the squaring `φ(t) = t²` of `𝔾_m` (`φ^* = 2 · id` on `X^*(𝔾_m) = ℤ`) acts on the point
`a ⊗ p` of `𝔾_m(P)` by `p ↦ p · p`: the argument of `φ_*` is the map on characters.
Catalogue: qt-con-p-points-h-p-x-h-p-of-a-split-torus. -/
theorem cocharacterPointsMap_sq_tmul (P : Type) [CoefficientSemifield P]
    (a : Module.Dual ℤ gm.Λ) (p : P) :
    PositiveTorus.cocharacterPointsMap (H₁ := gm) (H₂ := gm) ((2 : ℤ) • AddMonoidHom.id ℤ) P
      (a ⊗ₜ Additive.ofMul p) = a ⊗ₜ Additive.ofMul (p * p) := by
  have h : Module.Dual.transpose (R := ℤ) ((2 : ℤ) • AddMonoidHom.id ℤ).toIntLinearMap a =
      (2 : ℤ) • a :=
    LinearMap.ext fun x => by
      change a ((2 : ℤ) • x) = (2 : ℤ) • a x
      exact map_zsmul a 2 x
  change Module.Dual.transpose (R := ℤ) _ a ⊗ₜ Additive.ofMul p = _
  rw [h, TensorProduct.smul_tmul, two_smul]
  rfl

/-- Edge: the trivial homomorphism (`φ^* = 0`) sends every point to the unit `0` of `H₂(P)`.
Catalogue: qt-con-p-points-h-p-x-h-p-of-a-split-torus. -/
theorem cocharacterPointsMap_zero (H₁ H₂ : PositiveTorus) (P : Type) [CoefficientSemifield P] :
    PositiveTorus.cocharacterPointsMap (H₁ := H₁) (H₂ := H₂) 0 P = 0 :=
  AddMonoidHom.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q =>
      change Module.Dual.transpose (R := ℤ) (0 : H₂.Λ →+ H₁.Λ).toIntLinearMap a ⊗ₜ q = 0
      rw [show Module.Dual.transpose (R := ℤ) (0 : H₂.Λ →+ H₁.Λ).toIntLinearMap a = 0 from
        LinearMap.ext fun x => map_zero a, TensorProduct.zero_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, AddMonoidHom.zero_apply, add_zero]

/-- Agreement: on positive birational isomorphisms the functor is the library's `ψ_*`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem pointsFunctor_map_toPos {H₁ H₂ : PositiveTorus.Birational} (ψ : H₁ ⟶ H₂) (P : Type)
    [CoefficientSemifield P] (l : PositiveTorus.Point H₁ P) :
    (PositiveTorus.pointsFunctor P).map (PositiveTorus.Birational.toPos.map ψ) l =
      PositiveTorus.Point.map ψ l :=
  rfl

/-- `𝔾_m(ℤ^t)` has two distinct points, `{0}` and `x = ε`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem nontrivial_pointsFunctor_gm :
    Nontrivial ((PositiveTorus.pointsFunctor (MaxPlusTropical ℤ)).obj gm) :=
  ⟨⟨(epsilonPoint : gm.Point _), originPoint gm ℤ, fun h => by
    have := congrArg MaxPlusTropical.untrop
      (epsilonPoint_character_one.symm.trans (congrArg (fun l : gm.Point _ =>
        l.toFun (gm.character (1 : ℤ))) h))
    exact absurd this (by decide)⟩⟩

/-- Degenerate: the rank-zero torus has exactly the point `{0}` over `A^t`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem subsingleton_pointsFunctor_rankZero :
    Subsingleton ((PositiveTorus.pointsFunctor (MaxPlusTropical A)).obj rankZero) :=
  ⟨fun l l' => PositiveTorus.Point.ext (funext fun f =>
    (rankZero_point_eq l f).trans (rankZero_point_eq l' f).symm)⟩

/-- Test, negative half: `x − y` is not a positive function on `𝔾_m²` (it vanishes at
`x = y = 1`), so the inverse `x = x' − y'`, `y = y'` of `x' = x + y`, `y' = y` is not positive.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem xCoord_sub_yCoord_not_mem : xCoord - yCoord ∉ T2.positiveFunctions := by
  rintro ⟨a, b, ha, -, hca, -, h⟩
  have e : algebraMap (AddMonoidAlgebra ℚ T2.Λ) (torusScheme ℚ T2.Λ).functionField
      ((AddMonoidAlgebra.single (Finsupp.single 0 1) 1 -
        AddMonoidAlgebra.single (Finsupp.single 1 1) 1) * b) = algebraMap _ _ a := by
    rw [map_mul, map_sub]
    exact h
  have h' := IsFractionRing.injective _ _ e
  apply ha
  refine eq_zero_of_nonneg_of_lift_eq_zero a hca ?_
  rw [← h', map_mul, map_sub, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.one_apply, one_smul, sub_self, zero_mul]

/-- Test, negative half, in `Pos`: `x' = x + y`, `y' = y` is not an isomorphism of `Pos`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem not_exists_iso_add :
    ¬ ∃ ψ : T2 ≅ T2, (PositiveMap.pullback ψ.hom (T2.character (Finsupp.single 0 1))).1 =
      xCoord + yCoord ∧
      PositiveMap.pullback ψ.hom (T2.character (Finsupp.single 1 1)) =
        T2.character (Finsupp.single 1 1) := by
  rintro ⟨ψ, hx, hy⟩
  have hinv : ∀ f, PositiveMap.pullback ψ.inv (PositiveMap.pullback ψ.hom f) = f :=
    fun f => congrFun (congrArg PositiveMap.pullback ψ.inv_hom_id) f
  have hadd := PositiveMap.map_add' ψ.inv (T2.character (Finsupp.single 0 1))
    (T2.character (Finsupp.single 1 1)) (PositiveMap.pullback ψ.hom
      (T2.character (Finsupp.single 0 1))) hx
  rw [hinv, ← hy, hinv] at hadd
  have e : (PositiveMap.pullback ψ.inv (T2.character (Finsupp.single 0 1))).1 =
      xCoord - yCoord := eq_sub_of_add_eq hadd.symm
  apply xCoord_sub_yCoord_not_mem
  rw [← e]
  exact (PositiveMap.pullback ψ.inv (T2.character (Finsupp.single 0 1))).2

/-- Test, negative half, for birational isomorphisms: none has `ψ^* x = x + y`, `ψ^* y = y`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem not_exists_positiveBirationalIso_add :
    ¬ ∃ ψ : PositiveBirationalIso T2 T2, ψ.pullback xCoord = xCoord + yCoord ∧
      ψ.pullback yCoord = yCoord := by
  rintro ⟨ψ, hx, hy⟩
  apply xCoord_sub_yCoord_not_mem
  have e : ψ.pullback.symm xCoord = xCoord - yCoord := by
    rw [RingEquiv.symm_apply_eq, map_sub, hx, hy, add_sub_cancel_right]
  rw [← e]
  exact ψ.mapsTo_pullback_symm (T2.character (Finsupp.single 0 1)).2

/-- `[l] = [c · l]` in `PH(A^t)`.
Catalogue: qt-def-projectivization-ph-a-t-of-the-tropical-points-of-a-torus-an. -/
theorem mk_smul_eq (H : PositiveTorus) {B : Type} [Field B] [LinearOrder B] [IsStrictOrderedRing B]
    (l : H.Point (MaxPlusTropical B)) (hl : l.toFun ≠ fun _ => 1) (c : {c : B // 0 < c})
    (hc : (c • l).toFun ≠ fun _ => 1) :
    (Quotient.mk _ ⟨l, hl⟩ : H.projectivizedTropicalPoints B) = Quotient.mk _ ⟨c • l, hc⟩ :=
  Quotient.sound ⟨c⁻¹, inv_smul_smul c l⟩

/-- The scaling acts on coordinates: `2 · (x = ε)` has coordinate `−2` on `x`.
Catalogue: qt-def-projectivization-ph-a-t-of-the-tropical-points-of-a-torus-an. -/
theorem smul_value :
    MaxPlusTropical.untrop (((⟨2, two_pos⟩ : {c : ℚ // 0 < c}) • castPoint ℚ epsilonPoint).toFun
      (gm.character 1)) = -2 := by
  change (2 : ℚ) * MaxPlusTropical.untrop ((castPoint ℚ epsilonPoint).toFun (gm.character 1)) = -2
  rw [castPoint_value]; norm_num

/-- Degenerate: `PH(A^t)` of the rank-zero torus is empty (`H(A^t) = {0}`).
Catalogue: qt-def-projectivization-ph-a-t-of-the-tropical-points-of-a-torus-an. -/
theorem isEmpty_rankZero (B : Type) [Field B] [LinearOrder B] [IsStrictOrderedRing B] :
    IsEmpty (rankZero.projectivizedTropicalPoints B) :=
  ⟨fun p => Quotient.inductionOn (motive := fun _ => False) p fun l =>
    l.2 (funext (rankZero_point_eq l.1))⟩

/-- `ψ_*` is the identity for `ψ = 𝟙` (`PH(𝔾_m)(ℝ^t) = {±∞}` is moved by the inversion).
Catalogue: qt-def-projectivization-ph-a-t-of-the-tropical-points-of-a-torus-an. -/
theorem projectivizedTropicalization_id_gm (p : gm.projectivizedTropicalPoints ℝ) :
    PositiveBirationalIso.projectivizedTropicalization
      (𝟙 (show PositiveTorus.Birational from gm)) ℝ p = p :=
  Quotient.inductionOn p fun _ => rfl

/-- A point of `PX(A^t)` is determined by its value in the base chart.
Catalogue: qt-def-projectivized-a-tropicalization-px-a-t-of-a-positive-space. -/
theorem eval_base_injective (X : PositiveSpace.{0}) (α₀ : X.G) (B : Type) [Field B]
    [LinearOrder B] [IsStrictOrderedRing B] :
    Function.Injective fun p : X.projectivizedTropicalPoints α₀ B => p.1 α₀ (𝟙 α₀) := by
  intro p q hpq
  apply Subtype.ext
  funext α f
  have hp := p.2 f (𝟙 α₀)
  have hq := q.2 f (𝟙 α₀)
  rw [Category.comp_id] at hp hq
  have inj : ∀ x, PositiveBirationalIso.projectivizedTropicalization (X.ψ.map (Groupoid.inv f)) B
      (PositiveBirationalIso.projectivizedTropicalization (X.ψ.map f) B x) = x := fun x => by
    rw [← projectivizedTropicalization_comp, ← CategoryTheory.Functor.map_comp, Groupoid.comp_inv,
      CategoryTheory.Functor.map_id, projectivizedTropicalization_id]
  rw [← inj (p.1 α f), hp.trans (hpq.trans hq.symm), inj]

/-- Degenerate: a positive space of rank zero has empty `PX(A^t)`.
Catalogue: qt-def-projectivized-a-tropicalization-px-a-t-of-a-positive-space. -/
theorem isEmpty_px_rankZero (G : Type) [Groupoid.{0} G] [IsConnected G] (α₀ : G) (B : Type)
    [Field B] [LinearOrder B] [IsStrictOrderedRing B] :
    IsEmpty ((PositiveSpace.tautological G rankZero).projectivizedTropicalPoints α₀ B) :=
  ⟨fun p => (isEmpty_rankZero B).false (p.1 α₀ (𝟙 α₀))⟩

/-- Degenerate: `X(ℝ_{>0})` a point has empty boundary.
Catalogue: qt-def-thurston-boundary. -/
theorem isEmpty_thurstonBoundary_rankZero (G : Type) [Groupoid.{0} G] [IsConnected G] (α₀ : G) :
    IsEmpty ((PositiveSpace.tautological G rankZero).thurstonBoundary α₀) :=
  ⟨fun p => (isEmpty_rankZero ℝ).false (p.1 α₀ (𝟙 α₀))⟩

/-- `𝔾_m(ℝ_{>0}) ≅ ℝ` has (at least) two boundary points, `±∞`.
Catalogue: qt-def-thurston-boundary. -/
theorem nontrivial_thurstonBoundary_gm : Nontrivial (gmSpace.thurstonBoundary ⟨⟨⟩⟩) :=
  ⟨⟨constFamily (Quotient.mk _ ⟨εR, εR_ne⟩),
    constFamily (Quotient.mk _ ⟨PositiveTorus.Point.map gmInversion εR, εR_inv_ne⟩),
    fun h => mk_εR_ne (congrArg (fun p : gmSpace.thurstonBoundary ⟨⟨⟩⟩ => p.1 ⟨⟨⟩⟩ (𝟙 _)) h)⟩⟩

/-- Non-example: no generalised positive space is indexed by a two-element antichain.
Catalogue: qt-def-generalised-positive-space. -/
theorem not_exists_twoElementAntichain :
    ¬ ∃ (G : GeneralizedPositiveSpace.{0}) (i j : G.ι), i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
      ∀ a b : G.ι, a ≤ b → a = b := by
  rintro ⟨G, i, j, hij, -, hdisc⟩
  obtain ⟨k, hik, hjk⟩ : ∃ k, i ≤ k ∧ j ≤ k := directed_of (· ≤ ·) i j
  exact hij ((hdisc _ _ hik).trans (hdisc _ _ hjk).symm)

/-- Every positive space with simply connected coordinate groupoid is a generalised positive
space (the constant system).
Catalogue: qt-def-generalised-positive-space. -/
theorem exists_of_positiveSpace (X : PositiveSpace.{0}) (hX : Quiver.IsThin X.G) :
    ∃ G : GeneralizedPositiveSpace.{0}, ∃ i, G.space i = X :=
  ⟨{ ι := ℕ, nonempty := ⟨0⟩, space := fun _ => X, isThin := fun _ => hX
     restrictionFunctor := fun _ => 𝟭 _, restriction := fun _ => (Functor.leftUnitor _).inv
     restrictionFunctor_refl := fun _ => rfl, restrictionFunctor_trans := fun _ _ => rfl
     restriction_refl := fun _ _ => by simp, restriction_trans := fun _ _ _ => by simp },
    0, rfl⟩

/-- The constant system at a positive space `X` (`G_X` simply connected), indexed by `ℕ`, with
identity transitions. -/
abbrev constSystem (X : PositiveSpace.{0}) (hX : Quiver.IsThin X.G) :
    GeneralizedPositiveSpace.{0} :=
  { ι := ℕ, nonempty := ⟨0⟩, space := fun _ => X, isThin := fun _ => hX
    restrictionFunctor := fun _ => 𝟭 _, restriction := fun _ => (Functor.leftUnitor _).inv
    restrictionFunctor_refl := fun _ => rfl, restrictionFunctor_trans := fun _ _ => rfl
    restriction_refl := fun _ _ => by simp, restriction_trans := fun _ _ _ => by simp }

/-- The points of the constant system are determined at index `0` (every `m_{0i}` is the identity).
Catalogue: qt-def-generalised-positive-space. -/
theorem constSystem_points_eval_injective (X : PositiveSpace.{0}) (hX : Quiver.IsThin X.G)
    (P : Type) [CoefficientSemifield P] :
    Function.Injective fun x : (constSystem X hX).points P => x.1 0 := by
  intro x y hxy
  apply Subtype.ext
  funext i α
  have hx : x.1 i α = x.1 0 α := PositiveTorus.Point.ext (funext (x.2.2 (Nat.zero_le i) α))
  have hy : y.1 i α = y.1 0 α := PositiveTorus.Point.ext (funext (y.2.2 (Nat.zero_le i) α))
  rw [hx, hy]
  exact congrFun hxy α

/-- The constant system at `𝔾_m` has two distinct `ℤ^t`-points, `{0}` and `x = ε`.
Catalogue: qt-def-generalised-positive-space. -/
theorem nontrivial_points_constSystem_gm :
    Nontrivial ((constSystem gmSpace gmSpace_isThin).points (MaxPlusTropical ℤ)) :=
  ⟨⟨⟨fun _ _ => epsilonPoint, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨fun _ _ => originPoint gm ℤ, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun h => by
      have := congrArg MaxPlusTropical.untrop (epsilonPoint_character_one.symm.trans
        (congrArg (fun x : (constSystem gmSpace gmSpace_isThin).points (MaxPlusTropical ℤ) =>
          (x.1 0 ⟨⟨⟩⟩).toFun (gm.character (1 : ℤ))) h))
      exact absurd this (by decide)⟩⟩

variable {Y : Scheme.{0}} [IrreducibleSpace Y] {n : ℕ}

/-- A dominating atlas contains every chart of the dominated one, as a birational map.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem chart_mem_range_of_le {A₁ A₂ : PositiveAtlas Y n} (h : A₁ ≤ A₂) (α : A₁.Index) :
    (A₁.chart α).toRationalMap ∈ Set.range fun β => (A₂.chart β).toRationalMap := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i α, hi α⟩

/-- The charts of an atlas belong to its maximal atlas.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem chart_mem_maximalCharts (A₁ : PositiveAtlas Y n) (α : A₁.Index) :
    (A₁.chart α).toRationalMap ∈ A₁.maximalCharts :=
  ⟨A₁, le_rfl, α, rfl⟩

/-- Two atlases with the same charts as birational maps dominate each other, whatever opens the
representing partial isomorphisms are defined on.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem le_of_toRationalMap_eq {A₁ A₂ : PositiveAtlas Y n} (e : A₁.Index ≃ A₂.Index)
    (h : ∀ α, (A₂.chart (e α)).toRationalMap = (A₁.chart α).toRationalMap) : A₁ ≤ A₂ :=
  ⟨e.toEmbedding, h⟩

/-- Antisymmetry up to re-indexing: atlases dominating each other have index sets in bijection
commuting with the charts' rational maps (Schröder–Bernstein on each fibre over a rational map).
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem exists_equiv_of_le_of_le {A₁ A₂ : PositiveAtlas Y n} (h₁ : A₁ ≤ A₂) (h₂ : A₂ ≤ A₁) :
    ∃ e : A₁.Index ≃ A₂.Index,
      ∀ α, (A₂.chart (e α)).toRationalMap = (A₁.chart α).toRationalMap := by
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  have key : ∀ ψ : standardTorus n ⤏ Y, Nonempty ({α // (A₁.chart α).toRationalMap = ψ} ≃
      {β // (A₂.chart β).toRationalMap = ψ}) := fun ψ =>
    Function.Embedding.antisymm
      ⟨fun α => ⟨i α, (hi α).trans α.2⟩, fun _ _ h => Subtype.ext (i.injective (congrArg (·.1) h))⟩
      ⟨fun β => ⟨j β, (hj β).trans β.2⟩, fun _ _ h => Subtype.ext (j.injective (congrArg (·.1) h))⟩
  refine ⟨(Equiv.sigmaFiberEquiv fun α => (A₁.chart α).toRationalMap).symm.trans
    ((Equiv.sigmaCongrRight fun ψ => (key ψ).some).trans
      (Equiv.sigmaFiberEquiv fun β => (A₂.chart β).toRationalMap)), fun α => ?_⟩
  exact ((key _).some ⟨α, rfl⟩).2

/-- Passing to a dominating atlas does not enlarge the maximal atlas.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem maximalCharts_antitone {A₁ A₂ : PositiveAtlas Y n} (h : A₁ ≤ A₂) :
    A₂.maximalCharts ⊆ A₁.maximalCharts :=
  fun _ ⟨B, hB, hψ⟩ => ⟨B, h.trans hB, hψ⟩

/-- Passing to a dominating atlas does not enlarge `X^reg`.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem regularPart_antitone {A₁ A₂ : PositiveAtlas Y n} (h : A₁ ≤ A₂) :
    A₂.regularPart ⊆ A₁.regularPart :=
  Set.biUnion_subset_biUnion_left (maximalCharts_antitone h)

/-- For a regular atlas every chart image lies in `X^reg`.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem range_subset_regularPart (A₁ : PositiveAtlas Y n) (hA : A₁.IsRegular) (α : A₁.Index) :
    ∃ φ : standardTorus n ⟶ Y, IsOpenImmersion φ ∧ Set.range φ ⊆ A₁.regularPart := by
  obtain ⟨φ, hφ, e⟩ := hA α
  refine ⟨φ, hφ, fun y hy => Set.mem_biUnion (chart_mem_maximalCharts A₁ α)
    (Set.mem_iUnion.2 ⟨⟨φ.toPartialMap, ?_, e⟩, ?_⟩)⟩
  · show IsOpenImmersion ((standardTorus n).topIso.hom ≫ φ)
    infer_instance
  · obtain ⟨x, rfl⟩ := hy
    refine ⟨(standardTorus n).topIso.inv x, ?_⟩
    show ((standardTorus n).topIso.hom ≫ φ) ((standardTorus n).topIso.inv x) = φ x
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]

/-- Non-example: an atlas dominating `A₁` has at least as many charts.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem mk_index_le_of_le {A₁ A₂ : PositiveAtlas Y n} (h : A₁ ≤ A₂) :
    Cardinal.mk A₁.Index ≤ Cardinal.mk A₂.Index :=
  let ⟨i, _⟩ := h
  Cardinal.mk_le_of_injective i.injective

/-- The maximal atlas consists of birational charts: a rational map `𝔾_mⁿ ⇢ X` that is not the
rational map of a birational chart (a constant map, say) is not in it.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem maximalCharts_subset_range (A₁ : PositiveAtlas Y n) :
    A₁.maximalCharts ⊆ Set.range fun χ : (standardTorus n).PartialIso Y => χ.toRationalMap :=
  fun _ ⟨_, _, α, h⟩ => ⟨_, h⟩

namespace TorusTower

section Lattice

variable {Λ₁ Λ₂ Λ₃ : Type} [AddCommGroup Λ₁] [AddCommGroup Λ₂] [AddCommGroup Λ₃]
  [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂] [Module.Free ℤ Λ₃]

omit [Module.Free ℤ Λ₁] in
/-- For an injective lattice map `φ : Λ₁ → Λ₂`, `ℚ[Λ₁] → ℚ[Λ₂]` keeps non-zero-divisors. -/
theorem le_comap_nonZeroDivisors' {φ : Λ₁ →+ Λ₂} (hφ : Function.Injective φ) :
    nonZeroDivisors (AddMonoidAlgebra ℚ Λ₁) ≤
      (nonZeroDivisors (AddMonoidAlgebra ℚ Λ₂)).comap (AddMonoidAlgebra.mapDomainRingHom ℚ φ) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (AddMonoidAlgebra.mapDomain_injective hφ)

/-- The pullback `ℚ(Λ₁) → ℚ(Λ₂)`, `X^v ↦ X^{φ v}`, along the torus map `X_{Λ₂} → X_{Λ₁}` dual to an
injective lattice map `φ : Λ₁ → Λ₂`. -/
def towerPullback (φ : Λ₁ →+ Λ₂) (hφ : Function.Injective φ) :
    (torusScheme ℚ Λ₁).functionField →+* (torusScheme ℚ Λ₂).functionField :=
  IsLocalization.map _ (AddMonoidAlgebra.mapDomainRingHom ℚ φ) (le_comap_nonZeroDivisors' hφ)

theorem towerPullback_algebraMap (φ : Λ₁ →+ Λ₂) (hφ : Function.Injective φ)
    (a : AddMonoidAlgebra ℚ Λ₁) :
    towerPullback φ hφ (algebraMap _ _ a) =
      algebraMap _ _ (AddMonoidAlgebra.mapDomainRingHom ℚ φ a) :=
  IsLocalization.map_eq _ _

theorem towerPullback_congr {φ ψ : Λ₁ →+ Λ₂} (e : φ = ψ) (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) (x : (torusScheme ℚ Λ₁).functionField) :
    towerPullback φ hφ x = towerPullback ψ hψ x := by
  subst e
  rfl

theorem towerPullback_id (x : (torusScheme ℚ Λ₁).functionField) :
    towerPullback (AddMonoidHom.id Λ₁) Function.injective_id x = x :=
  RingHom.congr_fun (IsLocalization.map_unique _ (RingHom.id _) fun a => by simp) x

theorem towerPullback_comp (φ : Λ₁ →+ Λ₂) (hφ : Function.Injective φ) (χ : Λ₂ →+ Λ₃)
    (hχ : Function.Injective χ) (x : (torusScheme ℚ Λ₁).functionField) :
    towerPullback χ hχ (towerPullback φ hφ x) = towerPullback (χ.comp φ) (hχ.comp hφ) x := by
  unfold towerPullback
  rw [IsLocalization.map_map]
  have key : ∀ (g : AddMonoidAlgebra ℚ Λ₁ →+* AddMonoidAlgebra ℚ Λ₃)
      (hg : nonZeroDivisors _ ≤ (nonZeroDivisors _).comap g),
      g = AddMonoidAlgebra.mapDomainRingHom ℚ (χ.comp φ) →
      IsLocalization.map (torusScheme ℚ Λ₃).functionField g hg x =
        IsLocalization.map (torusScheme ℚ Λ₃).functionField
          (AddMonoidAlgebra.mapDomainRingHom ℚ (χ.comp φ))
          (le_comap_nonZeroDivisors' (hχ.comp hφ)) x := by
    rintro g hg rfl
    rfl
  exact key _ _ (AddMonoidAlgebra.mapDomainRingHom_comp χ φ).symm

omit [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂] in
/-- `X^v ↦ X^{φ v}` keeps coefficients non-negative. -/
theorem coeff_mapDomain_nonneg' {φ : Λ₁ →+ Λ₂} (hφ : Function.Injective φ)
    (a : AddMonoidAlgebra ℚ Λ₁) (ha : ∀ v, 0 ≤ a.coeff v) (w : Λ₂) :
    0 ≤ (AddMonoidAlgebra.mapDomainRingHom ℚ φ a).coeff w := by
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  by_cases hw : w ∈ Set.range φ
  · obtain ⟨v, rfl⟩ := hw
    rw [Finsupp.mapDomain_apply hφ]
    exact ha v
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]

/-- `X^v ↦ X^{φ v}` is positive. -/
theorem mapsTo_towerPullback {φ : Λ₁ →+ Λ₂} (hφ : Function.Injective φ) :
    Set.MapsTo (towerPullback φ hφ) (latticeTorus.positiveRationalFunctions Λ₁)
      (latticeTorus.positiveRationalFunctions Λ₂) := by
  rintro f ⟨a, b, ha, hb, ha', hb', h⟩
  have hinj : Function.Injective (AddMonoidAlgebra.mapDomainRingHom ℚ φ) :=
    AddMonoidAlgebra.mapDomain_injective hφ
  refine ⟨_, _, hinj.ne ha |>.trans_eq (map_zero _), hinj.ne hb |>.trans_eq (map_zero _),
    coeff_mapDomain_nonneg' hφ a ha', coeff_mapDomain_nonneg' hφ b hb', ?_⟩
  rw [← towerPullback_algebraMap φ hφ, ← towerPullback_algebraMap φ hφ, ← map_mul, h]

end Lattice

/-- The inclusion `ℤᵐ ↪ ℤⁿ` of the first `m` coordinates (`m ≤ n`). -/
def towerInclusion {m n : ℕ} (h : m ≤ n) : (Fin m →₀ ℤ) →+ (Fin n →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (Fin.castLE h)

theorem towerInclusion_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (towerInclusion h) :=
  Finsupp.mapDomain_injective (Fin.castLE_injective h)

theorem towerInclusion_refl (n : ℕ) :
    towerInclusion (le_refl n) = AddMonoidHom.id _ := by
  ext x
  simp [towerInclusion, Fin.castLE_rfl]

theorem towerInclusion_trans {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) :
    towerInclusion (h₁.trans h₂) = (towerInclusion h₂).comp (towerInclusion h₁) := by
  ext x
  simp only [towerInclusion, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
    ← Finsupp.mapDomain_comp]
  rfl

/-- The coordinate projection `𝔾_mⁿ → 𝔾_mᵐ` (`m ≤ n`), `x_j ↦ x_j`, a positive map. -/
def towerProjection {m n : ℕ} (h : m ≤ n) :
    PositiveTorus.standard n ⟶ PositiveTorus.standard m :=
  show PositiveMap _ _ from
  { pullback := fun f => ⟨towerPullback (towerInclusion h)
      (towerInclusion_injective h) f, mapsTo_towerPullback _ f.2⟩
    map_add' := fun _ _ _ e => by simp only [e, map_add]
    map_mul' := fun _ _ _ e => by simp only [e, map_mul] }

theorem towerProjection_refl (n : ℕ) : towerProjection (le_refl n) = 𝟙 _ := by
  refine PositiveMap.ext (funext fun f => Subtype.ext ?_)
  change towerPullback _ _ f.1 = f.1
  exact (towerPullback_congr (towerInclusion_refl n) _ Function.injective_id _).trans
    (towerPullback_id f.1)

theorem towerProjection_trans {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) :
    towerProjection (h₁.trans h₂) = towerProjection h₂ ≫ towerProjection h₁ := by
  refine PositiveMap.ext (funext fun f => Subtype.ext ?_)
  change towerPullback _ _ f.1 = towerPullback _ _ (towerPullback _ _ f.1)
  rw [towerPullback_comp]
  exact towerPullback_congr (towerInclusion_trans h₁ h₂) _ _ _

/-- The one-chart positive space `𝔾_mⁿ` (coordinate groupoid a point). -/
abbrev towerSpace (n : ℕ) : PositiveSpace.{0} :=
  PositiveSpace.tautological (Discrete PUnit.{1}) (PositiveTorus.standard n)

/-- `m_{mn} : ψ_{𝔾_mⁿ} ⟶ ψ_{𝔾_mᵐ}` in `Pos`, the coordinate projection at the one chart. -/
def towerRestriction {m n : ℕ} (h : m ≤ n) :
    (towerSpace n).ψ ⋙ PositiveTorus.Birational.toPos ⟶
      𝟭 (towerSpace n).G ⋙ (towerSpace m).ψ ⋙ PositiveTorus.Birational.toPos where
  app _ := towerProjection h
  naturality _ _ _ := rfl

end TorusTower

open TorusTower in
/-- The tower of tori `𝔾_mⁿ`, `n ∈ ℕ`, with the coordinate projections `𝔾_mⁿ → 𝔾_mᵐ`
(pullback `x_j ↦ x_j`), indexed by `(ℕ, ≤)`: a generalised positive space (a projective system of
positive spaces, FG §6.8 Remark 1) whose limit `𝔾_m^∞` is not a positive space (infinite rank).
Catalogue: qt-def-generalised-positive-space. -/
def torusTower_prepWitness : GeneralizedPositiveSpace.{0} where
  ι := ℕ
  nonempty := ⟨0⟩
  space := towerSpace
  isThin := fun _ (a b : Discrete PUnit.{1}) => Discrete.instSubsingletonDiscreteHom a b
  restrictionFunctor := fun _ => 𝟭 _
  restriction := towerRestriction
  restrictionFunctor_refl := fun _ => rfl
  restrictionFunctor_trans := fun _ _ => rfl
  restriction_refl := fun n _ => by
    rw [eqToHom_refl]
    exact towerProjection_refl n
  restriction_trans := fun h₁ h₂ _ => by
    rw [eqToHom_refl, Category.comp_id]
    exact towerProjection_trans h₁ h₂

/-- The codiscrete groupoid on two charts (a unique arrow between any two). -/
instance : Groupoid (Codiscrete Bool) :=
  { (inferInstance : Category (Codiscrete Bool)) with
    inv := fun _ => ()
    inv_comp := fun _ => rfl
    comp_inv := fun _ => rfl }

instance : IsConnected (Codiscrete Bool) :=
  IsConnected.of_induct (j₀ := ⟨false⟩) fun _ h0 h j =>
    (h (show (⟨false⟩ : Codiscrete Bool) ⟶ j from ())).1 h0

/-- Two charts `𝔾_m`, every transition the identity. -/
abbrev gmTwoCharts : PositiveSpace.{0} := PositiveSpace.tautological (Codiscrete Bool) gm

/-- A point of `PX(A^t)` takes in the second chart the value it takes in the base chart: the
compatibility `ψ_{α,β}(p_α) = p_β` runs across different charts, not only along automorphisms
(a definition imposing it only along `α ⟶ α` makes `PX` of two charts `PH × PH`).
Catalogue: qt-def-projectivized-a-tropicalization-px-a-t-of-a-positive-space. -/
theorem gmTwoCharts_px_eq (B : Type) [Field B] [LinearOrder B] [IsStrictOrderedRing B]
    (p : gmTwoCharts.projectivizedTropicalPoints ⟨false⟩ B)
    (f : (⟨true⟩ : Codiscrete Bool) ⟶ ⟨false⟩) :
    p.1 ⟨true⟩ f = p.1 ⟨false⟩ (𝟙 _) := by
  have h := p.2 f (𝟙 (⟨false⟩ : Codiscrete Bool))
  exact (projectivizedTropicalization_id (p.1 ⟨true⟩ f)).symm.trans h

/-- `PX(A^t)` of a positive space whose charts are all the rank-zero torus is empty: its only
tropical point is the origin `{0}`, which `PH(A^t)` removes. Catches a definition that forgets the
projectivization (families in `H_α(A^t)`, i.e. `X(A^t)`, which here is a point). The torus is
written out (`{ Λ := PUnit }`), so the statement names only module and library declarations.
Catalogue: qt-def-projectivized-a-tropicalization-px-a-t-of-a-positive-space. -/
theorem isEmpty_px_trivialTorus (G : Type) [Groupoid.{0} G] [IsConnected G] (α₀ : G) (B : Type)
    [Field B] [LinearOrder B] [IsStrictOrderedRing B] :
    IsEmpty (PositiveSpace.projectivizedTropicalPoints
      (PositiveSpace.tautological G ({ Λ := PUnit } : PositiveTorus)) α₀ B) :=
  isEmpty_px_rankZero G α₀ B

namespace RegularPartSeparation

/-- The Laurent ring `ℚ[x^±1]` of `𝔾_m`. -/
abbrev Laurent1 : Type := AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)

/-- The exponent of the coordinate `x`. -/
abbrev e0 : Fin 1 →₀ ℤ := Finsupp.single 0 1

/-- The coordinate `x`. -/
abbrev xCoord : Laurent1 := AddMonoidAlgebra.single e0 1

/-- The Laurent polynomial `1 + x`. -/
abbrev onePlusX : Laurent1 := 1 + xCoord

/-- The exponent of `x` is not zero. -/
theorem e0_ne_zero : e0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

/-- The constant coefficient of `1 + x` is `1`. -/
theorem coeff_onePlusX_zero : onePlusX.coeff 0 = 1 := by
  simp [onePlusX, xCoord, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]

/-- `1 + x` has non-negative coefficients. -/
theorem coeff_onePlusX_nonneg (m : Fin 1 →₀ ℤ) : 0 ≤ onePlusX.coeff m := by
  simp only [onePlusX, xCoord, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- `1 + x ≠ 0`. -/
theorem onePlusX_ne_zero : onePlusX ≠ 0 := fun h => by
  have := coeff_onePlusX_zero
  rw [h] at this
  simp at this

/-- `x` is a unit of `ℚ[x^±1]`. -/
theorem isUnit_xCoord : IsUnit xCoord :=
  isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-e0) 1, by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, AddMonoidAlgebra.one_def]⟩

/-- The ring `ℚ[x^±1, (1+x)⁻¹]`. -/
abbrev Ring1 : Type := Localization.Away onePlusX

/-- `ℚ[x^±1, (1+x)⁻¹]` is a domain. -/
instance : IsDomain Ring1 :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors onePlusX_ne_zero)

/-- The scheme `Y = Spec ℚ[x^±1, (1+x)⁻¹]`. -/
abbrev Ysep : Scheme.{0} := Spec (.of Ring1)

/-- The zero ideal of `ℚ[x^±1]` lies in `D(1 + x)`. -/
theorem bot_mem_basicOpen :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Laurent1) ∈ PrimeSpectrum.basicOpen onePlusX := by
  simp [PrimeSpectrum.mem_basicOpen, onePlusX_ne_zero]

/-- The chart `𝔾_m ⇢ Y`: `D(1 + x) ⊆ 𝔾_m` identified with `Y`. -/
def sepChart : (standardTorus 1).PartialIso Ysep where
  source := PrimeSpectrum.basicOpen onePlusX
  dense_source := (PrimeSpectrum.basicOpen onePlusX).isOpen.dense ⟨_, bot_mem_basicOpen⟩
  target := ⊤
  dense_target := dense_univ
  iso := basicOpenIsoSpecAway (R := .of Laurent1) onePlusX ≪≫ Ysep.topIso.symm

/-- A monomial with coefficient `1` has non-negative coefficients. -/
theorem coeff_single_nonneg (a : Fin 1 →₀ ℤ) (m : Fin 1 →₀ ℤ) :
    0 ≤ (AddMonoidAlgebra.single a (1 : ℚ)).coeff m := by
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The one-chart positive atlas of rank one on `Y`, regular off the positive divisor `1 + x`. -/
def sepAtlas : PositiveAtlas Ysep 1 where
  Index := Unit
  nonempty := ⟨()⟩
  chart _ := sepChart
  isPositiveFraction_coordinates _ _ j := ⟨AddMonoidAlgebra.single (Finsupp.single j 1) 1, 1,
    by simp, one_ne_zero, coeff_single_nonneg _, fun m => by
      rw [AddMonoidAlgebra.one_def]; exact coeff_single_nonneg _ m,
    by rw [map_one]; exact isUnit_one, by rw [map_one, mul_one]⟩
  exists_positive_basicOpen_le_domain _ := ⟨onePlusX, onePlusX_ne_zero, coeff_onePlusX_nonneg, by
    rw [basicOpen_eq_of_affine]; exact sepChart.toPartialMap.le_domain_toRationalMap⟩

/-- A unit of `ℚ[x^±1]` is a monomial (two distinct unique-sum pairs would give two monomials
of `u v = 1`). -/
theorem exists_single_of_isUnit {u : Laurent1} (hu : IsUnit u) :
    ∃ a c, u = AddMonoidAlgebra.single a c := by
  classical
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  have hA : u.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => hu0 (by
    ext m; simp [h])
  have hB : v.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => hv0 (by
    ext m; simp [h])
  have z : ∀ m, (1 : Laurent1).coeff m ≠ 0 → m = 0 := fun m hm => by
    by_contra h
    apply hm
    simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Ne.symm h]
  have key : u.coeff.support.card * v.coeff.support.card ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p1, hp1, p2, hp2, hne, h1, h2⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card hlt
    rw [Finset.mem_product] at hp1 hp2
    have c1 := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd h1
    have c2 := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd h2
    rw [huv] at c1 c2
    have n1 : u.coeff p1.1 * v.coeff p1.2 ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.1 hp1.1) (Finsupp.mem_support_iff.1 hp1.2)
    have n2 : u.coeff p2.1 * v.coeff p2.2 ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.1 hp2.1) (Finsupp.mem_support_iff.1 hp2.2)
    have s1 := z _ (c1 ▸ n1)
    have s2 := z _ (c2 ▸ n2)
    obtain ⟨e1, e2⟩ := h1 hp2.1 hp2.2 (s2.trans s1.symm)
    exact hne (Prod.ext e1 e2).symm
  have hcard : u.coeff.support.card = 1 :=
    le_antisymm (le_trans (Nat.le_mul_of_pos_right _ hB.card_pos) key) hA.card_pos
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
  have hs := Finsupp.support_eq_singleton.1 ha
  exact ⟨a, u.coeff a, by ext m; rw [AddMonoidAlgebra.coeff_single, ← hs.2]⟩

/-- If `u` and `1 + u` are units of `ℚ[x^±1]`, then `u` is a constant. -/
theorem eq_single_zero_of_isUnit {u : Laurent1} (hu : IsUnit u) (hu' : IsUnit (1 + u)) :
    ∃ c : ℚ, u = AddMonoidAlgebra.single 0 c := by
  classical
  obtain ⟨a, c, rfl⟩ := exists_single_of_isUnit hu
  by_cases ha : a = 0
  · exact ⟨c, ha ▸ rfl⟩
  exfalso
  have hc : c ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨b, d, hbd⟩ := exists_single_of_isUnit hu'
  have h0 := congrArg (fun w : Laurent1 => w.coeff 0) hbd
  have ha' := congrArg (fun w : Laurent1 => w.coeff a) hbd
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.single_apply] at h0 ha'
  by_cases hb : b = 0
  · subst hb
    simp [ha, Ne.symm ha, hc] at ha'
  · simp [hb, ha] at h0

/-- No morphism `𝔾_m → Y` is an open immersion: `x` and `1 + x` go to units of `ℚ[x^±1]`, so `x`
goes to a constant `c`, and the generic point of `Y`, which an open image contains, would be the
preimage of a prime containing `x - c`. -/
theorem no_openImmersion (φ : standardTorus 1 ⟶ Ysep) (hφ : IsOpenImmersion φ) : False := by
  classical
  let h : Ring1 →+* Laurent1 := (Spec.preimage φ).hom
  have hφ' : Spec.map (Spec.preimage φ) = φ := Spec.map_preimage φ
  have hx : IsUnit (h (algebraMap Laurent1 Ring1 xCoord)) := (isUnit_xCoord.map _).map h
  have hg : h (algebraMap Laurent1 Ring1 onePlusX) = 1 + h (algebraMap Laurent1 Ring1 xCoord) := by
    simp only [onePlusX, map_add, map_one]
  obtain ⟨c, hc⟩ := eq_single_zero_of_isUnit hx
    (hg ▸ (IsLocalization.Away.algebraMap_isUnit onePlusX).map h)
  have hopen : IsOpen (Set.range φ) := φ.isOpenEmbedding.isOpen_range
  obtain ⟨q0⟩ : Nonempty (standardTorus 1) := inferInstance
  obtain ⟨_, ⟨s, rfl⟩, hys, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_range_self (f := φ) q0) hopen
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hys
    exact absurd hys (Set.notMem_empty _)
  obtain ⟨q, hq⟩ := hsub (show (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Ring1) ∈
    PrimeSpectrum.basicOpen s by simp [PrimeSpectrum.mem_basicOpen, hs0])
  let q' : PrimeSpectrum Laurent1 := q
  have hq' : PrimeSpectrum.comap h q' = ⟨⊥, Ideal.isPrime_bot⟩ := by
    rw [← hq, ← hφ']
    rfl
  have hC : h (algebraMap Laurent1 Ring1 (AddMonoidAlgebra.single 0 c)) =
      AddMonoidAlgebra.single 0 c :=
    (h.comp (algebraMap Laurent1 Ring1)).map_rat_algebraMap c
  have hw : algebraMap Laurent1 Ring1 (xCoord - AddMonoidAlgebra.single 0 c) ∈
      (PrimeSpectrum.comap h q').asIdeal := by
    show h (algebraMap Laurent1 Ring1 (xCoord - AddMonoidAlgebra.single 0 c)) ∈ q'.asIdeal
    rw [map_sub, map_sub, hc, hC, sub_self]
    exact q'.asIdeal.zero_mem
  rw [hq'] at hw
  have h0 : xCoord - AddMonoidAlgebra.single 0 c = 0 :=
    IsLocalization.injective Ring1 (powers_le_nonZeroDivisors_of_noZeroDivisors onePlusX_ne_zero)
      (by simpa using hw)
  have := congrArg (fun w : Laurent1 => w.coeff e0) (sub_eq_zero.1 h0)
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, e0_ne_zero] at this

end RegularPartSeparation

open RegularPartSeparation in
/-- Every chart's target lies in `X^reg`: the chart is an open immersion on its source, whether
or not it extends to an open immersion of the whole torus.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem chart_target_subset_regularPart (A₁ : PositiveAtlas Y n) (α : A₁.Index) :
    ((A₁.chart α).target : Set Y) ⊆ A₁.regularPart := by
  intro y hy
  refine Set.mem_biUnion (chart_mem_maximalCharts A₁ α)
    (Set.mem_iUnion.2 ⟨⟨(A₁.chart α).toPartialMap, ?_, rfl⟩, ?_⟩)
  · show IsOpenImmersion ((A₁.chart α).iso.hom ≫ (A₁.chart α).target.ι)
    infer_instance
  · obtain ⟨z, rfl⟩ : y ∈ Set.range (A₁.chart α).target.ι := by
      rw [Scheme.Opens.range_ι]; exact hy
    refine ⟨(A₁.chart α).iso.inv z, ?_⟩
    show ((A₁.chart α).iso.hom ≫ (A₁.chart α).target.ι) ((A₁.chart α).iso.inv z) =
      (A₁.chart α).target.ι z
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]

/-- Separating example: the regular part of every positive atlas is non-empty. Fails for the whole-torus
reading: on
`Spec ℚ[x^±1, (1+x)⁻¹]`, rank one, no morphism `𝔾_m → X` is an open immersion.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem regularPart_nonempty (A₁ : PositiveAtlas Y n) : A₁.regularPart.Nonempty := by
  obtain ⟨α⟩ := A₁.nonempty
  exact ((A₁.chart α).dense_target.nonempty).mono (chart_target_subset_regularPart A₁ α)

open RegularPartSeparation in
/-- The non-regular one-chart atlas on `Spec ℚ[x^±1, (1+x)⁻¹]` has regular part all of `X`.
Catalogue: qt-def-domination-order-on-positive-atlases-maximal-atlas-and-regul. -/
theorem regularPart_sepAtlas : sepAtlas.regularPart = Set.univ :=
  Set.eq_univ_of_forall fun y => chart_target_subset_regularPart sepAtlas () (by
    change y ∈ ((⊤ : Ysep.Opens) : Set Ysep); trivial)

open RegularPartSeparation in
/-- A non-regular chart: the atlas on `Spec ℚ[x^±1, (1+x)⁻¹]` is not regular (its chart
is regular only off the positive divisor `1 + x`).
Catalogue: qt-def-regular-positive-atlas. -/
theorem not_isRegular_sepAtlas : ¬ sepAtlas.IsRegular := fun h => by
  obtain ⟨φ, hφ, -⟩ := h ()
  exact no_openImmersion φ hφ

section PointsFunctor

open scoped TensorProduct

variable (H : PositiveTorus) (P : Type) [CoefficientSemifield P]

/-- Universality of the positive functions: a point of `H(P)` is the same as its values at the
characters, a homomorphism `Λ → (P, ·)`. For every such `φ` exactly one point `l` has
`l(X^v) = φ(v)`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem pointsFunctor_obj_existsUnique_character (φ : H.Λ →+ Additive P) :
    ∃! l : (PositiveTorus.pointsFunctor P).obj H,
      ∀ v, Additive.ofMul (l.toFun (H.character v)) = φ v :=
  PositiveSpaceSanity.PositiveTorus.Point.existsUnique_character H P
    (AddMonoidHom.toMultiplicativeLeft φ)

/-- A point is determined by its values at the characters. -/
theorem point_ext_character {l l' : H.Point P}
    (h : ∀ v, l.toFun (H.character v) = l'.toFun (H.character v)) : l = l' :=
  PositiveTorus.Point.ext (funext (PositiveSpaceSanity.CharacterExt.eq_of_character
    l.toFun l'.toFun l.map_add' l'.map_add' l.map_mul' l'.map_mul'
    (fun _ _ _ e => mul_right_cancel e) h))

/-- The point of `H(P)` attached to an element of `X_*(H) ⊗ P`: its value at the character `X^v`
is the contraction with `v`, so that `a ⊗ p` gives `X^v ↦ p ^ ⟨a, v⟩`. -/
def cocharacterPoint (z : H.cocharacterPoints P) : (PositiveTorus.pointsFunctor P).obj H :=
  PositiveSpaceSanity.CharacterExt.pointOfHom H
    (AddMonoidHom.toMultiplicativeLeft (dualTensorHom ℤ H.Λ (Additive P) z).toAddMonoidHom)

/-- The values of `cocharacterPoint z` at the characters are the contraction of `z`, the natural
map `X_*(H) ⊗ P → Hom(Λ, P)`. -/
theorem cocharacterPoint_character (z : H.cocharacterPoints P) (v : H.Λ) :
    Additive.ofMul ((cocharacterPoint H P z).toFun (H.character v)) =
      dualTensorHom ℤ H.Λ (Additive P) z v :=
  congrArg Additive.ofMul (PositiveSpaceSanity.CharacterExt.pointOfHom_character H _ v)

/-- Value: the point of `a ⊗ p` takes `p ^ ⟨a, v⟩` at the character `X^v`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem cocharacterPoint_tmul (a : Module.Dual ℤ H.Λ) (p : P) (v : H.Λ) :
    (cocharacterPoint H P (a ⊗ₜ Additive.ofMul p)).toFun (H.character v) = p ^ a v :=
  (PositiveSpaceSanity.CharacterExt.pointOfHom_character H _ v).trans rfl

/-- The carrier of the functor is the source's `H(P) = X_*(H) ⊗_ℤ P`: `cocharacterPoint` is a
bijection from `X_*(H) ⊗ P` to the points of `H` with values in `P`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem cocharacterPoint_bijective : Function.Bijective (cocharacterPoint H P) := by
  refine ⟨fun z z' h => ?_, fun l => ?_⟩
  · refine (dualTensorHomEquiv ℤ H.Λ (Additive P)).injective (LinearMap.ext fun v => ?_)
    change dualTensorHom ℤ H.Λ (Additive P) z v = dualTensorHom ℤ H.Λ (Additive P) z' v
    rw [← cocharacterPoint_character, ← cocharacterPoint_character, h]
  · refine ⟨(dualTensorHomEquiv ℤ H.Λ (Additive P)).symm
      (PositiveSpaceSanity.CharacterExt.characterHom l).toIntLinearMap,
      point_ext_character H P fun v => Additive.ofMul.injective ?_⟩
    rw [cocharacterPoint_character]
    exact LinearMap.congr_fun ((dualTensorHomEquiv ℤ H.Λ (Additive P)).apply_symm_apply _) v

/-- `𝔾_m(P) = P`: the value at the coordinate `X` is a bijection from the points of `𝔾_m` to `P`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem pointsFunctor_obj_gm_bijective :
    Function.Bijective (fun l : (PositiveTorus.pointsFunctor P).obj gm =>
      l.toFun (gm.character 1)) := by
  refine ⟨fun l l' e => ?_, fun p => ?_⟩
  · have key : PositiveSpaceSanity.CharacterExt.characterHom l =
        PositiveSpaceSanity.CharacterExt.characterHom l' :=
      AddMonoidHom.ext_int (congrArg Additive.ofMul e)
    exact point_ext_character gm P fun v =>
      congrArg (fun F : ℤ →+ Additive P => Additive.toMul (F v)) key
  · obtain ⟨l, hl, -⟩ := pointsFunctor_obj_existsUnique_character gm P
      (zmultiplesHom (Additive P) (Additive.ofMul p))
    refine ⟨l, Additive.ofMul.injective ((hl 1).trans ?_)⟩
    rw [zmultiplesHom_apply, one_zsmul]

/-- `(𝔾_mⁿ)(P) = Pⁿ`: the values at the `n` coordinates give a bijection.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem pointsFunctor_obj_standard_bijective (n : ℕ) :
    Function.Bijective (fun (l : (PositiveTorus.pointsFunctor P).obj (PositiveTorus.standard n))
      (j : Fin n) => l.toFun ((PositiveTorus.standard n).character (Finsupp.single j 1))) :=
  PositiveSpaceSanity.PositiveTorus.standard_coordinates_bijective n P

/-- Degenerate: over the trivial semifield every torus has exactly one point.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem subsingleton_pointsFunctor_unit :
    Subsingleton ((PositiveTorus.pointsFunctor Unit).obj H) :=
  ⟨fun _ _ => PositiveTorus.Point.ext (funext fun _ => rfl)⟩

/-- A positive birational isomorphism `ψ : H₁ → H₂` induces a bijection `ψ_* : H₁(P) → H₂(P)`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem pointsFunctor_map_toPos_bijective {H₁ H₂ : PositiveTorus.Birational} (ψ : H₁ ⟶ H₂) :
    Function.Bijective ((PositiveTorus.pointsFunctor P).map
      (PositiveTorus.Birational.toPos.map ψ)) :=
  (((PositiveTorus.Birational.toPos ⋙ PositiveTorus.pointsFunctor P).mapIso
    (asIso ψ)).toEquiv).bijective

/-- Agreement: the points functor of a positive space is the composite `G_X → Pos → Sets`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem positiveSpace_pointsFunctor_eq (X : PositiveSpace.{0}) :
    X.pointsFunctor P =
      X.ψ ⋙ PositiveTorus.Birational.toPos ⋙ PositiveTorus.pointsFunctor P :=
  rfl

/-- Value on a map that is not a homomorphism of tori: for `ψ : x ↦ x, y ↦ y(1 + x)` of `𝔾_m²`
the point `ψ_* l` takes the value `l(y)(1 + l(x))` at `y`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem pointsFunctor_map_rankTwoIso
    (l : (PositiveTorus.pointsFunctor P).obj (PositiveTorus.standard 2)) :
    ((PositiveTorus.pointsFunctor P).map (PositiveTorus.Birational.toPos.map
        (X := PositiveSpaceSanity.RankTwo.std2B) (Y := PositiveSpaceSanity.RankTwo.std2B)
        PositiveSpaceSanity.RankTwo.rankTwoIso) l).toFun
        ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) =
      l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) *
        (1 + l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 0 1))) :=
  PositiveSpaceSanity.point_map_rankTwoIso_x1 l

end PointsFunctor

section Monomial

variable {H₁ H₂ : PositiveTorus} (f : H₂.Λ →+ H₁.Λ) (P : Type) [CoefficientSemifield P]

/-- The contraction of `φ_* z` with a character `v` of `H₂` is the contraction of `z` with
`φ^* v`. -/
theorem dualTensorHom_cocharacterPointsMap (z : H₁.cocharacterPoints P) (v : H₂.Λ) :
    dualTensorHom ℤ H₂.Λ (Additive P) (PositiveTorus.cocharacterPointsMap f P z) v =
      dualTensorHom ℤ H₁.Λ (Additive P) z (f v) := by
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul a q => rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- A homomorphism of tori is a morphism of `Pos`: for a map `f : Λ₂ → Λ₁` of character lattices
exactly one positive map `ψ : H₁ → H₂` has `ψ^* X^v = X^{f v}`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem existsUnique_monomialMap :
    ∃! ψ : H₁ ⟶ H₂, ∀ v, PositiveMap.pullback ψ (H₂.character v) = H₁.character (f v) :=
  PositiveSpaceSanity.PositiveMap.existsUnique_character (fun v => H₁.character (f v))
    fun v w => by
      change algebraMap _ _ _ = algebraMap _ _ _ * algebraMap _ _ _
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one, map_add]

/-- Agreement with the functor on tori and their homomorphisms: on a homomorphism of tori, with
map `f` on characters, the functor `Pos → Sets` is `X_*(φ) ⊗ id_P` under the bijection
`cocharacterPoint`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem pointsFunctor_map_cocharacterPoint (ψ : H₁ ⟶ H₂)
    (hψ : ∀ v, PositiveMap.pullback ψ (H₂.character v) = H₁.character (f v))
    (z : H₁.cocharacterPoints P) :
    (PositiveTorus.pointsFunctor P).map ψ (cocharacterPoint H₁ P z) =
      cocharacterPoint H₂ P (PositiveTorus.cocharacterPointsMap f P z) :=
  point_ext_character H₂ P fun v => Additive.ofMul.injective <| by
    rw [cocharacterPoint_character, dualTensorHom_cocharacterPointsMap,
      ← cocharacterPoint_character]
    exact congrArg (fun g => Additive.ofMul ((cocharacterPoint H₁ P z).toFun g)) (hψ v)

end Monomial

section AddMap

/-- `x + y` is a positive function on `𝔾_m²`. -/
theorem xCoord_add_yCoord_mem : xCoord + yCoord ∈ T2.positiveFunctions := by
  have e : xCoord + yCoord = algebraMap (AddMonoidAlgebra ℚ T2.Λ) _
      (AddMonoidAlgebra.single (Finsupp.single 0 1) 1 +
        AddMonoidAlgebra.single (Finsupp.single 1 1) 1) := (map_add _ _ _).symm
  rw [e]
  refine PositiveSpaceSanity.CharacterExt.algebraMap_mem (H := T2) (fun h => ?_) fun v => ?_
  · have h0 := congrArg (fun a : AddMonoidAlgebra ℚ T2.Λ => a.coeff (Finsupp.single 0 1)) h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
    split_ifs at h0 <;> norm_num at h0
  · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> norm_num

/-- Integer powers of a positive function are positive. -/
theorem zpow_mem_positiveFunctions {H : PositiveTorus} {f : (torusScheme ℚ H.Λ).functionField}
    (hf : f ∈ H.positiveFunctions) (n : ℤ) : f ^ n ∈ H.positiveFunctions := by
  have h1 : (1 : (torusScheme ℚ H.Λ).functionField) ∈ H.positiveFunctions := by
    have h := (H.character 0).2
    rwa [show ((H.character 0 : H.positiveFunctions) : (torusScheme ℚ H.Λ).functionField) = 1 by
      change algebraMap _ _ _ = _; rw [← AddMonoidAlgebra.one_def, map_one]] at h
  have hpow : ∀ k : ℕ, f ^ k ∈ H.positiveFunctions := fun k => by
    induction k with
    | zero => rwa [pow_zero]
    | succ k ih => rw [pow_succ]; exact latticeTorus.mul_mem_positiveRationalFunctions ih hf
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact hpow k
  · rw [zpow_neg, zpow_natCast]; exact latticeTorus.inv_mem_positiveRationalFunctions (hpow k)

/-- The sum of the coordinates is a morphism `𝔾_m² → 𝔾_m` of `Pos`, though no homomorphism of
tori: some positive map `a` has `a^* X = x + y`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem exists_addMap :
    ∃ a : T2 ⟶ gm, (PositiveMap.pullback a (gm.character 1)).1 = xCoord + yCoord := by
  obtain ⟨a, ha, -⟩ := PositiveSpaceSanity.PositiveMap.existsUnique_character (H₁ := T2) (H₂ := gm)
    (fun n => ⟨(xCoord + yCoord) ^ n, zpow_mem_positiveFunctions xCoord_add_yCoord_mem n⟩)
    fun v w => zpow_add₀
      (latticeTorus.ne_zero_of_mem_positiveRationalFunctions xCoord_add_yCoord_mem) v w
  exact ⟨a, (congrArg Subtype.val (ha 1)).trans (zpow_one _)⟩

variable (P : Type) [CoefficientSemifield P]

/-- Value on a morphism of `Pos` that is not invertible: the sum of the coordinates
`a : 𝔾_m² → 𝔾_m` adds the values in `P`, `(a_* l)(X) = l(x) + l(y)`.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem pointsFunctor_map_add (a : T2 ⟶ gm)
    (ha : (PositiveMap.pullback a (gm.character 1)).1 = xCoord + yCoord)
    (l : (PositiveTorus.pointsFunctor P).obj T2) :
    ((PositiveTorus.pointsFunctor P).map a l).toFun (gm.character 1) =
      l.toFun (T2.character (Finsupp.single 0 1)) + l.toFun (T2.character (Finsupp.single 1 1)) :=
  l.map_add' _ _ _ ha

/-- Over `ℤ^t` the sum of the coordinates acts as the maximum of the two coordinates of a point.
Catalogue: qt-def-category-pos-of-split-algebraic-tori-and-positive-rational-m. -/
theorem pointsFunctor_map_add_maxPlus (a : T2 ⟶ gm)
    (ha : (PositiveMap.pullback a (gm.character 1)).1 = xCoord + yCoord)
    (l : (PositiveTorus.pointsFunctor (MaxPlusTropical ℤ)).obj T2) :
    MaxPlusTropical.untrop (((PositiveTorus.pointsFunctor (MaxPlusTropical ℤ)).map a l).toFun
        (gm.character 1)) =
      max (MaxPlusTropical.untrop (l.toFun (T2.character (Finsupp.single 0 1))))
        (MaxPlusTropical.untrop (l.toFun (T2.character (Finsupp.single 1 1)))) :=
  (congrArg MaxPlusTropical.untrop (pointsFunctor_map_add _ a ha l)).trans (untrop_add' _ _)

end AddMap

end TropicalSanity
