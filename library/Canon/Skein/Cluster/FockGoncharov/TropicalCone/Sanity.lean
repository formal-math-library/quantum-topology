import Canon.Skein.Cluster.FockGoncharov.TropicalCone
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology ClusterAlgebra

universe u v

namespace TropicalConeSanity

theorem tropicalization_add {I A : Type*} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    (F G : AddMonoidAlgebra ℕ (I →₀ ℤ)) (x : I → A) :
    (F + G).tropicalization x = F.tropicalization x ⊔ G.tropicalization x := by
  classical
  unfold AddMonoidAlgebra.tropicalization
  rw [AddMonoidAlgebra.coeff_add, Finsupp.support_add_eq_union, Finset.sup_union]

theorem tropicalization_single {I A : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] (v : I →₀ ℤ) {n : ℕ} (hn : n ≠ 0) (x : I → A) :
    (AddMonoidAlgebra.single v n).tropicalization x =
      ((v.sum fun i k => k • x i : A) : WithBot A) := by
  classical
  unfold AddMonoidAlgebra.tropicalization
  rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hn, Finset.sup_singleton]

theorem tropicalization_zero {I A : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] (x : I → A) :
    (0 : AddMonoidAlgebra ℕ (I →₀ ℤ)).tropicalization x = ⊥ := by
  unfold AddMonoidAlgebra.tropicalization
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.sup_empty]

/-- `(X + X⁻¹ + 2)^t(x) = max(x, −x, 0) = |x|`, at `x = −3`. -/
theorem tropicalization_symmetric :
    (AddMonoidAlgebra.single (Finsupp.single () 1) 1 +
      AddMonoidAlgebra.single (Finsupp.single () (-1)) 1 + AddMonoidAlgebra.single 0 2 :
        AddMonoidAlgebra ℕ (Unit →₀ ℤ)).tropicalization (fun _ => (-3 : ℤ)) =
      ((3 : ℤ) : WithBot ℤ) := by
  rw [tropicalization_add, tropicalization_add, tropicalization_single _ one_ne_zero,
    tropicalization_single _ one_ne_zero, tropicalization_single _ two_ne_zero,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), Finsupp.sum_zero_index]
  decide

/-- FG (73) for `F = 1 + X`: `F^t(x) = max(0, x) = lim_{C→∞} log F(e^{Cx}) / C`. -/
theorem tropicalization_scaling_limit (x : ℝ) :
    (AddMonoidAlgebra.single (0 : Unit →₀ ℤ) 1 + AddMonoidAlgebra.single (Finsupp.single () 1) 1 :
      AddMonoidAlgebra ℕ (Unit →₀ ℤ)).tropicalization (fun _ => x) = ((max 0 x : ℝ) : WithBot ℝ) ∧
    Tendsto (fun C : ℝ => Real.log (1 + Real.exp (C * x)) / C) atTop (𝓝 (max 0 x)) := by
  refine ⟨?_, ?_⟩
  · rw [tropicalization_add, tropicalization_single _ one_ne_zero,
      tropicalization_single _ one_ne_zero, Finsupp.sum_zero_index,
      Finsupp.sum_single_index (by simp), one_smul]
    exact (WithBot.coe_max 0 x).symm
  · have hbound : ∀ C : ℝ, 0 < C → max 0 x ≤ Real.log (1 + Real.exp (C * x)) / C ∧
        Real.log (1 + Real.exp (C * x)) / C ≤ max 0 x + Real.log 2 / C := by
      intro C hC
      have hE : Real.exp (C * max 0 x) = max 1 (Real.exp (C * x)) := by
        rw [mul_max_of_nonneg _ _ hC.le, mul_zero, Real.exp_monotone.map_max, Real.exp_zero]
      have hpos : 0 < 1 + Real.exp (C * x) := by positivity
      have hlo : Real.exp (C * max 0 x) ≤ 1 + Real.exp (C * x) := by
        rw [hE]
        exact max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
          (le_add_of_nonneg_left zero_le_one)
      have hhi : 1 + Real.exp (C * x) ≤ 2 * Real.exp (C * max 0 x) := by
        rw [hE]
        linarith [le_max_left 1 (Real.exp (C * x)), le_max_right 1 (Real.exp (C * x))]
      have l1 : C * max 0 x ≤ Real.log (1 + Real.exp (C * x)) := by
        have := Real.log_le_log (Real.exp_pos _) hlo
        rwa [Real.log_exp] at this
      have l2 : Real.log (1 + Real.exp (C * x)) ≤ Real.log 2 + C * max 0 x := by
        have := Real.log_le_log hpos hhi
        rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at this
      constructor
      · rw [le_div_iff₀ hC]
        linarith
      · rw [div_le_iff₀ hC, add_mul, div_mul_cancel₀ _ hC.ne']
        linarith
    have h0 : Tendsto (fun C : ℝ => Real.log 2 / C) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hup : Tendsto (fun C : ℝ => max 0 x + Real.log 2 / C) atTop (𝓝 (max 0 x)) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => max 0 x) atTop (𝓝 (max 0 x))).add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with C hC using (hbound C hC).1
    · filter_upwards [eventually_gt_atTop 0] with C hC using (hbound C hC).2

/-- The chaotic groupoid on `α`: exactly one morphism between any two objects. -/
def Chaotic (α : Type) : Type := α

/-- The groupoid structure of `Chaotic α`. -/
instance (α : Type) : Groupoid (Chaotic α) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv _ := ()
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- An element of `α` as an object of `Chaotic α`. -/
def Chaotic.of {α : Type} (a : α) : Chaotic α := a

/-- The unique morphism `a ⟶ b` of `Chaotic α`. -/
def Chaotic.hom {α : Type} (a b : Chaotic α) : a ⟶ b := ()

/-- A chaotic groupoid on a non-empty type is connected. -/
instance (α : Type) [Nonempty α] : IsConnected (Chaotic α) :=
  IsConnected.of_induct (j₀ := Chaotic.of (Classical.arbitrary α)) fun _ h0 h j =>
    (h (Chaotic.hom _ j)).1 h0

/-- The multiplicative group `𝔾_m`, the torus of the lattice `ℤ`. -/
abbrev gm : PositiveTorus := { Λ := ℤ }

/-- `ε^n ∈ ℝ((ε))` as a multiplicative map of `ℤ`. -/
def epsilonPow : Multiplicative ℤ →* HahnSeries ℤ ℝ where
  toFun n := HahnSeries.single n.toAdd 1
  map_one' := rfl
  map_mul' m n := by simp [HahnSeries.single_mul_single]

/-- `ℚ[ℤ] → ℝ((ε))`, `X^n ↦ ε^n`: substituting `x = ε` (through `ℝ[ℤ]`). -/
def laurentEmbedding : AddMonoidAlgebra ℚ ℤ →+* HahnSeries ℤ ℝ :=
  AddMonoidAlgebra.liftNCRingHom (HahnSeries.C.comp (Rat.castHom ℝ)) epsilonPow
    fun _ _ => Commute.all _ _

theorem laurentEmbedding_single (n : ℤ) (q : ℚ) :
    laurentEmbedding (AddMonoidAlgebra.single n q) = HahnSeries.single n (q : ℝ) := by
  rw [laurentEmbedding, AddMonoidAlgebra.liftNCRingHom_single]
  change HahnSeries.C (q : ℝ) * HahnSeries.single n (1 : ℝ) = _
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

theorem coeff_laurentEmbedding (a : AddMonoidAlgebra ℚ ℤ) (m : ℤ) :
    (laurentEmbedding a).coeff m = (a.coeff m : ℝ) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single n q =>
    rw [laurentEmbedding_single, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases h : m = n
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), Rat.cast_zero]

theorem laurentEmbedding_injective : Function.Injective laurentEmbedding := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  ext m
  simpa using congrArg (fun F => F.coeff m) ha |>.symm.trans (coeff_laurentEmbedding a m) |>.symm

/-- `ℚ(x) → ℝ((ε))`, `x ↦ ε`, the point `x = ε` of `𝔾_m` over Laurent series. -/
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

/-- No cancellation in `ℝ_{>0}((ε))`: the order of a sum is the minimum of the orders. -/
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

/-- The point `x = ε^k` of `𝔾_m(ℤ^t)`: `f ↦ −k · deg f(ε)` (`k ≥ 0`; `k = 0` is the origin). -/
def epsilonPowerPoint (k : ℕ) : gm.Point (MaxPlusTropical ℤ) where
  toFun f := Tropical.trop (OrderDual.toDual (-((k : ℤ) * (epsilonEmbedding f.1).order)))
  map_add' f g h e := by
    rw [e, map_add, order_add_of_leadingCoeff_pos (leadingCoeff_epsilonEmbedding_pos f.2)
      (leadingCoeff_epsilonEmbedding_pos g.2), mul_min_of_nonneg _ _ (Int.natCast_nonneg k),
      ← Tropical.trop_min, ← max_neg_neg, toDual_max]
  map_mul' f g h e := by
    rw [e, map_mul, HahnSeries.order_mul (epsilonEmbedding_ne_zero f)
      (epsilonEmbedding_ne_zero g), ← Tropical.trop_add, mul_add, neg_add]
    rfl

/-- The coordinate of `ε^k` on the character `X^v` is `−k v`. -/
theorem epsilonPowerPoint_character (k : ℕ) (v : ℤ) :
    MaxPlusTropical.untrop ((epsilonPowerPoint k).toFun (gm.character v)) = -((k : ℤ) * v) := by
  change -((k : ℤ) * (epsilonEmbedding
    (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single v 1))).order) = _
  rw [epsilonEmbedding, IsFractionRing.lift_algebraMap, laurentEmbedding_single,
    HahnSeries.order_single (by norm_num)]

/-- `𝔾_m` as a positive space: one chart, the chaotic groupoid on it, identity transitions. -/
abbrev gmSpace : PositiveSpace.{0} := PositiveSpace.tautological (Chaotic Unit) gm

/-- The base chart of `gmSpace`. -/
abbrev star : gmSpace.G := Chaotic.of ()

/-- The origin of `H(ℤ^t)`: every positive function takes the tropical unit (the integer `0`). -/
def origin (H : PositiveTorus) : H.Point (MaxPlusTropical ℤ) where
  toFun _ := 1
  map_add' _ _ _ _ := (Tropical.add_self 1).symm
  map_mul' _ _ _ _ := (mul_one 1).symm

/-- The origin is `N`-divisible for every `N`, in every positive space. -/
theorem origin_mem_divisibleTropicalPoints (X : PositiveSpace.{0}) (α₀ : X.G) (N : ℕ+) :
    (origin (X.ψ.obj α₀) : X.points α₀ (MaxPlusTropical ℤ)) ∈ X.divisibleTropicalPoints α₀ N :=
  fun _ _ _ => by exact dvd_zero _

/-- `ε^k ∈ 𝔾_m(Nℤ^t)` iff `N ∣ k`. -/
theorem epsilonPowerPoint_mem_iff (k : ℕ) (N : ℕ+) :
    (epsilonPowerPoint k : gmSpace.points star (MaxPlusTropical ℤ)) ∈
      gmSpace.divisibleTropicalPoints star N ↔ ((N : ℕ) : ℤ) ∣ k := by
  constructor
  · intro h
    have h1 := h star (𝟙 _) (1 : ℤ)
    change ((N : ℕ) : ℤ) ∣ MaxPlusTropical.untrop ((epsilonPowerPoint k).toFun (gm.character 1))
      at h1
    rwa [epsilonPowerPoint_character, mul_one, dvd_neg] at h1
  · intro h α f (v : ℤ)
    change ((N : ℕ) : ℤ) ∣ MaxPlusTropical.untrop ((epsilonPowerPoint k).toFun (gm.character v))
    rw [epsilonPowerPoint_character, dvd_neg]
    exact Dvd.dvd.mul_right h v

theorem epsilon_not_mem_divisible_two :
    (epsilonPowerPoint 1 : gmSpace.points star (MaxPlusTropical ℤ)) ∉
      gmSpace.divisibleTropicalPoints star 2 := by
  rw [epsilonPowerPoint_mem_iff]
  norm_num

theorem epsilonSq_mem_divisible_two :
    (epsilonPowerPoint 2 : gmSpace.points star (MaxPlusTropical ℤ)) ∈
      gmSpace.divisibleTropicalPoints star 2 :=
  (epsilonPowerPoint_mem_iff 2 2).2 ⟨1, rfl⟩

/-- The identity morphism of a positive space. -/
def idHom (X : PositiveSpace.{0}) : X.Hom X := ⟨𝟭 _, (Functor.leftUnitor _).inv⟩

theorem single_epsilonSq_mem_divisibleSemigroup :
    Finsupp.single (epsilonPowerPoint 2 : gmSpace.points star (MaxPlusTropical ℤ)) 1 ∈
      (idHom gmSpace).divisibleSemigroup star 2 :=
  AddSubmonoid.subset_closure ⟨_, epsilonSq_mem_divisible_two, rfl⟩

theorem single_epsilon_not_mem_divisibleSemigroup :
    Finsupp.single (epsilonPowerPoint 1 : gmSpace.points star (MaxPlusTropical ℤ)) 1 ∉
      (idHom gmSpace).divisibleSemigroup star 2 := by
  classical
  intro h
  have key : ∀ F ∈ (idHom gmSpace).divisibleSemigroup star 2, ∀ a ∈ F.support,
      a ∈ gmSpace.divisibleTropicalPoints star 2 := by
    intro F hF
    induction hF using AddSubmonoid.closure_induction with
    | mem F hF =>
      obtain ⟨b, hb, rfl⟩ := hF
      intro a ha
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at ha
      subst ha
      exact hb
    | zero => intro a ha; simp at ha
    | add F G _ _ hF hG =>
      intro a ha
      rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
      exacts [hF a h, hG a h]
  exact epsilon_not_mem_divisible_two (key _ h _ (by
    rw [Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self _))

/-- The generators of `ZA(N)`: `1·a ∈ ZA(N)` iff `p(a) ∈ X(Nℤ^t)`, for every morphism `p`. -/
theorem single_mem_divisibleSemigroup_iff {A : PositiveSpace.{u}} {X : PositiveSpace.{v}}
    (p : A.Hom X) (α₀ : A.G) (N : ℕ+) (a : A.points α₀ (MaxPlusTropical ℤ)) :
    Finsupp.single a 1 ∈ p.divisibleSemigroup α₀ N ↔
      p.mapPoints α₀ (MaxPlusTropical ℤ) a ∈ X.divisibleTropicalPoints (p.μ.obj α₀) N := by
  classical
  constructor
  · intro h
    have key : ∀ F ∈ p.divisibleSemigroup α₀ N, ∀ b ∈ F.support,
        p.mapPoints α₀ (MaxPlusTropical ℤ) b ∈ X.divisibleTropicalPoints (p.μ.obj α₀) N := by
      intro F hF
      induction hF using AddSubmonoid.closure_induction with
      | mem F hF =>
        obtain ⟨c, hc, rfl⟩ := hF
        intro b hb
        rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hb
        subst hb
        exact hc
      | zero => intro b hb; simp at hb
      | add F G _ _ hF hG =>
        intro b hb
        rcases Finset.mem_union.1 (Finsupp.support_add hb) with h | h
        exacts [hF b h, hG b h]
    exact key _ h a (by
      rw [Finsupp.support_single _ one_ne_zero]
      exact Finset.mem_singleton_self _)
  · intro h
    exact AddSubmonoid.subset_closure ⟨a, h, rfl⟩

/-- `X^n ↦ X^{2n}` on `ℚ[ℤ]`. -/
def sqLaurent : AddMonoidAlgebra ℚ ℤ →+* AddMonoidAlgebra ℚ ℤ :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (AddMonoidHom.mulLeft (2 : ℤ))

theorem sqLaurent_injective : Function.Injective sqLaurent :=
  AddMonoidAlgebra.mapDomain_injective (mul_right_injective₀ two_ne_zero)

theorem sqLaurent_single (n : ℤ) (q : ℚ) :
    sqLaurent (AddMonoidAlgebra.single n q) = AddMonoidAlgebra.single (2 * n) q :=
  AddMonoidAlgebra.mapDomain_single

theorem coeff_sqLaurent_nonneg {a : AddMonoidAlgebra ℚ ℤ} (ha : ∀ v, 0 ≤ a.coeff v) (w : ℤ) :
    0 ≤ (sqLaurent a).coeff w := by
  change 0 ≤ (AddMonoidAlgebra.mapDomain (fun n : ℤ => 2 * n) a).coeff w
  rw [AddMonoidAlgebra.coeff_mapDomain]
  by_cases hw : w ∈ Set.range fun n : ℤ => 2 * n
  · obtain ⟨n, rfl⟩ := hw
    rw [Finsupp.mapDomain_apply (mul_right_injective₀ two_ne_zero)]
    exact ha n
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]

/-- `x ↦ x²` on `ℚ(x)`: `sqLaurent` lifted to the fraction field. -/
def sqField : (torusScheme ℚ ℤ).functionField →+* (torusScheme ℚ ℤ).functionField :=
  IsFractionRing.lift (A := AddMonoidAlgebra ℚ ℤ) (K := (torusScheme ℚ ℤ).functionField)
    (g := (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField).comp sqLaurent)
    ((IsFractionRing.injective _ _).comp sqLaurent_injective)

theorem sqField_algebraMap (a : AddMonoidAlgebra ℚ ℤ) :
    sqField (algebraMap _ _ a) = algebraMap _ _ (sqLaurent a) :=
  IsFractionRing.lift_algebraMap _ _

theorem mapsTo_sqField : Set.MapsTo sqField gm.positiveFunctions gm.positiveFunctions := by
  rintro f ⟨a, b, ha, hb, ha', hb', h⟩
  refine ⟨sqLaurent a, sqLaurent b, (map_ne_zero_iff _ sqLaurent_injective).2 ha,
    (map_ne_zero_iff _ sqLaurent_injective).2 hb, coeff_sqLaurent_nonneg ha',
    coeff_sqLaurent_nonneg hb', ?_⟩
  rw [← sqField_algebraMap, ← sqField_algebraMap, ← map_mul, h]

/-- The squaring map `x ↦ x²` of `𝔾_m` as a positive map: `p^* X^n = X^{2n}`. -/
def sqMap : PositiveMap gm gm where
  pullback f := ⟨sqField f, mapsTo_sqField f.2⟩
  map_add' _ _ _ e := by simp only [e, map_add]
  map_mul' _ _ _ e := by simp only [e, map_mul]

/-- The squaring morphism `p : 𝔾_m → 𝔾_m` of tautological spaces (`μ = 𝟭`, every `m_α = sqMap`),
as `tautHom` of `Scheme/Sanity.lean`. -/
def sqHom : gmSpace.Hom gmSpace where
  μ := 𝟭 _
  m := { app := fun _ => sqMap, naturality := fun _ _ _ => PositiveMap.ext rfl }

theorem sqMap_character (v : ℤ) : sqMap.pullback (gm.character v) = gm.character (2 * v) := by
  apply Subtype.ext
  change sqField (algebraMap _ _ (AddMonoidAlgebra.single v 1)) =
    algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single (2 * v) 1)
  rw [sqField_algebraMap, sqLaurent_single]

/-- `p(ε)` for the squaring map `p`: its coordinate on `X^v` is `−2v`. -/
theorem sqHom_mapPoints_epsilon_character (v : ℤ) :
    MaxPlusTropical.untrop ((sqHom.mapPoints star (MaxPlusTropical ℤ)
      (epsilonPowerPoint 1)).toFun (gm.character v)) = -(2 * v) := by
  change MaxPlusTropical.untrop ((epsilonPowerPoint 1).toFun (sqMap.pullback (gm.character v))) = _
  rw [sqMap_character, epsilonPowerPoint_character, Nat.cast_one, one_mul]

/-- `mapPoints` of the squaring map sends `ε` to the point with coordinate `−2` on `X`. -/
theorem sqHom_mapPoints_epsilon :
    MaxPlusTropical.untrop ((sqHom.mapPoints star (MaxPlusTropical ℤ)
      (epsilonPowerPoint 1)).toFun (gm.character 1)) = -2 := by
  rw [sqHom_mapPoints_epsilon_character, mul_one]

/-- `p(ε) ∈ 𝔾_m(2ℤ^t)` for the squaring map `p`, although `ε ∉ 𝔾_m(2ℤ^t)`. -/
theorem sqHom_mapPoints_epsilon_mem :
    sqHom.mapPoints star (MaxPlusTropical ℤ) (epsilonPowerPoint 1) ∈
      gmSpace.divisibleTropicalPoints (sqHom.μ.obj star) 2 := by
  intro α f (v : ℤ)
  change (((2 : ℕ+) : ℕ) : ℤ) ∣ MaxPlusTropical.untrop ((sqHom.mapPoints star
    (MaxPlusTropical ℤ) (epsilonPowerPoint 1)).toFun (gm.character v))
  rw [sqHom_mapPoints_epsilon_character, dvd_neg]
  exact dvd_mul_right _ _

/-- For the squaring map, the generator `ε` lies in `ZA(2)` (it does not for the identity). -/
theorem single_epsilon_mem_sqHom_divisibleSemigroup :
    Finsupp.single (epsilonPowerPoint 1 : gmSpace.points star (MaxPlusTropical ℤ)) 1 ∈
      sqHom.divisibleSemigroup star 2 :=
  AddSubmonoid.subset_closure
    (Set.mem_image_of_mem _ (Set.mem_preimage.2 sqHom_mapPoints_epsilon_mem))

/-- On the `B₂` seed `ε = [[0, 2], [−1, 0]]`, `d = (1, 2)`: `ω(e₀, e₁) = 2(ε̃₀₁) = 4`. -/
theorem tropicalTwoForm_b2 :
    (Feed.rankTwo 2 1).tropicalTwoForm (Pi.single 0 1) (Pi.single 1 1) = 4 := by
  simp [Feed.tropicalTwoForm, Feed.twoFormCoeff, Feed.rankTwo, Fin.sum_univ_two]
  norm_num

/-- On the `A₂` seed: `ω(e₁, e₀) = −2`. -/
theorem tropicalTwoForm_a2 :
    (Feed.rankTwo 1 1).tropicalTwoForm (Pi.single 1 1) (Pi.single 0 1) = -2 := by
  simp [Feed.tropicalTwoForm, Feed.twoFormCoeff, Feed.rankTwo, Fin.sum_univ_two]
  norm_num

/-- The mutation `μ₀` out of the `A₂` seed. -/
abbrev a2Mu0 : (Feed.rankTwo 1 1).ClusterTransformation ((Feed.rankTwo 1 1).mutate 0) :=
  Quiver.Path.nil.cons (Feed.ClusterStep.mutate _ 0)

theorem a2Mu0_apply (x : Fin 2 → ℝ) : a2Mu0.tropicalXPullback x = ![-x 0, x 1 + max 0 (x 0)] := by
  funext a
  fin_cases a <;>
    simp [Feed.ClusterTransformation.tropicalXPullback, Feed.ClusterStep.tropicalXPullback,
      Feed.rankTwo]

/-- The base cone is the non-negative quadrant: `(0, 0)` is in it, `(−1, 0)` is not. -/
theorem positiveCone_nil_a2 :
    (![0, 0] : Fin 2 → ℝ) ∈ Feed.ClusterTransformation.positiveCone ℝ
      (Quiver.Path.nil : (Feed.rankTwo 1 1).ClusterTransformation _) ∧
    (![-1, 0] : Fin 2 → ℝ) ∉ Feed.ClusterTransformation.positiveCone ℝ
      (Quiver.Path.nil : (Feed.rankTwo 1 1).ClusterTransformation _) := by
  refine ⟨fun a => ?_, fun h => ?_⟩
  · fin_cases a <;> simp [Feed.ClusterTransformation.tropicalXPullback]
  · have := h 0
    simp [Feed.ClusterTransformation.tropicalXPullback] at this
    norm_num at this

/-- The cone of `μ₀(A₂)` is the sector of FG §2.5 between the rays `(−1, 0)` and `(0, 1)`. -/
theorem positiveCone_a2Mu0 : a2Mu0.positiveCone ℝ = Feed.tropicalSector ℝ Feed.a2Rays 4 := by
  ext x
  simp only [Feed.ClusterTransformation.positiveCone, Feed.tropicalSector, Set.mem_ofPred_eq,
    a2Mu0_apply]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [max_eq_left (by linarith)] at h1
    refine ⟨-x 0, x 1, by linarith, by linarith, funext fun j => ?_⟩
    fin_cases j <;> simp [Feed.a2Rays]
  · rintro ⟨a, b, ha, hb, rfl⟩ j
    fin_cases j <;> simp [Feed.a2Rays, ha, hb]

theorem neg_mem_tropicalPositivePart_a2 :
    (![-1, 0] : Fin 2 → ℝ) ∈ (Feed.rankTwo 1 1).tropicalPositivePart ℝ := by
  refine Set.mem_iUnion₂.2 ⟨_, a2Mu0, fun a => ?_⟩
  rw [a2Mu0_apply]
  fin_cases a <;> simp

/-- The `A₁` seed: one vertex, `ε = 0`, `d = 1`. -/
def a1Feed : Feed (Fin 1) where
  ε := 0
  d := fun _ => 1
  d_pos _ := one_pos
  skew _ _ := by simp

/-- The mutation `μ₀` out of the `A₁` seed. -/
abbrev a1Mu0 : a1Feed.ClusterTransformation (a1Feed.mutate 0) :=
  Quiver.Path.nil.cons (Feed.ClusterStep.mutate _ 0)

theorem isDefiniteType_a1 : a1Feed.IsDefiniteType := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases hx : 0 ≤ x 0
  · exact Set.mem_iUnion₂.2 ⟨_, Quiver.Path.nil, fun a => by fin_cases a; exact hx⟩
  · refine Set.mem_iUnion₂.2 ⟨_, a1Mu0, fun a => ?_⟩
    fin_cases a
    simp [Feed.ClusterTransformation.tropicalXPullback, Feed.ClusterStep.tropicalXPullback]
    linarith

/-- Definition 5.6 is a trichotomy: every feed is of exactly one of the three types. -/
theorem type_trichotomy {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) :
    (i.IsDefiniteType ∨ i.IsSemiDefiniteType ∨ i.IsIndefiniteType) ∧
    ¬ (i.IsDefiniteType ∧ i.IsSemiDefiniteType) ∧ ¬ (i.IsDefiniteType ∧ i.IsIndefiniteType) ∧
    ¬ (i.IsSemiDefiniteType ∧ i.IsIndefiniteType) := by
  unfold Feed.IsDefiniteType Feed.IsSemiDefiniteType Feed.IsIndefiniteType
  refine ⟨?_, fun h => h.2.2 h.1, fun h => h.2 (by rw [h.1]; exact dense_univ),
    fun h => h.2 h.1.1⟩
  by_cases h1 : i.tropicalPositivePart ℝ = Set.univ
  · exact Or.inl h1
  · by_cases h2 : Dense (i.tropicalPositivePart ℝ)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr h2)

theorem a1_not_indefinite : ¬ a1Feed.IsIndefiniteType :=
  fun h => (type_trichotomy a1Feed).2.2.1 ⟨isDefiniteType_a1, h⟩

/-- The `A₁` space is not of semi-definite type (its positive part is everything). -/
theorem a1_not_semiDefinite : ¬ a1Feed.IsSemiDefiniteType :=
  fun h => (type_trichotomy a1Feed).2.1 ⟨isDefiniteType_a1, h⟩

/-- `IsSemiDefiniteType` is false on the `A₁` feed, whose positive part is all of `ℝ¹` (so the
second clause `X(ℝ^t)₊ ≠ X(ℝ^t)` fails): this rules out the junk value ⸤always True⸥. No
semi-definite feed is proved here (the Kronecker one is open), so ⸤always False⸥ stays unexcluded.
Catalogue: qt-def-definite-semi-definite-and-indefinite-type-of-a-positive-spa. -/
theorem isSemiDefiniteType_a1_test : ¬ Feed.IsSemiDefiniteType a1Feed := by
  intro h
  unfold Feed.IsSemiDefiniteType at h
  exact h.2 isDefiniteType_a1

/-- `IsIndefiniteType` is false on the `A₁` feed, whose positive part is all of `ℝ¹` and hence
dense: this rules out the junk value ⸤always True⸥. No indefinite feed is proved here, so
⸤always False⸥ stays unexcluded.
Catalogue: qt-def-definite-semi-definite-and-indefinite-type-of-a-positive-spa. -/
theorem isIndefiniteType_a1_test : ¬ Feed.IsIndefiniteType a1Feed := by
  intro h
  unfold Feed.IsIndefiniteType at h
  have e : a1Feed.tropicalPositivePart ℝ = Set.univ := isDefiniteType_a1
  rw [e] at h
  exact h dense_univ

/-- The Kronecker (affine `A₁^{(1)}`) feed: `ε = [[0, 2], [−2, 0]]`, `d = 1`. -/
def kroneckerFeed : Feed (Fin 2) where
  ε := !![0, 2; -2, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew a b := by fin_cases a <;> fin_cases b <;> simp

/-- The cones of the decomposition cover exactly the positive part. -/
theorem sUnion_canonicalConeDecomposition {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) :
    ⋃₀ i.canonicalConeDecomposition = i.tropicalPositivePart ℝ := by
  ext x
  simp only [Set.mem_sUnion, Feed.canonicalConeDecomposition, Feed.tropicalPositivePart,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨C, ⟨j, c, rfl⟩, hx⟩
    exact ⟨j, c, hx⟩
  · rintro ⟨j, c, hx⟩
    exact ⟨_, ⟨j, c, rfl⟩, hx⟩

/-- The `A₁` space is covered by its canonical cones (FG Theorems 5.2, 5.8 for `A₁`). -/
theorem a1_cones_cover : ⋃₀ a1Feed.canonicalConeDecomposition = Set.univ := by
  rw [sUnion_canonicalConeDecomposition]
  exact isDefiniteType_a1

/-- The `A₂` sector between `(−1, 0)` and `(0, 1)` is a cone of the decomposition. -/
theorem a2_sector_mem_canonicalConeDecomposition :
    Feed.tropicalSector ℝ Feed.a2Rays 4 ∈ (Feed.rankTwo 1 1).canonicalConeDecomposition :=
  ⟨_, a2Mu0, positiveCone_a2Mu0.symm⟩

/-- For the monomial map `l ↦ X^l`: `I(l, m) = ⟨l, m⟩`; `l = (1, 2)`, `m = (3, −1)` give `1`. -/
theorem tropicalLimitPairing_monomial :
    tropicalLimitPairing (fun l : Fin 2 → ℤ => AddMonoidAlgebra.single
      (Finsupp.equivFunOnFinite.symm l) 1) ![1, 2] (![3, -1] : Fin 2 → ℤ) =
      ((1 : ℤ) : WithBot ℤ) := by
  unfold tropicalLimitPairing
  rw [tropicalization_single _ one_ne_zero]
  simp [Finsupp.sum_fintype, Fin.sum_univ_two]

/-- For `l ↦ 1 + X^l`: `I(l, m) = max(0, ⟨l, m⟩)`; `l = (1, 2)`, `m = (−3, 1)` give `0`. -/
theorem tropicalLimitPairing_onePlusMonomial :
    tropicalLimitPairing (fun l : Fin 2 → ℤ => 1 + AddMonoidAlgebra.single
      (Finsupp.equivFunOnFinite.symm l) 1) ![1, 2] (![-3, 1] : Fin 2 → ℤ) =
      ((0 : ℤ) : WithBot ℤ) := by
  unfold tropicalLimitPairing
  rw [AddMonoidAlgebra.one_def, tropicalization_add, tropicalization_single _ one_ne_zero,
    tropicalization_single _ one_ne_zero, Finsupp.sum_zero_index]
  simp [Finsupp.sum_fintype, Fin.sum_univ_two]

end TropicalConeSanity
