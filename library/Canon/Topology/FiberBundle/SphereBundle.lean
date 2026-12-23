import Canon.Topology.Homotopy.Cofiber
import Canon.Topology.CWComplex.Classical.Skeleton
import Canon.Topology.FiberBundle.Classical
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.FiberBundle.Trivialization


universe u v w

open Set Metric Bundle unitInterval CategoryTheory AlgebraicTopology OnePoint Topology Filter

noncomputable section

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

namespace UnreducedSuspension

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] [TopologicalSpace G]
  (F : Type w) [TopologicalSpace F] [MulAction G F] (β : C(X, G))

inductive ClutchingRel : (F ⊕ F) ⊕ ((X × I × F) ⊕ (X × I × F)) →
    (F ⊕ F) ⊕ ((X × I × F) ⊕ (X × I × F)) → Prop
  | south (x : X) (f : F) : ClutchingRel (.inr (.inl (x, 0, f))) (.inl (.inl f))
  | glue (x : X) (f : F) : ClutchingRel (.inr (.inl (x, 1, f))) (.inr (.inr (x, 0, β x • f)))
  | north (x : X) (f : F) : ClutchingRel (.inr (.inr (x, 1, f))) (.inl (.inr f))

def Clutching : Type (max u w) := Quot (ClutchingRel F β)

instance : TopologicalSpace (Clutching F β) := inferInstanceAs (TopologicalSpace (Quot _))

def Clutching.proj : C(Clutching F β, UnreducedSuspension X) :=
  ⟨Quot.lift (Sum.elim (Sum.elim (fun _ ↦ south X) fun _ ↦ north X) (Sum.elim
      (fun p ↦ AdjunctionSpace.inr (p.1, ⟨(p.2.1 : ℝ) / 2, by
        constructor <;> linarith [p.2.1.2.1, p.2.1.2.2]⟩))
      (fun p ↦ AdjunctionSpace.inr (p.1, ⟨(1 + p.2.1 : ℝ) / 2, by
        constructor <;> linarith [p.2.1.2.1, p.2.1.2.2]⟩)))) (by
      have hs (x : X) : (AdjunctionSpace.inr (x, 0) : UnreducedSuspension X) = south X :=
        Quot.sound (.glue (Sum.inl x))
      have hn (x : X) : (AdjunctionSpace.inr (x, 1) : UnreducedSuspension X) = north X :=
        Quot.sound (.glue (Sum.inr x))
      rintro _ _ (⟨x, f⟩ | ⟨x, f⟩ | ⟨x, f⟩)
      · exact (congrArg (fun t : I ↦ (AdjunctionSpace.inr (x, t) : UnreducedSuspension X))
          (Subtype.ext (by norm_num))).trans (hs x)
      · exact congrArg (fun t : I ↦ (AdjunctionSpace.inr (x, t) : UnreducedSuspension X))
          (Subtype.ext (by norm_num))
      · exact (congrArg (fun t : I ↦ (AdjunctionSpace.inr (x, t) : UnreducedSuspension X))
          (Subtype.ext (by norm_num))).trans (hn x)),
    continuous_quot_lift _ (by fun_prop)⟩

end UnreducedSuspension

namespace ContinuousMap

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

abbrev IsSphereBundle (d : ℕ) (p : C(E, B)) : Prop :=
  Bundle.IsFiberBundle (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) p

def loopTransport (p : C(E, B)) {b : B} (γ : Path b b) (H : C(p ⁻¹' {b} × I, E))
    (hH : ∀ x t, p (H (x, t)) = γ t) : C(p ⁻¹' {b}, p ⁻¹' {b}) :=
  ⟨fun x ↦ ⟨H (x, 1), by simp only [mem_preimage, hH, Path.target, mem_singleton_iff]⟩,
    by fun_prop⟩

def IsOrientableSphereBundle (d : ℕ) (p : C(E, B)) : Prop :=
  p.IsSphereBundle d ∧ ∀ (b : B) (γ : Path b b) (H : C(p ⁻¹' {b} × I, E))
    (hH : ∀ x t, p (H (x, t)) = γ t), (∀ x, H (x, 0) = x) →
      relativeSingularCohomologyMap (ULift.{u} ℤ) (ULift.{u} ℤ)
        (TopCat.ofHom (p.loopTransport γ H hH)) (A := ∅) (B := ∅) (mapsTo_empty _ _) d =
        LinearMap.id

def IsOrientableDiskBundle (d : ℕ) (p : C(E, B)) (E' : Set E) : Prop :=
  (∀ b : B, ∃ e : Trivialization (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) p,
      b ∈ e.baseSet ∧ ∀ x ∈ e.source, x ∈ E' ↔ ‖((e x).2 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1) ∧
    (p.restrict E').IsOrientableSphereBundle d

end ContinuousMap

namespace EulerCircleBundle

def hopfMap : C(sphere (0 : ℂ²) 1, OnePoint ℂ) where
  toFun w := if (w : ℂ²) 1 = 0 then ∞ else ↑((w : ℂ²) 0 / (w : ℂ²) 1)
  continuous_toFun := by
    have hc (i : Fin 2) : Continuous fun w : sphere (0 : ℂ²) 1 ↦ (w : ℂ²) i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    refine continuous_iff_continuousAt.2 fun w ↦ ?_
    by_cases hw : (w : ℂ²) 1 = 0
    · have hw0 : (w : ℂ²) 0 ≠ 0 := fun h ↦ by
        have := norm_eq_of_mem_sphere w
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h, hw] at this
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_zero, zero_ne_one] at this
      have hg : ContinuousAt (fun u : ℂ ↦ if u = 0 then (∞ : OnePoint ℂ) else ↑u⁻¹) 0 := by
        rw [ContinuousAt, if_pos rfl, ← nhdsNE_sup_pure (0 : ℂ)]
        refine Tendsto.sup ?_ (tendsto_pure_left.2 fun s hs ↦ by simpa using mem_of_mem_nhds hs)
        refine (OnePoint.tendsto_coe_infty.comp (f := fun u : ℂ ↦ u⁻¹) ?_).congr'
          (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
        · rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact tendsto_inv₀_nhdsNE_zero
        · simp only [Function.comp_apply, show u ≠ 0 from hu, ↓reduceIte]
      refine (hg.comp_of_eq ((hc 1).continuousAt.div (hc 0).continuousAt hw0)
        (by simp only [Pi.div_apply, hw, zero_div])).congr ?_
      filter_upwards [(hc 0).continuousAt.eventually_ne hw0] with w' hw'
      by_cases h : (w' : ℂ²) 1 = 0
      · simp only [Function.comp_apply, Pi.div_apply, h, zero_div, ↓reduceIte]
      · simp only [Function.comp_apply, Pi.div_apply, div_eq_zero_iff, h, hw', or_self,
          ↓reduceIte, inv_div]
    · refine (OnePoint.continuous_coe.continuousAt.comp
        ((hc 0).continuousAt.div (hc 1).continuousAt hw)).congr ?_
      filter_upwards [(hc 1).continuousAt.eventually_ne hw] with w' hw'
      simp only [Function.comp_apply, Pi.div_apply, hw', ↓reduceIte]

end EulerCircleBundle

def EulerCircleBundle : ℕ → Type
  | 0 => OnePoint ℂ × Circle
  | n + 1 => LensSpace n.succPNat 1 isCoprime_one_right

namespace EulerCircleBundle

instance (n : ℕ) : TopologicalSpace (EulerCircleBundle n) :=
  match n with
  | 0 => inferInstanceAs (TopologicalSpace (OnePoint ℂ × Circle))
  | n + 1 => inferInstanceAs (TopologicalSpace (LensSpace n.succPNat 1 isCoprime_one_right))

def proj : (n : ℕ) → C(EulerCircleBundle n, OnePoint ℂ)
  | 0 => ContinuousMap.fst
  | n + 1 => ⟨Quot.lift hopfMap (by
      rintro x y ⟨k, hk⟩
      have key : ∀ c : ℂ, c ≠ 0 → ∀ a b : ℂ, (if c * b = 0 then (∞ : OnePoint ℂ) else
          ↑(c * a / (c * b))) = if b = 0 then ∞ else ↑(a / b) := fun c hc a b ↦ by
        simp only [mul_eq_zero, hc, false_or, ne_eq, not_false_eq_true, mul_div_mul_left]
      change (if (x : ℂ²) 1 = 0 then (∞ : OnePoint ℂ) else ↑((x : ℂ²) 0 / (x : ℂ²) 1)) =
        if (y : ℂ²) 1 = 0 then ∞ else ↑((y : ℂ²) 0 / (y : ℂ²) 1)
      rw [hk]
      simp only [LensSpace.diagRotation, one_mul]
      exact (key _ (zpow_ne_zero k (Complex.exp_ne_zero _)) _ _).symm),
    continuous_quot_lift _ hopfMap.continuous⟩

def sphereSMul (μ : Circle) (w : sphere (0 : ℂ²) 1) : sphere (0 : ℂ²) 1 :=
  ⟨(μ : ℂ) • (w : ℂ²), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, one_mul, norm_eq_of_mem_sphere w]⟩

def root (m : ℕ+) (g : Circle) : Circle := Circle.exp (Complex.arg g / (m : ℕ))


section NotationPlumbing

private theorem root_pow (m : ℕ+) (g : Circle) : root m g ^ (m : ℕ) = g := by
  rw [root, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast m.ne_zero),
    Circle.exp_arg]

private theorem root_eq (m : ℕ+) {ν g : Circle} (h : ν ^ (m : ℕ) = g) :
    ∃ k : ℤ, (root m g : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (m : ℕ)) ^ k * ν := by
  obtain ⟨φ, hφ⟩ := Circle.exp_surjective (root m g * ν⁻¹)
  have h1 : Circle.exp ((m : ℕ) • φ) = 1 := by
    rw [Circle.exp_nsmul, hφ, mul_pow, inv_pow, root_pow, h, mul_inv_cancel]
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
  refine ⟨k, ?_⟩
  have hm : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
  have hφ' : φ = k * (2 * Real.pi) / (m : ℕ) := by
    rw [nsmul_eq_mul] at hk; field_simp; linarith
  have : root m g = Circle.exp φ * ν := by rw [hφ, inv_mul_cancel_right]
  rw [this, Circle.coe_mul, Circle.coe_exp, hφ', ← Complex.exp_int_mul]
  congr 2
  push_cast
  ring

private theorem diagRotation_one (m : ℕ+) (k : ℤ) (w : ℂ²) :
    LensSpace.diagRotation m 1 k w = Complex.exp (2 * Real.pi * Complex.I / (m : ℕ)) ^ k • w := by
  ext i
  fin_cases i <;> simp only [LensSpace.diagRotation, Fin.isValue, one_mul, Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PiLp.smul_apply, smul_eq_mul]

end NotationPlumbing

def circleSMul : (n : ℕ) → Circle → EulerCircleBundle n → EulerCircleBundle n
  | 0, g, x => ((show OnePoint ℂ × Circle from x).1, (show OnePoint ℂ × Circle from x).2 * g)
  | n + 1, g, x => Quot.lift
      (fun w ↦ LensSpace.mk n.succPNat 1 isCoprime_one_right (sphereSMul (root n.succPNat g) w))
      (by
        rintro x y ⟨k, hk⟩
        refine Quot.sound ⟨k, ?_⟩
        change _ • (y : ℂ²) = LensSpace.diagRotation _ 1 k (_ • (x : ℂ²))
        rw [hk, diagRotation_one, diagRotation_one, smul_comm]) x

instance circleMulAction (n : ℕ) : MulAction Circle (EulerCircleBundle n) where
  smul := circleSMul n
  one_smul x := by
    cases n with
    | zero => exact Prod.ext rfl (mul_one _)
    | succ n =>
      induction x using Quot.ind with | _ w => ?_
      change LensSpace.mk _ 1 isCoprime_one_right (sphereSMul (root n.succPNat 1) w) = _
      have : root n.succPNat 1 = 1 := by
        rw [root, Circle.coe_one, Complex.arg_one, zero_div, Circle.exp_zero]
      rw [this]
      exact congrArg (Quot.mk _) (Subtype.ext (one_smul ℂ (w : ℂ²)))
  mul_smul a b x := by
    cases n with
    | zero => exact Prod.ext rfl (by
        change _ * (a * b) = _ * b * a
        rw [mul_comm a b, mul_assoc])
    | succ n =>
      induction x using Quot.ind with | _ w => ?_
      change LensSpace.mk _ 1 isCoprime_one_right (sphereSMul (root n.succPNat (a * b)) w) =
        LensSpace.mk _ 1 isCoprime_one_right
          (sphereSMul (root n.succPNat a) (sphereSMul (root n.succPNat b) w))
      obtain ⟨k, hk⟩ := root_eq n.succPNat (ν := root n.succPNat a * root n.succPNat b)
        (g := a * b) (by rw [mul_pow, root_pow, root_pow])
      refine (Quot.sound ⟨k, ?_⟩).symm
      change _ • (w : ℂ²) = LensSpace.diagRotation _ 1 k (_ • _ • (w : ℂ²))
      rw [diagRotation_one, smul_smul, smul_smul, hk, Circle.coe_mul, ← mul_assoc]

instance continuousSMul_circle (n : ℕ) : ContinuousSMul Circle (EulerCircleBundle n) where
  continuous_smul := by
    cases n with
    | zero =>
      change Continuous fun p : Circle × (OnePoint ℂ × Circle) ↦ (p.2.1, p.2.2 * p.1)
      fun_prop
    | succ n =>
      refine isQuotientMap_quot_mk.continuous_lift_prod_right
        (g := fun p : Circle × EulerCircleBundle (n + 1) ↦ p.1 • p.2) ?_
      have hq : IsQuotientMap fun μ : Circle ↦ μ ^ (n.succPNat : ℕ) :=
        IsClosedMap.isQuotientMap (Continuous.isClosedMap (by fun_prop)) (by fun_prop)
          fun g ↦ ⟨root n.succPNat g, root_pow n.succPNat g⟩
      refine hq.continuous_lift_prod_left
        (g := fun p : Circle × sphere (0 : ℂ²) 1 ↦
          p.1 • @id (EulerCircleBundle (n + 1)) (Quot.mk _ p.2)) ?_
      refine ((LensSpace.mk n.succPNat 1 isCoprime_one_right).continuous.comp ((by fun_prop :
        Continuous fun p : Circle × sphere (0 : ℂ²) 1 ↦ (p.1 : ℂ) • (p.2 : ℂ²)).subtype_mk
          fun p ↦ (sphereSMul p.1 p.2).2)).congr fun p ↦ ?_
      obtain ⟨k, hk⟩ := root_eq n.succPNat (ν := p.1) rfl
      refine Quot.sound ⟨k, ?_⟩
      change _ • (p.2 : ℂ²) = LensSpace.diagRotation _ 1 k (_ • (p.2 : ℂ²))
      rw [diagRotation_one, smul_smul, hk]

end EulerCircleBundle
