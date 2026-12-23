import Canon.Topology.Knot.FiniteType.SingularKnot

noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

structure FramedKnot extends ParametrizedKnot where
  frame : Circle → ℝ³
  frame_contDiff : ContDiff ℝ ∞ fun t => frame (Circle.exp t)
  frame_normal : ∀ t, ⟪frame (Circle.exp t), deriv (fun t => toFun (Circle.exp t)) t⟫_ℝ = 0
  frame_ne_zero : ∀ z, frame z ≠ 0

def FramedKnot.Isotopic (K L : FramedKnot) : Prop :=
  ∃ (I : Set ℝ) (F : ℝ → FramedKnot), IsSmoothCircleFamily I (fun u => ⇑(F u).toParametrizedKnot) ∧
    IsSmoothCircleFamily I (fun u => (F u).frame) ∧ ∃ a ∈ I, ∃ b ∈ I, F a = K ∧ F b = L

abbrev FramedKnotType : Type := Quot FramedKnot.Isotopic

def FramedKnotType.forget : FramedKnotType → KnotType :=
  Quot.lift (fun K => KnotType.mk K.toParametrizedKnot)
    fun _ _ ⟨I, F, hF, _, a, ha, b, hb, hFa, hFb⟩ => Quot.sound ⟨_, _, rfl, rfl,
      ⟨I, fun u => (F u).toParametrizedKnot, hF, a, ha, congrArg FramedKnot.toParametrizedKnot hFa⟩,
      b, hb, congrArg FramedKnot.toParametrizedKnot hFb⟩

namespace SingularFramedKnot

open Classical in
def IsResolution (K : SingularFramedKnot) (N : Set ℝ³) (W : Set Circle) (L : FramedKnot) : Prop :=
  (∀ s ∈ Ioc (0 : ℝ) 1, Injective (fun z => K.toFun z + s • (L.toFun z - K.toFun z)) ∧
    ∀ t, LinearIndependent ℝ ![deriv (fun t => K.toFun (Circle.exp t) +
        s • (L.toFun (Circle.exp t) - K.toFun (Circle.exp t))) t,
      K.frame.toFun (Circle.exp t) + s • (L.frame (Circle.exp t) - K.frame.toFun (Circle.exp t))]) ∧
  (∀ a b, Circle.exp a ≠ Circle.exp b → K.toFun (Circle.exp a) = K.toFun (Circle.exp b) →
    SignType.sign (Matrix.det (Matrix.of
      ![WithLp.ofLp (deriv (fun t => K.toFun (Circle.exp t)) a),
        WithLp.ofLp (deriv (fun t => K.toFun (Circle.exp t)) b),
        WithLp.ofLp (L.toFun (Circle.exp a) - L.toFun (Circle.exp b))])) =
      if K.toFun (Circle.exp a) ∈ N then -1 else 1) ∧
  ∀ t, K.frame.toFun (Circle.exp t) = 0 →
    SignType.sign (Matrix.det (Matrix.of
      ![WithLp.ofLp (deriv (fun t => K.toFun (Circle.exp t)) t),
        WithLp.ofLp (deriv (fun t => K.frame.toFun (Circle.exp t)) t),
        WithLp.ofLp (L.frame (Circle.exp t))])) = if Circle.exp t ∈ W then 1 else -1

structure Resolutions (K : SingularFramedKnot) where
  doubles : Finset ℝ³
  zeros : Finset Circle
  coe_doubles : ↑doubles = K.doublePoints
  coe_zeros : ↑zeros = {z | K.frame.toFun z = 0}
  resolution : Finset ℝ³ → Finset Circle → FramedKnot
  isResolution : ∀ N ⊆ doubles, ∀ W ⊆ zeros, K.IsResolution ↑N ↑W (resolution N W)

def Resolutions.extension {K : SingularFramedKnot} (ρ : K.Resolutions) {R : Type*} [CommRing R]
    (v : FramedKnotType → R) : R :=
  ∑ N ∈ ρ.doubles.powerset, ∑ W ∈ ρ.zeros.powerset,
    (-1) ^ (N.card + W.card) * v (Quot.mk _ (ρ.resolution N W))

end SingularFramedKnot

namespace FramedKnotType

def IsVassilievOfOrder {R : Type*} [CommRing R] (v : FramedKnotType → R) (n : ℕ) : Prop :=
  ∀ (K : SingularFramedKnot) (ρ : K.Resolutions), n < ρ.doubles.card + ρ.zeros.card →
    ρ.extension v = 0

def vassilievFiltration (R : Type*) [CommRing R] (n : ℕ) : Submodule R (FramedKnotType → R) where
  carrier := {v | IsVassilievOfOrder v n}
  add_mem' {v w} hv hw K ρ h := by
    have h1 := hv K ρ h; have h2 := hw K ρ h
    simp only [SingularFramedKnot.Resolutions.extension, Pi.add_apply, mul_add,
      Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  zero_mem' K ρ _ := by
    simp only [SingularFramedKnot.Resolutions.extension, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
  smul_mem' c v hv K ρ h := by
    have h1 := hv K ρ h
    simp only [SingularFramedKnot.Resolutions.extension, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← mul_zero c, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def ofUnframed (R : Type*) [CommRing R] : (KnotType → R) →ₗ[R] (FramedKnotType → R) :=
  LinearMap.funLeft R R forget

end FramedKnotType

