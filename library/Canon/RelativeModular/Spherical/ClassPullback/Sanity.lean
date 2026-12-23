/-
Tests of the pullback of first cohomology classes.
-/
import Canon.Lemmas.SingularCohomology.LoopClass
import Canon.Lemmas.Skein.FirstCohomologyLoopClass
import Canon.RelativeModular.Spherical.ClassPullback
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Tests of the pullback of first cohomology classes

On the torus the exchange of the two circles exchanges the periods of a class, the identity keeps
them and a constant map kills them. Homotopic maps have the same pullback, and a homeomorphism gives
a bijection of the classes. The classes are those of singular cohomology, by their values on loops,
and the pullback is the one of singular cohomology.
-/

noncomputable section

namespace FirstCohomologyClass.ComapSanity

universe u

open FundamentalGroup

/-- The exchange of the two circles. -/
abbrev exchange : C(Circle × Circle, Circle × Circle) :=
  ⟨fun p => (p.2, p.1), by fun_prop⟩

variable {A : Type*} [AddCommGroup A] (a b : A)

/-- Value. Pulled back along the exchange of the circles, the loop winding `m` and `n` times has
the value `n a + m b`. -/
theorem comap_exchange (s t : ℝ) (m n : ℤ) :
    (comap exchange (torusClass a b)).toFun (torusLoop s t m n) = n • a + m • b := by
  have h : (comap exchange (torusClass a b)).toFun (torusLoop s t m n) =
      (torusClass b a).toFun (torusLoop s t m n) := add_comm _ _
  rw [h, torusClass_toFun_torusLoop, add_comm]

/-- Example. The identity gives the class back. -/
theorem comap_id {X : Type*} [TopologicalSpace X] (φ : FirstCohomologyClass X A) {x : X}
    (γ : Path x x) : (comap (ContinuousMap.id X) φ).toFun γ = φ.toFun γ :=
  rfl

/-- Value. A constant map gives every loop the value zero. -/
theorem comap_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (y : Y)
    (φ : FirstCohomologyClass Y A) {x : X} (γ : Path x x) :
    (comap (ContinuousMap.const X y) φ).toFun γ = 0 := by
  have h : (γ.map (ContinuousMap.const X y).continuous) = Path.refl y := Path.ext rfl
  change φ.toFun (γ.map (ContinuousMap.const X y).continuous) = 0
  rw [h]
  have := φ.trans (Path.refl y) (Path.refl y)
  rwa [Path.refl_trans_refl, left_eq_add] at this

/-- Property. Pulling back is contravariant: along a composite it is the composite of the
pullbacks in the opposite order. -/
theorem comap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (φ : FirstCohomologyClass Z A) {x : X} (γ : Path x x) :
    (comap (g.comp f) φ).toFun γ = (comap f (comap g φ)).toFun γ :=
  rfl

/-- Property. Homotopic maps have the same pullback. -/
theorem comap_eq_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (φ : FirstCohomologyClass Y A) {x : X} (γ : Path x x) :
    (comap f φ).toFun γ = (comap g φ).toFun γ := by
  obtain ⟨F⟩ := h
  have hF : (((F.evalAt x).symm.trans (γ.map f.continuous)).trans (F.evalAt x)).Homotopic
      (γ.map g.continuous) :=
    .trans ⟨.transAssoc _ _ _⟩ <| .trans (.hcomp (.refl _) (.map_trans_evalAt F γ)) <|
      .trans ⟨.symm (.transAssoc _ _ _)⟩ <|
        .trans (.hcomp ⟨.symm (.reflSymmTrans _)⟩ (.refl _)) ⟨.reflTrans _⟩
  exact (φ.conj (F.evalAt x) _).symm.trans (φ.homotopic hF)

/-- Property. The classes of homeomorphic spaces correspond: pulling back along a homeomorphism is
a bijection, and the inverse homeomorphism gives its inverse. -/
theorem bijective_comap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Function.Bijective (comap (A := A) (e : C(X, Y))) := by
  refine Function.bijective_iff_has_inverse.2 ⟨comap (e.symm : C(Y, X)), fun φ => ?_, fun φ => ?_⟩
  · change comap ((e : C(X, Y)).comp (e.symm : C(Y, X))) φ = φ
    rw [e.toContinuousMap_comp_symm]
    rfl
  · change comap ((e.symm : C(Y, X)).comp (e : C(X, Y))) φ = φ
    rw [e.symm_comp_toContinuousMap]
    rfl

/-- The sum of two classes. -/
abbrev sum {X : Type*} [TopologicalSpace X] (φ ψ : FirstCohomologyClass X A) :
    FirstCohomologyClass X A where
  toFun γ := φ.toFun γ + ψ.toFun γ
  homotopic h := by rw [φ.homotopic h, ψ.homotopic h]
  trans γ γ' := by rw [φ.trans, ψ.trans, add_add_add_comm]
  conj p γ := by rw [φ.conj, ψ.conj]

/-- Property. Pulling back is additive: the pullback of a sum is the sum of the pullbacks. -/
theorem comap_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (φ ψ : FirstCohomologyClass Y A) : comap f (sum φ ψ) = sum (comap f φ) (comap f ψ) :=
  rfl

/-- Property. As a function on the fundamental group the pullback is the class after the induced
homomorphism: its value on a loop `γ` is that of every loop `δ` in the image of the class of `γ`. -/
theorem comap_toFun_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (φ : FirstCohomologyClass Y A) {x : X} {γ : Path x x} {δ : Path (f x) (f x)}
    (h : FundamentalGroup.map f x (fromPath (.mk γ)) = fromPath (.mk δ)) :
    (comap f φ).toFun γ = φ.toFun δ :=
  φ.homotopic (Path.Homotopic.Quotient.exact h)

/-- Property. On a path-connected space the classes are those of the first singular cohomology, each
given by its values on loops. -/
theorem bijective_ofSingular {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] :
    Function.Bijective
      (ofSingular : AlgebraicTopology.singularCohomologyB ℤ X A 1 → FirstCohomologyClass X A) :=
  FirstCohomologyClass.bijective_ofSingular

/-- Property. Pulling back is pulling back in singular cohomology. -/
theorem comap_ofSingular {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (c : AlgebraicTopology.singularCohomologyB ℤ Y A 1) :
    comap f (ofSingular c) =
      ofSingular (AlgebraicTopology.singularCohomologyB.map ℤ A 1 f c) := by
  unfold comap ofSingular
  congr
  funext x γ
  exact (AlgebraicTopology.singularCohomologyB.evalLoop_map f γ c).symm

/-- The double covering of the torus by squaring the first circle. -/
abbrev squareFirst : C(Circle × Circle, Circle × Circle) :=
  ⟨fun p => (p.1 * p.1, p.2), by fun_prop⟩

/-- Value. Pulled back along the double covering, the loop winding `m` and `n` times has the value
of the loop winding `2 m` and `n` times. -/
theorem comap_squareFirst (s t : ℝ) (m n : ℤ) :
    (comap squareFirst (torusClass a b)).toFun (torusLoop s t m n) = (2 * m) • a + n • b := by
  change (torusClass a b).toFun ((torusLoop s t m n).map squareFirst.continuous) = _
  rw [torusClass_toFun, (torusEquiv_apply_eq_iff _
    ⟨fun u => 2 * (s + m * u * (2 * Real.pi)), by fun_prop⟩
    ⟨fun u => t + n * u * (2 * Real.pi), by fun_prop⟩
    (fun u => by simp [torusLoop_apply, two_mul, Circle.exp_add])
    (fun u => by simp [torusLoop_apply]) (2 * m) n).2
      ⟨by push_cast; simp; ring, by simp⟩]
  rfl

/-- Non-example. The exchange does not fix a class with different periods. -/
theorem comap_exchange_ne :
    comap exchange (torusClass (1 : ℤ) 0) ≠ torusClass (1 : ℤ) 0 := by
  intro h
  have h' := congrArg (fun φ : FirstCohomologyClass (Circle × Circle) ℤ =>
    φ.toFun (torusLoop 0 0 1 0)) h
  simp only [comap_exchange, torusClass_toFun_torusLoop] at h'
  norm_num at h'

end FirstCohomologyClass.ComapSanity

end
