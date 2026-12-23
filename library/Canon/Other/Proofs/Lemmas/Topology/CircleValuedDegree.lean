import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CentralLoop
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Degrees of loops in a space with the homotopy type of the circle

A map to the circle counts the turns along loops. When it is a homotopy equivalence, loops with
the same number of turns have the same class.
-/

noncomputable section

open scoped unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A map to the circle, turned so that a chosen point goes to `1`. -/
def normalisedCircleMap (f : C(X, Circle)) (x : X) : C(X, Circle) :=
  ⟨fun y => f y * (f x)⁻¹, f.continuous.mul continuous_const⟩

/-- The turned map sends the chosen point to `1`. -/
lemma normalisedCircleMap_self (f : C(X, Circle)) (x : X) : normalisedCircleMap f x x = 1 :=
  mul_inv_cancel (f x)

/-- The number of turns of a map to the circle along loops. -/
def circleDegreeHom (f : C(X, Circle)) (x : X) : FundamentalGroup X x →* Multiplicative ℤ :=
  Circle.degreeEquiv.toMonoidHom.comp
    (FundamentalGroup.mapOfEq (normalisedCircleMap f x) (normalisedCircleMap_self f x))

/-- The number of turns is read off a lift. -/
theorem circleDegreeHom_of_lift (f : C(X, Circle)) {x : X} {p : Path x x} {k : ℤ} (L : C(I, ℝ))
    (hL : ∀ s, Circle.exp (L s) = f (p s)) (hd : L 1 - L 0 = 2 * Real.pi * k) :
    circleDegreeHom f x (FundamentalGroup.fromPath (.mk p)) = Multiplicative.ofAdd k := by
  show Circle.degreeEquiv (FundamentalGroup.mapOfEq _ _ _) = _
  rw [mapOfEq_fromPath]
  refine Circle.degreeEquiv_of_lift ⟨fun s => L s - L 0, by fun_prop⟩ (fun s => ?_) (by simpa)
  show Circle.exp (L s - L 0) = f (p s) * (f x)⁻¹
  rw [Circle.exp_sub, hL, hL, p.source, div_eq_mul_inv]

/-- Under a homotopy equivalence with the circle the number of turns identifies the classes of
loops with the integers. -/
theorem bijective_circleDegreeHom {f : C(X, Circle)} {s : C(Circle, X)}
    (hfs : (f.comp s).Homotopic (ContinuousMap.id _))
    (hsf : (s.comp f).Homotopic (ContinuousMap.id _)) (x : X) :
    Function.Bijective (circleDegreeHom f x) := by
  refine Circle.degreeEquiv.bijective.comp ?_
  let e : ContinuousMap.HomotopyEquiv X Circle :=
    (ContinuousMap.HomotopyEquiv.mk f s hsf hfs).trans
      (Homeomorph.mulRight (f x)⁻¹).toHomotopyEquiv
  have he : e.toFun = normalisedCircleMap f x := ContinuousMap.ext fun y => rfl
  have hb : Function.Bijective (FundamentalGroup.map (normalisedCircleMap f x) x) := by
    rw [← he]
    exact (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective _ _
  have hcast : ∀ (y : Circle) (h : normalisedCircleMap f x x = y),
      Function.Bijective (FundamentalGroup.mapOfEq (normalisedCircleMap f x) h) := by
    rintro y rfl
    convert hb using 1
    funext g
    exact (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  exact hcast _ (normalisedCircleMap_self f x)

/-- Along a loop a map to the circle has a lift, which changes by turns. -/
theorem exists_loop_lift (f : C(X, Circle)) {x : X} (p : Path x x) :
    ∃ (L : C(I, ℝ)) (k : ℤ), (∀ s, Circle.exp (L s) = f (p s)) ∧
      L 1 - L 0 = 2 * Real.pi * k := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (f x)
  let γ : C(I, Circle) := f.comp p.toContinuousMap
  have h0 : γ 0 = Circle.exp a := by
    show f (p 0) = Circle.exp a
    rw [p.source, ha]
  have hL : ∀ s, Circle.exp (Circle.isCoveringMap_exp.liftPath γ a h0 s) = f (p s) := fun s =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ a h0) s
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (Circle.isCoveringMap_exp.liftPath γ a h0 1) =
      Circle.exp (Circle.isCoveringMap_exp.liftPath γ a h0 0) by
      rw [hL, hL, p.source, p.target])
  exact ⟨_, k, hL, by rw [hk]; ring⟩

/-- The turns of a product are the sums of the turns. -/
theorem circleDegreeHom_mul (f g : C(X, Circle)) (x : X) (a : FundamentalGroup X x) :
    circleDegreeHom (f * g) x a = circleDegreeHom f x a * circleDegreeHom g x a := by
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = a := Quotient.exists_rep a
  obtain ⟨L, k, hL, hk⟩ := exists_loop_lift f p
  obtain ⟨L', k', hL', hk'⟩ := exists_loop_lift g p
  rw [circleDegreeHom_of_lift f L hL hk, circleDegreeHom_of_lift g L' hL' hk',
    circleDegreeHom_of_lift (f * g) (L + L') (k := k + k')
      (fun s => by simp [Circle.exp_add, hL, hL']) (by simp; linarith), ofAdd_add]

/-- A map with a real lift does not turn. -/
theorem circleDegreeHom_eq_one_of_lift (f : C(X, Circle)) (θ : C(X, ℝ))
    (hθ : ∀ y, Circle.exp (θ y) = f y) (x : X) (a : FundamentalGroup X x) :
    circleDegreeHom f x a = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = a := Quotient.exists_rep a
  exact circleDegreeHom_of_lift f (θ.comp p.toContinuousMap) (k := 0) (fun s => hθ _) (by simp)

/-- The turns of a finite product are the sums of the turns. -/
theorem circleDegreeHom_prod {ι : Type*} (s : Finset ι) (f : ι → C(X, Circle)) (x : X)
    (a : FundamentalGroup X x) :
    circleDegreeHom (∏ i ∈ s, f i) x a = ∏ i ∈ s, circleDegreeHom (f i) x a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact circleDegreeHom_eq_one_of_lift 1 0 (fun y => by simp) x a
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, circleDegreeHom_mul, ih]

/-- Maps whose quotient has a real lift turn alike. -/
theorem circleDegreeHom_congr (f g : C(X, Circle)) (θ : C(X, ℝ))
    (hθ : ∀ y, Circle.exp (θ y) * g y = f y) (x : X) :
    circleDegreeHom f x = circleDegreeHom g x := by
  refine MonoidHom.ext fun a => ?_
  rw [show f = Circle.exp.comp θ * g from ContinuousMap.ext fun y => (hθ y).symm,
    circleDegreeHom_mul, circleDegreeHom_eq_one_of_lift _ θ (fun y => rfl), one_mul]

end Canon
