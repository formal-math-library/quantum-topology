/-
Tests for the parity of the winding number and for lifts to the Heisenberg group.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.FundamentalGroup.CentralExtensionLift
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.Topology.CircleClass
import Canon.Published2.Bruschlinsky.Parity
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Tests for parities and their lifts to the Heisenberg group

The parity of a map is computed from a continuous angle, and on the loops of the circle.  A pair of
homomorphisms lifts to the Heisenberg group exactly when their cup product is a coboundary of the
group, and the parities of two maps lift exactly when the cup product of their classes in singular
cohomology vanishes.  The parities of a map with itself lift; those of the two projections of the
torus do not.
-/

namespace Published2.Bruschlinsky.ParityTest

open AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The parity in terms of the isomorphism of the fundamental group of the circle with `ℤ`. -/
theorem parity_apply (x : X) (u : C(X, Circle)) (γ : FundamentalGroup X x) :
    parity x u γ = .ofAdd ((Circle.fundamentalGroupEquiv (u x)
      (FundamentalGroup.map u x γ)).toAdd : ZMod 2) :=
  congrArg (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2)))
    (Circle.ofAdd_round_monodromy_exp (u x) (FundamentalGroup.map u x γ))

/-- The value on a loop `γ`: if `θ` is a continuous angle of `u ∘ γ`, the parity of the number of
turns of `θ`. -/
theorem parity_mk {x : X} (u : C(X, Circle)) (γ : Path x x) (θ : C(I, ℝ))
    (hθ : ∀ t, Circle.exp (θ t) = u (γ t)) {n : ℤ} (hn : θ 1 = θ 0 + n * (2 * Real.pi)) :
    parity x u (FundamentalGroup.fromPath (.mk γ)) = .ofAdd (n : ZMod 2) := by
  have h := (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map u.continuous) θ hθ n).2 hn
  exact (parity_apply x u _).trans (congrArg (fun k : Multiplicative ℤ =>
    Multiplicative.ofAdd (k.toAdd : ZMod 2)) h)

/-- On the circle a loop that turns `k` times has the parity of `k`, for the identity map. -/
theorem parity_id_loop (a : ℝ) (k : ℤ) :
    parity (Circle.exp a) (.id Circle) (FundamentalGroup.fromPath (.mk (Circle.loop a k))) =
      .ofAdd (k : ZMod 2) :=
  parity_mk _ _ ⟨fun t => a + k * t * (2 * Real.pi), by fun_prop⟩ (fun _ => rfl) (by simp)

/-- The parity of a product of maps is the sum of their parities. -/
theorem parity_mul (x : X) (u v : C(X, Circle)) : parity x (u * v) = parity x u * parity x v :=
  MonoidHom.ext fun γ => by
    rw [MonoidHom.mul_apply, parity_apply, parity_apply, parity_apply,
      Circle.fundamentalGroupEquiv_map_mul, toAdd_mul, Int.cast_add, ofAdd_add]

/-- Homotopic maps have the same parities. -/
theorem parity_eq_of_homotopic (x : X) {u v : C(X, Circle)} (h : u.Homotopic v) :
    parity x u = parity x v :=
  MonoidHom.ext fun γ => by
    rw [parity_apply, parity_apply, Circle.fundamentalGroupEquiv_map_eq_of_homotopic h]

/-- The parity of a composite `u ∘ f` is that of `u` along the image of the loop under `f`. -/
theorem parity_comp (x : X) (f : C(X, Y)) (u : C(Y, Circle)) (γ : FundamentalGroup X x) :
    parity x (u.comp f) γ = parity (f x) u (FundamentalGroup.map f x γ) := by
  rw [parity_apply, parity_apply, FundamentalGroup.map_comp_apply]
  rfl

section Group

variable {G R : Type*} [Group G]

/-- A pair of homomorphisms `f`, `g` lifts exactly when the function `f a * g b` of two elements is
the failure of a function on the group to be additive. -/
theorem liftsToHeisenberg_iff [Ring R] {f g : G →* Multiplicative R} : LiftsToHeisenberg f g ↔
    ∃ c : G → R, ∀ a b, c (a * b) = c a + c b + (f a).toAdd * (g b).toAdd := by
  constructor
  · rintro ⟨φ, hφ⟩
    choose c hc using hφ
    refine ⟨c, fun a b => ?_⟩
    have h := congrFun (congrFun (map_mul φ a b) 0) 2
    rw [hc, hc, hc] at h
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at h
    simpa [add_comm, add_left_comm, add_assoc] using h
  · rintro ⟨c, hc⟩
    have h1 : c 1 = 0 := by simpa using hc 1 1
    refine ⟨⟨⟨fun a => !![1, (f a).toAdd, c a; 0, 1, (g a).toAdd; 0, 0, 1], ?_⟩, fun a b => ?_⟩,
      fun a => ⟨c a, rfl⟩⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h1]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, hc, add_comm, add_assoc]

/-- **Dwyer's criterion in the cohomology of groups.**  A pair of homomorphisms to a commutative
ring lifts exactly when the cocycle `f a * g b` of their cup product is a coboundary. -/
theorem liftsToHeisenberg_iff_mem_coboundaries₂ {R : Type} {G : Type} [Group G] [CommRing R]
    {f g : G →* Multiplicative R} : LiftsToHeisenberg f g ↔
      (fun p : G × G => (f p.1).toAdd * (g p.2).toAdd) ∈
        groupCohomology.coboundaries₂ (Rep.trivial R G R) := by
  rw [liftsToHeisenberg_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨-c, funext fun p => ?_⟩
    change -c p.2 - -c (p.1 * p.2) + -c p.1 = _
    rw [hc]
    abel
  · rintro ⟨c, hc⟩
    refine ⟨-c, fun a b => ?_⟩
    have h : c b - c (a * b) + c a = (f a).toAdd * (g b).toAdd := congrFun hc (a, b)
    rw [← h, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply]
    abel

end Group

section Lifts

/-- The parities of a map and itself lift: the cup square of the class modulo two of a map to the
circle vanishes. -/
theorem paritiesLift_self (u : C(X, Circle)) : ParitiesLift u u := fun x => by
  let w : FundamentalGroup X x → ℤ := fun γ =>
    (Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x γ)).toAdd
  refine liftsToHeisenberg_iff.2 ⟨fun γ => ((w γ * (w γ - 1) / 2 : ℤ) : ZMod 2), fun a b => ?_⟩
  have hw : w (a * b) = w a + w b := by
    simp only [w, map_mul, toAdd_mul]
  have h2 : ∀ n : ℤ, 2 * (n * (n - 1) / 2) = n * (n - 1) := fun n =>
    Int.mul_ediv_cancel' (even_iff_two_dvd.1 (Int.even_mul_pred_self n))
  have h : w (a * b) * (w (a * b) - 1) / 2 =
      w a * (w a - 1) / 2 + w b * (w b - 1) / 2 + w a * w b := by
    have := h2 (w a)
    have := h2 (w b)
    have := h2 (w (a * b))
    rw [hw] at this ⊢
    linarith [mul_comm (w a) (w b)]
  change ((w (a * b) * (w (a * b) - 1) / 2 : ℤ) : ZMod 2) = _
  rw [h, parity_apply, parity_apply]
  push_cast
  rfl

/-- A constant map has trivial parity. -/
theorem parity_const (x : X) (z : Circle) : parity x (.const X z) = 1 := MonoidHom.ext fun a => by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  obtain ⟨t, ht⟩ := Circle.exp_surjective z
  have h : parity x (.const X z) (FundamentalGroup.fromPath (.mk γ)) = .ofAdd ((0 : ℤ) : ZMod 2) :=
    parity_mk (.const X z) γ (.const I t) (fun _ => ht) (by simp)
  rw [hγ] at h
  exact h

/-- A constant map lifts together with every other map. -/
theorem paritiesLift_const (z : Circle) (v : C(X, Circle)) : ParitiesLift (.const X z) v :=
  fun x => liftsToHeisenberg_iff.2 ⟨0, fun a b => by simp [parity_const]⟩

/-- Lifting is inherited along continuous maps. -/
theorem ParitiesLift.comp {u v : C(Y, Circle)} (h : ParitiesLift u v) (f : C(X, Y)) :
    ParitiesLift (u.comp f) (v.comp f) := fun x => by
  obtain ⟨c, hc⟩ := liftsToHeisenberg_iff.1 (h (f x))
  refine liftsToHeisenberg_iff.2 ⟨fun γ => c (FundamentalGroup.map f x γ), fun a b => ?_⟩
  change c (FundamentalGroup.map f x (a * b)) = _
  rw [map_mul, hc, parity_comp, parity_comp]

/-- **The torus.**  The parities of its two projections to the circle do not lift: the loops that
turn once in one factor commute, while matrices with the parities `(1, 0)` and `(0, 1)` do not. -/
theorem not_paritiesLift_torus :
    ¬ ParitiesLift (ContinuousMap.fst : C(Circle × Circle, Circle)) ContinuousMap.snd := by
  intro h
  obtain ⟨c, hc⟩ := liftsToHeisenberg_iff.1 (h (Circle.exp 0, Circle.exp 0))
  let l : FundamentalGroup Circle (Circle.exp 0) :=
    FundamentalGroup.fromPath (.mk (Circle.loop 0 1))
  let e := FundamentalGroup.prodMulEquiv (Circle.exp 0) (Circle.exp 0)
  have h1 : ∀ p : FundamentalGroup Circle (Circle.exp 0) × FundamentalGroup Circle (Circle.exp 0),
      parity (Circle.exp 0, Circle.exp 0) (ContinuousMap.fst : C(Circle × Circle, Circle))
        (e.symm p) = parity (Circle.exp 0) (.id Circle) p.1 := fun p => by
    have hp : p = e (e.symm p) := (e.apply_symm_apply p).symm
    conv_rhs => rw [hp]
    rw [parity_apply, parity_apply, FundamentalGroup.map_id_apply]
    rfl
  have h2 : ∀ p : FundamentalGroup Circle (Circle.exp 0) × FundamentalGroup Circle (Circle.exp 0),
      parity (Circle.exp 0, Circle.exp 0) (ContinuousMap.snd : C(Circle × Circle, Circle))
        (e.symm p) = parity (Circle.exp 0) (.id Circle) p.2 := fun p => by
    have hp : p = e (e.symm p) := (e.apply_symm_apply p).symm
    conv_rhs => rw [hp]
    rw [parity_apply, parity_apply, FundamentalGroup.map_id_apply]
    rfl
  have hl : parity (Circle.exp 0) (.id Circle) l = .ofAdd ((1 : ℤ) : ZMod 2) := parity_id_loop 0 1
  have e1 := hc (e.symm (l, 1)) (e.symm (1, l))
  have e2 := hc (e.symm (1, l)) (e.symm (l, 1))
  rw [← map_mul, h1, h2] at e1 e2
  simp only [Prod.mk_mul_mk, mul_one, one_mul, hl, map_one, toAdd_one, toAdd_ofAdd, mul_zero,
    add_zero] at e1 e2
  rw [e1, add_comm (c _)] at e2
  simp at e2

end Lifts

section Cup

variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X]

/-- The unitriangular matrix with the entries `a`, `c`, `b` above the diagonal. -/
def unitriangular (a b c : R) : (Matrix (Fin 3) (Fin 3) R)ˣ where
  val := !![1, a, c; 0, 1, b; 0, 0, 1]
  inv := !![1, -a, a * b - c; 0, 1, -b; 0, 0, 1]
  val_inv := by
    have h : a * b - c + -(a * b) + c = 0 := by ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h]
  inv_val := by
    have h : c + -(a * b) + (a * b - c) = 0 := by ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h]

/-- Two classes of degree one of a path connected space with the same values on the loops at one
point are equal. -/
theorem eq_of_evalLoop_eq [PathConnectedSpace X] (x : X) {a b : singularCohomologyB R X R 1}
    (h : ∀ γ : Path x x,
      singularCohomologyB.evalLoop R R γ a = singularCohomologyB.evalLoop R R γ b) : a = b := by
  refine (singularCohomologyOneEquivHom R X R x).injective (AddMonoidHom.ext fun p => ?_)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p.toMul)
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨β, rfl⟩ := singularCohomologyB.exists_mk_eq b
  have hp : p = Additive.ofMul (FundamentalGroup.fromPath (.mk γ)) := by rw [hγ]; rfl
  rw [hp]
  exact h γ

/-- The coboundary of a cochain of degree one on a triangle. -/
theorem singularCoboundary_one_apply (φ : singularCochain X R 1)
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) : singularCoboundary R X R 1 φ τ =
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) - φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) +
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) := by
  simp [singularCoboundary, Fin.sum_univ_three, sub_eq_add_neg]

/-- The path of the singular simplex of a path. -/
theorem conjLoopClass_ofPath [PathConnectedSpace X] {x : X} (γ : Path x x) :
    Hurewicz.conjLoopClass x (Hurewicz.simplexPath (SingularSimplex.ofPath γ)) =
      Hurewicz.conjLoopClass x γ := by
  refine Hurewicz.conjLoopClass_congr x _ _ fun t => ?_
  refine (SingularSimplex.toMap_ofPath γ (stdSimplexHomeomorphUnitInterval.symm t)).trans ?_
  exact congrArg γ (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)

/-- **Dwyer's criterion in singular cohomology.**  Let `a` and `b` be classes of degree one of a
path connected space.  The homomorphisms of the fundamental group given by their values on loops
lift to the Heisenberg group exactly when the cup product of `a` and `b` vanishes. -/
theorem liftsToHeisenberg_iff_cupProductB_eq_zero [PathConnectedSpace X] {x : X}
    {a b : singularCohomologyB R X R 1} {f g : FundamentalGroup X x →* Multiplicative R}
    (hf : ∀ γ : Path x x,
      (f (FundamentalGroup.fromPath (.mk γ))).toAdd = singularCohomologyB.evalLoop R R γ a)
    (hg : ∀ γ : Path x x,
      (g (FundamentalGroup.fromPath (.mk γ))).toAdd = singularCohomologyB.evalLoop R R γ b) :
    LiftsToHeisenberg f g ↔ cupProductB (LinearMap.mul R R) a b = 0 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := liftsToHeisenberg_iff.1 h
    let L : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → FundamentalGroup X x := fun e =>
      Hurewicz.conjLoopClass x (Hurewicz.simplexPath e)
    have hL : ∀ τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌,
        L ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
          L ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
            L ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) :=
      Hurewicz.conjLoopClass_triangle x
    have key : ∀ (k : FundamentalGroup X x →* Multiplicative R) (d : singularCohomologyB R X R 1),
        (∀ γ : Path x x, (k (FundamentalGroup.fromPath (.mk γ))).toAdd =
          singularCohomologyB.evalLoop R R γ d) →
        ∃ φ : singularCocyclesB R X R 1, Submodule.Quotient.mk φ = d ∧
          ∀ e, (φ : singularCochain X R 1) e = (k (L e)).toAdd := by
      intro k d hk
      have hφ : (fun e => (k (L e)).toAdd : singularCochain X R 1) ∈ singularCocyclesB R X R 1 := by
        rw [singularCocycles_one_eq]
        intro τ
        simp only [hL, map_mul, toAdd_mul]
        abel
      refine ⟨⟨_, hφ⟩, eq_of_evalLoop_eq x fun γ => ?_, fun e => rfl⟩
      rw [singularCohomologyB.evalLoop_mk, ← hk]
      change (k (L (SingularSimplex.ofPath γ))).toAdd = _
      rw [show L (SingularSimplex.ofPath γ) = _ from conjLoopClass_ofPath γ,
        Hurewicz.conjLoopClass_loop]
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
      abel
    obtain ⟨α, rfl, hα⟩ := key f a hf
    obtain ⟨β, rfl, hβ⟩ := key g b hg
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨fun e => c (L e) - (f (L e)).toAdd * (g (L e)).toAdd, funext fun τ => ?_⟩
    have hcup := TorusCup.cochainCup_one_one_apply (LinearMap.mul R R)
      (α : singularCochain X R 1) (β : singularCochain X R 1) τ
    refine (singularCoboundary_one_apply _ τ).trans (Eq.trans ?_ hcup.symm)
    simp only [hα, hβ, hL, hc, map_mul, toAdd_mul, LinearMap.mul_apply']
    ring
  · intro h
    obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq a
    obtain ⟨β, rfl⟩ := singularCohomologyB.exists_mk_eq b
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    have hcocycle : ∀ (φ : singularCocyclesB R X R 1) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌),
        (φ : singularCochain X R 1) ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
          (φ : singularCochain X R 1) ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) +
            (φ : singularCochain X R 1) ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) := fun φ τ => by
      have h0 := (singularCoboundary_one_apply (φ : singularCochain X R 1) τ).symm.trans
        (congrFun φ.2 τ)
      rw [Pi.zero_apply, sub_add_eq_add_sub, sub_eq_zero] at h0
      exact h0.symm
    obtain ⟨θ, hθ⟩ := FundamentalGroup.exists_hom_of_triangle x
      (fun e => unitriangular ((α : singularCochain X R 1) e) ((β : singularCochain X R 1) e)
        (ψ e + (α : singularCochain X R 1) e * (β : singularCochain X R 1) e)) fun τ => by
      have h1 := (singularCoboundary_one_apply ψ τ).symm.trans ((congrFun hψ τ).trans
        (TorusCup.cochainCup_one_one_apply (LinearMap.mul R R) (α : singularCochain X R 1)
          (β : singularCochain X R 1) τ))
      rw [LinearMap.mul_apply'] at h1
      refine Units.ext (Matrix.ext fun i j => ?_)
      rw [Units.val_mul]
      simp only [unitriangular, hcocycle, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp
      · exact add_comm _ _
      · linear_combination -h1
      · exact add_comm _ _
    refine ⟨(Units.coeHom _).comp θ, fun p => ?_⟩
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
    have hp : p = FundamentalGroup.fromPath (.mk γ) := by rw [hγ]
    have hs : Hurewicz.pathSimplex γ = SingularSimplex.ofPath γ :=
      SingularSimplex.ext_toMap fun s => (SingularSimplex.toMap_ofPath γ s).symm
    refine ⟨ψ (SingularSimplex.ofPath γ) + (α : singularCochain X R 1) (SingularSimplex.ofPath γ) *
      (β : singularCochain X R 1) (SingularSimplex.ofPath γ), ?_⟩
    rw [hp, hf, hg, singularCohomologyB.evalLoop_mk, singularCohomologyB.evalLoop_mk,
      MonoidHom.comp_apply, hθ, hs]
    rfl

end Cup

/-- The parity does not change when a loop is carried along a path to another base point. -/
theorem parity_mulEquivOfPath {x y : X} (p : Path x y) (u : C(X, Circle))
    (γ : FundamentalGroup X x) :
    parity y u (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ) = parity x u γ := by
  rw [parity_apply, parity_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    Circle.fundamentalGroupEquiv_mulEquivOfPath]

/-- The parities of a map are the values on loops of one class in `H¹(X; ℤ/2)`. -/
theorem existsUnique_class [PathConnectedSpace X] (u : C(X, Circle)) :
    ∃! a : singularCohomologyB (ZMod 2) X (ZMod 2) 1, ∀ (x : X) (γ : Path x x),
      (parity x u (FundamentalGroup.fromPath (.mk γ))).toAdd =
        singularCohomologyB.evalLoop (ZMod 2) (ZMod 2) γ a := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine ⟨(singularCohomologyOneEquivHom (ZMod 2) X (ZMod 2) x₀).symm
    (AddMonoidHom.toMultiplicativeRight.symm (parity x₀ u)), fun x γ => ?_, fun b hb => ?_⟩
  · rw [singularCohomologyB.evalLoop_equivHom_symm x₀ _ γ (PathConnectedSpace.somePath x x₀),
      ← parity_mulEquivOfPath (PathConnectedSpace.somePath x x₀)]
    rfl
  · refine eq_of_evalLoop_eq x₀ fun γ => ?_
    rw [← hb, singularCohomologyB.evalLoop_equivHom_symm x₀ _ γ (PathConnectedSpace.somePath x₀ x₀)]
    exact (congrArg Multiplicative.toAdd (parity_mulEquivOfPath _ u _)).symm

/-- **The cup product of maps to the circle modulo two.**  The parities of two maps lift exactly
when the cup product of their classes in `H¹(X; ℤ/2)` vanishes. -/
theorem paritiesLift_iff_cupProductB_eq_zero [PathConnectedSpace X] {u v : C(X, Circle)}
    {a b : singularCohomologyB (ZMod 2) X (ZMod 2) 1}
    (ha : ∀ (x : X) (γ : Path x x), (parity x u (FundamentalGroup.fromPath (.mk γ))).toAdd =
      singularCohomologyB.evalLoop (ZMod 2) (ZMod 2) γ a)
    (hb : ∀ (x : X) (γ : Path x x), (parity x v (FundamentalGroup.fromPath (.mk γ))).toAdd =
      singularCohomologyB.evalLoop (ZMod 2) (ZMod 2) γ b) :
    ParitiesLift u v ↔ cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) a b = 0 := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  exact ⟨fun h => (liftsToHeisenberg_iff_cupProductB_eq_zero (ha x₀) (hb x₀)).1 (h x₀),
    fun h x => (liftsToHeisenberg_iff_cupProductB_eq_zero (ha x) (hb x)).2 h⟩

end Published2.Bruschlinsky.ParityTest
