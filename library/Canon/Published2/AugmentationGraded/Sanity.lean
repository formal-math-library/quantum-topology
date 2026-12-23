/-
Tests of the augmentation quotients and of the completed associated graded algebra of a group
algebra.
-/
import Canon.Braid.DiagramClass
import Canon.GroupTheory.AugmentationGradedRing
import Canon.Published2.AugmentationGraded

/-!
# Tests of the associated graded algebra of a group algebra

`I` is the augmentation ideal of `k[G]`.

* `pieceZeroEquiv`: the augmentation identifies `k[G] / I` with `k`.
* `piece_succ_subsingleton`: for the trivial group `Iⁿ / Iⁿ⁺¹` vanishes for `n ≥ 1`.
* `component_bijective`, `component_cls`, `component_cls_of_ne`, `cls_mul`: the completed algebra is
  the product of the modules `Iⁿ / Iⁿ⁺¹`, and the product of two classes is the class of the
  product.
* `pieceIntEquiv`: over the integers the quotients are the graded pieces
  `Group.augmentationGraded.piece` of the integral group ring.
* `diagramClass_codomain`: the canonical map `Braid.diagramClass` from the chord diagrams takes its
  values in the augmentation quotients of the pure braid group.
* `generator_pow_ne_zero`, `nontrivial_piece_one`: for the infinite cyclic group with generator `t`,
  the class of `(t - 1)ⁿ` in degree `n` is not zero.
* `algebraMap_bijective_zmod_two`, `card_completedAlgebra_zmod_two`: for the group of order two and
  coefficients modulo three the completed algebra consists of the scalars.
-/

namespace Published2.AugmentationGradedSanity

open MonoidAlgebra GroupAlgebra AugmentationGraded

noncomputable section

variable {k : Type*} [CommRing k] {G : Type*} [Group G]

/-- The class of an element of `Iⁿ` in `Iⁿ / Iⁿ⁺¹`. -/
def pieceMk (n : ℕ) : ↥(augPow k G n) →ₗ[k] Piece k G n :=
  Submodule.mkQ _ ∘ₗ
    (LinearEquiv.ofEq _ _ (augmentationIdeal_pow_restrictScalars n).symm).toLinearMap

/-- The class of an element of `Iⁿ` vanishes exactly if the element lies in `Iⁿ⁺¹`. -/
theorem pieceMk_eq_zero_iff (n : ℕ) (x : ↥(augPow k G n)) :
    pieceMk n x = 0 ↔ (x : MonoidAlgebra k G) ∈ augPow k G (n + 1) := by
  rw [pieceMk, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (x : MonoidAlgebra k G) ∈ (augmentationIdealB k G ^ (n + 1)).restrictScalars k ↔ _
  rw [augmentationIdeal_pow_restrictScalars]

/-- Every class is the class of an element. -/
theorem pieceMk_surjective (n : ℕ) : Function.Surjective (pieceMk (k := k) (G := G) n) :=
  (Submodule.mkQ_surjective _).comp (LinearEquiv.surjective _)

/-- The augmentation identifies the quotient `k[G] / I` of degree zero with `k`. -/
def pieceZeroEquiv : Piece k G 0 ≃ₗ[k] k :=
  LinearEquiv.symm <| LinearEquiv.ofBijective
    (pieceMk 0 ∘ₗ (Algebra.linearMap k (MonoidAlgebra k G)).codRestrict (augPow k G 0)
      fun _ => Submodule.mem_top) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      rw [LinearMap.comp_apply, pieceMk_eq_zero_iff, zero_add, augPow_one, mem_augSub] at ha
      exact ((aug k G).commutes a).symm.trans ha
    · intro y
      obtain ⟨x, rfl⟩ := pieceMk_surjective 0 y
      refine ⟨aug k G x, ?_⟩
      rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, pieceMk_eq_zero_iff, zero_add,
        augPow_one, mem_augSub]
      change aug k G (algebraMap k _ (aug k G x) - x) = 0
      rw [map_sub, AlgHom.commutes]
      exact sub_self _

/-- For the trivial group the quotients of positive degree vanish. -/
theorem piece_succ_subsingleton [Subsingleton G] (n : ℕ) : Subsingleton (Piece k G (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨x, rfl⟩ := pieceMk_surjective (n + 1) y
  have hI : augSub k G = ⊥ := by
    rw [augSub_eq_span, Submodule.span_eq_bot]
    rintro _ ⟨g, rfl⟩
    rw [Subsingleton.elim g 1]
    exact sub_self _
  have hx : (x : MonoidAlgebra k G) = 0 := by
    have h := augPow_le_augSub k G n.succ_ne_zero x.2
    rwa [hI, Submodule.mem_bot] at h
  rw [pieceMk_eq_zero_iff, hx]
  exact zero_mem _

variable (k G) in
/-- The component of degree `n` of an element of the completed associated graded algebra: the class
in `Iⁿ / Iⁿ⁺¹` of the term of degree `n` of a series that represents the element. -/
def component (n : ℕ) : CompletedAlgebra k G →ₗ[k] Piece k G n :=
  Submodule.liftQ ((reesIdeal k G).restrictScalars k)
      (pieceMk n ∘ₗ LinearMap.proj n ∘ₗ (GradedCompletion.equivPi (augPow k G)).toLinearMap)
      (fun _ hx => LinearMap.mem_ker.2 ((pieceMk_eq_zero_iff n _).2 (hx n))) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k (reesIdeal k G)).symm.toLinearMap

/-- The component of degree `n` of the class of a series is the class of the term of degree `n`. -/
theorem component_mk (n : ℕ) (x : ↥(GradedCompletion (augPow k G))) :
    component k G n (Ideal.Quotient.mk (reesIdeal k G) x) =
      pieceMk n (GradedCompletion.equivPi (augPow k G) x n) :=
  rfl

/-- The completed associated graded algebra is the product of the quotients `Iⁿ / Iⁿ⁺¹`: its
elements correspond to the families of components. -/
theorem component_bijective :
    Function.Bijective fun (x : CompletedAlgebra k G) (n : ℕ) => component k G n x := by
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.Quotient.eq.2 fun n => ?_
    have hn : component k G n (Ideal.Quotient.mk _ x) = component k G n (Ideal.Quotient.mk _ y) :=
      congrFun h n
    rw [component_mk, component_mk, ← sub_eq_zero, ← map_sub, pieceMk_eq_zero_iff] at hn
    exact hn
  · intro y
    choose x hx using fun n => pieceMk_surjective n (y n)
    refine ⟨Ideal.Quotient.mk _ ((GradedCompletion.equivPi (augPow k G)).symm x),
      funext fun n => ?_⟩
    change component k G n _ = _
    rw [component_mk, LinearEquiv.apply_symm_apply, hx n]

/-- The component of degree `n` of the class of `x ∈ Iⁿ` is the class of `x` in `Iⁿ / Iⁿ⁺¹`. -/
theorem component_cls (n : ℕ) (x : ↥(augPow k G n)) :
    component k G n (cls k G n x) = pieceMk n x :=
  congrArg (pieceMk n) (Subtype.ext (GradedCompletion.component_ofHomogeneous_self _ _))

/-- The components of the class of `x ∈ Iⁿ` in the degrees other than `n` vanish. -/
theorem component_cls_of_ne {m n : ℕ} (h : m ≠ n) (x : ↥(augPow k G n)) :
    component k G m (cls k G n x) = 0 := by
  refine (pieceMk_eq_zero_iff m _).2 ?_
  change GradedCompletion.component (augPow k G) m (GradedCompletion.ofHomogeneous _ n x) ∈ _
  rw [GradedCompletion.component_ofHomogeneous, if_neg h]
  exact zero_mem _

/-- The product of the classes of `x ∈ Iᵃ` and `y ∈ Iᵇ` is the class of `x y` in degree `a + b`. -/
theorem cls_mul {a b : ℕ} (x : ↥(augPow k G a)) (y : ↥(augPow k G b)) :
    (cls k G a x * cls k G b y : CompletedAlgebra k G) =
      cls k G (a + b) ⟨(x : MonoidAlgebra k G) * y, mul_mem_augPow_add x.2 y.2⟩ :=
  cls_mul_cls x y

variable (G) in
/-- Over the integers the augmentation quotients are the graded pieces of the integral group ring,
by the identity on representatives. -/
def pieceIntEquiv (n : ℕ) : Piece ℤ G n ≃+ Group.augmentationGraded.piece G n :=
  AddEquiv.refl _

/-- The canonical map from the chord diagrams with `n` chords on `m` strands takes its values in
the `n`-th augmentation quotient of the pure braid group. -/
theorem diagramClass_codomain (m n : ℕ) :
    ∃ f : ↥(ChordDiagram.HorizontalAlgebra.gradedPart k m n) →ₗ[k]
      Piece k ↥(Braid.PureBraidGroup m) n, f = Braid.diagramClass k m n :=
  ⟨Braid.diagramClass k m n, rfl⟩

/-- The `n`-th power of an element of the augmentation ideal lies in the `n`-th power of the
ideal. -/
theorem pow_mem_augPow {x : MonoidAlgebra k G} (hx : x ∈ augPow k G 1) (n : ℕ) :
    x ^ n ∈ augPow k G n := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih => exact pow_succ x n ▸ mul_mem_augPow_add ih hx

/-- For the infinite cyclic group with generator `t`, the class of `(t - 1)ⁿ` in `Iⁿ / Iⁿ⁺¹` is not
zero: the algebra map to the power series that takes `t` to `1 + X` takes `Iⁿ⁺¹` to multiples of
`Xⁿ⁺¹`. -/
theorem generator_pow_ne_zero [Nontrivial k] (n : ℕ)
    (h : (single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) - 1) ^ n ∈
      augPow k (Multiplicative ℤ) n) :
    pieceMk n ⟨_, h⟩ ≠ 0 := by
  have hu : IsUnit (1 + PowerSeries.X : PowerSeries k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  obtain ⟨u, hu⟩ := hu
  let φ : MonoidAlgebra k (Multiplicative ℤ) →ₐ[k] PowerSeries k :=
    MonoidAlgebra.lift k (PowerSeries k) (Multiplicative ℤ)
      ((Units.coeHom (PowerSeries k)).comp (zpowersHom _ u))
  have hφt : φ (single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) - 1) = PowerSeries.X := by
    rw [map_sub, map_one φ, MonoidAlgebra.lift_single, one_smul]
    change ((u ^ (1 : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) - 1 = PowerSeries.X
    rw [zpow_one, hu, add_sub_cancel_left]
  have hI : ∀ x ∈ augSub k (Multiplicative ℤ), PowerSeries.X ∣ φ x := by
    intro x hx
    rw [augSub_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [PowerSeries.X_dvd_iff, map_sub, map_one, MonoidAlgebra.lift_single, one_smul, map_sub,
        map_one, sub_eq_zero]
      have hc : Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom u = 1 := by
        ext
        simp [hu]
      have hz := map_zpow (Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom) u g.toAdd
      rw [hc, one_zpow] at hz
      exact congrArg Units.val hz
    | zero => rw [map_zero]; exact dvd_zero _
    | add x y _ _ hx hy => rw [map_add]; exact dvd_add hx hy
    | smul a x _ hx => rw [map_smul, PowerSeries.smul_eq_C_mul]; exact hx.mul_left _
  have hpow : ∀ m, ∀ x ∈ augPow k (Multiplicative ℤ) m, PowerSeries.X ^ m ∣ φ x := by
    intro m
    induction m with
    | zero => exact fun x _ => by rw [pow_zero]; exact one_dvd _
    | succ m ih =>
      intro x hx
      rw [augPow_succ] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        rw [map_mul, pow_succ']
        exact mul_dvd_mul (hI a ha) (ih b hb)
      | add y _ z _ hy hz => rw [map_add]; exact dvd_add hy hz
  intro h0
  rw [pieceMk_eq_zero_iff] at h0
  have h1 := hpow _ _ h0
  rw [map_pow, hφt, PowerSeries.X_pow_dvd_iff] at h1
  exact one_ne_zero ((PowerSeries.coeff_X_pow_self n).symm.trans (h1 n n.lt_succ_self))

/-- For the infinite cyclic group `I / I²` is not zero. -/
theorem nontrivial_piece_one : Nontrivial (Piece ℚ (Multiplicative ℤ) 1) :=
  ⟨_, 0, generator_pow_ne_zero (k := ℚ) 1
    (pow_mem_augPow (by rw [augPow_one]; exact single_sub_one_mem _) 1)⟩

/-- For the group of order two and coefficients modulo three `I = I²`, so that all powers of `I` are
equal. -/
theorem augPow_le_augPow_succ (n : ℕ) :
    augPow (ZMod 3) (Multiplicative (ZMod 2)) (n + 1) ≤
      augPow (ZMod 3) (Multiplicative (ZMod 2)) (n + 2) := by
  induction n with
  | zero =>
    have hg : ∀ g : Multiplicative (ZMod 2), g * g = 1 := by decide
    rw [zero_add, augPow_one, augSub_eq_span, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    have h3 : (3 : ZMod 3) = 0 := rfl
    have h : (single g (1 : ZMod 3) - 1 : MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))) =
        (single g 1 - 1) * (single g 1 - 1) := by
      have h0 : (3 : ZMod 3) • (single g (1 : ZMod 3) - 1 :
          MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))) = 0 := by rw [h3, zero_smul]
      rw [sub_mul, mul_sub, single_mul_single, hg, mul_one, ← MonoidAlgebra.one_def, one_mul,
        mul_one, ← sub_eq_zero, ← h0]
      module
    change (single g (1 : ZMod 3) - 1 : MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))) ∈ _
    rw [h]
    exact mul_mem_augPow_succ (single_sub_one_mem g)
      (by rw [augPow_one]; exact single_sub_one_mem g)
  | succ n ih => exact mul_le_mul_right ih _

/-- For the group of order two and coefficients modulo three the completed associated graded algebra
consists of the scalars. -/
theorem algebraMap_bijective_zmod_two : Function.Bijective
    (algebraMap (ZMod 3) (CompletedAlgebra (ZMod 3) (Multiplicative (ZMod 2)))) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h := Ideal.Quotient.eq_zero_iff_mem.1 ha 0
    rw [GradedCompletion.component_algebraMap, if_pos rfl, augPow_one, mem_augSub,
      AlgHom.commutes] at h
    exact h
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨aug (ZMod 3) _ (GradedCompletion.component _ 0 x), ?_⟩
    change Ideal.Quotient.mk _ (algebraMap (ZMod 3) _ _) = _
    refine Ideal.Quotient.eq.2 fun n => ?_
    rw [map_sub, GradedCompletion.component_algebraMap]
    cases n with
    | zero =>
      rw [if_pos rfl, augPow_one, mem_augSub, map_sub, AlgHom.commutes]
      exact sub_self _
    | succ n =>
      rw [if_neg n.succ_ne_zero, zero_sub]
      exact neg_mem (augPow_le_augPow_succ n (GradedCompletion.component_mem _ x))

/-- For the group of order two and coefficients modulo three the completed associated graded algebra
has three elements. -/
theorem card_completedAlgebra_zmod_two :
    Nat.card (CompletedAlgebra (ZMod 3) (Multiplicative (ZMod 2))) = 3 :=
  (Nat.card_congr (Equiv.ofBijective _ algebraMap_bijective_zmod_two).symm).trans (Nat.card_zmod 3)

end

end Published2.AugmentationGradedSanity
