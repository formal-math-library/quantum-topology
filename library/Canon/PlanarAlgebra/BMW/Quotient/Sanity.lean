/-
Tests for the planar algebra BMW as a quotient of the universal planar algebra.
-/
import Canon.PlanarAlgebra.BMW.Quotient
import Canon.PlanarAlgebra.BMW.Sanity
import Canon.Lemmas.BMWPlanar.QuotientModel
import Canon.Lemmas.PlanarAlgebra.TensorOperations

/-!
# Tests for the planar algebra BMW

The example is the family of algebras presented by the relations (i) to (v), with its quotient
maps and its maps adding a string (`isBMW_presented`).  Any two families with the property are
isomorphic, by isomorphisms that respect the classes of tangles and the maps between the levels
(`IsBMW.exists_algEquiv`), and a homomorphism out of a level is determined by its values on the
classes of tangles (`IsBMW.algHom_ext`), so that the isomorphisms are unique.

In every family with the property the relations hold (`IsBMW.map_combination` and the special
cases after it).  When `x` is invertible, level `n ≥ 1` has dimension `1 · 3 · 5 ⋯ (2 n - 1)`
and is the Birman–Murakami–Wenzl algebra, and a closed string beside a string is
`(a + a⁻¹) / x - 1` times the string.  No value of a closed string is imposed at level 0: there
the closed string is not a multiple of the empty network, the map from level 0 to level 1 is not
injective, and the closed networks form a space of dimension one only after a string is added:
every closed network beside a string is a multiple of the string
(`IsBMW.exists_incl_map_eq_algebraMap`), and from level 1 on the maps between the levels are
injective (`IsBMW.injective_incl`), so that the levels form an increasing union whose closed
networks are the image of level 0 in level 1.  For `x = 0` and `a + a⁻¹ ≠ 0` the levels with at
least one string are zero (`IsBMW.subsingleton_of_x_eq_zero`).

The zero family, the universal planar algebra itself and the family in which a closed string is
given a non-zero value beside the relations do not have the property, and the parameter `a` can
be read off from a family that has it.
-/

namespace PlanarAlgebraB

namespace BMW

/-! ### The example -/

/-- The example: the algebras presented by the relations (i) to (v), with the quotient maps and
the maps adding a string on the right, are the planar algebra BMW. -/
theorem isBMW_presented (a : ℂˣ) (x : ℂ) :
    IsBMW a x (P := fun n => Presented ℂ (relations a x) n) (Presented.incl ℂ (relations a x))
      (Presented.mk ℂ (relations a x)) where
  surjective := Presented.mk_surjective ℂ _
  map_eq_zero_iff := Presented.mk_eq_zero_iff_mem_generatedIdeal _
  map_addStrand n T := (Presented.incl_mk_of_tangle ℂ _ n T).symm

section Model

variable {a : ℂˣ} {x : ℂ} {P : ℕ → Type*} [∀ n, Ring (P n)] [∀ n, Algebra ℂ (P n)]
  {incl : ∀ n, P n →ₐ[ℂ] P (n + 1)}
  {π : ∀ n, MonoidAlgebra ℂ (TangleB Label false n n) →ₐ[ℂ] P n}

/-! ### Uniqueness -/

/-- Two combinations of tangles have the same class in a family that is the planar algebra BMW
exactly when they have the same class in the algebra presented by the relations. -/
theorem IsBMW.map_eq_map_iff (h : IsBMW a x incl π) (n : ℕ)
    (y z : MonoidAlgebra ℂ (TangleB Label false n n)) :
    π n y = π n z ↔
      Presented.mk ℂ (relations a x) n y = Presented.mk ℂ (relations a x) n z := by
  rw [← sub_eq_zero, ← map_sub, h.map_eq_zero_iff, ← Presented.mk_eq_zero_iff_mem_generatedIdeal,
    map_sub, sub_eq_zero]

/-- A homomorphism out of a level of the planar algebra BMW is determined by its values on the
classes of the tangles. -/
theorem IsBMW.algHom_ext (h : IsBMW a x incl π) {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (f g : P n →ₐ[ℂ] A)
    (hfg : ∀ T : TangleB Label false n n,
      f (π n (MonoidAlgebra.of ℂ _ T)) = g (π n (MonoidAlgebra.of ℂ _ T))) : f = g := by
  refine AlgHom.ext fun p => ?_
  obtain ⟨y, rfl⟩ := h.surjective n p
  induction y using MonoidAlgebra.induction_on with
  | of T => exact hfg T
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | smul c y hy => rw [map_smul, map_smul, map_smul, hy]

/-- The planar algebra BMW is unique: two families with the property are isomorphic level by
level, by isomorphisms that take classes of tangles to classes of tangles and commute with the
maps between the levels. -/
theorem IsBMW.exists_algEquiv {Q : ℕ → Type*} [∀ n, Ring (Q n)] [∀ n, Algebra ℂ (Q n)]
    {incl' : ∀ n, Q n →ₐ[ℂ] Q (n + 1)}
    {π' : ∀ n, MonoidAlgebra ℂ (TangleB Label false n n) →ₐ[ℂ] Q n}
    (h : IsBMW a x incl π) (h' : IsBMW a x incl' π') :
    ∃ e : ∀ n, P n ≃ₐ[ℂ] Q n, (∀ n y, e n (π n y) = π' n y) ∧
      ∀ n p, e (n + 1) (incl n p) = incl' n (e n p) := by
  choose e₁ he₁ using fun n =>
    Presented.exists_algEquiv_of_map_eq_zero_iff (π n) (h.surjective n) (h.map_eq_zero_iff n)
  choose e₂ he₂ using fun n =>
    Presented.exists_algEquiv_of_map_eq_zero_iff (π' n) (h'.surjective n) (h'.map_eq_zero_iff n)
  have key : ∀ n y, ((e₁ n).trans (e₂ n).symm) (π n y) = π' n y := fun n y => by
    rw [AlgEquiv.trans_apply, he₁, AlgEquiv.symm_apply_eq, he₂]
  refine ⟨fun n => (e₁ n).trans (e₂ n).symm, key, fun n p => ?_⟩
  have e : ((((e₁ (n + 1)).trans (e₂ (n + 1)).symm : P (n + 1) ≃ₐ[ℂ] Q (n + 1)) :
      P (n + 1) →ₐ[ℂ] Q (n + 1)).comp (incl n)) =
      (incl' n).comp (((e₁ n).trans (e₂ n).symm : P n ≃ₐ[ℂ] Q n) : P n →ₐ[ℂ] Q n) := by
    refine h.algHom_ext _ _ fun T => ?_
    show ((e₁ (n + 1)).trans (e₂ (n + 1)).symm) (incl n (π n (MonoidAlgebra.of ℂ _ T))) =
      incl' n (((e₁ n).trans (e₂ n).symm) (π n (MonoidAlgebra.of ℂ _ T)))
    rw [← h.map_addStrand, key, key, h'.map_addStrand]
  exact DFunLike.congr_fun e p

/-! ### The relations -/

/-- Every relation of (i) to (v) holds in the planar algebra BMW. -/
theorem IsBMW.map_combination (h : IsBMW a x incl π)
    {p : ℕ × List (ℂ × List (Slice Label))} (hp : p ∈ relationList a x) :
    π p.1 (combination p.1 p.2) = 0 := by
  have h0 := mk_combination a x hp
  rw [← map_zero (Presented.mk ℂ (relations a x) p.1)] at h0
  rw [← map_zero (π p.1)]
  exact (h.map_eq_map_iff _ _ _).2 h0

/-- Relation (i) in the planar algebra BMW: `R` above `Q` is the unit. -/
theorem IsBMW.map_R_mul_map_Q (h : IsBMW a x incl π) :
    π 2 (MonoidAlgebra.of ℂ _ (place Label.R 2 0)) *
      π 2 (MonoidAlgebra.of ℂ _ (place Label.Q 2 0)) = 1 := by
  rw [← map_mul, ← map_one (π 2), h.map_eq_map_iff, map_mul, map_one]
  exact mk_R_mul_mk_Q a x

/-- Relation (v) in the planar algebra BMW: `R + Q` is `x` times the sum of the unit and the
cup above the cap. -/
theorem IsBMW.map_R_add_map_Q (h : IsBMW a x incl π) :
    π 2 (MonoidAlgebra.of ℂ _ (place Label.R 2 0)) +
        π 2 (MonoidAlgebra.of ℂ _ (place Label.Q 2 0)) =
      x • (1 + π 2 (MonoidAlgebra.of ℂ _ (TangleB.jonesE 2 1))) := by
  have e : π 2 (MonoidAlgebra.of ℂ _ (place Label.R 2 0) +
        MonoidAlgebra.of ℂ _ (place Label.Q 2 0)) =
      π 2 (x • (1 + MonoidAlgebra.of ℂ _ (TangleB.jonesE 2 1))) := by
    rw [h.map_eq_map_iff, map_add, map_smul, map_add, map_one]
    exact mk_R_add_mk_Q a x
  rw [map_add, map_smul, map_add, map_one] at e
  exact e

/-- Relation (iii) in the planar algebra BMW: `R` with its last string closed around the right
is `a` times a string, and `Q` closed likewise is `a⁻¹` times a string. -/
theorem IsBMW.map_closeRight_place (h : IsBMW a x incl π) :
    π 1 (MonoidAlgebra.of ℂ _ (TangleB.closeRight (a := 1) (b := 1) (place Label.R 2 0))) =
        algebraMap ℂ _ (a : ℂ) ∧
      π 1 (MonoidAlgebra.of ℂ _ (TangleB.closeRight (a := 1) (b := 1) (place Label.Q 2 0))) =
        algebraMap ℂ _ ((a⁻¹ : ℂˣ) : ℂ) := by
  rw [← AlgHom.commutes (π 1), ← AlgHom.commutes (π 1), h.map_eq_map_iff, h.map_eq_map_iff,
    AlgHom.commutes, AlgHom.commutes]
  exact mk_closeRight_place a x

/-- For `x = 0` relation (v) reads `R + Q = 0` in the planar algebra BMW. -/
theorem IsBMW.map_R_add_map_Q_of_x_eq_zero (h : IsBMW a 0 incl π) :
    π 2 (MonoidAlgebra.of ℂ _ (place Label.R 2 0)) +
      π 2 (MonoidAlgebra.of ℂ _ (place Label.Q 2 0)) = 0 := by
  rw [h.map_R_add_map_Q, zero_smul]

/-- The planar algebra BMW can be zero, as the source remarks: for `x = 0` and `a + a⁻¹ ≠ 0`
closing the last string in (v) makes `a + a⁻¹` times the string zero, so that every level with
at least one string is the zero algebra. -/
theorem IsBMW.subsingleton_of_x_eq_zero (h : IsBMW a 0 incl π)
    (ha : (a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) ≠ 0) {n : ℕ} (hn : 1 ≤ n) : Subsingleton (P n) := by
  have s : π 1 (MonoidAlgebra.of ℂ _
        (TangleB.closeRight (a := 1) (b := 1) (place Label.R 2 0))) +
      π 1 (MonoidAlgebra.of ℂ _
        (TangleB.closeRight (a := 1) (b := 1) (place Label.Q 2 0))) = 0 := by
    rw [← map_add, ← map_zero (π 1), h.map_eq_map_iff, map_add, map_zero,
      ← Presented.closeRight_mk_of, ← Presented.closeRight_mk_of, ← map_add,
      mk_R_add_mk_Q_of_x_eq_zero, map_zero]
  rw [h.map_closeRight_place.1, h.map_closeRight_place.2, ← map_add] at s
  have h1 : (0 : P 1) = 1 := by
    have e := congrArg (fun p : P 1 => ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ))⁻¹ • p) s
    simp only [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ ha, one_smul,
      smul_zero] at e
    exact e.symm
  have hall : ∀ m, 1 ≤ m → (0 : P m) = 1 := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact h1
    | succ m _ ih => rw [← map_zero (incl m), ih, map_one]
  exact subsingleton_of_zero_eq_one (hall n hn)

/-! ### No value of a closed string is imposed -/

/-- No consequence of the relations involves the empty network: on a combination of closed
networks that vanishes in the planar algebra BMW the coefficient of the empty network is
zero. -/
theorem IsBMW.coeff_one_eq_zero (h : IsBMW a x incl π)
    {y : MonoidAlgebra ℂ (TangleB Label false 0 0)} (hy : π 0 y = 0) : y.coeff 1 = 0 := by
  rw [← map_zero (π 0), h.map_eq_map_iff, map_zero] at hy
  exact coeff_one_eq_zero_of_mk_eq_zero a x hy

/-- The closed networks of the planar algebra BMW are not zero. -/
theorem IsBMW.nontrivial_zero (h : IsBMW a x incl π) : Nontrivial (P 0) := by
  refine ⟨⟨1, 0, fun h1 => ?_⟩⟩
  have h0 : π 0 1 = 0 := by rw [map_one, h1]
  have h2 := h.coeff_one_eq_zero h0
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
  exact one_ne_zero h2

/-- No relation gives the closed string a value: in the planar algebra BMW the closed string is
not a non-zero multiple of the empty network. -/
theorem IsBMW.map_closeRight_one_ne (h : IsBMW a x incl π) {c : ℂ} (hc : c ≠ 0) :
    π 0 (MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1))) ≠
      algebraMap ℂ _ c := by
  intro e
  have h0 : π 0 (MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ c) = 0 := by
    rw [map_sub, e, AlgHom.commutes, sub_self]
  have h1 := h.coeff_one_eq_zero h0
  have hne : TangleB.closeRight (1 : TangleB Label false 1 1) ≠ 1 := by
    have hv : Valid false 0 [(Slice.cap 0 : Slice Label), Slice.cup 0] 0 := by decide
    exact fun e => by simpa using (TangleB.ofWord_eq_one_iff hv).1 e
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hne),
    MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, zero_sub, neg_eq_zero] at h1
  exact hc (by simpa using h1)

end Model

/-! ### Dimensions and the closed string beside a string, for invertible `x` -/

section Unit

variable {a x : ℂˣ} {P : ℕ → Type*} [∀ n, Ring (P n)] [∀ n, Algebra ℂ (P n)]
  {incl : ∀ n, P n →ₐ[ℂ] P (n + 1)}
  {π : ∀ n, MonoidAlgebra ℂ (TangleB Label false n n) →ₐ[ℂ] P n}

/-- The dimension count of the source, attained for invertible `x`: level `n ≥ 1` of the planar
algebra BMW has dimension `1 · 3 · 5 ⋯ (2 n - 1)`. -/
theorem IsBMW.finrank_eq (h : IsBMW a (x : ℂ) incl π) {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (P n) = Nat.doubleFactorial (2 * n - 1) := by
  obtain ⟨e, -⟩ :=
    Presented.exists_algEquiv_of_map_eq_zero_iff (π n) (h.surjective n) (h.map_eq_zero_iff n)
  rw [e.toLinearEquiv.finrank_eq]
  exact finrank_presented_of_pos a x hn

/-- The levels 1, 2 and 3 of the planar algebra BMW have dimensions 1, 3 and 15. -/
theorem IsBMW.finrank_one_two_three (h : IsBMW a (x : ℂ) incl π) :
    Module.finrank ℂ (P 1) = 1 ∧ Module.finrank ℂ (P 2) = 3 ∧ Module.finrank ℂ (P 3) = 15 :=
  ⟨h.finrank_eq le_rfl, h.finrank_eq (Nat.le_succ 1), h.finrank_eq (Nat.le_add_left 1 2)⟩

/-- The homomorphism of the source: level `n ≥ 1` of the planar algebra BMW is isomorphic to
the Birman–Murakami–Wenzl algebra on `n` strands, `R` and `Q` on the first two strings going to
the first generator and its inverse. -/
theorem IsBMW.exists_algEquiv_bmwAlgebra (h : IsBMW a (x : ℂ) incl π) {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : P n ≃ₐ[ℂ] BMWAlgebraB ℂ a x n, ∀ i : Fin (n - 1), (i : ℕ) % 2 = 0 →
      e (π n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
          (BMWAlgebraB.g a x i : (BMWAlgebraB ℂ a x n)ˣ) ∧
        e (π n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
          ((BMWAlgebraB.g a x i)⁻¹ : (BMWAlgebraB ℂ a x n)ˣ) := by
  obtain ⟨e₁, he₁⟩ :=
    Presented.exists_algEquiv_of_map_eq_zero_iff (π n) (h.surjective n) (h.map_eq_zero_iff n)
  obtain ⟨e₂, he₂⟩ := exists_algEquiv_presented_of_pos a x hn
  refine ⟨e₁.trans e₂, fun i hi => ?_⟩
  have h2 := he₂ i
  rw [if_pos hi, if_pos hi] at h2
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, he₁, he₁]
  exact h2

/-- The third Reidemeister move as a braid relation in the planar algebra BMW: on three strings
`R` on the first two strings and `Q` placed on the last two satisfy the braid relation. -/
theorem IsBMW.map_place_braid (h : IsBMW a (x : ℂ) incl π) :
    π 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0)) *
        π 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1)) *
          π 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0)) =
      π 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1)) *
        π 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0)) *
          π 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1)) := by
  rw [← map_mul (π 3), ← map_mul (π 3), ← map_mul (π 3), ← map_mul (π 3), h.map_eq_map_iff,
    map_mul, map_mul, map_mul, map_mul]
  exact mk_place_braid a x

/-- A consequence of (iii) and (v): in the planar algebra BMW a closed string with a string
added on its right is `(a + a⁻¹) / x - 1` times the string. -/
theorem IsBMW.incl_map_closeRight_one (h : IsBMW a (x : ℂ) incl π) :
    incl 0 (π 0 (MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)))) =
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) * ((x⁻¹ : ℂˣ) : ℂ) - 1) := by
  rw [← h.map_addStrand, ← AlgHom.commutes (π 1), h.map_eq_map_iff, AlgHom.commutes,
    ← Presented.incl_mk_of_tangle]
  exact incl_mk_closeRight_one_relations a x

/-- When the value `(a + a⁻¹) / x - 1` of a closed string beside a string is not zero, the
closed string alone is not a multiple of the empty network in the planar algebra BMW: the
relations leave it free. -/
theorem IsBMW.map_closeRight_one_ne_algebraMap (h : IsBMW a (x : ℂ) incl π)
    (hax : (a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) ≠ x) (c : ℂ) :
    π 0 (MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1))) ≠
      algebraMap ℂ _ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · intro e
    have h1 := h.incl_map_closeRight_one
    rw [e, map_zero, map_zero] at h1
    have hnt : Nontrivial (P 1) := Module.nontrivial_of_finrank_pos (R := ℂ) (by
      rw [h.finrank_eq le_rfl]
      exact Nat.doubleFactorial_pos _)
    have h2 := (algebraMap ℂ (P 1)).injective (h1.symm.trans (map_zero _).symm)
    have h3 : ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) * ((x⁻¹ : ℂˣ) : ℂ) * x = x := by
      linear_combination (x : ℂ) * h2
    rw [mul_assoc, Units.inv_mul, mul_one] at h3
    exact hax h3
  · exact h.map_closeRight_one_ne hc

/-- The levels of the planar algebra BMW do not form an increasing union at the bottom: when
`(a + a⁻¹) / x - 1` is not zero, the map from the closed networks to level 1 is not injective,
the closed string and its value times the empty network having the same image. -/
theorem IsBMW.not_injective_incl_zero (h : IsBMW a (x : ℂ) incl π)
    (hax : (a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) ≠ x) : ¬ Function.Injective (incl 0) := by
  intro hinj
  refine h.map_closeRight_one_ne_algebraMap hax
    (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) * ((x⁻¹ : ℂˣ) : ℂ) - 1) (hinj ?_)
  rw [h.incl_map_closeRight_one, AlgHom.commutes]

/-- Planarity where the source looks at it: the closed networks of the planar algebra BMW, as
they lie in level 1, form a space of dimension one. -/
theorem IsBMW.finrank_range_incl_zero (h : IsBMW a (x : ℂ) incl π) :
    Module.finrank ℂ (LinearMap.range (incl 0).toLinearMap) = 1 := by
  obtain ⟨e, -⟩ :=
    Presented.exists_algEquiv_of_map_eq_zero_iff (π 1) (h.surjective 1) (h.map_eq_zero_iff 1)
  have htop : LinearMap.range (incl 0).toLinearMap = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_presented_one a x (e y)
    refine ⟨algebraMap ℂ _ c, ?_⟩
    show incl 0 (algebraMap ℂ _ c) = y
    rw [AlgHom.commutes]
    exact e.injective (by rw [AlgEquiv.commutes, hc])
  rw [htop, finrank_top]
  exact h.finrank_eq le_rfl

/-- The closed networks where the source looks at them: in the planar algebra BMW every closed
network with a string added on its right is a multiple of the string. -/
theorem IsBMW.exists_incl_map_eq_algebraMap (h : IsBMW a (x : ℂ) incl π)
    (y : MonoidAlgebra ℂ (TangleB Label false 0 0)) :
    ∃ c : ℂ, incl 0 (π 0 y) = algebraMap ℂ (P 1) c := by
  obtain ⟨e, -⟩ :=
    Presented.exists_algEquiv_of_map_eq_zero_iff (π 1) (h.surjective 1) (h.map_eq_zero_iff 1)
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_presented_one a x (e (incl 0 (π 0 y)))
  exact ⟨c, e.injective (by rw [AlgEquiv.commutes, hc])⟩

/-- From level 1 on the levels of the planar algebra BMW form an increasing union: adding a
string on the right is injective on every level with at least one string. -/
theorem IsBMW.injective_incl (h : IsBMW a (x : ℂ) incl π) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (incl n) := by
  obtain ⟨e, -, he⟩ := h.exists_algEquiv (isBMW_presented a (x : ℂ))
  intro p q hpq
  have e1 := congrArg (e (n + 1)) hpq
  rw [he, he] at e1
  exact (e n).injective (incl_relations_injective_of_pos a x hn e1)

/-- The parameter `a` can be read off from the planar algebra BMW: a family that is the planar
algebra BMW for `a` and for `a'`, with invertible `x`, has `a = a'`. -/
theorem IsBMW.parameter_eq {a' : ℂˣ} {x' : ℂ} (h : IsBMW a (x : ℂ) incl π)
    (h' : IsBMW a' x' incl π) : a = a' := by
  have hnt : Nontrivial (P 1) := Module.nontrivial_of_finrank_pos (R := ℂ) (by
    rw [h.finrank_eq le_rfl]
    exact Nat.doubleFactorial_pos _)
  exact Units.ext ((algebraMap ℂ (P 1)).injective
    (h.map_closeRight_place.1.symm.trans h'.map_closeRight_place.1))

end Unit

/-! ### Families that are not the planar algebra BMW -/

/-- The zero family is not the planar algebra BMW, whatever the maps. -/
theorem not_isBMW_punit (a : ℂˣ) (x : ℂ) (incl : ∀ _ : ℕ, PUnit.{1} →ₐ[ℂ] PUnit.{1})
    (π : ∀ n, MonoidAlgebra ℂ (TangleB Label false n n) →ₐ[ℂ] PUnit.{1}) :
    ¬ IsBMW a x (P := fun _ => PUnit.{1}) incl π := fun h => by
  obtain ⟨y, z, hyz⟩ := h.nontrivial_zero
  exact hyz (Subsingleton.elim y z)

/-- The universal planar algebra itself, with no relation divided out, is not the planar
algebra BMW: there `R` above `Q` is not the unit. -/
theorem not_isBMW_id (a : ℂˣ) (x : ℂ)
    (incl : ∀ n, MonoidAlgebra ℂ (TangleB Label false n n) →ₐ[ℂ]
      MonoidAlgebra ℂ (TangleB Label false (n + 1) (n + 1))) :
    ¬ IsBMW a x (P := fun n => MonoidAlgebra ℂ (TangleB Label false n n)) incl
      (fun _ => AlgHom.id ℂ _) := fun h => by
  have h1 := h.map_R_mul_map_Q
  have h2 : MonoidAlgebra.of ℂ (TangleB Label false 2 2) (place Label.R 2 0 * place Label.Q 2 0) =
      MonoidAlgebra.of ℂ _ 1 := by
    rw [map_mul, map_one]
    exact h1
  have h3 := congrArg (Tensor.eval (K := ℚ) (I := Unit) fun _ _ => 0)
    (MonoidAlgebra.of_injective (R := ℂ) h2)
  have hR : place Label.R 2 0 = TangleB.box Label.R := dif_pos _
  rw [Tensor.eval_mul, Tensor.eval_one, hR, Tensor.eval_box, zero_mul] at h3
  exact zero_ne_one h3

/-- A value for the closed string is not part of the planar algebra BMW: the family presented
by any set of relations that gives the closed string a non-zero value `c`, such as the relations
(i) to (v) together with that value, does not have the property. -/
theorem not_isBMW_presented_of_mem (a : ℂˣ) (x : ℂ) {c : ℂ} (hc : c ≠ 0)
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : (⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ c⟩ : Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)) ∈ S) :
    ¬ IsBMW a x (P := fun n => Presented ℂ S n) (Presented.incl ℂ S) (Presented.mk ℂ S) := by
  intro h
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_self (L := Label) 0
  have h0 : Presented.mk ℂ S 0
      (MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap ℂ _ c) = 0 :=
    (Presented.mk_eq_zero_iff ℂ S 0 _).2 (Submodule.subset_span ⟨0, _, A, hS, by
      rw [show A.act = id from funext hA]
      ext
      simp⟩)
  rw [map_sub, sub_eq_zero, AlgHom.commutes] at h0
  exact h.map_closeRight_one_ne hc h0

end BMW

end PlanarAlgebraB
