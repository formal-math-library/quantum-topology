import Canon.RepresentationTheory.Hecke.Bernstein
import Canon.RepresentationTheory.Hecke.ExtendedAffine
import Canon.RepresentationTheory.Hecke.Iwahori
import Canon.RepresentationTheory.Hecke.IwahoriStandardBasis
import Canon.Lemmas.Links3.Coxeter.DihedralOrder

namespace CoxeterSystem.BernsteinSanity

open LaurentPolynomial
open scoped Pointwise

noncomputable section General

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa only [h, length_one, zero_ne_one] using cs.length_simple i

theorem coe_heckeUnit (i : B) :
    ((cs.heckeUnit i : cs.heckeAlgebraˣ) : cs.heckeAlgebra) = cs.heckeGenerator i := rfl

theorem coe_heckeUnit_inv (i : B) :
    (((cs.heckeUnit i)⁻¹ : cs.heckeAlgebraˣ) : cs.heckeAlgebra) =
      cs.heckeGenerator i + algebraMap ℤ[T;T⁻¹] _ (T 1 - T (-1)) := rfl

theorem T_one_mul_T_neg_one : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

theorem heckeOperator_single_one (i : B) (a : ℤ[T;T⁻¹]) :
    cs.heckeOperator i (Finsupp.single 1 a) = Finsupp.single (cs.simple i) a := by
  simp only [heckeOperator, Int.reduceNeg, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_sub, Finsupp.linearCombination_single, cs.not_isLeftDescent_one i, ↓reduceIte]

/-- `h_s² + (v − v⁻¹) h_s = 1`. -/
theorem heckeGenerator_mul_self (i : B) :
    cs.heckeGenerator i * cs.heckeGenerator i +
      (T 1 - T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i = 1 := by
  have h := (cs.heckeUnit i).mul_inv
  rw [coe_heckeUnit, coe_heckeUnit_inv, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
    mul_one] at h
  exact h

/-- `h_1 = 1`. -/
theorem heckeStandardUnit_one : cs.heckeStandardUnit 1 = 1 := by
  have h := Classical.choose_spec (cs.exists_isReduced (1 : W))
  unfold heckeStandardUnit
  generalize Classical.choose (cs.exists_isReduced (1 : W)) = ω at h ⊢
  have hr : cs.length (cs.wordProd ω) = ω.length := h.1
  have hl : ω.length = 0 := by rw [← hr, ← h.2, cs.length_one]
  rw [List.eq_nil_of_length_eq_zero hl]
  simp only [List.map_nil, List.prod_nil]

/-- `h_s` is the generator `h_s`, not its inverse. -/
theorem heckeStandardUnit_simple (i : B) : cs.heckeStandardUnit (cs.simple i) = cs.heckeUnit i := by
  have h := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  unfold heckeStandardUnit
  generalize Classical.choose (cs.exists_isReduced (cs.simple i)) = ω at h ⊢
  obtain ⟨hr, hw⟩ := h
  have hr' : cs.length (cs.wordProd ω) = ω.length := hr
  have hl : ω.length = 1 := by rw [← hr', ← hw, cs.length_simple]
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hl
  have hji : cs.simple j = cs.simple i := by rw [hw, cs.wordProd_singleton]
  have hop : cs.heckeOperator j = cs.heckeOperator i := by
    unfold heckeOperator IsLeftDescent
    rw [hji]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact Units.ext (Subtype.ext hop)

/-- With Soergel's parameters `a_s = v⁻¹ − v`, `b_s = 1`, the library's `T_s`
(`iwahoriHeckeOperator`) is `h_s`. -/
theorem heckeOperator_eq_iwahoriHeckeOperator (i : B) :
    cs.heckeOperator i = cs.iwahoriHeckeOperator
      (⟨fun _ ↦ T (-1) - T 1, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩ :
        M.HeckeParameters ℤ[T;T⁻¹]) i := by
  unfold heckeOperator iwahoriHeckeOperator
  congr 1
  funext w
  split_ifs
  · rw [one_smul, add_comm]
  · rfl

/-- Agreement with the library's standard basis (rt-con-standard-basis-iwahori-hecke-algebra): for
Soergel's parameters `a_s = v⁻¹ − v`, `b_s = 1`, the operator of `h_w` is that of
`iwahoriHeckeStandard w` (the same chosen reduced expression). -/
theorem coe_heckeStandardUnit_eq_iwahoriHeckeStandard (w : W) :
    (((cs.heckeStandardUnit w : cs.heckeAlgebraˣ) : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) =
      cs.iwahoriHeckeStandard
        (⟨fun _ ↦ T (-1) - T 1, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩ :
          M.HeckeParameters ℤ[T;T⁻¹]) w := by
  unfold heckeStandardUnit iwahoriHeckeStandard iwahoriHeckeWord
  generalize Classical.choose (cs.exists_isReduced w) = ω
  induction ω with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, Units.val_one,
      OneMemClass.coe_one, OneMemClass.coe_one]
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Units.val_mul,
      Subalgebra.coe_mul, Subalgebra.coe_mul, ih]
    exact congrArg (· * _) (heckeOperator_eq_iwahoriHeckeOperator cs i)

theorem coe_parabolicSubgroup_empty : (cs.parabolicSubgroup ∅ : Set W) = {1} := by
  simp only [parabolicSubgroup, Set.image_empty, Subgroup.closure_empty, Subgroup.coe_bot]

theorem coe_parabolicSubgroup_singleton (i : B) :
    (cs.parabolicSubgroup {i} : Set W) = {1, cs.simple i} := by
  ext w
  simp only [parabolicSubgroup, Set.image_singleton, SetLike.mem_coe,
    Subgroup.mem_closure_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
    · left; rw [zpow_mul, zpow_two, cs.simple_mul_simple_self, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_two, cs.simple_mul_simple_self, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

theorem finite_parabolicSubgroup_singleton (i : B) : Finite (cs.parabolicSubgroup {i}) := by
  have : Finite (cs.parabolicSubgroup {i} : Set W) := by
    rw [coe_parabolicSubgroup_singleton]
    exact ((Set.finite_singleton (cs.simple i)).insert 1).to_subtype
  exact this

theorem length_parabolicLongestElement_singleton (i : B) :
    cs.length (cs.parabolicLongestElement {i} (finite_parabolicSubgroup_singleton cs i)) = 1 := by
  have hJ := finite_parabolicSubgroup_singleton cs i
  obtain ⟨h1, h2⟩ := (Set.exists_max_image (cs.parabolicSubgroup {i} : Set W) cs.length
    (Set.toFinite _) ⟨1, (cs.parabolicSubgroup {i}).one_mem⟩).choose_spec
  have e : cs.parabolicLongestElement {i} (finite_parabolicSubgroup_singleton cs i) =
      (Set.exists_max_image (cs.parabolicSubgroup {i} : Set W) cs.length
        (Set.toFinite _) ⟨1, (cs.parabolicSubgroup {i}).one_mem⟩).choose := rfl
  rw [e]
  refine key _ h1 h2
where
  key (w0 : W) (h1 : w0 ∈ (cs.parabolicSubgroup {i} : Set W))
      (h2 : ∀ b ∈ (cs.parabolicSubgroup {i} : Set W), cs.length b ≤ cs.length w0) :
      cs.length w0 = 1 := by
    have hs : cs.simple i ∈ (cs.parabolicSubgroup {i} : Set W) := by
      rw [coe_parabolicSubgroup_singleton]; exact Set.mem_insert_of_mem _ rfl
    have hle := h2 _ hs
    rw [cs.length_simple] at hle
    rw [coe_parabolicSubgroup_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with h | h
    · rw [h, cs.length_one] at hle; omega
    · rw [h, cs.length_simple]

/-- Degenerate case: for the trivial finite Weyl group `W_∅ = 1`, `ξ = 1`. -/
theorem antisphericalProjector_empty : cs.antisphericalProjector ∅ = 1 := by
  rw [antisphericalProjector, coe_parabolicSubgroup_empty, finsum_mem_singleton]
  simp only [heckeStandardUnit_one, cs.length_one, pow_zero, one_smul, Units.val_one]

theorem antisphericalProjector_singleton (i : B) :
    cs.antisphericalProjector {i} = 1 + (-T 1 : ℤ[T;T⁻¹]) • cs.heckeGenerator i := by
  rw [antisphericalProjector, coe_parabolicSubgroup_singleton,
    finsum_mem_pair (simple_ne_one cs i).symm]
  simp only [heckeStandardUnit_one, heckeStandardUnit_simple, cs.length_one, cs.length_simple,
    pow_zero, pow_one, one_smul, Units.val_one, coe_heckeUnit]

/-- Rank one: `ξ = 1 − v h_s` is the sign eigenvector, `h_s ξ = −v ξ`. -/
theorem heckeGenerator_mul_antisphericalProjector_singleton (i : B) :
    cs.heckeGenerator i * cs.antisphericalProjector {i} =
      (-T 1 : ℤ[T;T⁻¹]) • cs.antisphericalProjector {i} := by
  have hsq := heckeGenerator_mul_self cs i
  rw [antisphericalProjector_singleton, mul_add, mul_one, mul_smul_comm]
  conv_rhs => rw [← hsq]
  match_scalars <;> first
    | ring1
    | linear_combination T_one_mul_T_neg_one
    | linear_combination -T_one_mul_T_neg_one

/-- `h_w h_w' = h_{ww'}` in `H(W, S)` when the lengths add. -/
theorem heckeStandardUnit_mul {w w' : W} (h : cs.length (w * w') = cs.length w + cs.length w') :
    cs.heckeStandardUnit w * cs.heckeStandardUnit w' = cs.heckeStandardUnit (w * w') := by
  apply Units.ext
  apply Subtype.ext
  rw [Units.val_mul, Subalgebra.coe_mul, coe_heckeStandardUnit_eq_iwahoriHeckeStandard,
    coe_heckeStandardUnit_eq_iwahoriHeckeStandard, coe_heckeStandardUnit_eq_iwahoriHeckeStandard,
    ← Subalgebra.coe_mul, cs.iwahoriHeckeStandard_mul_of_length _ _ _ h]

/-- The operator of left multiplication by `h_w` on the regular module. -/
def standardOperator (w : W) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) :=
  (cs.heckeStandardUnit w : cs.heckeAlgebra)

/-- `h_w δ_1 = δ_w`. -/
theorem standardOperator_single_one (w : W) :
    standardOperator cs w (Finsupp.single 1 1) = Finsupp.single w 1 := by
  rw [standardOperator, coe_heckeStandardUnit_eq_iwahoriHeckeStandard]
  exact cs.evalOne_iwahoriHeckeStandard _ w

/-- An automorphism of `(W, S)` permutes the simple reflections. -/
theorem exists_simple_eq (γ : cs.diagramAutGroup) (i : B) :
    ∃ j, cs.simple j = γ.1 (cs.simple i) := by
  have h : γ.1 • Set.range cs.simple = Set.range cs.simple := γ.2
  have h2 : γ.1 • cs.simple i ∈ γ.1 • Set.range cs.simple := Set.smul_mem_smul_set ⟨i, rfl⟩
  rw [h] at h2
  exact h2

/-- An automorphism of `(W, S)` does not change the length. -/
theorem length_diagramAut (γ : cs.diagramAutGroup) (w : W) : cs.length (γ.1 w) = cs.length w := by
  have key : ∀ (γ : cs.diagramAutGroup) (w : W), cs.length (γ.1 w) ≤ cs.length w := by
    intro γ w
    choose f hf using exists_simple_eq cs γ
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    have h1 : γ.1 (cs.wordProd ω) = cs.wordProd (ω.map f) := by
      rw [wordProd, wordProd, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ => (hf i).symm)
    rw [h1, hω.eq]
    exact (cs.length_wordProd_le _).trans (by rw [List.length_map])
  refine le_antisymm (key γ w) ?_
  have h := key γ⁻¹ (γ.1 w)
  rwa [Subgroup.coe_inv, MulAut.inv_apply_self] at h

section Extended

variable {Ω : Type*} [Group Ω] (φ : Ω →* cs.diagramAutGroup)

/-- `h_x h_y = h_{xy}` when the lengths add. -/
theorem extendedHeckeUnit_mul {x y : cs.ExtendedGroup φ}
    (h : cs.extendedLength φ (x * y) = cs.extendedLength φ x + cs.extendedLength φ y) :
    cs.extendedHeckeUnit φ x * cs.extendedHeckeUnit φ y = cs.extendedHeckeUnit φ (x * y) := by
  have h1 : (LengthBraidGroup.of x * LengthBraidGroup.of y :
      LengthBraidGroup _ (cs.extendedLength φ)) = LengthBraidGroup.of (x * y) :=
    mul_inv_eq_one.1 (PresentedGroup.one_of_mem ⟨x, y, h, rfl⟩)
  rw [extendedHeckeUnit, extendedHeckeUnit, ← map_mul, h1]
  rfl

/-- `h_1 = 1`. -/
theorem extendedHeckeUnit_one : cs.extendedHeckeUnit φ 1 = 1 := by
  have h := extendedHeckeUnit_mul cs φ (x := 1) (y := 1) (by
    simp [extendedLength])
  rwa [mul_one, mul_eq_left] at h

/-- The elements of `Ω` have length `0`, and multiplication by them does not change the length. -/
theorem extendedLength_inr_mul (u : Ω) (x : cs.ExtendedGroup φ) :
    cs.extendedLength φ (.inr u * x) = cs.extendedLength φ x := by
  simp [extendedLength, length_diagramAut cs (φ u) x.left]

theorem extendedLength_mul_inr (x : cs.ExtendedGroup φ) (u : Ω) :
    cs.extendedLength φ (x * .inr u) = cs.extendedLength φ x := by
  simp [extendedLength]

theorem extendedLength_inr (u : Ω) : cs.extendedLength φ (.inr u) = 0 := by
  simp [extendedLength]

theorem extendedLength_inl (w : W) : cs.extendedLength φ (.inl w) = cs.length w := by
  simp [extendedLength]

/-- `h_ω h_x = h_{ωx}` for `ω ∈ Ω`. -/
theorem extendedHeckeUnit_inr_mul (u : Ω) (x : cs.ExtendedGroup φ) :
    cs.extendedHeckeUnit φ (.inr u) * cs.extendedHeckeUnit φ x =
      cs.extendedHeckeUnit φ (.inr u * x) :=
  extendedHeckeUnit_mul cs φ (by rw [extendedLength_inr_mul, extendedLength_inr, zero_add])

/-- `h_x h_ω = h_{xω}` for `ω ∈ Ω`. -/
theorem extendedHeckeUnit_mul_inr (x : cs.ExtendedGroup φ) (u : Ω) :
    cs.extendedHeckeUnit φ x * cs.extendedHeckeUnit φ (.inr u) =
      cs.extendedHeckeUnit φ (x * .inr u) :=
  extendedHeckeUnit_mul cs φ (by rw [extendedLength_mul_inr, extendedLength_inr, add_zero])

/-- `(h_s + v)(h_s - v⁻¹) = 0`. -/
theorem extendedHeckeUnit_quadratic (i : B) :
    ((cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ) +
      algebraMap ℤ[T;T⁻¹] _ (T 1)) *
      ((cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ) -
        algebraMap ℤ[T;T⁻¹] _ (T (-1))) = 0 := by
  have h : ExtendedHeckeAlgebra.mk cs φ _ = ExtendedHeckeAlgebra.mk cs φ _ :=
    RingQuot.mkAlgHom_rel ℤ[T;T⁻¹] (s := cs.ExtendedHeckeRel φ) (.quadratic i)
  rw [map_mul, map_add, map_sub, map_zero, AlgHom.commutes, AlgHom.commutes] at h
  exact h

/-- The universal property of `H̃`: units `f x`, `x ∈ W̃`, of a ring that satisfy the two rules are
the images of the `h_x`. -/
theorem exists_ringHom {A : Type*} [Ring A] (e : ℤ[T;T⁻¹] →+* A) (he : ∀ a x, Commute (e a) x)
    (f : cs.ExtendedGroup φ → Aˣ)
    (hmul : ∀ x y, cs.extendedLength φ (x * y) = cs.extendedLength φ x + cs.extendedLength φ y →
      f x * f y = f (x * y))
    (hquad : ∀ i, ((f (.inl (cs.simple i)) : A) + e (T 1)) *
      ((f (.inl (cs.simple i)) : A) - e (T (-1))) = 0) :
    ∃ F : cs.ExtendedHeckeAlgebra φ →+* A, (∀ x, F (cs.extendedHeckeUnit φ x) = f x) ∧
      ∀ a, F (algebraMap ℤ[T;T⁻¹] _ a) = e a := by
  let b : LengthBraidGroup (cs.ExtendedGroup φ) (cs.extendedLength φ) →* Aˣ :=
    PresentedGroup.toGroup (f := f) <| by
      rintro _ ⟨x, y, h, rfl⟩
      simp [hmul x y h]
  have hb : ∀ x, b (.of x) = f x := fun x => PresentedGroup.toGroup.of _
  let g : MonoidAlgebra ℤ[T;T⁻¹] (LengthBraidGroup (cs.ExtendedGroup φ) (cs.extendedLength φ)) →+*
      A := MonoidAlgebra.liftNCRingHom e ((Units.coeHom A).comp b) fun a x => he a _
  have hg : ∀ x, g (MonoidAlgebra.of _ _ (.of x)) = f x := fun x => by
    have h := MonoidAlgebra.liftNC_single (e : ℤ[T;T⁻¹] →+ A) ((Units.coeHom A).comp b)
      (LengthBraidGroup.of x) 1
    refine h.trans ?_
    simp [hb]
  have hc : ∀ a, g (algebraMap ℤ[T;T⁻¹] _ a) = e a := fun a => by
    have h := MonoidAlgebra.liftNC_single (e : ℤ[T;T⁻¹] →+ A) ((Units.coeHom A).comp b) 1 a
    refine h.trans ?_
    simp
  have hrel : ∀ ⦃a b⦄, cs.ExtendedHeckeRel φ a b → g a = g b := by
    rintro _ _ ⟨i⟩
    rw [map_mul, map_add, map_sub, hg, hc, hc, hquad, map_zero]
  let F : cs.ExtendedHeckeAlgebra φ →+* A := RingQuot.lift ⟨g, hrel⟩
  have hF : ∀ a, F (ExtendedHeckeAlgebra.mk cs φ a) = g a := fun a =>
    (congrArg (RingQuot.lift ⟨g, hrel⟩)
      (DFunLike.congr_fun (RingQuot.mkAlgHom_coe ℤ[T;T⁻¹] (cs.ExtendedHeckeRel φ)) a)).trans
        (RingQuot.lift_mkRingHom_apply g hrel a)
  refine ⟨F, fun x => (hF _).trans (hg x), fun a => ?_⟩
  rw [← (ExtendedHeckeAlgebra.mk cs φ).commutes a, hF, hc]

/-- At `v = 1` the algebra `H̃` becomes the group ring `ℤ[W̃]`, and `h_x` becomes `x`. -/
theorem exists_specialization :
    ∃ F : cs.ExtendedHeckeAlgebra φ →+* MonoidAlgebra ℤ (cs.ExtendedGroup φ),
      (∀ x, F (cs.extendedHeckeUnit φ x) = MonoidAlgebra.of ℤ _ x) ∧
        ∀ n, F (algebraMap ℤ[T;T⁻¹] _ (T n)) = 1 := by
  let e : ℤ[T;T⁻¹] →+* MonoidAlgebra ℤ (cs.ExtendedGroup φ) :=
    (algebraMap ℤ _).comp (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1)
  have he : ∀ n, e (T n) = 1 := fun n => by
    rw [RingHom.comp_apply, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, map_one]
  have hc : ∀ a x, Commute (e a) x := fun a x => by
    rw [RingHom.comp_apply]
    exact Algebra.commutes _ _
  obtain ⟨F, hF, hF'⟩ := exists_ringHom cs φ e hc
    (MonoidAlgebra.of ℤ (cs.ExtendedGroup φ)).toHomUnits (fun x y _ => (map_mul _ _ _).symm)
    fun i => by
      rw [he, he, MonoidHom.coe_toHomUnits, add_mul, mul_sub, one_mul, mul_one, ← map_mul,
        ← map_mul, simple_mul_simple_self, map_one, map_one]
      abel
  exact ⟨F, hF, fun n => (hF' _).trans (he n)⟩

/-- The permutation of the regular module by an automorphism of `W`. -/
def permute (γ : MulAut W) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) :=
  Finsupp.lmapDomain _ _ γ

theorem permute_single (γ : MulAut W) (w : W) (a : ℤ[T;T⁻¹]) :
    permute γ (Finsupp.single w a) = Finsupp.single (γ w) a :=
  Finsupp.mapDomain_single

/-- `γ h_s γ⁻¹ = h_{γ(s)}` on the regular module, for an automorphism `γ` of `(W, S)`. -/
theorem permute_mul_heckeOperator (γ : cs.diagramAutGroup) {i j : B}
    (h : cs.simple j = γ.1 (cs.simple i)) :
    permute γ.1 * cs.heckeOperator i = cs.heckeOperator j * permute γ.1 := by
  classical
  refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
  have hd : cs.IsLeftDescent (γ.1 w) j ↔ cs.IsLeftDescent w i := by
    rw [IsLeftDescent, IsLeftDescent, h, ← map_mul, length_diagramAut, length_diagramAut]
  have hw : cs.simple j * γ.1 w = γ.1 (cs.simple i * w) := by rw [h, map_mul]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply, permute_single,
    heckeOperator, Finsupp.linearCombination_single, one_smul, hd, hw]
  split_ifs
  · rw [map_add, map_smul, permute_single, permute_single]
  · rw [permute_single]

/-- The operator of `h_w` along a reduced word of `w`. -/
theorem prod_heckeOperator {ω : List B} (hω : cs.IsReduced ω) :
    (ω.map cs.heckeOperator).prod = standardOperator cs (cs.wordProd ω) := by
  induction ω with
  | nil =>
    rw [List.map_nil, List.prod_nil, wordProd_nil, standardOperator, heckeStandardUnit_one]
    rfl
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := hω.drop 1
    have hl : cs.length (cs.simple i * cs.wordProd ω) =
        cs.length (cs.simple i) + cs.length (cs.wordProd ω) := by
      have h := hω.eq
      rw [wordProd_cons, List.length_cons] at h
      rw [h, hω'.eq, length_simple, add_comm]
    rw [List.map_cons, List.prod_cons, ih hω', wordProd_cons, standardOperator, standardOperator,
      ← heckeStandardUnit_mul cs hl, heckeStandardUnit_simple]
    rfl

/-- `γ h_w γ⁻¹ = h_{γ(w)}` on the regular module, for an automorphism `γ` of `(W, S)`. -/
theorem permute_mul_standardOperator (γ : cs.diagramAutGroup) (w : W) :
    permute γ.1 * standardOperator cs w = standardOperator cs (γ.1 w) * permute γ.1 := by
  choose f hf using exists_simple_eq cs γ
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have h1 : γ.1 (cs.wordProd ω) = cs.wordProd (ω.map f) := by
    rw [wordProd, wordProd, map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => (hf i).symm)
  have h2 : cs.IsReduced (ω.map f) := by
    rw [IsReduced, ← h1, length_diagramAut, hω.eq, List.length_map]
  rw [h1, ← prod_heckeOperator cs hω, ← prod_heckeOperator cs h2]
  clear h1 h2 hω
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.map_cons, List.prod_cons, ← mul_assoc,
      permute_mul_heckeOperator cs γ (hf i), mul_assoc, ih, mul_assoc]

/-- The operators on the functions from `Ω` to the regular module that act on the values. -/
def onValues : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) →*
    Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹]) where
  toFun S := S.compLeft Ω
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The action of `Ω` on the functions from `Ω` to the regular module. -/
def shift : Ω →* Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹]) where
  toFun u := (permute (φ u).1).compLeft Ω ∘ₗ LinearMap.funLeft _ _ (u⁻¹ * ·)
  map_one' := by
    refine LinearMap.ext fun f => funext fun u => ?_
    simp [permute, LinearMap.funLeft_apply]
  map_mul' u u' := by
    refine LinearMap.ext fun f => funext fun y => ?_
    simp [permute, LinearMap.funLeft_apply, mul_assoc, Finsupp.mapDomain_comp]

/-- `ω h_w ω⁻¹ = h_{ω(w)}` for these operators. -/
theorem shift_mul_onValues (u : Ω) (w : W) :
    shift cs φ u * onValues (standardOperator cs w) =
      onValues (standardOperator cs ((φ u).1 w)) * shift cs φ u :=
  LinearMap.ext fun f => funext fun y =>
    LinearMap.congr_fun (permute_mul_standardOperator cs (φ u) w) (f (u⁻¹ * y))

/-- The algebra `H̃` acts on the functions from `Ω` to the regular module of `(W, S)`, and `h_{wω}`
takes the function with value `δ_1` at `1` to the one with value `δ_w` at `ω`. -/
theorem exists_regular [DecidableEq Ω] :
    ∃ F : cs.ExtendedHeckeAlgebra φ →+* Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹]),
      (∀ x : cs.ExtendedGroup φ, F (cs.extendedHeckeUnit φ x) (Pi.single 1 (Finsupp.single 1 1)) =
        Pi.single x.right (Finsupp.single x.left 1)) ∧
      ∀ a, F (algebraMap ℤ[T;T⁻¹] _ a) = algebraMap ℤ[T;T⁻¹] _ a := by
  let f : cs.ExtendedGroup φ → (Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹]))ˣ := fun x =>
    Units.map (onValues.comp cs.heckeAlgebra.val.toMonoidHom) (cs.heckeStandardUnit x.left) *
      (shift cs φ).toHomUnits x.right
  have hf : ∀ x, (f x : Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹])) =
      onValues (standardOperator cs x.left) * shift cs φ x.right := fun x => rfl
  have hc : ∀ (a : ℤ[T;T⁻¹]) (x : Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹])),
      Commute (algebraMap ℤ[T;T⁻¹] (Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹])) a) x :=
    fun a x => Algebra.commutes a x
  have hmul : ∀ x y, cs.extendedLength φ (x * y) =
      cs.extendedLength φ x + cs.extendedLength φ y → f x * f y = f (x * y) := fun x y h => by
    apply Units.ext
    rw [Units.val_mul, hf, hf, hf, mul_assoc, ← mul_assoc (shift cs φ x.right),
      shift_mul_onValues, mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    have h1 : standardOperator cs x.left * standardOperator cs ((φ x.right).1 y.left) =
        standardOperator cs (x * y).left := by
      have h2 : cs.length (x.left * (φ x.right).1 y.left) =
          cs.length x.left + cs.length ((φ x.right).1 y.left) := by
        rw [length_diagramAut]
        exact h
      exact congrArg (fun z : cs.heckeAlgebraˣ => ((z : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))) (heckeStandardUnit_mul cs h2)
    rw [h1]
    rfl
  have hquad : ∀ i, ((f (.inl (cs.simple i)) : Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹])) +
      algebraMap ℤ[T;T⁻¹] _ (T 1)) * ((f (.inl (cs.simple i)) :
        Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹])) - algebraMap ℤ[T;T⁻¹] _ (T (-1))) = 0 := by
    intro i
    have h1 : (f (.inl (cs.simple i)) : Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹])) =
        onValues (cs.heckeOperator i) := by
      rw [hf, SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, mul_one,
        standardOperator, heckeStandardUnit_simple]
      rfl
    have h2 : cs.heckeOperator i * cs.heckeOperator i +
        (T 1 - T (-1) : ℤ[T;T⁻¹]) • cs.heckeOperator i = 1 :=
      congrArg (fun z : cs.heckeAlgebra => (z : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])))
        (heckeGenerator_mul_self cs i)
    rw [h1]
    refine LinearMap.ext fun g => funext fun y => ?_
    have h3 := LinearMap.congr_fun h2 (g y)
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply] at h3
    change cs.heckeOperator i (cs.heckeOperator i (g y) - (T (-1) : ℤ[T;T⁻¹]) • g y) +
      (T 1 : ℤ[T;T⁻¹]) • (cs.heckeOperator i (g y) - (T (-1) : ℤ[T;T⁻¹]) • g y) = 0
    rw [map_sub, map_smul, smul_sub, smul_smul, T_one_mul_T_neg_one, one_smul]
    rw [sub_smul] at h3
    nth_rw 4 [← h3]
    abel
  obtain ⟨F, hF, hF'⟩ := exists_ringHom (A := Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹])) cs φ
    (algebraMap ℤ[T;T⁻¹] (Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹]))) hc f hmul hquad
  refine ⟨F, fun x => ?_, hF'⟩
  rw [hF, hf]
  funext y
  have h1 : (onValues (standardOperator cs x.left) * shift cs φ x.right :
      Module.End ℤ[T;T⁻¹] (Ω → W →₀ ℤ[T;T⁻¹])) (Pi.single 1 (Finsupp.single 1 1)) y =
      standardOperator cs x.left (permute (φ x.right).1
        ((Pi.single 1 (Finsupp.single 1 1) : Ω → W →₀ ℤ[T;T⁻¹]) (x.right⁻¹ * y))) := rfl
  rw [h1]
  by_cases hy : y = x.right
  · subst hy
    rw [inv_mul_cancel, Pi.single_eq_same, permute_single, map_one, standardOperator_single_one,
      Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (fun h => hy (inv_mul_eq_one.1 h).symm), map_zero, map_zero,
      Pi.single_eq_of_ne hy]

/-- The elements `h_x`, `x ∈ W̃`, of `H̃` are linearly independent. -/
theorem linearIndependent_extendedHeckeUnit : LinearIndependent ℤ[T;T⁻¹]
    fun x => (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ) := by
  classical
  obtain ⟨F, hF, hF'⟩ := exists_regular cs φ
  have h1 : ∀ a : cs.ExtendedHeckeAlgebra φ, ∀ r : ℤ[T;T⁻¹], F (r • a) = r • F a := fun a r => by
    rw [Algebra.smul_def, map_mul, hF', ← Algebra.smul_def]
  have h2 : ∀ (c : cs.ExtendedGroup φ →₀ ℤ[T;T⁻¹]) x, F (Finsupp.linearCombination ℤ[T;T⁻¹]
      (fun x => (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ)) c)
        (Pi.single 1 (Finsupp.single 1 1)) x.right x.left = c x := fun c x => by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, h1, LinearMap.sum_apply,
      LinearMap.smul_apply, hF, Finset.sum_apply, Pi.smul_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      by_cases hr : x.right = y.right
      · have hl : y.left ≠ x.left := fun h => hy (SemidirectProduct.ext h hr.symm)
        rw [hr, Pi.single_eq_same, Finsupp.single_eq_of_ne hl.symm, smul_zero]
      · rw [Pi.single_eq_of_ne hr, Finsupp.zero_apply, smul_zero]
    · intro hx
      rw [Finsupp.notMem_support_iff.1 hx, zero_smul]
  intro c c' h
  ext1 x
  rw [← h2 c x, ← h2 c' x, h]

/-- `h_s² + (v − v⁻¹) h_s = 1` in `H̃`. -/
theorem extendedHeckeUnit_mul_self (i : B) :
    (cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ) *
        cs.extendedHeckeUnit φ (.inl (cs.simple i)) + (T 1 - T (-1) : ℤ[T;T⁻¹]) •
        (cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ) = 1 := by
  have h := extendedHeckeUnit_quadratic cs φ i
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, mul_sub,
    smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, mul_smul_comm, mul_one, smul_smul,
    T_one_mul_T_neg_one, one_smul] at h
  rw [← sub_eq_zero, ← h, sub_smul]
  abel

/-- The units of `H̃` that preserve the span of the `h_x` under multiplication from the left. -/
def preserving : Subgroup (cs.ExtendedHeckeAlgebra φ)ˣ where
  carrier := {u | ∀ a ∈ Submodule.span ℤ[T;T⁻¹] (Set.range fun x =>
    (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ)), (u : cs.ExtendedHeckeAlgebra φ) * a ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range fun x =>
        (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ)) ∧
      ((u⁻¹ : (cs.ExtendedHeckeAlgebra φ)ˣ) : cs.ExtendedHeckeAlgebra φ) * a ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range fun x =>
        (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ))}
  one_mem' a ha := by simpa using ha
  mul_mem' {u u'} hu hu' a ha := by
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]
    exact ⟨(hu _ (hu' a ha).1).1, (hu' _ (hu a ha).2).2⟩
  inv_mem' {u} hu a ha := by
    rw [inv_inv]
    exact (hu a ha).symm

theorem extendedHeckeUnit_mem_preserving (x : cs.ExtendedGroup φ) :
    cs.extendedHeckeUnit φ x ∈ preserving cs φ := by
  have hspan : ∀ x, (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ) ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range fun x =>
        (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ)) :=
    fun x => Submodule.subset_span ⟨x, rfl⟩
  -- a left multiplication that takes the `h_x` to the span preserves the span
  have key : ∀ c : cs.ExtendedHeckeAlgebra φ, (∀ x, c * cs.extendedHeckeUnit φ x ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range fun x =>
        (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ))) → ∀ a ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range fun x =>
        (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ)), c * a ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range fun x =>
        (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ)) := fun c hc a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, rfl⟩ := ha
      exact hc x
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  have hu : ∀ u : Ω, cs.extendedHeckeUnit φ (.inr u) ∈ preserving cs φ := fun u => by
    have h1 : (cs.extendedHeckeUnit φ (.inr u))⁻¹ = cs.extendedHeckeUnit φ (.inr u⁻¹) :=
      inv_eq_of_mul_eq_one_right (by
        rw [extendedHeckeUnit_inr_mul, ← map_mul, mul_inv_cancel, map_one, extendedHeckeUnit_one])
    refine fun a ha => ⟨key _ (fun x => ?_) a ha, ?_⟩
    · rw [← Units.val_mul, extendedHeckeUnit_inr_mul]
      exact hspan _
    · rw [h1]
      refine key _ (fun x => ?_) a ha
      rw [← Units.val_mul, extendedHeckeUnit_inr_mul]
      exact hspan _
  have hs : ∀ i, cs.extendedHeckeUnit φ (.inl (cs.simple i)) ∈ preserving cs φ := fun i => by
    have h2 := extendedHeckeUnit_mul_self cs φ i
    have h1 : (((cs.extendedHeckeUnit φ (.inl (cs.simple i)))⁻¹ : (cs.ExtendedHeckeAlgebra φ)ˣ) :
        cs.ExtendedHeckeAlgebra φ) = cs.extendedHeckeUnit φ (.inl (cs.simple i)) +
          (T 1 - T (-1) : ℤ[T;T⁻¹]) • 1 := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [mul_add, mul_smul_comm, mul_one, h2]
    have h3 : ∀ x, (cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ) *
        cs.extendedHeckeUnit φ x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range fun x =>
          (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ)) := fun x => by
      by_cases hd : cs.IsLeftDescent x.left i
      · have h4 : cs.extendedHeckeUnit φ (.inl (cs.simple i)) *
            cs.extendedHeckeUnit φ (.inl (cs.simple i) * x) = cs.extendedHeckeUnit φ x := by
          rw [extendedHeckeUnit_mul, ← mul_assoc, ← map_mul, simple_mul_simple_self, map_one,
            one_mul]
          rw [← mul_assoc, ← map_mul, simple_mul_simple_self, map_one, one_mul, extendedLength_inl,
            length_simple]
          have h5 := cs.isLeftDescent_iff.1 hd
          simp only [extendedLength, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
            SemidirectProduct.right_inl, map_one, MulAut.one_apply]
          omega
        rw [← h4, Units.val_mul, ← mul_assoc, eq_sub_of_add_eq h2, sub_mul, one_mul,
          smul_mul_assoc, ← Units.val_mul, h4]
        exact sub_mem (hspan _) (Submodule.smul_mem _ _ (hspan _))
      · rw [← Units.val_mul, extendedHeckeUnit_mul]
        · exact hspan _
        · have h5 := cs.not_isLeftDescent_iff.1 hd
          rw [extendedLength_inl, length_simple]
          simp only [extendedLength, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
            SemidirectProduct.right_inl, map_one, MulAut.one_apply]
          omega
    refine fun a ha => ⟨key _ h3 a ha, ?_⟩
    rw [h1, add_mul, smul_mul_assoc, one_mul]
    exact add_mem (key _ h3 a ha) (Submodule.smul_mem _ _ ha)
  have hw : ∀ ω, cs.IsReduced ω →
      cs.extendedHeckeUnit φ (.inl (cs.wordProd ω)) ∈ preserving cs φ := fun ω hω => by
    induction ω with
    | nil =>
      rw [wordProd_nil, map_one, extendedHeckeUnit_one]
      exact one_mem _
    | cons i ω ih =>
      have hω' : cs.IsReduced ω := hω.drop 1
      have hl : cs.length (cs.simple i * cs.wordProd ω) =
          cs.length (cs.simple i) + cs.length (cs.wordProd ω) := by
        have h := hω.eq
        rw [wordProd_cons, List.length_cons] at h
        rw [h, hω'.eq, length_simple, add_comm]
      rw [wordProd_cons, map_mul, ← extendedHeckeUnit_mul cs φ (by
        rw [← map_mul, extendedLength_inl, extendedLength_inl, extendedLength_inl, hl])]
      exact mul_mem (hs i) (ih hω')
  obtain ⟨ω, hω, h⟩ := cs.exists_isReduced x.left
  rw [← SemidirectProduct.inl_left_mul_inr_right x, ← extendedHeckeUnit_mul_inr, h]
  exact mul_mem (hw ω hω) (hu _)

/-- The elements `h_x`, `x ∈ W̃`, span `H̃`, which consists of their linear combinations. -/
theorem span_extendedHeckeUnit : Submodule.span ℤ[T;T⁻¹] (Set.range fun x =>
    (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ)) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨b, rfl⟩ : ∃ b, ExtendedHeckeAlgebra.mk cs φ b = a :=
    RingQuot.mkAlgHom_surjective ℤ[T;T⁻¹] (cs.ExtendedHeckeRel φ) a
  let f := ((ExtendedHeckeAlgebra.mk cs φ).toMonoidHom.comp
    (MonoidAlgebra.of ℤ[T;T⁻¹] (LengthBraidGroup (cs.ExtendedGroup φ)
      (cs.extendedLength φ)))).toHomUnits
  have h1 : ∀ g, f g ∈ preserving cs φ := by
    have h2 : (⊤ : Subgroup (LengthBraidGroup (cs.ExtendedGroup φ) (cs.extendedLength φ))) ≤
        (preserving cs φ).comap f := by
      refine (PresentedGroup.closure_range_of _).symm.le.trans ((Subgroup.closure_le _).2 ?_)
      rintro _ ⟨x, rfl⟩
      exact extendedHeckeUnit_mem_preserving cs φ x
    exact fun g => h2 (Subgroup.mem_top g)
  induction b using MonoidAlgebra.induction_on with
  | of g =>
    have h2 : (f g : cs.ExtendedHeckeAlgebra φ) * cs.extendedHeckeUnit φ 1 ∈ _ :=
      (h1 g _ (Submodule.subset_span ⟨1, rfl⟩)).1
    rwa [extendedHeckeUnit_one, Units.val_one, mul_one] at h2
  | add a b ha hb =>
    rw [map_add]
    exact add_mem (ha trivial) (hb trivial)
  | smul r a ha =>
    rw [map_smul]
    exact Submodule.smul_mem _ r (ha trivial)

variable {Λ : Type*} [AddCommGroup Λ] (t : Multiplicative Λ →* cs.ExtendedGroup φ)
  (D : AddSubmonoid Λ)

/-- `θ_0 = 1`, whatever decomposition `0 = λ₁ − λ₂` is chosen. -/
theorem bernsteinElement_zero : cs.bernsteinElement φ t D 0 = 1 := by
  unfold bernsteinElement
  split_ifs with h
  · obtain ⟨-, -, h3⟩ := h.choose_spec
    generalize h.choose = p at h3 ⊢
    rw [sub_eq_zero.mp h3.symm, mul_inv_cancel]
  · rfl

/-- The lengths of the translations add on the dominant cone (Lusztig (6.11)). -/
def IsAdditiveOn : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, cs.extendedLength φ (t (Multiplicative.ofAdd (a + b))) =
    cs.extendedLength φ (t (Multiplicative.ofAdd a)) +
      cs.extendedLength φ (t (Multiplicative.ofAdd b))

variable {t D}

theorem extendedHeckeUnit_translation_mul (hl : IsAdditiveOn cs φ t D) {a b : Λ} (ha : a ∈ D)
    (hb : b ∈ D) : cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd a)) *
      cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd b)) =
        cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd (a + b))) := by
  have h := hl a ha b hb
  rw [ofAdd_add, map_mul] at h ⊢
  exact extendedHeckeUnit_mul cs φ h

theorem commute_translation (hl : IsAdditiveOn cs φ t D) {a b : Λ} (ha : a ∈ D) (hb : b ∈ D) :
    Commute (cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd a)))
      (cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd b))) := by
  show _ * _ = _ * _
  rw [extendedHeckeUnit_translation_mul cs φ hl ha hb,
    extendedHeckeUnit_translation_mul cs φ hl hb ha, add_comm]

/-- `θ_λ = h_{p_{λ₁}} h_{p_{λ₂}}⁻¹` for every decomposition `λ = λ₁ − λ₂` into dominant weights: the
chosen one does not matter. -/
theorem bernsteinElement_sub (hl : IsAdditiveOn cs φ t D) {a b : Λ} (ha : a ∈ D) (hb : b ∈ D) :
    cs.bernsteinElement φ t D (a - b) = cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd a)) *
      (cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd b)))⁻¹ := by
  have hex : ∃ p : Λ × Λ, p.1 ∈ D ∧ p.2 ∈ D ∧ a - b = p.1 - p.2 := ⟨(a, b), ha, hb, rfl⟩
  rw [bernsteinElement, dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  generalize hex.choose = p at h1 h2 h3 ⊢
  have hc := commute_translation cs φ hl hb h2
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, hc.inv_left.eq, ← mul_assoc, eq_mul_inv_iff_mul_eq,
    extendedHeckeUnit_translation_mul cs φ hl ha h2,
    extendedHeckeUnit_translation_mul cs φ hl h1 hb, sub_eq_sub_iff_add_eq_add.1 h3]

/-- `θ_λ = h_{p_λ}` for dominant `λ`. -/
theorem bernsteinElement_of_mem (hl : IsAdditiveOn cs φ t D) {l : Λ} (h : l ∈ D) :
    cs.bernsteinElement φ t D l = cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd l)) := by
  have h1 := bernsteinElement_sub cs φ hl h D.zero_mem
  rwa [sub_zero, ofAdd_zero, map_one, extendedHeckeUnit_one, inv_one, mul_one] at h1

/-- `θ_λ θ_μ = θ_{λ+μ}` for differences `λ` and `μ` of dominant weights. -/
theorem bernsteinElement_add (hl : IsAdditiveOn cs φ t D) {a b c d : Λ} (ha : a ∈ D) (hb : b ∈ D)
    (hc : c ∈ D) (hd : d ∈ D) : cs.bernsteinElement φ t D (a - b) *
      cs.bernsteinElement φ t D (c - d) = cs.bernsteinElement φ t D (a - b + (c - d)) := by
  rw [show a - b + (c - d) = (a + c) - (b + d) by abel, bernsteinElement_sub cs φ hl ha hb,
    bernsteinElement_sub cs φ hl hc hd,
    bernsteinElement_sub cs φ hl (add_mem ha hc) (add_mem hb hd),
    ← extendedHeckeUnit_translation_mul cs φ hl ha hc,
    ← extendedHeckeUnit_translation_mul cs φ hl hb hd, mul_inv_rev, mul_assoc, mul_assoc,
    ← mul_assoc _ _ (_)⁻¹, (commute_translation cs φ hl hb hc).inv_left.eq, mul_assoc,
    (commute_translation cs φ hl hb hd).inv_inv.eq]

theorem bernsteinElement_eq_mul_inv (l : Λ) : ∃ a ∈ D, ∃ b ∈ D,
    cs.bernsteinElement φ t D l = cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd a)) *
      (cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd b)))⁻¹ := by
  unfold bernsteinElement
  split_ifs with h
  · exact ⟨_, h.choose_spec.1, _, h.choose_spec.2.1, rfl⟩
  · exact ⟨0, D.zero_mem, 0, D.zero_mem, (mul_inv_cancel _).symm⟩

/-- Bernstein's subalgebra is commutative. -/
theorem isMulCommutative_bernsteinSubalgebra (hl : IsAdditiveOn cs φ t D) :
    IsMulCommutative (cs.bernsteinSubalgebra φ t D) := by
  have hθ : ∀ l m, Commute (cs.bernsteinElement φ t D l) (cs.bernsteinElement φ t D m) := by
    intro l m
    obtain ⟨a, ha, b, hb, e1⟩ := bernsteinElement_eq_mul_inv cs φ (t := t) (D := D) l
    obtain ⟨c, hc, d, hd, e2⟩ := bernsteinElement_eq_mul_inv cs φ (t := t) (D := D) m
    have hf : ∀ a ∈ D, ∀ c ∈ D, Commute (cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd a)))
      (cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd c))) :=
      fun a ha c hc => commute_translation cs φ hl ha hc
    rw [e1, e2]
    exact ((hf a ha c hc).mul_right (hf a ha d hd).inv_right).mul_left
      ((hf b hb c hc).mul_right (hf b hb d hd).inv_right).inv_left
  unfold bernsteinSubalgebra
  refine Algebra.isMulCommutative_adjoin _ ?_
  rintro _ ⟨l, rfl⟩ _ ⟨m, rfl⟩
  show (cs.bernsteinElement φ t D l : cs.ExtendedHeckeAlgebra φ) * cs.bernsteinElement φ t D m =
    cs.bernsteinElement φ t D m * cs.bernsteinElement φ t D l
  rw [← Units.val_mul, ← Units.val_mul, (hθ l m).eq]

variable (t D)

/-- Non-instance: if all translations are trivial, `A` is the scalars, so `h_s ∉ A`. -/
theorem extendedHeckeUnit_notMem_bernsteinSubalgebra_one (i : B) :
    (cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ) ∉
      cs.bernsteinSubalgebra φ (1 : Multiplicative Λ →* cs.ExtendedGroup φ) D := by
  have h1 : ∀ l, cs.bernsteinElement φ (1 : Multiplicative Λ →* cs.ExtendedGroup φ) D l = 1 :=
    fun l => by
      unfold bernsteinElement
      split_ifs <;> simp only [MonoidHom.one_apply, extendedHeckeUnit_one, inv_one, mul_one]
  intro hmem
  have hle : cs.bernsteinSubalgebra φ (1 : Multiplicative Λ →* cs.ExtendedGroup φ) D ≤ ⊥ := by
    unfold bernsteinSubalgebra
    apply Algebra.adjoin_le
    rintro _ ⟨l, rfl⟩
    simp only [h1, Units.val_one]
    exact Subalgebra.one_mem _
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hle hmem)
  have h2 := linearIndependent_extendedHeckeUnit cs φ
  have h3 : (Finsupp.single (1 : cs.ExtendedGroup φ) c) =
      Finsupp.single (.inl (cs.simple i)) (1 : ℤ[T;T⁻¹]) := h2 (by
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, ← hc,
      extendedHeckeUnit_one, Units.val_one, Algebra.algebraMap_eq_smul_one])
  have h4 : (1 : cs.ExtendedGroup φ) ≠ .inl (cs.simple i) := fun h =>
    simple_ne_one cs i (SemidirectProduct.inl_injective (h.symm.trans (map_one _).symm))
  have h5 := DFunLike.congr_fun h3 (.inl (cs.simple i))
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h4.symm] at h5
  exact zero_ne_one h5

/-- `h_s⁻¹ = h_s + v − v⁻¹`. -/
theorem coe_extendedHeckeUnit_inv (i : B) :
    (((cs.extendedHeckeUnit φ (.inl (cs.simple i)))⁻¹ : (cs.ExtendedHeckeAlgebra φ)ˣ) :
      cs.ExtendedHeckeAlgebra φ) = cs.extendedHeckeUnit φ (.inl (cs.simple i)) +
        (T 1 - T (-1) : ℤ[T;T⁻¹]) • 1 := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [mul_add, mul_smul_comm, mul_one, extendedHeckeUnit_mul_self]

/-- Rank one: `J̃_λ = v⁻¹ (1 − v h_s) θ_λ (1 + v⁻¹ h_s)`. -/
theorem heckeAlternant_singleton (i : B) (l : Λ) :
    cs.heckeAlternant φ t D {i} (finite_parabolicSubgroup_singleton cs i) l =
      (T (-1) : ℤ[T;T⁻¹]) • ((1 - (T 1 : ℤ[T;T⁻¹]) •
        (cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ)) *
          (cs.bernsteinElement φ t D l : cs.ExtendedHeckeAlgebra φ) *
          (1 + (T (-1) : ℤ[T;T⁻¹]) •
            (cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ))) := by
  rw [heckeAlternant, length_parabolicLongestElement_singleton, coe_parabolicSubgroup_singleton,
    finsum_mem_pair (simple_ne_one cs i).symm, finsum_mem_pair (simple_ne_one cs i).symm]
  simp only [map_one, extendedHeckeUnit_one, cs.length_one, cs.length_simple, pow_zero, pow_one,
    one_smul, inv_one, Units.val_one, coe_extendedHeckeUnit_inv, Nat.cast_zero, Nat.cast_one,
    neg_zero, T_zero]
  have h1 : (T 1 : ℤ[T;T⁻¹]) • ((1 : cs.ExtendedHeckeAlgebra φ) + (-T (-1) : ℤ[T;T⁻¹]) •
      (cs.extendedHeckeUnit φ (.inl (cs.simple i)) + (T 1 - T (-1) : ℤ[T;T⁻¹]) • 1)) =
      (T (-1) : ℤ[T;T⁻¹]) • (1 - (T 1 : ℤ[T;T⁻¹]) •
        (cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ)) := by
    match_scalars
    · linear_combination ((T (-1) : ℤ[T;T⁻¹]) - (T 1 : ℤ[T;T⁻¹])) * T_one_mul_T_neg_one
    · ring1
  rw [← smul_mul_assoc, ← smul_mul_assoc, h1, smul_mul_assoc, smul_mul_assoc]

/-- `h_s (1 − v h_s) = −v (1 − v h_s)`. -/
theorem extendedHeckeUnit_mul_sub (i : B) :
    (cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ) *
        (1 - (T 1 : ℤ[T;T⁻¹]) • (cs.extendedHeckeUnit φ (.inl (cs.simple i)) :
          cs.ExtendedHeckeAlgebra φ)) = (-T 1 : ℤ[T;T⁻¹]) • (1 - (T 1 : ℤ[T;T⁻¹]) •
      (cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ)) := by
  rw [mul_sub, mul_one, mul_smul_comm, eq_sub_of_add_eq (extendedHeckeUnit_mul_self cs φ i)]
  match_scalars
  · linear_combination -T_one_mul_T_neg_one
  · ring1

/-- `(1 + v⁻¹ h_s) h_s = v⁻¹ (1 + v⁻¹ h_s)`. -/
theorem add_mul_extendedHeckeUnit (i : B) :
    (1 + (T (-1) : ℤ[T;T⁻¹]) • (cs.extendedHeckeUnit φ (.inl (cs.simple i)) :
        cs.ExtendedHeckeAlgebra φ)) * cs.extendedHeckeUnit φ (.inl (cs.simple i)) =
      (T (-1) : ℤ[T;T⁻¹]) • (1 + (T (-1) : ℤ[T;T⁻¹]) •
        (cs.extendedHeckeUnit φ (.inl (cs.simple i)) : cs.ExtendedHeckeAlgebra φ)) := by
  rw [add_mul, one_mul, smul_mul_assoc, eq_sub_of_add_eq (extendedHeckeUnit_mul_self cs φ i)]
  match_scalars
  · linear_combination -T_one_mul_T_neg_one
  · ring1

/-- Rank one: `J̃_λ` is a sign eigenvector on the left, `h_s J̃_λ = −v J̃_λ`. -/
theorem extendedHeckeUnit_mul_heckeAlternant_singleton (i : B) (l : Λ) :
    cs.extendedHeckeUnit φ (.inl (cs.simple i)) *
        cs.heckeAlternant φ t D {i} (finite_parabolicSubgroup_singleton cs i) l =
      (-T 1 : ℤ[T;T⁻¹]) •
        cs.heckeAlternant φ t D {i} (finite_parabolicSubgroup_singleton cs i) l := by
  rw [heckeAlternant_singleton, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    extendedHeckeUnit_mul_sub, smul_mul_assoc, smul_mul_assoc, smul_comm]

/-- Rank one: `J̃_λ` is an eigenvector on the right, `J̃_λ h_s = v⁻¹ J̃_λ`. -/
theorem heckeAlternant_singleton_mul_extendedHeckeUnit (i : B) (l : Λ) :
    cs.heckeAlternant φ t D {i} (finite_parabolicSubgroup_singleton cs i) l *
        cs.extendedHeckeUnit φ (.inl (cs.simple i)) = (T (-1) : ℤ[T;T⁻¹]) •
      cs.heckeAlternant φ t D {i} (finite_parabolicSubgroup_singleton cs i) l := by
  rw [heckeAlternant_singleton, smul_mul_assoc, mul_assoc, add_mul_extendedHeckeUnit,
    mul_smul_comm, smul_comm]

/-- For the trivial finite Weyl group, `ν = 0` and `ε = ε' = 1`, so `J̃_λ = θ_λ`. -/
theorem heckeAlternant_empty (hJ : Finite (cs.parabolicSubgroup ∅)) (l : Λ) :
    cs.heckeAlternant φ t D ∅ hJ l = (cs.bernsteinElement φ t D l : cs.ExtendedHeckeAlgebra φ) := by
  obtain ⟨h1, -⟩ := (Set.exists_max_image (cs.parabolicSubgroup ∅ : Set W) cs.length
    (Set.toFinite _) ⟨1, (cs.parabolicSubgroup ∅).one_mem⟩).choose_spec
  have hmem : cs.parabolicLongestElement ∅ hJ ∈ (cs.parabolicSubgroup ∅ : Set W) := h1
  rw [coe_parabolicSubgroup_empty, Set.mem_singleton_iff] at hmem
  rw [heckeAlternant, hmem, coe_parabolicSubgroup_empty, finsum_mem_singleton,
    finsum_mem_singleton]
  simp only [map_one, extendedHeckeUnit_one, cs.length_one, pow_zero, one_smul, inv_one,
    Units.val_one, Nat.cast_zero, neg_zero, T_zero, one_mul, mul_one]

end Extended

section RootDatum

open RootPairing.Base

variable {Ω : Type*} [Group Ω] (φ : Ω →* cs.diagramAutGroup)

/-- The element `T_x = v^{-ℓ(x)} h_x` of `H̃`. -/
def iwahoriElement (x : cs.ExtendedGroup φ) : cs.ExtendedHeckeAlgebra φ :=
  (T (-(cs.extendedLength φ x : ℤ)) : ℤ[T;T⁻¹]) •
    (cs.extendedHeckeUnit φ x : cs.ExtendedHeckeAlgebra φ)

/-- `T_x T_y = T_{xy}` when the lengths add. -/
theorem iwahoriElement_mul {x y : cs.ExtendedGroup φ}
    (h : cs.extendedLength φ (x * y) = cs.extendedLength φ x + cs.extendedLength φ y) :
    iwahoriElement cs φ x * iwahoriElement cs φ y = iwahoriElement cs φ (x * y) := by
  rw [iwahoriElement, iwahoriElement, iwahoriElement, smul_mul_smul_comm, ← Units.val_mul,
    extendedHeckeUnit_mul cs φ h, h, ← T_add, Nat.cast_add, neg_add]

/-- `T_s² = (q - 1) T_s + q` with `q = v⁻²`. -/
theorem iwahoriElement_mul_self (i : B) :
    iwahoriElement cs φ (.inl (cs.simple i)) * iwahoriElement cs φ (.inl (cs.simple i)) =
      (T (-2) - 1 : ℤ[T;T⁻¹]) • iwahoriElement cs φ (.inl (cs.simple i)) +
        algebraMap ℤ[T;T⁻¹] _ (T (-2)) := by
  have h := eq_sub_of_add_eq (extendedHeckeUnit_mul_self cs φ i)
  have h2 : (T (-1) : ℤ[T;T⁻¹]) * T (-1) = T (-2) := by rw [← T_add]; rfl
  rw [iwahoriElement, extendedLength_inl, length_simple, smul_mul_smul_comm, Nat.cast_one, h, h2,
    Algebra.algebraMap_eq_smul_one]
  rw [smul_sub, smul_smul, smul_smul, add_comm, sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [← h2]
  linear_combination (-(T (-1) : ℤ[T;T⁻¹])) * T_one_mul_T_neg_one

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype ι] [Module.Finite ℤ X]
  {P : RootPairing ι ℤ X Y} [P.IsReduced] {b : P.Base} {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  {t : Module.Basis P.iwahoriWeylGroup ℤ[T;T⁻¹] H}

/-- The library's affine Hecke algebra of a root datum (`IsExtendedAffineHeckeAlgebra`) is the
subring of `H̃` with the elements `T_x = v^{-ℓ(x)} h_x` and the scalars in `q = v⁻²`, when its
extended affine Weyl group is `W̃`. -/
theorem exists_ringHom_of_isExtendedAffineHeckeAlgebra (h : b.IsExtendedAffineHeckeAlgebra t)
    (e : P.iwahoriWeylGroup ≃* cs.ExtendedGroup φ)
    (hl : ∀ w, cs.extendedLength φ (e w) = IsExtendedAffineHeckeAlgebra.length b w)
    (hs : ∀ i, e.symm (.inl (cs.simple i)) ∈ IsExtendedAffineHeckeAlgebra.simpleReflections b) :
    ∃ F : H →+* cs.ExtendedHeckeAlgebra φ, Function.Injective F ∧
      (∀ w, F (t w) = iwahoriElement cs φ (e w)) ∧
        ∀ n, F (algebraMap ℤ[T;T⁻¹] H (T n)) = algebraMap ℤ[T;T⁻¹] _ (T (-2 * n)) := by
  let σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
    AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (-2 : ℤ))
  have hσ : ∀ n, σ (T n) = T (-2 * n) := fun n => AddMonoidAlgebra.mapDomain_single
  let G : H →+ cs.ExtendedHeckeAlgebra φ :=
    (Finsupp.liftAddHom fun w => (AddMonoidHom.mulRight (iwahoriElement cs φ (e w))).comp
      ((algebraMap ℤ[T;T⁻¹] (cs.ExtendedHeckeAlgebra φ)).comp σ).toAddMonoidHom).comp
      (t.repr : H →ₗ[ℤ[T;T⁻¹]] _).toAddMonoidHom
  have hG : ∀ a w, G (a • t w) = σ a • iwahoriElement cs φ (e w) := fun a w => by
    have h1 : t.repr (a • t w) = Finsupp.single w a := by
      rw [map_smul, t.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : G (a • t w) = Finsupp.liftAddHom (fun w => (AddMonoidHom.mulRight
      (iwahoriElement cs φ (e w))).comp ((algebraMap ℤ[T;T⁻¹]
        (cs.ExtendedHeckeAlgebra φ)).comp σ).toAddMonoidHom) (t.repr (a • t w)) := rfl
    rw [h2, h1, Finsupp.liftAddHom_apply_single, Algebra.smul_def]
    rfl
  have hG1 : ∀ w, G (t w) = iwahoriElement cs φ (e w) := fun w => by
    simpa using hG 1 w
  -- additive maps that agree on the multiples of the basis agree
  have hext : ∀ f g : H →+ cs.ExtendedHeckeAlgebra φ,
      (∀ a w, f (a • t w) = g (a • t w)) → ∀ x, f x = g x := fun f g hfg x => by
    rw [← t.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      map_sum]
    exact Finset.sum_congr rfl fun w _ => hfg _ w
  have hsmul : ∀ a x, G (a • x) = σ a • G x := fun a x =>
    hext (G.comp (DistribSMul.toAddMonoidHom H a))
      ((DistribSMul.toAddMonoidHom (cs.ExtendedHeckeAlgebra φ) (σ a)).comp G) (fun c w => by
        show G (a • c • t w) = σ a • G (c • t w)
        rw [smul_smul, hG, hG, map_mul, mul_smul]) x
  have hone : t 1 = 1 := by
    have h1 : ∀ x, t 1 * x = x := fun x => by
      have h2 : ∀ w, t 1 * t w = t w := fun w => by
        have := h.1 1 w (by rw [← hl, ← hl, ← hl, map_one, one_mul]; simp [extendedLength])
        rwa [one_mul] at this
      refine LinearMap.congr_fun (t.ext fun w => ?_ : LinearMap.mulLeft ℤ[T;T⁻¹] (t 1) =
        LinearMap.id) x
      exact h2 w
    exact (mul_one _).symm.trans (h1 1)
  have hadd : ∀ {w w'}, cs.extendedLength φ (e w * e w') =
      cs.extendedLength φ (e w) + cs.extendedLength φ (e w') → t w * t w' = t (w * w') :=
    fun {w w'} hw => h.1 w w' (by rw [← hl, ← hl, ← hl, map_mul, hw])
  -- the elements with whose `T_w` the map is multiplicative
  let Good : P.iwahoriWeylGroup → Prop := fun w =>
    ∀ x, G (t w * x) = iwahoriElement cs φ (e w) * G x
  have good_of_basis : ∀ w, (∀ w', G (t w * t w') =
      iwahoriElement cs φ (e w) * iwahoriElement cs φ (e w')) → Good w := fun w hw x =>
    hext (G.comp (AddMonoidHom.mulLeft (t w)))
      ((AddMonoidHom.mulLeft (iwahoriElement cs φ (e w))).comp G) (fun a w' => by
        show G (t w * a • t w') = iwahoriElement cs φ (e w) * G (a • t w')
        rw [mul_smul_comm, hsmul, hw, hG, mul_smul_comm]) x
  have good_mul : ∀ {w w'}, Good w → Good w' → cs.extendedLength φ (e w * e w') =
      cs.extendedLength φ (e w) + cs.extendedLength φ (e w') → Good (w * w') :=
    fun {w w'} hw hw' hh x => by
      rw [← hadd hh, mul_assoc, hw, hw', map_mul, ← iwahoriElement_mul cs φ hh, mul_assoc]
  have good_inr : ∀ u, Good (e.symm (.inr u)) := fun u => good_of_basis _ fun w' => by
    have h1 : cs.extendedLength φ (e (e.symm (.inr u)) * e w') =
        cs.extendedLength φ (e (e.symm (.inr u))) + cs.extendedLength φ (e w') := by
      rw [e.apply_symm_apply, extendedLength_inr_mul, extendedLength_inr, zero_add]
    rw [hadd h1, hG1, map_mul, iwahoriElement_mul cs φ h1]
  have good_simple : ∀ i, Good (e.symm (.inl (cs.simple i))) := fun i => good_of_basis _ fun w => by
    have hss : e.symm (.inl (cs.simple i)) * e.symm (.inl (cs.simple i)) = 1 := by
      rw [← map_mul, ← map_mul, simple_mul_simple_self, map_one, map_one]
    have hle : ∀ x, cs.extendedLength φ (.inl (cs.simple i) * x) =
        cs.length (cs.simple i * x.left) := fun x => by simp [extendedLength]
    have h2 : t (e.symm (.inl (cs.simple i))) * t (e.symm (.inl (cs.simple i))) =
        (T 1 - 1 : ℤ[T;T⁻¹]) • t (e.symm (.inl (cs.simple i))) + algebraMap ℤ[T;T⁻¹] H (T 1) := by
      have h3 := h.2 _ (hs i)
      rw [sub_mul, mul_add, mul_one, mul_add, mul_one, ← Algebra.smul_def, sub_eq_zero] at h3
      rw [eq_sub_of_add_eq h3, sub_smul, one_smul]
      abel
    by_cases hd : cs.IsLeftDescent (e w).left i
    · have h1 : cs.extendedLength φ (e (e.symm (.inl (cs.simple i))) *
          e (e.symm (.inl (cs.simple i)) * w)) =
          cs.extendedLength φ (e (e.symm (.inl (cs.simple i)))) +
            cs.extendedLength φ (e (e.symm (.inl (cs.simple i)) * w)) := by
        have h4 := cs.isLeftDescent_iff.1 hd
        rw [← map_mul, ← mul_assoc, hss, one_mul, map_mul, e.apply_symm_apply, hle,
          extendedLength_inl, length_simple, add_comm, h4]
        rfl
      have h5 : t (e.symm (.inl (cs.simple i))) * t (e.symm (.inl (cs.simple i)) * w) = t w := by
        rw [hadd h1, ← mul_assoc, hss, one_mul]
      have h6 : iwahoriElement cs φ (.inl (cs.simple i)) *
          iwahoriElement cs φ (e (e.symm (.inl (cs.simple i)) * w)) =
            iwahoriElement cs φ (e w) := by
        have h7 := iwahoriElement_mul cs φ h1
        rwa [← map_mul, ← mul_assoc, hss, one_mul, e.apply_symm_apply] at h7
      rw [← h5, ← mul_assoc, h2, add_mul, smul_mul_assoc, h5, ← Algebra.smul_def, map_add, hG, hG,
        e.apply_symm_apply, ← h6, ← mul_assoc (iwahoriElement cs φ _), iwahoriElement_mul_self,
        add_mul, smul_mul_assoc, ← Algebra.smul_def, map_sub, map_one, hσ, mul_one]
    · have h1 : cs.extendedLength φ (e (e.symm (.inl (cs.simple i))) * e w) =
          cs.extendedLength φ (e (e.symm (.inl (cs.simple i)))) + cs.extendedLength φ (e w) := by
        rw [e.apply_symm_apply, hle, extendedLength_inl, length_simple,
          cs.not_isLeftDescent_iff.1 hd, add_comm]
        rfl
      rw [hadd h1, hG1, map_mul, iwahoriElement_mul cs φ h1]
  have h1 : iwahoriElement cs φ 1 = 1 := by
    rw [iwahoriElement, extendedHeckeUnit_one]
    simp [extendedLength]
  have good_inl : ∀ ω, cs.IsReduced ω → Good (e.symm (.inl (cs.wordProd ω))) := fun ω hω => by
    induction ω with
    | nil =>
      intro x
      rw [wordProd_nil, map_one, map_one, hone, one_mul, map_one, h1, one_mul]
    | cons i ω ih =>
      have hω' : cs.IsReduced ω := hω.drop 1
      rw [wordProd_cons, map_mul, map_mul]
      refine good_mul (good_simple i) (ih hω') ?_
      have h := hω.eq
      rw [wordProd_cons, List.length_cons] at h
      rw [e.apply_symm_apply, e.apply_symm_apply, ← map_mul, extendedLength_inl, extendedLength_inl,
        extendedLength_inl, h, hω'.eq, length_simple, add_comm]
  have hmul : ∀ w, Good w := fun w => by
    obtain ⟨ω, hω, h1⟩ := cs.exists_isReduced (e w).left
    have h2 : w = e.symm (.inl (cs.wordProd ω)) * e.symm (.inr (e w).right) := by
      rw [← map_mul, ← h1, SemidirectProduct.inl_left_mul_inr_right, e.symm_apply_apply]
    rw [h2]
    refine good_mul (good_inl ω hω) (good_inr _) ?_
    rw [e.apply_symm_apply, e.apply_symm_apply, extendedLength_mul_inr, extendedLength_inr,
      add_zero]
  have hG0 : G 1 = 1 := by
    rw [← hone, hG1, map_one, h1]
  have hmul' : ∀ x y, G (x * y) = G x * G y := fun x y =>
    hext (G.comp (AddMonoidHom.mulRight y)) ((AddMonoidHom.mulRight (G y)).comp G) (fun a w => by
      show G (a • t w * y) = G (a • t w) * G y
      rw [smul_mul_assoc, hsmul, hmul, hG, smul_mul_assoc]) x
  refine ⟨{ G with map_one' := hG0, map_mul' := hmul' }, ?_, hG1, fun n => ?_⟩
  · refine (injective_iff_map_eq_zero G).2 fun x hx => ?_
    have h2 : LinearIndependent ℤ[T;T⁻¹] fun w => iwahoriElement cs φ (e w) :=
      ((linearIndependent_extendedHeckeUnit cs φ).comp e e.injective).units_smul
        fun w => (isUnit_T (-(cs.extendedLength φ (e w) : ℤ))).unit
    have h3 : G x = Finsupp.linearCombination ℤ[T;T⁻¹] (fun w => iwahoriElement cs φ (e w))
        ((t.repr x).mapRange σ (map_zero σ)) := by
      refine Eq.trans ?_ (Finsupp.sum_mapRange_index
        (h := fun w a => a • iwahoriElement cs φ (e w)) fun _ => zero_smul _ _).symm
      simp only [Algebra.smul_def]
      rfl
    have h4 : (t.repr x).mapRange σ (map_zero σ) = 0 := h2 (by rw [← h3, hx, map_zero])
    have h5 : Function.Injective σ := AddMonoidAlgebra.mapDomain_injective fun a b h => by
      have h6 : -2 * a = -2 * b := h
      omega
    refine t.repr.map_eq_zero_iff.1 (Finsupp.ext fun w => h5 ?_)
    have h6 := DFunLike.congr_fun h4 w
    rwa [Finsupp.mapRange_apply, Finsupp.zero_apply, ← map_zero σ] at h6
  · show G _ = _
    rw [Algebra.algebraMap_eq_smul_one, hsmul, hG0, hσ, Algebra.algebraMap_eq_smul_one]

end RootDatum

end General

/-! ### The weight lattice of type `A₁`

The affine Weyl group has two simple reflections `s₀`, `s₁` without a relation, and `σ` exchanges
them. The weight lattice is `ℤρ`, the translation by `ρ` is `s₀σ`, and `s₁` generates the finite
Weyl group. -/

noncomputable section TypeAOne

variable {W : Type*} [Group W] {M : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem M W)

/-- The automorphism of the affine Weyl group of type `A₁` that exchanges `s₀` and `s₁`. -/
def exchange : cs.diagramAutGroup :=
  let f : W →* W := cs.lift ⟨fun i => cs.simple i.rev, fun i j => by
    have h : M i j = M i.rev j.rev := by
      fin_cases i <;> fin_cases j <;> simp [M.symmetric 0 1]
    rw [h]
    exact cs.simple_mul_simple_pow _ _⟩
  have hf : ∀ i, f (cs.simple i) = cs.simple i.rev := fun i => cs.lift_apply_simple _ i
  have h : f.comp f = MonoidHom.id W := cs.ext_simple fun i => by
    rw [MonoidHom.comp_apply, hf, hf, Fin.rev_rev, MonoidHom.id_apply]
  ⟨f.toMulEquiv f h h, by
    show f.toMulEquiv f h h • Set.range cs.simple = Set.range cs.simple
    rw [Set.smul_set_range]
    have h1 : (fun i => f.toMulEquiv f h h • cs.simple i) = cs.simple ∘ Fin.rev :=
      funext hf
    rw [h1, Fin.rev_surjective.range_comp]⟩

theorem exchange_simple (i : Fin 2) : (exchange cs).1 (cs.simple i) = cs.simple i.rev :=
  cs.lift_apply_simple _ i

/-- The translations `p_{nρ} = (s₀σ)ⁿ` by the weights of type `A₁`. -/
def weightTranslation : Multiplicative ℤ →* cs.ExtendedGroup (MonoidHom.id cs.diagramAutGroup) :=
  zpowersHom _ (.inl (cs.simple 0) * .inr (exchange cs))

/-- `(s₀σ)ⁿ = w σⁿ` with `w⁻¹ = ⋯ s₁ s₀` the alternating word of length `n` that ends in `s₀`. -/
theorem left_weightTranslation_inv (n : ℕ) :
    ((weightTranslation cs (Multiplicative.ofAdd (n : ℤ))).left)⁻¹ =
      cs.wordProd (alternatingWord 1 0 n) ∧
    (weightTranslation cs (Multiplicative.ofAdd (n : ℤ))).right = exchange cs ^ n := by
  have h0 : weightTranslation cs (Multiplicative.ofAdd (n : ℤ)) =
      (.inl (cs.simple 0) * .inr (exchange cs)) ^ n := by
    simp [weightTranslation]
  rw [h0]
  induction n with
  | zero => simp [alternatingWord]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by simp [weightTranslation])
    have h3 : ∀ n : ℕ, (exchange cs ^ n).1 (cs.simple 0) = cs.simple (if Even n then 0 else 1) :=
      fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ']
          have h4 := congrArg (exchange cs).1 ih
          refine h4.trans ?_
          rw [exchange_simple]
          by_cases hn : Even n <;> simp [hn, Nat.even_add_one]
    rw [pow_succ]
    constructor
    · rw [alternatingWord_succ', wordProd_cons, ← h1]
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, SemidirectProduct.left_inr, mul_one, mul_inv_rev, h2]
      congr 1
      rw [← h3, ← map_inv, cs.inv_simple]
      rfl
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, one_mul, h2, pow_succ]

/-- The translation by `nρ`, `n ≥ 0`, has length `n`. -/
theorem extendedLength_weightTranslation (hM : M 0 1 = 0) (n : ℕ) :
    cs.extendedLength _ (weightTranslation cs (Multiplicative.ofAdd (n : ℤ))) = n := by
  rw [extendedLength, ← cs.length_inv, (left_weightTranslation_inv cs n).1,
    (Published3.Coxeter.isReduced_alternatingWord cs (.inl ((M.symmetric 1 0).trans hM))).eq,
    length_alternatingWord]

/-- The dominant weights `nρ`, `n ≥ 0`. -/
def dominantWeights : AddSubmonoid ℤ := AddSubmonoid.nonneg ℤ

theorem isAdditiveOn_weightTranslation (hM : M 0 1 = 0) :
    IsAdditiveOn cs _ (weightTranslation cs) dominantWeights := fun a ha b hb => by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ a from ha)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ b from hb)
  simp only [← Nat.cast_add, extendedLength_weightTranslation cs hM]

/-- The weight `ρ` is not in the root lattice, and `θ_ρ = h_{s₀} h_σ`. -/
theorem bernsteinElement_rho (hM : M 0 1 = 0) :
    cs.bernsteinElement _ (weightTranslation cs) dominantWeights 1 =
      cs.extendedHeckeUnit _ (.inl (cs.simple 0)) *
        cs.extendedHeckeUnit _ (.inr (exchange cs)) := by
  rw [bernsteinElement_of_mem cs _ (isAdditiveOn_weightTranslation cs hM)
    (show (0 : ℤ) ≤ 1 from zero_le_one), extendedHeckeUnit_mul_inr, weightTranslation,
    zpowersHom_apply, toAdd_ofAdd, zpow_one]

theorem exchange_mul_self : exchange cs * exchange cs = 1 := by
  refine Subtype.ext (MulEquiv.ext fun w => ?_)
  have h : ((exchange cs).1 : W →* W).comp ((exchange cs).1 : W →* W) = MonoidHom.id W :=
    cs.ext_simple fun i => by
      show (exchange cs).1 ((exchange cs).1 (cs.simple i)) = cs.simple i
      rw [exchange_simple, exchange_simple, Fin.rev_rev]
  exact DFunLike.congr_fun h w

/-- `θ_{-ρ} = h_σ h_{s₀}⁻¹`. -/
theorem bernsteinElement_neg_rho (hM : M 0 1 = 0) :
    cs.bernsteinElement _ (weightTranslation cs) dominantWeights (-1) =
      cs.extendedHeckeUnit _ (.inr (exchange cs)) *
        (cs.extendedHeckeUnit _ (.inl (cs.simple 0)))⁻¹ := by
  have hl := isAdditiveOn_weightTranslation cs hM
  have h1 : (1 : ℤ) ∈ dominantWeights := show (0 : ℤ) ≤ 1 from zero_le_one
  have h2 := bernsteinElement_sub cs _ hl (zero_mem _) h1
  rw [← bernsteinElement_of_mem cs _ hl h1, bernsteinElement_rho cs hM, ofAdd_zero, map_one,
    extendedHeckeUnit_one, one_mul, zero_sub, mul_inv_rev] at h2
  rw [h2]
  congr 1
  rw [inv_eq_iff_mul_eq_one, extendedHeckeUnit_inr_mul, ← map_mul, exchange_mul_self, map_one,
    extendedHeckeUnit_one]

/-- Bernstein's relation (Lusztig's Lemma 7.1) for the weight `ρ` of type `A₁`: `h_{s₁}` commutes
with `θ_ρ + θ_{-ρ}`. -/
theorem commute_bernsteinElement_rho (hM : M 0 1 = 0) :
    Commute (cs.extendedHeckeUnit (MonoidHom.id _) (.inl (cs.simple 1)) :
        cs.ExtendedHeckeAlgebra (MonoidHom.id cs.diagramAutGroup))
      (cs.bernsteinElement (MonoidHom.id _) (weightTranslation cs) dominantWeights 1 +
        cs.bernsteinElement (MonoidHom.id _) (weightTranslation cs) dominantWeights (-1)) := by
  have hx : ∀ i : Fin 2, (cs.extendedHeckeUnit (MonoidHom.id _) (.inr (exchange cs)) :
      cs.ExtendedHeckeAlgebra (MonoidHom.id cs.diagramAutGroup)) *
        cs.extendedHeckeUnit (MonoidHom.id _) (.inl (cs.simple i)) =
      cs.extendedHeckeUnit (MonoidHom.id _) (.inl (cs.simple i.rev)) *
        cs.extendedHeckeUnit (MonoidHom.id _) (.inr (exchange cs)) := fun i => by
    rw [← Units.val_mul, ← Units.val_mul, extendedHeckeUnit_inr_mul, extendedHeckeUnit_mul_inr]
    congr 2
    rw [← exchange_simple]
    exact SemidirectProduct.ext (by simp) (by simp)
  have hA := extendedHeckeUnit_mul_self cs (MonoidHom.id _) 0
  have hB := extendedHeckeUnit_mul_self cs (MonoidHom.id _) 1
  have h0 := hx 0
  have h1 := hx 1
  rw [show Fin.rev (0 : Fin 2) = 1 from rfl] at h0
  rw [show Fin.rev (1 : Fin 2) = 0 from rfl] at h1
  rw [bernsteinElement_rho cs hM, bernsteinElement_neg_rho cs hM, Units.val_mul, Units.val_mul,
    coe_extendedHeckeUnit_inv]
  generalize (cs.extendedHeckeUnit (MonoidHom.id _) (.inl (cs.simple 0)) :
    cs.ExtendedHeckeAlgebra (MonoidHom.id cs.diagramAutGroup)) = a at *
  generalize (cs.extendedHeckeUnit (MonoidHom.id _) (.inl (cs.simple 1)) :
    cs.ExtendedHeckeAlgebra (MonoidHom.id cs.diagramAutGroup)) = b at *
  generalize (cs.extendedHeckeUnit (MonoidHom.id _) (.inr (exchange cs)) :
    cs.ExtendedHeckeAlgebra (MonoidHom.id cs.diagramAutGroup)) = x at *
  show b * (a * x + x * (a + _)) = (a * x + x * (a + _)) * b
  generalize (T 1 - T (-1) : ℤ[T;T⁻¹]) = c at *
  have e1 : b * (a * x + x * (a + c • 1)) = b * a * x + (b * b + c • b) * x := by
    rw [mul_add x, h0]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
  have e2 : (a * x + x * (a + c • 1)) * b = (a * a + c • a) * x + b * a * x := by
    rw [mul_add x, h0]
    simp only [add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, h1]
    abel
  rw [e1, e2, hA, hB, add_comm]

/-- Lusztig's Lemma 7.3 for the weight `ρ` of type `A₁`: `J̃_{-ρ} = -J̃_ρ`. -/
theorem heckeAlternant_neg_rho (hM : M 0 1 = 0) :
    cs.heckeAlternant _ (weightTranslation cs) dominantWeights {1}
        (finite_parabolicSubgroup_singleton cs 1) (-1) =
      -cs.heckeAlternant _ (weightTranslation cs) dominantWeights {1}
        (finite_parabolicSubgroup_singleton cs 1) 1 := by
  have h := (commute_bernsteinElement_rho cs hM).eq
  have hB := extendedHeckeUnit_mul_self cs (MonoidHom.id _) 1
  rw [heckeAlternant_singleton, heckeAlternant_singleton, eq_neg_iff_add_eq_zero, ← smul_add,
    ← add_mul, ← mul_add, add_comm (Units.val _)]
  generalize (cs.bernsteinElement (MonoidHom.id _) (weightTranslation cs) dominantWeights 1 +
    cs.bernsteinElement (MonoidHom.id _) (weightTranslation cs) dominantWeights (-1) :
      cs.ExtendedHeckeAlgebra (MonoidHom.id cs.diagramAutGroup)) = θ at *
  generalize (cs.extendedHeckeUnit (MonoidHom.id _) (.inl (cs.simple 1)) :
    cs.ExtendedHeckeAlgebra (MonoidHom.id cs.diagramAutGroup)) = b at *
  rw [show (1 - (T 1 : ℤ[T;T⁻¹]) • b) * θ = θ * (1 - (T 1 : ℤ[T;T⁻¹]) • b) by
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, h, mul_smul_comm], mul_assoc]
  have h2 : (1 - (T 1 : ℤ[T;T⁻¹]) • b) * (1 + (T (-1) : ℤ[T;T⁻¹]) • b) = 0 := by
    rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, T_one_mul_T_neg_one, one_smul,
      ← hB, sub_smul]
    abel
  rw [h2, mul_zero, smul_zero]

end TypeAOne

end CoxeterSystem.BernsteinSanity
