/-
Tests for factorizable Poisson-Lie groups.
-/
import Canon.Skein.PoissonLie.Factorizable
import Canon.Skein.PoissonLie.Dressing
import Canon.Lemmas.Skein.PoissonLie.AffineDouble
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Tests for factorizable Poisson-Lie groups

* Properties.  In a Manin triple the form makes the Lie algebra of the dual group the dual space
  of that of the group (`bijective_pairing`), so both groups have half the dimension of the
  double.  In a factorizable group every element of the double is a product in each order in
  exactly one way; the group and the dual group embed.
* Examples.  The plane, as an abelian double with the hyperbolic form and its two axes, is
  factorizable (`exists_plane_isFactorizable`).  So is the nonabelian group `Aff` in its
  cotangent double `Aff ⋉ aff*`, with the abelian group `aff*` as dual
  (`exists_cotangent_isFactorizable`, `aff_not_commutative`).
* Non-example.  The double `Aff ⋉ aff*` of the group of affine motions of the line, with `Aff`
  and the graph of the cocycle `g ↦ g · λ - λ` at a point `λ` of the open coadjoint orbit, is not
  factorizable: the second multiplication map misses a hyperplane (`exists_affine_not_isFactorizable`).
* The setting.  The plane is no double of the trivial group and itself
  (`isEmpty_plane_trivial`) nor of two trivial groups (`isEmpty_plane_points`), and the group of
  affine motions, which has no invariant non-degenerate form, is no double at all (`isEmpty_aff`).
-/

namespace PoissonLie.FactorizableSanity

open scoped Manifold ContDiff

open Examples

/-! ### Properties -/

/-- Two embedded groups whose multiplication map is bijective have complementary ranges. -/
theorem isComplement'_range {D A B : Type*} [Group D] [Group A] [Group B] {a : A →* D}
    {b : B →* D} (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : Function.Bijective fun p : A × B => a p.1 * b p.2) :
    a.range.IsComplement' b.range := by
  rw [Subgroup.IsComplement', Subgroup.isComplement_iff_bijective]
  let e : A × B ≃ Prod ↥(a.range : Set D) ↥(b.range : Set D) :=
    (MonoidHom.ofInjective ha).toEquiv.prodCongr (MonoidHom.ofInjective hb).toEquiv
  rw [← e.bijective_comp]
  exact hab

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {D : Type*} [Group D] [TopologicalSpace D] [ChartedSpace E D] [LieGroup 𝓘(ℝ, E) ∞ D]
  [SimplyConnectedSpace D] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E₁ G]
  [LieGroup 𝓘(ℝ, E₁) ∞ G] [SimplyConnectedSpace G] {G' : Type*} [Group G'] [TopologicalSpace G']
  [ChartedSpace E₂ G'] [LieGroup 𝓘(ℝ, E₂) ∞ G'] [SimplyConnectedSpace G']

/-- The form pairs the Lie algebras of the group and of the dual group without degeneracy: each
is the dual space of the other. -/
theorem bijective_pairing (T : IntegratedManinTriple E E₁ E₂ D G G') :
    Function.Bijective fun x : E₁ =>
      (T.form (differential E₁ E T.incl x)).comp (differential E₂ E T.incl').toLinearMap := by
  let i := (differential E₁ E T.incl).toLinearMap
  let j := (differential E₂ E T.incl').toLinearMap
  let Φ : E₁ →ₗ[ℝ] Module.Dual ℝ E₂ := (j.lcomp ℝ ℝ).comp (LinearMap.comp T.form i)
  let Ψ : E₂ →ₗ[ℝ] Module.Dual ℝ E₁ := (i.lcomp ℝ ℝ).comp (LinearMap.comp T.form j)
  have hΦ : Function.Injective Φ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => T.injective_differential ?_)
    rw [map_zero]
    refine T.nondegenerate_form.1 _ fun w => ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := T.bijective_coprod.2 w
    rw [ContinuousLinearMap.coprod_apply, map_add, T.isotropic x a, zero_add]
    exact LinearMap.congr_fun hx b
  have hΨ : Function.Injective Ψ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun y hy => T.injective_differential' ?_)
    rw [map_zero]
    refine T.nondegenerate_form.1 _ fun w => ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := T.bijective_coprod.2 w
    rw [ContinuousLinearMap.coprod_apply, map_add, T.isotropic' y b, add_zero]
    exact LinearMap.congr_fun hy a
  have hd : Module.finrank ℝ E₁ = Module.finrank ℝ (Module.Dual ℝ E₂) := by
    have h₁ := LinearMap.finrank_le_finrank_of_injective hΦ
    have h₂ := LinearMap.finrank_le_finrank_of_injective hΨ
    rw [Subspace.dual_finrank_eq] at h₁ h₂ ⊢
    omega
  exact ⟨hΦ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hΦ⟩

/-- The double of a factorizable group is factorized in both orders, uniquely. -/
theorem bijective_of_isFactorizable {T : IntegratedManinTriple E E₁ E₂ D G G'}
    (h : T.IsFactorizable) :
    (Function.Bijective fun p : G × G' => T.incl p.1 * T.incl' p.2) ∧
      Function.Bijective fun p : G' × G => T.incl' p.1 * T.incl p.2 := by
  obtain ⟨⟨Φ, hΦ⟩, Ψ, hΨ⟩ := h
  constructor
  · rw [show (fun p : G × G' => T.incl p.1 * T.incl' p.2) = Φ from
      funext fun p => (hΦ p.1 p.2).symm]
    exact Φ.toEquiv.bijective
  · rw [show (fun p : G' × G => T.incl' p.1 * T.incl p.2) = Ψ from
      funext fun p => (hΨ p.1 p.2).symm]
    exact Ψ.toEquiv.bijective

/-- The homomorphisms of a factorizable group are injective and their images meet trivially. -/
theorem injective_of_isFactorizable {T : IntegratedManinTriple E E₁ E₂ D G G'}
    (h : T.IsFactorizable) :
    Function.Injective T.incl ∧ Function.Injective T.incl' ∧
      ∀ x y, T.incl x = T.incl' y → x = 1 ∧ y = 1 := by
  have hb := (bijective_of_isFactorizable h).1.1
  refine ⟨fun x x' he => ?_, fun y y' he => ?_, fun x y he => ?_⟩
  · simpa using @hb (x, 1) (x', 1) (by simp [he])
  · simpa using @hb (1, y) (1, y') (by simp [he])
  · have := @hb (x, y⁻¹) (1, 1) (by simp [he])
    simpa using this

/-- On points a factorizable group gives an exact factorization of the double by two subgroups. -/
theorem isExactFactorization_of_isFactorizable {T : IntegratedManinTriple E E₁ E₂ D G G'}
    (h : T.IsFactorizable) : T.incl.range.IsExactFactorization T.incl'.range := by
  obtain ⟨hi, hi', -⟩ := injective_of_isFactorizable h
  obtain ⟨b₁, b₂⟩ := bijective_of_isFactorizable h
  exact ⟨isComplement'_range hi hi' b₁, isComplement'_range hi' hi b₂⟩

end Properties

/-! ### The differentials of the examples -/

theorem differential_plane₁ :
    differential ℝ (ℝ × ℝ) axis₁ = ContinuousLinearMap.inl ℝ ℝ ℝ :=
  Examples.differential_axis₁

theorem differential_plane₂ :
    differential ℝ (ℝ × ℝ) axis₂ = ContinuousLinearMap.inr ℝ ℝ ℝ :=
  Examples.differential_axis₂

theorem differential_shift (x : ℝ × ℝ) :
    differential (ℝ × ℝ) (ℝ × ℝ) (fun h : Aff => Aff.shift * h * Aff.shift⁻¹) x =
      (x.1, x.2 - x.1) :=
  Examples.Aff.differential_conj x

theorem differential_double (g : Examples.AffDouble) (x : ℝ × ℝ × ℝ × ℝ) :
    differential (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ) (fun h : Examples.AffDouble => g * h * g⁻¹) x =
      (x.1, Real.exp g.1 * x.2.1 - g.2.1 * x.1,
        x.2.2.1 + Real.exp (-g.1) * g.2.1 * x.2.2.2 -
          g.2.2.2 * (Real.exp g.1 * x.2.1 - g.2.1 * x.1),
        Real.exp (-g.1) * x.2.2.2 + g.2.2.2 * x.1) :=
  Examples.AffDouble.differential_conj g x

theorem differential_group (x : ℝ × ℝ) :
    differential (ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ) Examples.AffDouble.incl x = (x.1, x.2, 0, 0) :=
  Examples.AffDouble.differential_incl x

theorem differential_group' (x : ℝ × ℝ) :
    differential (ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ) Examples.AffDouble.incl' x = (x.1, x.2, x.2, -x.1) :=
  Examples.AffDouble.differential_incl' x

/-- The Manin triple of the plane and its two axes. -/
noncomputable def plane :
    IntegratedManinTriple (ℝ × ℝ) ℝ ℝ (Trans (ℝ × ℝ)) (Trans ℝ) (Trans ℝ) where
  incl := axis₁
  incl' := axis₂
  contMDiff_incl := (contMDiff_id (M := ℝ)).prodMk_space contMDiff_const
  contMDiff_incl' := contMDiff_const.prodMk_space (contMDiff_id (M := ℝ))
  injective_differential x y h := by
    rw [differential_plane₁] at h
    exact congrArg Prod.fst h
  injective_differential' x y h := by
    rw [differential_plane₂] at h
    exact congrArg Prod.snd h
  form := hyperbolic
  isSymm_form := ⟨fun p q => by simp [hyperbolic]; ring⟩
  nondegenerate_form := hyperbolic_nondegenerate
  form_conj g x y := by
    have h : (fun h : Trans (ℝ × ℝ) => g * h * g⁻¹) = id :=
      funext fun h => by simp [mul_comm g h]
    rw [h, show differential (ℝ × ℝ) (ℝ × ℝ) (id : Trans (ℝ × ℝ) → Trans (ℝ × ℝ)) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) from mfderiv_id]
    rfl
  isotropic x y := by
    rw [differential_plane₁]
    simp [hyperbolic]
  isotropic' x y := by
    rw [differential_plane₂]
    simp [hyperbolic]
  bijective_coprod := by
    rw [differential_plane₁, differential_plane₂, ContinuousLinearMap.coprod_inl_inr]
    exact Function.bijective_id

/-- Example: the plane and its axes form a factorizable triple. -/
theorem exists_plane_isFactorizable :
    ∃ T : IntegratedManinTriple (ℝ × ℝ) ℝ ℝ (Trans (ℝ × ℝ)) (Trans ℝ) (Trans ℝ),
      T.IsFactorizable := by
  have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => p :=
    (contMDiff_fst (M := ℝ) (N := ℝ)).prodMk_space contMDiff_snd
  have h₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ => p :=
    (contDiff_fst.contMDiff (f := fun p : ℝ × ℝ => p.1)).prodMk
      (contDiff_snd.contMDiff (f := fun p : ℝ × ℝ => p.2))
  have h₃ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (p.2, p.1) :=
    (contMDiff_snd (M := ℝ) (N := ℝ)).prodMk_space contMDiff_fst
  have h₄ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ => (p.2, p.1) :=
    (contDiff_snd.contMDiff (f := fun p : ℝ × ℝ => p.2)).prodMk
      (contDiff_fst.contMDiff (f := fun p : ℝ × ℝ => p.1))
  refine ⟨plane, ⟨⟨Equiv.refl (ℝ × ℝ), h₁, h₂⟩, fun x y => ?_⟩,
    ⟨⟨Equiv.prodComm ℝ ℝ, h₃, h₄⟩, fun y x => ?_⟩⟩
  · exact Prod.ext (add_zero (M := ℝ) x).symm (zero_add (M := ℝ) y).symm
  · exact Prod.ext (zero_add (M := ℝ) x).symm (add_zero (M := ℝ) y).symm

/-- The setting: the plane is no double of the trivial group and itself, the form of a Manin
triple being non-degenerate with both groups isotropic. -/
theorem isEmpty_plane_trivial :
    IsEmpty (IntegratedManinTriple (ℝ × ℝ) (Fin 0 → ℝ) (ℝ × ℝ) (Trans (ℝ × ℝ))
      (Trans (Fin 0 → ℝ)) (Trans (ℝ × ℝ))) := by
  refine ⟨fun T => ?_⟩
  have h0 : ∀ v w : ℝ × ℝ, T.form v w = 0 := fun v w => by
    obtain ⟨⟨a, b⟩, rfl⟩ := T.bijective_coprod.2 v
    obtain ⟨⟨a', b'⟩, rfl⟩ := T.bijective_coprod.2 w
    rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply, Subsingleton.elim a 0,
      Subsingleton.elim a' 0]
    simp only [map_zero, zero_add]
    exact T.isotropic' b b'
  have h1 := T.nondegenerate_form.1 (1, 0) fun w => h0 _ w
  simp at h1

/-- The setting: the group of affine motions of the line is no double, whatever the two groups,
as it has no symmetric invariant non-degenerate form. -/
theorem isEmpty_aff :
    IsEmpty (IntegratedManinTriple (ℝ × ℝ) ℝ ℝ Aff (Trans ℝ) (Trans ℝ)) := by
  refine ⟨fun T => ?_⟩
  have h := fun x y => T.form_conj Aff.shift x y
  simp only [differential_shift] at h
  have e : ((1, 0 - 1) : ℝ × ℝ) = ((1, 0) : ℝ × ℝ) - (0, 1) := by simp
  have e' : ((0, 1 - 0) : ℝ × ℝ) = (0, 1) := by simp
  have h12 := h (1, 0) (0, 1)
  have h11 := h (1, 0) (1, 0)
  simp only [e, e', map_sub, LinearMap.sub_apply] at h12 h11
  have h22 : T.form (0, 1) (0, 1) = 0 := by linarith
  have hs : T.form (0, 1) (1, 0) = T.form (1, 0) (0, 1) := T.isSymm_form.eq _ _
  have h21 : T.form (0, 1) (1, 0) = 0 := by linarith
  have hd := T.nondegenerate_form.1 (0, 1) fun w => by
    have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • (0, 1) := by simp
    rw [hw, map_add, map_smul, map_smul, h21, h22]
    simp
  simp at hd

/-- The setting: the plane is no double of two trivial groups, the Lie algebra of a double being
the sum of those of the two groups. -/
theorem isEmpty_plane_points :
    IsEmpty (IntegratedManinTriple (ℝ × ℝ) (Fin 0 → ℝ) (Fin 0 → ℝ) (Trans (ℝ × ℝ))
      (Trans (Fin 0 → ℝ)) (Trans (Fin 0 → ℝ))) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨p, hp⟩ := T.bijective_coprod.2 (1, 0)
  rw [Subsingleton.elim p 0, map_zero] at hp
  exact zero_ne_one (congrArg (fun p : ℝ × ℝ => p.1) hp)

namespace Cotangent

open Examples.AffDouble

/-- The homomorphism of the dual space `aff*` into the double, as its normal subgroup. -/
noncomputable def inclForms : Trans (ℝ × ℝ) →* Examples.AffDouble :=
  MonoidHom.mk' (fun p => ((0, 0, p.1, p.2) : ℝ × ℝ × ℝ × ℝ)) fun p q => by
    show ((0 : ℝ), (0 : ℝ), p.1 + q.1, p.2 + q.2) = mulFun (0, 0, p.1, p.2) (0, 0, q.1, q.2)
    simp [mulFun]

theorem differential_inclForms (x : ℝ × ℝ) :
    differential (ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ) inclForms x = (0, 0, x.1, x.2) := by
  refine (DFunLike.congr_fun (differential_eq (f := fun p : ℝ × ℝ => ((0 : ℝ), (0 : ℝ), p.1, p.2))
    (z := (0, 0)) ((hasFDerivAt_const (0 : ℝ) _).prodMk ((hasFDerivAt_const (0 : ℝ) _).prodMk
      (hasFDerivAt_fst.prodMk hasFDerivAt_snd)))) x).trans ?_
  rfl

/-- The cotangent double of `Aff`: the Manin triple `(aff, aff*, aff ⋉ aff*)`. -/
noncomputable def triple :
    IntegratedManinTriple (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) Examples.AffDouble Aff
      (Trans (ℝ × ℝ)) where
  incl := incl
  incl' := inclForms
  contMDiff_incl := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ), (0 : ℝ)) := by fun_prop
    exact h.contMDiff
  contMDiff_incl' := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((0 : ℝ), (0 : ℝ), p.1, p.2) := by fun_prop
    exact h.contMDiff
  injective_differential x y h := by
    rw [differential_group, differential_group] at h
    have h₁ : x.1 = y.1 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.1) h
    exact Prod.ext h₁ (congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) h)
  injective_differential' x y h := by
    rw [differential_inclForms, differential_inclForms] at h
    exact congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2) h
  form := form
  isSymm_form := ⟨fun p q => by simp [form]; ring⟩
  nondegenerate_form := by
    refine ⟨fun x hx => Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)),
      fun x hx => Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · simpa [form] using hx (0, 0, 1, 0)
    · simpa [form] using hx (0, 0, 0, 1)
    · simpa [form] using hx (1, 0, 0, 0)
    · simpa [form] using hx (0, 1, 0, 0)
    · simpa [form] using hx (0, 0, 1, 0)
    · simpa [form] using hx (0, 0, 0, 1)
    · simpa [form] using hx (1, 0, 0, 0)
    · simpa [form] using hx (0, 1, 0, 0)
  form_conj g x y := by
    rw [differential_double, differential_double]
    simp only [form, LinearMap.mk₂_apply, Real.exp_neg]
    field_simp
    ring
  isotropic x y := by
    rw [differential_group, differential_group]
    simp [form]
  isotropic' x y := by
    rw [differential_inclForms, differential_inclForms]
    simp [form]
  bijective_coprod := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun z => ((z.1, z.2.1), z.2.2), fun p => ?_,
      fun z => ?_⟩ <;>
    simp [ContinuousLinearMap.coprod_apply, differential_group, differential_inclForms, ← Prod.zero_eq_mk]

/-- The multiplication of a motion and a form as an equivalence with the double. -/
noncomputable def mulEquiv : Aff × Trans (ℝ × ℝ) ≃ Examples.AffDouble where
  toFun p := ((p.1.1, p.1.2, p.2.1 + Real.exp (-p.1.1) * p.1.2 * p.2.2,
    Real.exp (-p.1.1) * p.2.2) : ℝ × ℝ × ℝ × ℝ)
  invFun q := (((q.1, q.2.1) : ℝ × ℝ),
    ((q.2.2.1 - q.2.1 * q.2.2.2, Real.exp q.1 * q.2.2.2) : ℝ × ℝ))
  left_inv p := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show p.2.1 + Real.exp (-p.1.1) * p.1.2 * p.2.2 - p.1.2 * (Real.exp (-p.1.1) * p.2.2) = p.2.1
      ring
    · show Real.exp p.1.1 * (Real.exp (-p.1.1) * p.2.2) = p.2.2
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  right_inv q := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · show q.2.2.1 - q.2.1 * q.2.2.2 + Real.exp (-q.1) * q.2.1 * (Real.exp q.1 * q.2.2.2) = q.2.2.1
      rw [Real.exp_neg]
      field_simp
      ring
    · show Real.exp (-q.1) * (Real.exp q.1 * q.2.2.2) = q.2.2.2
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The multiplication of a form and a motion as an equivalence with the double. -/
def mulEquiv' : Trans (ℝ × ℝ) × Aff ≃ Examples.AffDouble where
  toFun p := ((p.2.1, p.2.2, p.1.1, p.1.2) : ℝ × ℝ × ℝ × ℝ)
  invFun q := ((q.2.2 : ℝ × ℝ), ((q.1, q.2.1) : ℝ × ℝ))
  left_inv _ := rfl
  right_inv _ := rfl

end Cotangent

/-- `Aff` is not commutative: a dilation and a translation do not commute. -/
theorem aff_not_commutative : ∃ p q : Aff, p * q ≠ q * p := by
  refine ⟨((1, 0) : ℝ × ℝ), ((0, 1) : ℝ × ℝ), fun h => ?_⟩
  have h₂ : (0 : ℝ) + Real.exp 1 * 1 = 1 + Real.exp 0 * 0 :=
    congrArg (fun p : ℝ × ℝ => p.2) h
  have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  linarith

open Cotangent in
/-- Example: the nonabelian group `Aff` is factorizable in its cotangent double, every element
being a motion times a form and a form times a motion. -/
theorem exists_cotangent_isFactorizable :
    ∃ T : IntegratedManinTriple (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) Examples.AffDouble Aff
      (Trans (ℝ × ℝ)), T.IsFactorizable := by
  refine ⟨triple, ⟨⟨mulEquiv, ?_, ?_⟩, fun x y => ?_⟩, ⟨mulEquiv', ?_, ?_⟩, fun y x => ?_⟩
  · have hc : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (p.1.1, p.1.2, p.2.1 + Real.exp (-p.1.1) * p.1.2 * p.2.2,
          Real.exp (-p.1.1) * p.2.2) := by fun_prop
    exact hc.contMDiff.comp
      ((contMDiff_fst (M := ℝ × ℝ) (N := ℝ × ℝ)).prodMk_space contMDiff_snd)
  · have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
    have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ =>
        (q.2.2.1 - q.2.1 * q.2.2.2, Real.exp q.1 * q.2.2.2) := by fun_prop
    exact h₁.contMDiff.prodMk h₂.contMDiff
  · show mulEquiv (x, y) = Examples.AffDouble.mulFun (x.1, x.2, 0, 0) (0, 0, y.1, y.2)
    simp [Examples.AffDouble.mulFun, mulEquiv]
    rfl
  · have hc : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.2.1, p.2.2, p.1.1, p.1.2) := by
      fun_prop
    exact hc.contMDiff.comp
      ((contMDiff_fst (M := ℝ × ℝ) (N := ℝ × ℝ)).prodMk_space contMDiff_snd)
  · have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => q.2.2 := by fun_prop
    have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
    exact h₁.contMDiff.prodMk h₂.contMDiff
  · show mulEquiv' (y, x) = Examples.AffDouble.mulFun (0, 0, y.1, y.2) (x.1, x.2, 0, 0)
    simp [Examples.AffDouble.mulFun, mulEquiv']
    rfl

namespace AffDouble

open Examples.AffDouble

/-- The Manin triple of the double of `Aff`. -/
noncomputable def triple :
    IntegratedManinTriple (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) AffDouble Aff Aff where
  incl := incl
  incl' := incl'
  contMDiff_incl := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ), (0 : ℝ)) := by fun_prop
    exact h.contMDiff
  contMDiff_incl' := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (p.1, p.2, Real.exp (-p.1) * p.2, Real.exp (-p.1) - 1) := by fun_prop
    exact h.contMDiff
  injective_differential x y h := by
    rw [differential_group, differential_group] at h
    have h₁ : x.1 = y.1 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.1) h
    exact Prod.ext h₁ (congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) h)
  injective_differential' x y h := by
    rw [differential_group', differential_group'] at h
    have h₁ : x.1 = y.1 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.1) h
    exact Prod.ext h₁ (congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) h)
  form := form
  isSymm_form := ⟨fun p q => by simp [form]; ring⟩
  nondegenerate_form := by
    refine ⟨fun x hx => Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)),
      fun x hx => Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · simpa [form] using hx (0, 0, 1, 0)
    · simpa [form] using hx (0, 0, 0, 1)
    · simpa [form] using hx (1, 0, 0, 0)
    · simpa [form] using hx (0, 1, 0, 0)
    · simpa [form] using hx (0, 0, 1, 0)
    · simpa [form] using hx (0, 0, 0, 1)
    · simpa [form] using hx (1, 0, 0, 0)
    · simpa [form] using hx (0, 1, 0, 0)
  form_conj g x y := by
    rw [differential_double, differential_double]
    simp only [form, LinearMap.mk₂_apply, Real.exp_neg]
    field_simp
    ring
  isotropic x y := by
    rw [differential_group, differential_group]
    simp [form]
  isotropic' x y := by
    rw [differential_group', differential_group']
    simp [form]
  bijective_coprod := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun z => ((z.1 + z.2.2.2, z.2.1 - z.2.2.1),
      (-z.2.2.2, z.2.2.1)), fun p => ?_, fun z => ?_⟩
    · simp only [ContinuousLinearMap.coprod_apply, differential_group,
        differential_group']
      simp
    · simp only [ContinuousLinearMap.coprod_apply, differential_group,
        differential_group']
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp

/-- The second multiplication map of the triple misses the points with last coordinate `-1`. -/
theorem incl'_mul_incl_ne (y x : Aff) :
    incl' y * incl x ≠ (((0, 0, 0, -1) : ℝ × ℝ × ℝ × ℝ) : AffDouble) := by
  intro h
  have h4 : Real.exp (-y.1) - 1 + Real.exp (-y.1) * 0 = -1 :=
    congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) h
  linarith [Real.exp_pos (-y.1)]

end AffDouble

/-- Non-example: the double of the affine motions is a Manin triple of a group which is not
factorizable. -/
theorem exists_affine_not_isFactorizable :
    ∃ T : IntegratedManinTriple (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) AffDouble Aff Aff,
      ¬ T.IsFactorizable := by
  refine ⟨AffDouble.triple, fun h => ?_⟩
  obtain ⟨⟨y, x⟩, hyx⟩ := (bijective_of_isFactorizable h).2.2
    (((0, 0, 0, -1) : ℝ × ℝ × ℝ × ℝ) : AffDouble)
  exact AffDouble.incl'_mul_incl_ne y x hyx

end PoissonLie.FactorizableSanity
