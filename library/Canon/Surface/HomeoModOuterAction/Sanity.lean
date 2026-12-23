/-
Tests of the outer action of the mapping class group.
-/
import Canon.Surface.HomeoModOuterAction
import Canon.Lemmas.Surface.TorusHomeoTwist
import Canon.Surface.DehnNielsenBaer.Sanity
import Canon.Lemmas.Surface.PuncturedTorusShearAut
import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.Surface.Homeotopy.Sanity

/-!
# Tests of the action of `Mod(S)` by outer automorphisms

* `outerAction_mk`: a homeomorphism acts by conjugation along any path back to the base point.
* `outerAction_basepointChange`: the base point does not matter; `outerAction_mod`: the classes
  of diffeomorphisms act by the same formula.
* `outerAction_homeoModHom`: on the torus the class of a matrix of `SL(2, ℤ)` acts by that
  matrix, not by its transpose or its inverse.
* `outerAction_homeoModHom_injective`: different matrices act differently.
* `outerAction_not_commute`: the order of a product matters.
* `outerAction_puncturedShear`: on the punctured torus the shear, which moves the base point,
  acts on the free group by `α ↦ β α`, `β ↦ β`.
* `outerAction_shear_ne_one`: the action is not trivial, and the shear and its inverse differ.
* `isLeftAction_outAction_outerAction`, `outAction_outerAction_mk`: through it mapping classes
  act on `Hom(π₁, G)/G`, independently of paths, inner automorphisms acting trivially;
  `outAction_outerAction_shear_ne`: on the torus the shear moves a class.
* `outerAction_annulusTwist`: with boundary the action is not injective.
-/

noncomputable section

namespace Surface.HomeoModOuterActionSanity

open scoped Manifold

open Homeomorph Homeomorph.MappingClassGroup

/-- A homeomorphism acts as the automorphism induced along any path back to the base point. -/
theorem outerAction_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [PathConnectedSpace S]
    (o : Manifold.Orientation I S) (x : S) (f : homeoGroup o (∅ : Set S))
    (γ : Path ((f : S ≃ₜ S) x) x) :
    HomeoMod.outerAction o x (HomeoMod.mk f) =
      QuotientGroup.mk ((f : S ≃ₜ S).mulAutFundamentalGroup γ) :=
  (Homeomorph.toOuterMulAut_eq_mk x (f : S ≃ₜ S) γ)

/-- The base point does not matter: along any path from `x` to `y` the values at the two points
have representatives that correspond under the change of base point. -/
theorem outerAction_basepointChange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [PathConnectedSpace S]
    (o : Manifold.Orientation I S) (x y : S) (f : homeoGroup o (∅ : Set S)) (η : Path x y) :
    ∃ (φ : MulAut (FundamentalGroup.Concat S x)) (ψ : MulAut (FundamentalGroup.Concat S y)),
      HomeoMod.outerAction o x (HomeoMod.mk f) = QuotientGroup.mk φ ∧
      HomeoMod.outerAction o y (HomeoMod.mk f) = QuotientGroup.mk ψ ∧
      ∀ a, ψ (FundamentalGroup.Concat.basepointChange η a) =
        FundamentalGroup.Concat.basepointChange η (φ a) :=
  exists_mulAut_basepointChange x y (f : S ≃ₜ S) η

open scoped ContDiff in
/-- The source's setting: through the map of classes of diffeomorphisms to classes of
homeomorphisms, the components of the group of orientation-preserving diffeomorphisms act, the
class of `f` by the automorphism that `f` induces along any path. -/
theorem outerAction_mod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [PathConnectedSpace S]
    (o : Manifold.Orientation I S) (x : S) :
    ∃ χ : Mod o (∅ : Set S) →* HomeoMod o (∅ : Set S),
      ∀ (f : diffeoGroup o (∅ : Set S)) (γ : Path ((f : S ≃ₜ S) x) x),
        χ (QuotientGroup.mk f) =
            HomeoMod.mk ⟨(f : S ≃ₜ S), HomeotopySanity.diffeoGroup_subset_homeoGroup o ∅ f.2⟩ ∧
          HomeoMod.outerAction o x (χ (QuotientGroup.mk f)) =
            QuotientGroup.mk ((f : S ≃ₜ S).mulAutFundamentalGroup γ) := by
  obtain ⟨χ, hχ⟩ := HomeotopySanity.exists_monoidHom_mod o (∅ : Set S)
  refine ⟨χ, fun f γ => ⟨hχ f, ?_⟩⟩
  rw [hχ f]
  exact outerAction_mk o x ⟨(f : S ≃ₜ S), HomeotopySanity.diffeoGroup_subset_homeoGroup o ∅ f.2⟩ γ

/-! ### The action on classes of representations -/

section Representations

open CharacterVariety (HomConj outAction)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [PathConnectedSpace S]
  (o : Manifold.Orientation I S) (x : S) {G : Type*} [Group G]

/-- Through the outer action `Mod(S)` acts from the left on `Hom(π₁, G)/G`, and inner
automorphisms act trivially there. -/
theorem isLeftAction_outAction_outerAction (a b : HomeoMod o (∅ : Set S))
    (c : FundamentalGroup.Concat S x) (z : HomConj (FundamentalGroup.Concat S x) G) :
    outAction (HomeoMod.outerAction o x 1) z = z ∧
      outAction (HomeoMod.outerAction o x (a * b)) z =
        outAction (HomeoMod.outerAction o x a) (outAction (HomeoMod.outerAction o x b) z) ∧
      outAction (QuotientGroup.mk (MulAut.conj c)) z = z := by
  refine ⟨?_, ?_, ?_⟩
  · show (HomConj.outComapHom _ _ (HomeoMod.outerAction o x 1)⁻¹).unop z = z
    rw [map_one, inv_one, map_one]
    rfl
  · show (HomConj.outComapHom _ _ (HomeoMod.outerAction o x (a * b))⁻¹).unop z = _
    rw [map_mul, mul_inv_rev, map_mul]
    rfl
  · show (HomConj.outComapHom _ _
      (QuotientGroup.mk (MulAut.conj c) : OuterMulAut _)⁻¹).unop z = z
    rw [(QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨c, rfl⟩), inv_one, map_one]
    rfl

/-- The class of `f` sends the class of `φ` to that of `φ` composed with the inverse of the
automorphism induced by `f`, whatever the path. -/
theorem outAction_outerAction_mk (f : homeoGroup o (∅ : Set S)) (γ : Path ((f : S ≃ₜ S) x) x)
    (φ : FundamentalGroup.Concat S x →* G) :
    outAction (HomeoMod.outerAction o x (HomeoMod.mk f)) (HomConj.mk φ) =
      HomConj.mk (φ.comp ((f : S ≃ₜ S).mulAutFundamentalGroup γ)⁻¹.toMonoidHom) := by
  rw [outerAction_mk o x f γ]
  rfl

end Representations

/-! ### The shear of the punctured torus -/

/-- **A value where the fundamental group is not abelian and the base point moves.**  On the
punctured torus the shear sends the loop `α` to `β α` and fixes `β`, up to an inner
automorphism; this class is not trivial. -/
theorem outerAction_puncturedShear :
    (∃ φ : MulAut (FundamentalGroup.Concat puncturedTorus puncturedTorus.basePoint),
      HomeoMod.outerAction (torusOrientation.restrictOpens puncturedTorus) puncturedTorus.basePoint
          (HomeoMod.mk ⟨puncturedTorus.shear, puncturedTorus.shear_mem_homeoGroup⟩) = QuotientGroup.mk φ ∧
        φ (FundamentalGroup.Concat.mk puncturedTorus.loopFst) =
          FundamentalGroup.Concat.mk puncturedTorus.loopSnd *
            FundamentalGroup.Concat.mk puncturedTorus.loopFst ∧
        φ (FundamentalGroup.Concat.mk puncturedTorus.loopSnd) =
          FundamentalGroup.Concat.mk puncturedTorus.loopSnd) ∧
      HomeoMod.outerAction (torusOrientation.restrictOpens puncturedTorus) puncturedTorus.basePoint
          (HomeoMod.mk ⟨puncturedTorus.shear, puncturedTorus.shear_mem_homeoGroup⟩) ≠ 1 :=
  ⟨toOuterMulAut_puncturedShear, toOuterMulAut_puncturedShear_ne_one⟩

/-! ### The torus -/

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- The class of a matrix acts on `π₁(T²) = ℤ²` by the matrix. -/
theorem outerAction_homeoModHom (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ φ : MulAut (FundamentalGroup.Concat (Circle × Circle) (1, 1)),
      HomeoMod.outerAction o ((1, 1) : Circle × Circle) (Torus.homeoModHom o A) =
          QuotientGroup.mk φ ∧
        ∀ y, FundamentalGroup.torusEquiv 1 1 (φ y).unop =
          ((FundamentalGroup.torusEquiv 1 1 y.unop).1 ^ A.1 0 0 *
              (FundamentalGroup.torusEquiv 1 1 y.unop).2 ^ A.1 0 1,
            (FundamentalGroup.torusEquiv 1 1 y.unop).1 ^ A.1 1 0 *
              (FundamentalGroup.torusEquiv 1 1 y.unop).2 ^ A.1 1 1) :=
  MappingClassGroup.toOuterMulAut_monomial_value _ _ _ _ _ fun a b => Torus.slDiffeo_apply o A (a, b)

/-- Different matrices act by different outer classes. -/
theorem outerAction_homeoModHom_injective :
    Function.Injective fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      HomeoMod.outerAction o ((1, 1) : Circle × Circle) (Torus.homeoModHom o A) := by
  intro A B h
  obtain ⟨φ, hφ, hA⟩ := outerAction_homeoModHom o A
  obtain ⟨ψ, hψ, hB⟩ := outerAction_homeoModHom o B
  obtain ⟨c, hc⟩ := QuotientGroup.eq.1 ((hφ.symm.trans h).trans hψ : QuotientGroup.mk φ = _)
  have key : ∀ y, FundamentalGroup.torusEquiv 1 1 (ψ y).unop =
      FundamentalGroup.torusEquiv 1 1 (φ y).unop := fun y => by
    have h1 := congrArg (fun z => FundamentalGroup.torusEquiv 1 1 (φ z).unop)
      (DFunLike.congr_fun hc y)
    simp only [MulAut.mul_apply, MulAut.apply_inv_self] at h1
    rw [← h1, MulAut.conj_apply, map_mul φ, map_mul φ, map_inv φ,
      MulOpposite.map_unop_conj_eq (FundamentalGroup.torusEquiv 1 1)]
  have k₁ := key (MulOpposite.op
    ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1)))
  have k₂ := key (MulOpposite.op
    ((FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1)))
  rw [hA, hB] at k₁ k₂
  simp [Prod.ext_iff, ← ofAdd_zsmul] at k₁ k₂
  ext i j
  fin_cases i <;> fin_cases j
  · exact k₁.1.symm
  · exact k₂.1.symm
  · exact k₁.2.symm
  · exact k₂.2.symm

/-- The order of the product matters, so the rule with `f⁻¹` in place of `f` is no homomorphism:
two matrices whose products differ act by classes that do not commute. -/
theorem outerAction_not_commute :
    ∃ a b : HomeoMod o (∅ : Set (Circle × Circle)),
      HomeoMod.outerAction o ((1, 1) : Circle × Circle) (a * b) ≠
        HomeoMod.outerAction o ((1, 1) : Circle × Circle) (b * a) := by
  let u : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  let v : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  refine ⟨Torus.homeoModHom o u, Torus.homeoModHom o v, ?_⟩
  rw [← map_mul, ← map_mul]
  intro h
  have h1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 0 0)
    (outerAction_homeoModHom_injective o h)
  simp only [u, v] at h1
  exact absurd h1 (by decide)

/-- The shear acts non-trivially, even after squaring. -/
theorem outerAction_shear_ne_one :
    HomeoMod.outerAction o ((1, 1) : Circle × Circle)
          (Torus.homeoModHom o (⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ :
            Matrix.SpecialLinearGroup (Fin 2) ℤ)) *
        HomeoMod.outerAction o ((1, 1) : Circle × Circle)
          (Torus.homeoModHom o (⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ :
            Matrix.SpecialLinearGroup (Fin 2) ℤ)) ≠ 1 := by
  intro h
  refine MappingClassGroup.toOuterMulAut_shear_sq_ne_one.2 ?_
  have e : ∀ f : Circle × Circle ≃ₜ Circle × Circle,
      (∀ p, f p = (p.1, p.1 * p.2)) → f = Homeomorph.shearMulRight Circle :=
    fun f hf => Homeomorph.ext hf
  have := e (Torus.slDiffeo o
      (⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Circle × Circle ≃ₜ Circle × Circle) fun p => by
    refine (Torus.slDiffeo_apply o _ p).trans ?_
    simp
  rw [← this]
  exact h

/-- The action on classes of representations is not trivial: on the torus the shear moves the
class of the character `(k, l) ↦ l`. -/
theorem outAction_outerAction_shear_ne :
    ∃ φ : FundamentalGroup.Concat (Circle × Circle) (1, 1) →* Multiplicative ℤ,
      CharacterVariety.outAction (HomeoMod.outerAction o ((1, 1) : Circle × Circle)
          (Torus.homeoModHom o (⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ :
            Matrix.SpecialLinearGroup (Fin 2) ℤ))) (CharacterVariety.HomConj.mk φ) ≠
        CharacterVariety.HomConj.mk φ := by
  let e := FundamentalGroup.torusEquiv 1 1
  let φ : FundamentalGroup.Concat (Circle × Circle) (1, 1) →* Multiplicative ℤ :=
    { toFun := fun y => (e y.unop).2
      map_one' := congrArg Prod.snd (map_one e)
      map_mul' := fun a b =>
        (congrArg Prod.snd (map_mul e b.unop a.unop)).trans (mul_comm _ _) }
  refine ⟨φ, fun h => ?_⟩
  obtain ⟨α, hα, hα'⟩ := outerAction_homeoModHom o
    (⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
  rw [hα] at h
  obtain ⟨γ, hγ⟩ : CharacterVariety.IsHomConj _ _ (φ.comp (α⁻¹).toMonoidHom) φ :=
    Quotient.exact h
  let y : FundamentalGroup.Concat (Circle × Circle) (1, 1) :=
    MulOpposite.op (e.symm (Multiplicative.ofAdd 1, 1))
  -- `φ` is `0` at the first loop and `1` at its image under the shear
  have h1 := DFunLike.congr_fun hγ (α y)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
    MulEquiv.symm_apply_apply, MulAut.conj_apply, mul_inv_cancel_comm] at h1
  simp [φ, e, hα', y] at h1

/-! ### The annulus -/

attribute [local instance] MappingClassGroup.pathConnectedSpace_annulus

/-- With boundary the action is not injective: a twist of the annulus by a non-zero whole number
of turns is a non-trivial mapping class, as isotopies fix the boundary, and it acts trivially. -/
theorem outerAction_annulusTwist
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1))
    {n : ℤ} (hn : n ≠ 0) (x : Circle × Set.Icc (0 : ℝ) 1) :
    (HomeoMod.mk ⟨_, (HomeotopySanity.twist_mem_iff o (n : ℝ)).2 ⟨n, rfl⟩⟩ :
        HomeoMod o (∅ : Set (Circle × Set.Icc (0 : ℝ) 1))) ≠ HomeoMod.mk 1 ∧
      HomeoMod.outerAction o x
        (HomeoMod.mk ⟨_, (HomeotopySanity.twist_mem_iff o (n : ℝ)).2 ⟨n, rfl⟩⟩) = 1 := by
  refine ⟨HomeotopySanity.twist_ne_one o hn, ?_⟩
  let h : (AnnulusTwist.twist (n : ℝ) : C(Circle × Set.Icc (0 : ℝ) 1, Circle × Set.Icc (0 : ℝ) 1)
      ).Homotopy ((1 : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) :
        C(Circle × Set.Icc (0 : ℝ) 1, Circle × Set.Icc (0 : ℝ) 1)) :=
    { toFun := fun q => AnnulusTwist.twist ((1 - (q.1 : ℝ)) * n) q.2
      continuous_toFun := by
        have hc := AnnulusTwist.contDiff_profile.continuous
        simp only [AnnulusTwist.twist_apply]
        fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp [AnnulusTwist.twist_zero] }
  have h1 : MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk (AnnulusTwist.twist (n : ℝ))) =
      MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk 1) :=
    MappingClassGroup.toOuterMulAut_of_homotopic x _ _ ⟨h⟩
  have h2 : MappingClassGroup.mk (1 : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) =
      1 := map_one (QuotientGroup.mk' _)
  rw [h2, map_one] at h1
  exact h1

end Surface.HomeoModOuterActionSanity

end
