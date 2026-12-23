import Canon.Topology.Knot.Khovanov.TangleOneOne.Basic
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section

universe u

namespace Khovanov.TangleOneOneSanity

open Set CategoryTheory MonoidalCategory ClosedOrientedManifold Khovanov
open scoped ContDiff TensorProduct CategoryTheory.MonoidalCategory.MonoidalLeftAction
  RealInnerProductSpace

/-- Isotopy of marked links is reflexive (the constant isotopy, `φ = id`). Catches the components'
orientations compared with the wrong sign (`φ (s + 1) = φ s - 1`).
Catalogue: qt-def-marked-link-closure-of-a-1-1-tangle. -/
theorem markedLink_isotopic_refl (L : MarkedLink) : L.Isotopic L :=
  ⟨fun _ => Homeomorph.refl _, (Homeomorph.refl _).continuous.comp continuous_snd, rfl,
    ⟨Homeomorph.refl ℝ, fun _ => rfl, fun _ => rfl⟩, Equiv.refl _,
    fun _ => ⟨Homeomorph.refl ℝ, fun _ => rfl, fun _ => rfl⟩⟩

/-- `X` lowers the degree of `A` by `2`: `X (r + sX) = rX`. -/
theorem eps_smul_mem_frobeniusGrading {j : ℤ} {x : DualNumber GroundRing}
    (hx : x ∈ frobeniusGrading j) :
    (DualNumber.eps : DualNumber GroundRing) * x ∈ frobeniusGrading (j - 2) := by
  obtain ⟨h1, -⟩ := hx
  refine show _ ∧ _ from ⟨?_, ?_⟩
  · rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]; exact zero_mem _
  · have e : ((DualNumber.eps : DualNumber GroundRing) * x).snd = x.fst := by
      simp [TrivSqZeroExt.snd_mul]
    rw [e, show j - 2 + 1 = j - 1 by ring]; exact h1

/-- `A` with its own multiplication is a graded `A`-module. Catches `X` of the wrong
degree (e.g. `+2`, which `A`'s multiplication does not have).
Catalogue: qt-def-graded-a-module. -/
theorem exists_frobenius_gradedAModule :
    ∃ M : GradedAModule.{0}, M.toGradedModule = frobeniusModule :=
  ⟨{ frobeniusModule with
      isAModule := inferInstanceAs (Module (DualNumber GroundRing) (DualNumber GroundRing))
      isScalarTower := inferInstanceAs
        (IsScalarTower GroundRing (DualNumber GroundRing) (DualNumber GroundRing))
      eps_smul_mem := fun _ _ hx => eps_smul_mem_frobeniusGrading hx }, rfl⟩

/-- `A` as a graded `A`-module. -/
def frobeniusAModule : GradedAModule.{0} :=
  { frobeniusModule with
    isAModule := inferInstanceAs (Module (DualNumber GroundRing) (DualNumber GroundRing))
    isScalarTower := inferInstanceAs
      (IsScalarTower GroundRing (DualNumber GroundRing) (DualNumber GroundRing))
    eps_smul_mem := fun _ _ hx => eps_smul_mem_frobeniusGrading hx }

/-- `X² = 0` on every graded `A`-module. Catches an `A` other than `R[X]/(X²)` (e.g. `R[X]`).
Catalogue: qt-def-graded-a-module. -/
theorem eps_smul_eps_smul (M : GradedAModule.{u}) (x : M.carrier) :
    (DualNumber.eps : DualNumber GroundRing) • (DualNumber.eps : DualNumber GroundRing) • x =
      0 := by
  rw [smul_smul, DualNumber.eps_mul_eps, zero_smul]

/-- `Xc = cX` on every graded `A`-module. Catches an `A`-module structure not extending the
`R`-module structure (the scalar tower dropped). Catalogue: qt-def-graded-a-module. -/
theorem eps_smul_c_smul (M : GradedAModule.{u}) (x : M.carrier) :
    (DualNumber.eps : DualNumber GroundRing) • (GroundRing.c • x) =
      GroundRing.c • (DualNumber.eps : DualNumber GroundRing) • x :=
  smul_comm _ _ _

/-- The constant term of a homogeneous element of `R = ℤ[c]` of nonzero degree is `0` (a helper
lemma). -/
theorem constantCoeff_eq_zero_of_mem_grading {i : ℤ} (hi : i ≠ 0) {r : GroundRing}
    (hr : r ∈ GroundRing.grading i) : MvPolynomial.constantCoeff r = 0 := by
  rw [MvPolynomial.constantCoeff_eq]
  by_contra h
  have := (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 hr h
  simp at this
  exact hi this.symm

/-- `ℤ` in degree `0` with `c` and `X` acting as `0`: `R = ℤ[c]` acts through `c ↦ 0`, `A` through
`A → R → ℤ`. -/
def zeroActionAModule : GradedAModule.{0} :=
  letI : Module GroundRing ℤ := Module.compHom ℤ (MvPolynomial.constantCoeff : GroundRing →+* ℤ)
  letI : Module (DualNumber GroundRing) ℤ := Module.compHom ℤ
    ((MvPolynomial.constantCoeff : GroundRing →+* ℤ).comp
      (TrivSqZeroExt.fstHom GroundRing GroundRing GroundRing).toRingHom)
  { carrier := ℤ
    grading := fun j => if j = 0 then ⊤ else ⊥
    isInternal := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨iSupIndep_def.2 fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp))⟩
      by_cases hi : i = 0
      · subst hi
        refine Disjoint.mono_right (le_of_eq ?_) disjoint_bot_right
        exact iSup₂_eq_bot.2 fun j hj => if_neg hj
      · simp [hi]
    gradedSMul := ⟨fun i j r x hr hx => by
      by_cases hj : j = 0
      · by_cases hi : i = 0
        · subst hi hj; simp
        · have h0 : r • x = 0 := by
            change (MvPolynomial.constantCoeff r) • x = 0
            rw [constantCoeff_eq_zero_of_mem_grading hi hr, zero_smul]
          rw [h0]; exact zero_mem _
      · simp only [hj, if_false, Submodule.mem_bot] at hx
        rw [hx, smul_zero]; exact zero_mem _⟩
    isScalarTower := ⟨fun r a x => by
      change MvPolynomial.constantCoeff (r • a).fst • x =
        MvPolynomial.constantCoeff r • MvPolynomial.constantCoeff a.fst • x
      simp only [TrivSqZeroExt.fst_smul, smul_eq_mul, map_mul, mul_assoc]⟩
    eps_smul_mem := fun j x _ => by
      have h0 : (DualNumber.eps : DualNumber GroundRing) • x = 0 := by
        change MvPolynomial.constantCoeff (DualNumber.eps : DualNumber GroundRing).fst • x = 0
        rw [DualNumber.fst_eps, map_zero, zero_smul]
      change (DualNumber.eps : DualNumber GroundRing) • x ∈ (if j - 2 = 0 then ⊤ else ⊥ :
        Submodule ℤ ℤ)
      rw [h0]; exact zero_mem _ }

/-- A nonzero graded abelian group with `X` and `c` acting as `0` (`ℤ` in degree `0`) is a
graded `A`-module. Catches a definition forcing `X` or `c` to act faithfully (e.g. `A` free
over itself), or a degree law `X` cannot meet by acting as `0`.
Catalogue: qt-def-graded-a-module. -/
theorem exists_gradedAModule_eps_smul_eq_zero_c_smul_eq_zero :
    ∃ M : GradedAModule.{0}, Nontrivial M.carrier ∧
      ∀ x : M.carrier, (DualNumber.eps : DualNumber GroundRing) • x = 0 ∧
        GroundRing.c • x = 0 :=
  ⟨zeroActionAModule, inferInstanceAs (Nontrivial ℤ), fun x => ⟨by
    change MvPolynomial.constantCoeff (DualNumber.eps : DualNumber GroundRing).fst • x = 0
    rw [DualNumber.fst_eps, map_zero, zero_smul], by
    change MvPolynomial.constantCoeff GroundRing.c • (x : ℤ) = 0
    rw [GroundRing.c, MvPolynomial.constantCoeff_X, zero_smul]⟩⟩

/-- Non-instance: `r + sX ↦ r` is `R`-linear of degree `0` on `A` but not a homomorphism of graded
`A`-modules (it kills `X · 1 = X` but not `X`). Catches homomorphisms that intertwine `c` only.
Catalogue: qt-def-homomorphism-of-graded-a-modules. -/
theorem not_hom_fst : ¬ ∃ f : frobeniusAModule ⟶ frobeniusAModule,
    ∀ x : DualNumber GroundRing, GradedAModule.homToLinearMap f x = TrivSqZeroExt.inl x.fst := by
  rintro ⟨f, hf⟩
  let g : DualNumber GroundRing → DualNumber GroundRing := GradedAModule.homToLinearMap f
  have hg : ∀ x, g x = TrivSqZeroExt.inl x.fst := hf
  have h : g ((DualNumber.eps : DualNumber GroundRing) * 1) =
      (DualNumber.eps : DualNumber GroundRing) * g 1 :=
    (show GradedAModule.HomOfDegree frobeniusAModule frobeniusAModule 0 from f).map_eps_smul
      (1 : DualNumber GroundRing)
  rw [hg, hg] at h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

/-- Multiplication by `X` as a homomorphism `A → A` of graded `A`-modules of degree `-2`
(`1 ↦ X`, `X ↦ 0`; a helper). -/
def mulEpsHom : GradedAModule.HomOfDegree frobeniusAModule frobeniusAModule (-2) where
  toLinearMap := LinearMap.mulLeft GroundRing (DualNumber.eps : DualNumber GroundRing)
  map_mem := fun j x hx => by
    rw [show -2 + j = j - 2 by ring]
    exact eps_smul_mem_frobeniusGrading hx
  map_eps_smul := fun _ => rfl

/-- `A` as an object of `A-mod`. -/
def frobeniusAllDegrees : GradedAModule.AllDegrees.{0} := ⟨frobeniusAModule⟩

/-- Multiplication by `X`, of degree `-2`, is a morphism `A → A` of `A-mod` sending `1` to
`X`. Catches `A-mod` restricted to the degree-`0` maps (a copy of `A-mod0`).
Catalogue: qt-def-homomorphism-of-graded-a-modules. -/
theorem exists_allDegrees_hom_one_eq_eps :
    ∃ f : frobeniusAllDegrees ⟶ frobeniusAllDegrees,
      GradedAModule.AllDegrees.homToLinearMap f (1 : DualNumber GroundRing) = DualNumber.eps :=
  ⟨⟨mulEpsHom.toLinearMap, AddSubgroup.subset_closure ⟨-2, mulEpsHom, rfl⟩⟩, by
    change (DualNumber.eps : DualNumber GroundRing) * 1 = _
    rw [mul_one]⟩

/-- `m_M ∘ Δ_M = 2X`: `X t + X t + c X² t`. -/
theorem actionMul_deformedCoaction {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M] (c : R) (t : M) :
    actionMul (R := R) M (deformedCoaction M c t) =
      (2 : R) • (DualNumber.eps : DualNumber R) • t := by
  have e : (DualNumber.eps : DualNumber R) • (DualNumber.eps : DualNumber R) • t = 0 := by
    rw [smul_smul, DualNumber.eps_mul_eps, zero_smul]
  simp [actionMul, deformedCoaction, e, two_smul]

end Khovanov.TangleOneOneSanity

namespace Khovanov.TangleOneOneSanity

open Set Real

/-- The shear `((a, t), b) ↦ ((a + τ t (1 - t), t), b)` of `ℝ³`: each plane of constant height `t`
slides along the first axis by `τ t (1 - t)`, so the planes `t = 0` and `t = 1` stay fixed
pointwise. -/
def shearHomeo (τ : ℝ) : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun y := ((y.1.1 + τ * (y.1.2 * (1 - y.1.2)), y.1.2), y.2)
  invFun y := ((y.1.1 - τ * (y.1.2 * (1 - y.1.2)), y.1.2), y.2)
  left_inv y := by simp
  right_inv y := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear isotopy: at time `t` the shear by `t`. -/
def shearIsotopy : unitInterval → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ := fun t => shearHomeo t

/-- The slide isotopy: at time `t` the translation by `t` along the first axis; it keeps every
plane of constant height setwise but moves every point. -/
def slideIsotopy : unitInterval → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
  fun t => Homeomorph.addRight (((t : ℝ), (0 : ℝ)), (0 : ℝ))

/-- The shear isotopy (at time `t`, `((a, s), b) ↦ ((a + t s (1 - s), s), b)`) fixes the boundary:
it is jointly continuous, the identity at time `0`, and at `s = 0` or `s = 1` the shift
`t s (1 - s)` is `0`. The slide isotopy (translation by `t` along the first axis) is not: it keeps
both boundary planes setwise but at time `1` moves the point `((0, 0), 0)` of the bottom plane to
`((1, 0), 0)`. Catches a boundary condition read setwise (the planes preserved, not fixed), or a
predicate true of every isotopy or of none.
Catalogue: qt-def-isotopy-of-1-1-tangles. -/
theorem isBoundaryFixingIsotopy_shear_not_slide :
    IsBoundaryFixingIsotopy shearIsotopy ∧ ¬ IsBoundaryFixingIsotopy slideIsotopy := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change Continuous fun p : unitInterval × ((ℝ × ℝ) × ℝ) =>
      ((p.2.1.1 + (p.1 : ℝ) * (p.2.1.2 * (1 - p.2.1.2)), p.2.1.2), p.2.2)
    fun_prop
  · ext y <;> simp [shearIsotopy, shearHomeo]
  · rintro t ⟨⟨a, s⟩, b⟩ (h | h) <;> simp only at h <;> subst h <;>
      simp [shearIsotopy, shearHomeo]
  · rintro ⟨-, -, h⟩
    have h1 := congrArg (fun y : (ℝ × ℝ) × ℝ => y.1.1)
      (h 1 (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) (Or.inl rfl))
    simp [slideIsotopy] at h1

section TestFoot

open CategoryTheory
open scoped TensorProduct

/-- Multiplication by `3` on the graded `A`-module `ℤ` (in degree `0`, `X` and `c` acting as `0`),
a homomorphism of graded `A`-modules of degree `0`. -/
def tripleHom : zeroActionAModule ⟶ zeroActionAModule :=
  (⟨⟨(3 : ℕ) • LinearMap.id, fun j x hx => by
      rw [zero_add]; exact nsmul_mem hx 3⟩, fun x => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply]
      exact smul_comm _ _ _⟩ : GradedAModule.HomOfDegree zeroActionAModule zeroActionAModule 0)

/-- The underlying `R`-linear map of multiplication by `3` on the graded `A`-module `ℤ` (degree
`0`, `X` and `c` acting as `0`), a morphism of `A-mod0`, sends `5` to `15`,
and so is not the identity map (which fixes `1`, sent to `3`). Catches an underlying map read as
the identity (it would give `5`), as `0`, or as another map of the same type.
Catalogue: qt-def-homomorphism-of-graded-a-modules. -/
theorem tripleHom_homToLinearMap :
    GradedAModule.homToLinearMap tripleHom (show zeroActionAModule.carrier from (5 : ℤ)) =
      (show zeroActionAModule.carrier from (15 : ℤ)) ∧
    GradedAModule.homToLinearMap tripleHom ≠ LinearMap.id := by
  refine ⟨?_, fun h => ?_⟩
  · change (3 : ℕ) • (5 : ℤ) = 15
    norm_num
  · have h1 := LinearMap.congr_fun h (show zeroActionAModule.carrier from (1 : ℤ))
    change (3 : ℕ) • (1 : ℤ) = 1 at h1
    norm_num at h1

end TestFoot

section HomFoot

open CategoryTheory

/-- The underlying map of the identity of `A-mod₀` is the identity map of `A`. -/
theorem homToLinearMap_id_frobenius :
    GradedAModule.homToLinearMap (𝟙 frobeniusAModule) = LinearMap.id :=
  rfl

/-- Composition in `A-mod₀` is ordinary composition of the underlying maps. -/
theorem homToLinearMap_comp {M N P : GradedAModule.{0}} (f : M ⟶ N) (g : N ⟶ P) :
    GradedAModule.homToLinearMap (f ≫ g) =
      GradedAModule.homToLinearMap g ∘ₗ GradedAModule.homToLinearMap f :=
  rfl

/-- A morphism of `A-mod₀` preserves the grading and commutes with `X`. -/
theorem homToLinearMap_mem_and_eps {M N : GradedAModule.{0}} (f : M ⟶ N) :
    (∀ (j : ℤ) (x : M.carrier), x ∈ M.grading j →
      GradedAModule.homToLinearMap f x ∈ N.grading j) ∧
    ∀ x : M.carrier, GradedAModule.homToLinearMap f
      ((DualNumber.eps : DualNumber GroundRing) • x) =
        (DualNumber.eps : DualNumber GroundRing) • GradedAModule.homToLinearMap f x :=
  ⟨fun j x hx => by
    have h := (show GradedAModule.HomOfDegree M N 0 from f).map_mem hx
    rwa [zero_add] at h,
   (show GradedAModule.HomOfDegree M N 0 from f).map_eps_smul⟩

/-- A morphism of `A-mod₀` is determined by its underlying map. -/
theorem homToLinearMap_injective {M N : GradedAModule.{0}} :
    Function.Injective (GradedAModule.homToLinearMap : (M ⟶ N) → _) := by
  intro f g h
  have key : ∀ φ ψ : GradedAModule.HomOfDegree M N 0, φ.toLinearMap = ψ.toLinearMap → φ = ψ := by
    rintro ⟨⟨φ₁, φ₂⟩, φ₃⟩ ⟨⟨ψ₁, ψ₂⟩, ψ₃⟩ (h' : φ₁ = ψ₁)
    subst h'
    rfl
  exact key f g h

/-- A homogeneous map of degree `r` composed with one of degree `s` has degree `s + r`:
multiplication by `X` twice is of degree `-4` (and is zero, as `X² = 0`). -/
theorem mulEpsHom_comp_self :
    ∃ h : GradedAModule.HomOfDegree frobeniusAModule frobeniusAModule (-4),
      h.toLinearMap = mulEpsHom.toLinearMap ∘ₗ mulEpsHom.toLinearMap ∧ h.toLinearMap = 0 := by
  have h0 : mulEpsHom.toLinearMap ∘ₗ mulEpsHom.toLinearMap = 0 :=
    LinearMap.ext fun x => by
      change (DualNumber.eps : DualNumber GroundRing) *
        (DualNumber.eps * (show DualNumber GroundRing from x)) = 0
      rw [← mul_assoc, DualNumber.eps_mul_eps, zero_mul]
  exact ⟨⟨⟨0, fun _ _ _ => zero_mem _⟩, fun x => by simp⟩, h0.symm, rfl⟩

end HomFoot

section DegreeFoot

/-- A graded `A`-module gives back the two structure maps of the source in every degree:
multiplication by `X` and by `c` restrict to additive maps `M_i → M_{i-2}` and `M_i → M_{i+2}`.
Catches the degree of `X` left out of the definition. -/
theorem exists_addMonoidHom_eps_c (M : GradedAModule.{0}) (i : ℤ) :
    (∃ X : M.grading i →+ M.grading (i - 2), ∀ x : M.grading i,
      (X x : M.carrier) = (DualNumber.eps : DualNumber GroundRing) • (x : M.carrier)) ∧
    ∃ c : M.grading i →+ M.grading (i + 2), ∀ x : M.grading i,
      (c x : M.carrier) = GroundRing.c • (x : M.carrier) :=
  ⟨⟨{ toFun := fun x => ⟨_, M.eps_smul_mem x.2⟩
      map_zero' := Subtype.ext (smul_zero _)
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _) }, fun _ => rfl⟩,
    ⟨{ toFun := fun x => ⟨GroundRing.c • (x : M.carrier), by
          have h := SetLike.GradedSMul.smul_mem (show GroundRing.c ∈ GroundRing.grading 2 from
            MvPolynomial.isWeightedHomogeneous_X ℤ (fun _ : Unit => (2 : ℤ)) ()) x.2
          rwa [vadd_eq_add, add_comm] at h⟩
       map_zero' := Subtype.ext (smul_zero _)
       map_add' := fun _ _ => Subtype.ext (smul_add _ _ _) }, fun _ => rfl⟩⟩

end DegreeFoot

section AllDegreesFoot

open CategoryTheory

/-- Composition in `A-mod` is ordinary composition of the underlying maps. -/
theorem allDegrees_comp_val {M N P : GradedAModule.AllDegrees.{0}} (f : M ⟶ N) (g : N ⟶ P) :
    GradedAModule.AllDegrees.homToLinearMap (f ≫ g) =
      GradedAModule.AllDegrees.homToLinearMap g ∘ₗ GradedAModule.AllDegrees.homToLinearMap f :=
  rfl

/-- The identity of an object of `A-mod` is the identity map. -/
theorem allDegrees_id_val (M : GradedAModule.AllDegrees.{0}) :
    GradedAModule.AllDegrees.homToLinearMap (𝟙 M) = LinearMap.id :=
  rfl

/-- The negative of a homogeneous homomorphism of graded `A`-modules. -/
def negHomOfDegree {M N : GradedAModule.{0}} {i : ℤ} (h : GradedAModule.HomOfDegree M N i) :
    GradedAModule.HomOfDegree M N i where
  toLinearMap := -h.toLinearMap
  map_mem := fun _ _ hx => neg_mem (h.map_mem hx)
  map_eps_smul := fun x => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, h.map_eps_smul, smul_neg]

/-- The source's description of the morphisms of `A-mod`, one half: every morphism is a finite
sum `f_{r_1} + ⋯ + f_{r_k}` of homomorphisms of graded `A`-modules, `f_{r_j}` homogeneous of
degree `r_j`. -/
theorem exists_list_sum_eq_of_hom {M N : GradedAModule.AllDegrees.{0}} (f : M ⟶ N) :
    ∃ l : List (Σ r : ℤ, GradedAModule.HomOfDegree M.1 N.1 r),
      GradedAModule.AllDegrees.homToLinearMap f = (l.map fun p => p.2.toLinearMap).sum := by
  obtain ⟨f, hf⟩ := f
  change ∃ l : List (Σ r : ℤ, GradedAModule.HomOfDegree M.1 N.1 r),
    f = (l.map fun p => p.2.toLinearMap).sum
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨i, h, rfl⟩ := hf
    exact ⟨[⟨i, h⟩], by simp⟩
  | zero => exact ⟨[], rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨l, hl⟩ := hf
    obtain ⟨l', hl'⟩ := hg
    exact ⟨l ++ l', by
      change f + g = _
      rw [List.map_append, List.sum_append, ← hl, ← hl']⟩
  | neg f _ hf =>
    obtain ⟨l, hl⟩ := hf
    refine ⟨l.map fun p => ⟨p.1, negHomOfDegree p.2⟩, ?_⟩
    change -f = _
    have key : ∀ l : List (Σ r : ℤ, GradedAModule.HomOfDegree M.1 N.1 r),
        ((l.map fun p => (⟨p.1, negHomOfDegree p.2⟩ :
          Σ r : ℤ, GradedAModule.HomOfDegree M.1 N.1 r)).map fun p => p.2.toLinearMap).sum =
          -(l.map fun p => p.2.toLinearMap).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
          neg_add]
        rfl
    rw [key, ← hl]

/-- The source's description of the morphisms of `A-mod`, other half: every finite sum of
homogeneous homomorphisms of graded `A`-modules, of whatever degrees, is a morphism. Catches
morphism sets that are not closed under sums (maps homogeneous of a single degree). -/
theorem exists_hom_eq_list_sum {M N : GradedAModule.AllDegrees.{0}}
    (l : List (Σ r : ℤ, GradedAModule.HomOfDegree M.1 N.1 r)) :
    ∃ f : M ⟶ N, GradedAModule.AllDegrees.homToLinearMap f =
      (l.map fun p => p.2.toLinearMap).sum :=
  ⟨⟨_, AddSubgroup.list_sum_mem _ fun f hf => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    exact AddSubgroup.subset_closure ⟨p.1, p.2, rfl⟩⟩, rfl⟩

/-- Every morphism of `A-mod` commutes with `X` (and, being `R`-linear, with `c`). Catches
morphism sets containing maps that intertwine `c` only. -/
theorem allDegrees_hom_map_eps_smul {M N : GradedAModule.AllDegrees.{0}} (f : M ⟶ N)
    (x : M.1.carrier) :
    GradedAModule.AllDegrees.homToLinearMap f ((DualNumber.eps : DualNumber GroundRing) • x) =
      (DualNumber.eps : DualNumber GroundRing) • GradedAModule.AllDegrees.homToLinearMap f x := by
  obtain ⟨l, hl⟩ := exists_list_sum_eq_of_hom f
  have key : ∀ l : List (Σ r : ℤ, GradedAModule.HomOfDegree M.1 N.1 r),
      (l.map fun p => p.2.toLinearMap).sum ((DualNumber.eps : DualNumber GroundRing) • x) =
        (DualNumber.eps : DualNumber GroundRing) • (l.map fun p => p.2.toLinearMap).sum x := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.add_apply, ih,
        a.2.map_eps_smul, smul_add]
  rw [hl, key]

/-- The identity of `A` plus multiplication by `X` is a morphism `A → A` of `A-mod`, sending `1`
to `1 + X`, which is homogeneous of no degree: `1 + X` has components in the degrees `1` and
`-1`. Catches `A-mod` with only the maps homogeneous of one degree as morphisms. -/
theorem exists_allDegrees_hom_not_homogeneous :
    ∃ f : frobeniusAllDegrees ⟶ frobeniusAllDegrees,
      GradedAModule.AllDegrees.homToLinearMap f (1 : DualNumber GroundRing) =
        1 + DualNumber.eps ∧
      ∀ i : ℤ, ¬ ∃ h : GradedAModule.HomOfDegree frobeniusAModule frobeniusAModule i,
        h.toLinearMap = GradedAModule.AllDegrees.homToLinearMap f := by
  have h1 : (1 : DualNumber GroundRing) ∈ frobeniusGrading 1 := by
    refine show _ ∧ _ from ⟨?_, ?_⟩
    · rw [TrivSqZeroExt.fst_one, sub_self]; exact SetLike.GradedOne.one_mem
    · rw [TrivSqZeroExt.snd_one]; exact zero_mem _
  have hv : ((LinearMap.id : frobeniusAModule.carrier →ₗ[GroundRing] frobeniusAModule.carrier) +
      mulEpsHom.toLinearMap) (1 : DualNumber GroundRing) =
      ((1 : DualNumber GroundRing) + DualNumber.eps : DualNumber GroundRing) :=
    congrArg (fun y : DualNumber GroundRing => (1 : DualNumber GroundRing) + y)
      (mul_one (DualNumber.eps : DualNumber GroundRing))
  refine ⟨⟨(LinearMap.id : frobeniusAModule.carrier →ₗ[GroundRing] frobeniusAModule.carrier) +
    mulEpsHom.toLinearMap, add_mem (AddSubgroup.subset_closure
    ⟨0, ⟨⟨LinearMap.id, fun j x hx => by rw [zero_add]; exact hx⟩, fun _ => rfl⟩, rfl⟩)
    (AddSubgroup.subset_closure ⟨-2, mulEpsHom, rfl⟩)⟩, hv, ?_⟩
  rintro i ⟨h, hh⟩
  have hm : h.toLinearMap (1 : DualNumber GroundRing) ∈ frobeniusGrading (i + 1) :=
    h.map_mem (show (1 : DualNumber GroundRing) ∈ frobeniusAModule.grading 1 from h1)
  have hval : h.toLinearMap (1 : DualNumber GroundRing) =
      ((1 : DualNumber GroundRing) + DualNumber.eps : DualNumber GroundRing) := by
    rw [hh]; exact hv
  have hm' : ((1 : DualNumber GroundRing) + DualNumber.eps : DualNumber GroundRing) ∈
      frobeniusGrading (i + 1) := hval ▸ hm
  obtain ⟨ha, hb⟩ := hm'
  have ha' : (1 : GroundRing) ∈ GroundRing.grading (i + 1 - 1) := by simpa using ha
  have hb' : (1 : GroundRing) ∈ GroundRing.grading (i + 1 + 1) := by simpa using hb
  have hi : i + 1 - 1 = 0 := by
    by_contra hne
    have := constantCoeff_eq_zero_of_mem_grading hne ha'
    simp at this
  have hi' : i + 1 + 1 = 0 := by
    by_contra hne
    have := constantCoeff_eq_zero_of_mem_grading hne hb'
    simp at this
  omega

/-- The sum over the degrees is direct, as in the source (`⊕_{r ∈ ℤ}` of the homogeneous maps of
degree `r`): if a sum of homogeneous homomorphisms of graded `A`-modules, one of each degree of a
finite set, is zero, then every summand is zero. So a morphism of `A-mod` has only one expression
as a sum of nonzero homogeneous maps of distinct degrees. -/
theorem toLinearMap_eq_zero_of_sum_eq_zero {M N : GradedAModule.{0}} (s : Finset ℤ)
    (φ : ∀ r : ℤ, GradedAModule.HomOfDegree M N r)
    (h0 : ∑ r ∈ s, (φ r).toLinearMap = 0) : ∀ r ∈ s, (φ r).toLinearMap = 0 := by
  intro r hr
  obtain ⟨hN, -⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 N.isInternal
  obtain ⟨-, hM⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.zero_apply]
  have hx : x ∈ ⨆ k, M.grading k := hM ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem k x hx =>
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      (hN.comp (add_left_injective k)) s (fun r => (φ r).toLinearMap x)
      (fun r _ => (φ r).map_mem hx)
      (by rw [← LinearMap.sum_apply, h0, LinearMap.zero_apply]) r hr
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]

/-- The inclusion of `A-mod₀` in `A-mod`: the identity on objects and on the underlying maps. -/
def inclAllDegrees : GradedAModule.{0} ⥤ GradedAModule.AllDegrees.{0} where
  obj M := ⟨M⟩
  map f := ⟨GradedAModule.homToLinearMap f, AddSubgroup.subset_closure ⟨0, f, rfl⟩⟩

/-- The morphisms of `A-mod` contain those of `A-mod₀`, as the morphisms that preserve the
grading: a morphism of `A-mod` between two graded `A`-modules comes from `A-mod₀`, and then from
one morphism only, exactly when it sends every `M_j` into `N_j`. Catches an `A-mod` that loses
morphisms of `A-mod₀` or identifies two of them. -/
theorem exists_unique_inclAllDegrees_map_eq_iff {M N : GradedAModule.{0}}
    (f : inclAllDegrees.obj M ⟶ inclAllDegrees.obj N) :
    (∃! g : M ⟶ N, inclAllDegrees.map g = f) ↔
      ∀ (j : ℤ) (x : M.carrier), x ∈ M.grading j →
        GradedAModule.AllDegrees.homToLinearMap f x ∈ N.grading j := by
  constructor
  · rintro ⟨g, rfl, -⟩ j x hx
    exact (homToLinearMap_mem_and_eps g).1 j x hx
  · intro h
    refine ⟨(⟨⟨f.1, fun j x hx => by rw [zero_add]; exact h j x hx⟩,
      allDegrees_hom_map_eps_smul f⟩ : GradedAModule.HomOfDegree M N 0), rfl, fun g hg => ?_⟩
    exact homToLinearMap_injective (congrArg Subtype.val hg)

/-- `A-mod` and `A-mod₀` have the same objects: every graded `A`-module underlies exactly one
object of `A-mod`. Catches an `A-mod` with fewer or more objects, such as one keeping the finitely
generated modules only. -/
theorem allDegrees_toGradedAModule_bijective :
    Function.Bijective (GradedAModule.AllDegrees.toGradedAModule :
      GradedAModule.AllDegrees.{0} → GradedAModule.{0}) :=
  ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg _ h, fun M => ⟨⟨M⟩, rfl⟩⟩

end AllDegreesFoot

end Khovanov.TangleOneOneSanity

end
