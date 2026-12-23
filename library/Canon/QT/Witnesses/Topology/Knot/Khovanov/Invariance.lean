import Canon.Topology.Knot.Khovanov.Invariance
import Canon.Topology.Knot.Khovanov.Invariance.Sanity
import Canon.QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Real CategoryTheory Limits
open scoped TensorProduct

open QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth

namespace QT.Witnesses.Topology.Knot.Khovanov.Invariance

noncomputable section

open _root_.Khovanov

/-- `A = R[X]/(X²)`, `X = ε`. -/
abbrev Alg : Type := DualNumber GroundRing

/-- `c` as an element of `A`. -/
abbrev cA : Alg := algebraMap GroundRing Alg GroundRing.c

/-- `cX ∈ A`. -/
abbrev cε : Alg := cA * DualNumber.eps

lemma c_mem_grading : GroundRing.c ∈ GroundRing.grading 2 :=
  (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
    (MvPolynomial.isWeightedHomogeneous_X _ _ _)

lemma isInternal_shift (s : ℤ) :
    DirectSum.IsInternal fun j : ℤ => frobeniusGrading (j + s) := by
  have h : DirectSum.IsInternal frobeniusGrading := frobeniusModule.isInternal
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨h.1.comp (add_left_injective s), ?_⟩
  rw [← h.2]
  exact (Equiv.addRight s).iSup_comp (g := frobeniusGrading)

lemma smul_mem_shift {s i j : ℤ} {r : GroundRing} {a : Alg} (hr : r ∈ GroundRing.grading i)
    (ha : a ∈ frobeniusGrading (j + s)) : r • a ∈ frobeniusGrading (i + j + s) := by
  have := frobeniusModule.gradedSMul.smul_mem hr ha
  rw [vadd_eq_add, ← add_assoc] at this
  exact this

/-- `A{-s}`: `A` with `A{-s}_j = A_{j+s}`. -/
abbrev gradedA (s : ℤ) : GradedModule.{0} where
  carrier := Alg
  grading j := frobeniusGrading (j + s)
  isInternal := isInternal_shift s
  gradedSMul := ⟨fun _ _ _ _ hr ha => by rw [vadd_eq_add]; exact smul_mem_shift hr ha⟩

lemma isInternal_prod (s : ℤ) : DirectSum.IsInternal fun j : ℤ =>
    (frobeniusGrading (j + (s - 1))).prod (frobeniusGrading (j + (s + 1))) := by
  have h1 := isInternal_shift (s - 1)
  have h2 := isInternal_shift (s + 1)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h1 h2 ⊢
  constructor
  · refine iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun x hx hs => ?_
    have hle : (⨆ (j) (_ : j ≠ i),
        (frobeniusGrading (j + (s - 1))).prod (frobeniusGrading (j + (s + 1)))) ≤
        (⨆ (j) (_ : j ≠ i), frobeniusGrading (j + (s - 1))).prod
          (⨆ (j) (_ : j ≠ i), frobeniusGrading (j + (s + 1))) :=
      iSup₂_le fun j hj => Submodule.prod_mono
        (le_iSup₂_of_le (f := fun j (_ : j ≠ i) => frobeniusGrading (j + (s - 1))) j hj le_rfl)
        (le_iSup₂_of_le (f := fun j (_ : j ≠ i) => frobeniusGrading (j + (s + 1))) j hj le_rfl)
    obtain ⟨hs1, hs2⟩ := hle hs
    exact Prod.ext (Submodule.disjoint_def.1 (iSupIndep_def.1 h1.1 i) _ hx.1 hs1)
      (Submodule.disjoint_def.1 (iSupIndep_def.1 h2.1 i) _ hx.2 hs2)
  · rw [Submodule.eq_top_iff']
    intro x
    have hx : x = (x.1, 0) + (0, x.2) := by simp
    rw [hx]
    refine add_mem ?_ ?_
    · refine Submodule.iSup_induction _ (motive := fun p => ((p, 0) : Alg × Alg) ∈ _)
        (h1.2 ▸ Submodule.mem_top (x := x.1))
        (fun j p hp => Submodule.mem_iSup_of_mem j ⟨hp, zero_mem _⟩) (zero_mem _)
        fun p q hp hq => ?_
      rw [show ((p + q, 0) : Alg × Alg) = (p, 0) + (q, 0) by simp]
      exact add_mem hp hq
    · refine Submodule.iSup_induction _ (motive := fun q => ((0, q) : Alg × Alg) ∈ _)
        (h2.2 ▸ Submodule.mem_top (x := x.2))
        (fun j q hq => Submodule.mem_iSup_of_mem j ⟨zero_mem _, hq⟩) (zero_mem _)
        fun p q hp hq => ?_
      rw [show ((0, p + q) : Alg × Alg) = (0, p) + (0, q) by simp]
      exact add_mem hp hq

/-- `(A ⊗ A){-s}` as `A × A` through `a ⊗ 1 + b ⊗ X ↦ (a, b)`: `(a, b)` has degree `j` iff
`a ∈ A_{j+s-1}` and `b ∈ A_{j+s+1}` (`deg (a ⊗ 1) = deg a + 1`, `deg (b ⊗ X) = deg b - 1`). -/
abbrev gradedAA (s : ℤ) : GradedModule.{0} where
  carrier := Alg × Alg
  grading j := (frobeniusGrading (j + (s - 1))).prod (frobeniusGrading (j + (s + 1)))
  isInternal := isInternal_prod s
  gradedSMul := ⟨fun i j r x hr hx => by
    rw [vadd_eq_add]
    refine ⟨?_, ?_⟩
    · have := smul_mem_shift (s := s - 1) hr hx.1; exact this
    · have := smul_mem_shift (s := s + 1) hr hx.2; exact this⟩

lemma eps_mul_mem {k l : ℤ} {a : Alg} (ha : a ∈ frobeniusGrading k) (h : k = l + 2) :
    DualNumber.eps * a ∈ frobeniusGrading l := by
  subst h
  refine ⟨?_, ?_⟩
  · simp only [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]; exact zero_mem _
  · have h2 := ha.1
    simp only [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, zero_mul, zero_add]
    convert h2 using 2; ring

lemma eps_mul_eps_mul (a : Alg) : DualNumber.eps * (DualNumber.eps * a) = 0 := by
  rw [← mul_assoc, DualNumber.eps_mul_eps, zero_mul]

/-- The merge `m : A ⊗ A → A`, `a ⊗ 1 + b ⊗ X ↦ a + bX`, as a map `A ⊗ A → A{-1}` of degree `0`. -/
def mergeHom : gradedAA 0 ⟶ gradedA (-1) where
  toLinearMap := LinearMap.fst GroundRing Alg Alg +
    LinearMap.mulLeft GroundRing DualNumber.eps ∘ₗ LinearMap.snd GroundRing Alg Alg
  map_mem j x hx := by
    show x.1 + DualNumber.eps * x.2 ∈ frobeniusGrading (0 + j + -1)
    have h1 := hx.1
    have h2 := hx.2
    rw [show j + (0 - 1) = 0 + j + -1 by ring] at h1
    exact add_mem h1 (eps_mul_mem h2 (by ring))

/-- Khovanov's deformed split `Δ : A → A ⊗ A`, `Δ(1) = 1 ⊗ X + X ⊗ 1 + c X ⊗ X`, `Δ(X) = X ⊗ X`,
i.e. `a ↦ (Xa, a + cXa)`, as a map `A → (A ⊗ A){-1}` of degree `0`. -/
def splitHom : gradedA 0 ⟶ gradedAA (-1) where
  toLinearMap := LinearMap.prod (LinearMap.mulLeft GroundRing DualNumber.eps)
    (LinearMap.id + LinearMap.mulLeft GroundRing cε)
  map_mem j a ha := by
    have ha' : a ∈ frobeniusGrading j := by
      simpa using (ha : a ∈ frobeniusGrading (j + 0))
    have h1 : DualNumber.eps * a ∈ frobeniusGrading (0 + j + (-1 - 1)) :=
      eps_mul_mem ha' (by ring)
    have h3 : cε * a ∈ frobeniusGrading (0 + j + (-1 + 1)) := by
      show algebraMap GroundRing Alg GroundRing.c * DualNumber.eps * a ∈ _
      rw [mul_assoc, ← Algebra.smul_def]
      have := smul_mem_shift (s := 0) c_mem_grading
        (show DualNumber.eps * a ∈ frobeniusGrading (j - 2 + 0) from eps_mul_mem ha' (by ring))
      rwa [show 2 + (j - 2) + 0 = 0 + j + (-1 + 1) by ring] at this
    have h2 : a ∈ frobeniusGrading (0 + j + (-1 + 1)) := by
      rwa [show 0 + j + (-1 + 1) = j by ring]
    exact ⟨h1, add_mem h2 h3⟩

/-- The cube on one crossing with vertices `M₀ → M₁` from an arrow: the composite of
`L ↦ (0 ∈ L)` and the functor `Bool ⥤ R-mod0` of the arrow. -/
def boolFunctor {M₀ M₁ : GradedModule.{0}} (f : M₀ ⟶ M₁) : Bool ⥤ GradedModule.{0} where
  obj b := match b with
    | false => M₀
    | true => M₁
  map {b b'} h := match b, b', h with
    | false, false, _ => 𝟙 _
    | true, true, _ => 𝟙 _
    | false, true, _ => f
    | true, false, h => absurd (leOfHom h) (by decide)
  map_id b := by cases b <;> rfl
  map_comp {b₁ b₂ b₃} g h := by
    cases b₁ <;> cases b₂ <;> cases b₃
    all_goals first
      | rfl
      | exact absurd (leOfHom g) (by decide)
      | exact absurd (leOfHom h) (by decide)

/-- The one-crossing cube `V(∅) → V({0})` with edge `f`. -/
def edgeCube {M₀ M₁ : GradedModule.{0}} (f : M₀ ⟶ M₁) : CommCube (Fin 1) GradedModule.{0} :=
  Monotone.functor (f := fun L : Finset (Fin 1) => decide ((0 : Fin 1) ∈ L))
    (fun L L' h => by
      simp only [Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h0 => h h0) ⋙ boolFunctor f

lemma fin1_cases (L : Finset (Fin 1)) : L = ∅ ∨ L = {0} := by
  revert L; decide

/-- A submodule of a graded module is graded if it is the image of a degree-`0` idempotent. -/
lemma graded_of_proj (M : GradedModule.{0}) (P : Submodule GroundRing M.carrier)
    (pr : M.carrier →ₗ[GroundRing] M.carrier) (hrange : ∀ x, pr x ∈ P) (hfix : ∀ x ∈ P, pr x = x)
    (hdeg : ∀ j x, x ∈ M.grading j → pr x ∈ M.grading j) :
    P.restrictScalars ℤ = ⨆ j, P.restrictScalars ℤ ⊓ M.grading j := by
  apply le_antisymm
  · intro x hx
    have htop : x ∈ ⨆ j, M.grading j := M.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
    rw [← hfix x hx]
    refine Submodule.iSup_induction _
      (motive := fun y => pr y ∈ ⨆ j, P.restrictScalars ℤ ⊓ M.grading j) htop
      (fun j y hy => Submodule.mem_iSup_of_mem j ⟨hrange y, hdeg j y hy⟩)
      (by rw [map_zero]; exact zero_mem _) fun y z hy hz => by rw [map_add]; exact add_mem hy hz
  · exact iSup_le fun _ => inf_le_left

lemma graded_bot (M : GradedModule.{0}) :
    (⊥ : Submodule GroundRing M.carrier).restrictScalars ℤ =
      ⨆ j, (⊥ : Submodule GroundRing M.carrier).restrictScalars ℤ ⊓ M.grading j :=
  graded_of_proj M ⊥ 0 (fun _ => zero_mem _) (fun _ hx => ((Submodule.mem_bot _).1 hx).symm)
    fun _ _ _ => zero_mem _

lemma graded_top (M : GradedModule.{0}) :
    (⊤ : Submodule GroundRing M.carrier).restrictScalars ℤ =
      ⨆ j, (⊤ : Submodule GroundRing M.carrier).restrictScalars ℤ ⊓ M.grading j :=
  graded_of_proj M ⊤ LinearMap.id (fun _ => Submodule.mem_top) (fun _ _ => rfl)
    fun _ _ hx => hx

/-- The degree-`0` inclusion `a ↦ (a, 0)` of the summand `A ⊗ 1`. -/
abbrev inlA : Alg →ₗ[GroundRing] Alg × Alg := LinearMap.inl GroundRing Alg Alg

/-- The cube `V_D1` of the left-twisted curl on its crossing: `V(∗0) = A ⊗ A` (the curl
resolved into two circles), `V(∗1) = A{-1}` (one circle), `ξ = m`. -/
abbrev leftCurlCube : CommCube (Fin 1) GradedModule.{0} := edgeCube mergeHom

/-- `V'` of the left curl: `ker m` on `∗0`, `0` on `∗1`. -/
def leftFst : ∀ b : Bool, Submodule GroundRing ((boolFunctor mergeHom).obj b).carrier
  | false => LinearMap.ker mergeHom.toLinearMap
  | true => ⊥

/-- `V''` of the left curl: `A ⊗ 1` on `∗0`, everything on `∗1`. -/
def leftSnd : ∀ b : Bool, Submodule GroundRing ((boolFunctor mergeHom).obj b).carrier
  | false => LinearMap.range inlA
  | true => ⊤

lemma mergeHom_apply (x : Alg × Alg) :
    mergeHom.toLinearMap x = x.1 + DualNumber.eps * x.2 := rfl

lemma ker_merge_isCompl : IsCompl (LinearMap.ker mergeHom.toLinearMap) (LinearMap.range inlA) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨p, rfl⟩
    have : p + DualNumber.eps * 0 = 0 := hx
    simp only [mul_zero, add_zero] at this
    rw [this, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    rintro x -
    have hx : x = (-(DualNumber.eps * x.2), x.2) + inlA (x.1 + DualNumber.eps * x.2) :=
      Prod.ext (by simp) (by simp)
    rw [hx]
    refine Submodule.add_mem_sup ?_ (LinearMap.mem_range_self _ _)
    exact (mergeHom_apply _).trans (neg_add_cancel _)

lemma leftFst_isCompl (b : Bool) : IsCompl (leftFst b) (leftSnd b) := by
  cases b
  · exact ker_merge_isCompl
  · exact isCompl_bot_top

lemma ker_merge_graded : (LinearMap.ker mergeHom.toLinearMap).restrictScalars ℤ =
    ⨆ j, (LinearMap.ker mergeHom.toLinearMap).restrictScalars ℤ ⊓ (gradedAA 0).grading j :=
  graded_of_proj (gradedAA 0) _
    (LinearMap.prod (-(LinearMap.mulLeft GroundRing DualNumber.eps ∘ₗ
      LinearMap.snd GroundRing Alg Alg)) (LinearMap.snd GroundRing Alg Alg))
    (fun x => (mergeHom_apply _).trans (by simp))
    (fun x hx => Prod.ext (by
      have h : x.1 + DualNumber.eps * x.2 = 0 := hx
      exact (eq_neg_of_add_eq_zero_left h).symm) rfl)
    fun j x hx => ⟨neg_mem (eps_mul_mem hx.2 (by ring)), hx.2⟩

lemma range_inl_graded_merge : (LinearMap.range inlA).restrictScalars ℤ =
    ⨆ j, (LinearMap.range inlA).restrictScalars ℤ ⊓ (gradedAA 0).grading j :=
  graded_of_proj (gradedAA 0) _ (inlA ∘ₗ mergeHom.toLinearMap)
    (fun x => LinearMap.mem_range_self _ _)
    (fun x hx => by
      obtain ⟨p, rfl⟩ := hx
      exact Prod.ext ((mergeHom_apply (p, 0)).trans (by simp)) rfl)
    fun j x hx => ⟨add_mem hx.1 (eps_mul_mem hx.2 (by ring)), zero_mem _⟩

lemma leftFst_graded (b : Bool) : (leftFst b).restrictScalars ℤ =
    ⨆ j, (leftFst b).restrictScalars ℤ ⊓ ((boolFunctor mergeHom).obj b).grading j := by
  cases b
  · exact ker_merge_graded
  · exact graded_bot _

lemma leftSnd_graded (b : Bool) : (leftSnd b).restrictScalars ℤ =
    ⨆ j, (leftSnd b).restrictScalars ℤ ⊓ ((boolFunctor mergeHom).obj b).grading j := by
  cases b
  · exact range_inl_graded_merge
  · exact graded_top _

/-- The splitting `V_D1 = V' ⊕ V''` of the left-twisted curl (Khovanov §5.1, eq. (78)-(84)):
`V'(∗0) = ker m ≠ 0`, `V''(∗0) = A ⊗ 1`, `V'(∗1) = 0`, `V''(∗1) = A{-1}`. -/
def lsplit : leftCurlCube.Splitting where
  fst L := leftFst (decide ((0 : Fin 1) ∈ L))
  snd L := leftSnd (decide ((0 : Fin 1) ∈ L))
  isCompl L := leftFst_isCompl _
  fst_graded L := leftFst_graded _
  snd_graded L := leftSnd_graded _
  map_fst L a := by
    obtain rfl := Subsingleton.elim a 0
    rcases fin1_cases L with rfl | rfl
    · intro x hx
      show mergeHom.toLinearMap x ∈ (⊥ : Submodule GroundRing Alg)
      exact (Submodule.mem_bot _).2 hx
    · intro x hx
      exact hx
  map_snd L a := by
    obtain rfl := Subsingleton.elim a 0
    rcases fin1_cases L with rfl | rfl
    · intro _ _
      exact Submodule.mem_top
    · intro x hx
      exact hx

/-- The left-curl splitting of `V_D1` at its crossing (Khovanov §5.1): `V'(∗0) = ker m ≠ 0`
(`lcurl_fst_ne_bot`), `V'(∗1) = 0`. -/
def lcurl : leftCurlCube.LeftCurlSplitting 0 where
  toSplitting := lsplit
  fst_eq_ker L h := by
    rcases fin1_cases L with rfl | rfl
    · rfl
    · exact absurd (Finset.mem_singleton_self 0) h
  fst_eq_bot L h := by
    rcases fin1_cases L with rfl | rfl
    · exact absurd h (Finset.notMem_empty 0)
    · rfl

/-- The cube `V_D1` of the right-twisted curl on its crossing: `V(∗0) = A` (one circle),
`V(∗1) = (A ⊗ A){-1}` (the curl split off), `ξ = Δ`. -/
abbrev rightCurlCube : CommCube (Fin 1) GradedModule.{0} := edgeCube splitHom

/-- `V'` of the right curl: `0` on `∗0`, `A ⊗ 1` on `∗1`. -/
def rightFst : ∀ b : Bool, Submodule GroundRing ((boolFunctor splitHom).obj b).carrier
  | false => ⊥
  | true => LinearMap.range inlA

/-- `V''` of the right curl: everything on `∗0`, `Δ(A)` on `∗1`. -/
def rightSnd : ∀ b : Bool, Submodule GroundRing ((boolFunctor splitHom).obj b).carrier
  | false => ⊤
  | true => LinearMap.range splitHom.toLinearMap

lemma splitHom_apply (a : Alg) :
    splitHom.toLinearMap a = (DualNumber.eps * a, a + cε * a) := rfl

lemma splitHom_apply_sub (y : Alg) :
    splitHom.toLinearMap (y - cε * y) = (DualNumber.eps * y, y) := by
  rw [splitHom_apply]
  have e := DualNumber.eps_mul_eps (R := GroundRing)
  refine Prod.ext ?_ ?_
  · show DualNumber.eps * (y - cA * DualNumber.eps * y) = DualNumber.eps * y
    linear_combination (-(cA * y)) * e
  · show y - cA * DualNumber.eps * y + cA * DualNumber.eps * (y - cA * DualNumber.eps * y) = y
    linear_combination (-(cA * cA * y)) * e

lemma range_inl_split_isCompl :
    IsCompl (LinearMap.range inlA) (LinearMap.range splitHom.toLinearMap) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨p, rfl⟩ ⟨a, ha⟩
    rw [splitHom_apply] at ha
    have h1 : a + cε * a = 0 := by
      have := congrArg Prod.snd ha
      simp only [LinearMap.inl_apply] at this
      exact this
    have ha0 : a = 0 := by
      simp only [cε] at h1
      have e := DualNumber.eps_mul_eps (R := GroundRing)
      linear_combination (1 - cA * DualNumber.eps) * h1 + cA * cA * a * e
    have h2 : DualNumber.eps * a = p := congrArg Prod.fst ha
    rw [ha0, mul_zero] at h2
    rw [← h2, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    rintro x -
    have hx : x = inlA (x.1 - DualNumber.eps * x.2) +
        splitHom.toLinearMap (x.2 - cε * x.2) := by
      rw [splitHom_apply_sub]; exact Prod.ext (by simp) (by simp)
    rw [hx]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

lemma rightFst_isCompl (b : Bool) : IsCompl (rightFst b) (rightSnd b) := by
  cases b
  · exact isCompl_bot_top
  · exact range_inl_split_isCompl

lemma range_inl_graded_split : (LinearMap.range inlA).restrictScalars ℤ =
    ⨆ j, (LinearMap.range inlA).restrictScalars ℤ ⊓ (gradedAA (-1)).grading j :=
  graded_of_proj (gradedAA (-1)) _
    (inlA ∘ₗ (LinearMap.fst GroundRing Alg Alg -
      LinearMap.mulLeft GroundRing DualNumber.eps ∘ₗ LinearMap.snd GroundRing Alg Alg))
    (fun x => LinearMap.mem_range_self _ _)
    (fun x hx => by
      obtain ⟨p, rfl⟩ := hx
      exact Prod.ext (by simp) rfl)
    fun j x hx => ⟨sub_mem hx.1 (eps_mul_mem hx.2 (by ring)), zero_mem _⟩

lemma range_split_graded : (LinearMap.range splitHom.toLinearMap).restrictScalars ℤ =
    ⨆ j, (LinearMap.range splitHom.toLinearMap).restrictScalars ℤ ⊓ (gradedAA (-1)).grading j :=
  graded_of_proj (gradedAA (-1)) _
    (LinearMap.prod (LinearMap.mulLeft GroundRing DualNumber.eps ∘ₗ
      LinearMap.snd GroundRing Alg Alg) (LinearMap.snd GroundRing Alg Alg))
    (fun x => ⟨x.2 - cε * x.2, splitHom_apply_sub x.2⟩)
    (fun x hx => by
      obtain ⟨a, rfl⟩ := hx
      rw [splitHom_apply]
      refine Prod.ext ?_ rfl
      show DualNumber.eps * (a + cA * DualNumber.eps * a) = DualNumber.eps * a
      linear_combination (cA * a) * DualNumber.eps_mul_eps (R := GroundRing))
    fun j x hx => ⟨eps_mul_mem hx.2 (by ring), hx.2⟩

lemma rightFst_graded (b : Bool) : (rightFst b).restrictScalars ℤ =
    ⨆ j, (rightFst b).restrictScalars ℤ ⊓ ((boolFunctor splitHom).obj b).grading j := by
  cases b
  · exact graded_bot _
  · exact range_inl_graded_split

lemma rightSnd_graded (b : Bool) : (rightSnd b).restrictScalars ℤ =
    ⨆ j, (rightSnd b).restrictScalars ℤ ⊓ ((boolFunctor splitHom).obj b).grading j := by
  cases b
  · exact graded_top _
  · exact range_split_graded

/-- The splitting `V_D1 = V' ⊕ V''` of the right-twisted curl, `V''(∗1) = Δ(A)`. -/
def rightCurlSplitting : rightCurlCube.Splitting where
  fst L := rightFst (decide ((0 : Fin 1) ∈ L))
  snd L := rightSnd (decide ((0 : Fin 1) ∈ L))
  isCompl L := rightFst_isCompl _
  fst_graded L := rightFst_graded _
  snd_graded L := rightSnd_graded _
  map_fst L a := by
    obtain rfl := Subsingleton.elim a 0
    rcases fin1_cases L with rfl | rfl
    · exact bot_le
    · intro x hx
      exact hx
  map_snd L a := by
    obtain rfl := Subsingleton.elim a 0
    rcases fin1_cases L with rfl | rfl
    · exact fun x _ => ⟨x, rfl⟩
    · intro x hx
      exact hx

/-- The right-curl splitting of `V_D1` at its crossing (Khovanov §5.2, eq. (95)-(101)):
`V'(∗0) = 0`, `V''(∗1) = Δ(A)`, `V'(∗1) = A ⊗ 1 ≠ 0` (`rcurl_fst_ne_bot`). -/
def rcurl : rightCurlCube.RightCurlSplitting 0 where
  toSplitting := rightCurlSplitting
  fst_eq_bot L h := by
    rcases fin1_cases L with rfl | rfl
    · rfl
    · exact absurd (Finset.mem_singleton_self 0) h
  snd_eq_range L h := by
    rcases fin1_cases L with rfl | rfl
    · rfl
    · exact absurd (Finset.mem_singleton_self 0) h

/-- The left-curl model is not the trivial splitting: `V'(∗0) = ker m` contains
`X ⊗ 1 - 1 ⊗ X ↦ (-X, 1)`. -/
theorem lcurl_fst_ne_bot : ∃ x : (leftCurlCube.obj ∅).carrier, x ∈ lcurl.fst ∅ ∧ x ≠ 0 :=
  ⟨(show Alg × Alg from (-DualNumber.eps, 1)), (mergeHom_apply _).trans (by simp),
    fun h => one_ne_zero (congrArg Prod.snd h)⟩

/-- The right-curl model is not the trivial splitting: `V'(∗1) = A ⊗ 1 ∋ (1, 0)`. -/
theorem rcurl_fst_ne_bot :
    ∃ x : (rightCurlCube.obj {0}).carrier, x ∈ rcurl.fst {0} ∧ x ≠ 0 :=
  ⟨(show Alg × Alg from (1, 0)), ⟨1, rfl⟩, fun h => one_ne_zero (congrArg Prod.fst h)⟩

end

end QT.Witnesses.Topology.Knot.Khovanov.Invariance

open _root_.Khovanov
open scoped ContDiff

namespace QT.Witnesses.Topology.Knot.Khovanov.Invariance.Twist

noncomputable section

/-- The bump `χ v = ψ(9/25 - v²)`, zero for `|v| ≥ 3/5`. -/
def chi (v : ℝ) : ℝ := smoothTransition (9 / 25 - v ^ 2)

/-- The vertical profile `φ v = v / √(v² + χ v)`: `±1` for `|v| ≥ 3/5`. -/
def phi (v : ℝ) : ℝ := v / √(v ^ 2 + chi v)

/-- The horizontal step, `±1` for `|u| ≥ 4/5`, monotone. -/
def step (u : ℝ) : ℝ := 2 * smoothTransition (5 / 8 * (u + 4 / 5)) - 1

/-- The horizontal profile `g_L u = u + L · step u` of a stadium of straight length `2L`. -/
def gx (L u : ℝ) : ℝ := u + L * step u

lemma contDiff_chi : ContDiff ℝ ∞ chi :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma den_pos (v : ℝ) : 0 < v ^ 2 + chi v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp only [chi]; norm_num; exact smoothTransition.pos_of_pos (by norm_num)
  · have := smoothTransition.nonneg (9 / 25 - v ^ 2)
    have : 0 < v ^ 2 := by positivity
    simp only [chi]; linarith

lemma contDiff_phi : ContDiff ℝ ∞ phi :=
  contDiff_id.div ((contDiff_id.pow 2).add contDiff_chi |>.sqrt fun v => (den_pos v).ne')
    fun v => (Real.sqrt_pos.2 (den_pos v)).ne'

lemma phi_of_ge {v : ℝ} (h : 3 / 5 ≤ v) : phi v = 1 := by
  have : chi v = 0 := smoothTransition.zero_of_nonpos (by nlinarith)
  rw [phi, this, add_zero, Real.sqrt_sq (by linarith), div_self (by linarith)]

lemma phi_of_le {v : ℝ} (h : v ≤ -3 / 5) : phi v = -1 := by
  have : chi v = 0 := smoothTransition.zero_of_nonpos (by nlinarith)
  rw [phi, this, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith), div_neg,
    div_self (by linarith)]

lemma phi_pos {v : ℝ} (h : 0 < v) : 0 < phi v :=
  div_pos h (Real.sqrt_pos.2 (den_pos v))

lemma phi_neg {v : ℝ} (h : v < 0) : phi v < 0 :=
  div_neg_of_neg_of_pos h (Real.sqrt_pos.2 (den_pos v))

lemma abs_phi_le (v : ℝ) : |phi v| ≤ 1 := by
  rw [phi, abs_div, abs_of_pos (Real.sqrt_pos.2 (den_pos v)),
    div_le_one (Real.sqrt_pos.2 (den_pos v)), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by have := smoothTransition.nonneg (9 / 25 - v ^ 2); simp only [chi]
                              linarith)

lemma hasDerivAt_phi_zero : ∃ d ≠ 0, HasDerivAt phi d 0 := by
  have hk : ContDiff ℝ ∞ fun v => (√(v ^ 2 + chi v))⁻¹ :=
    ((contDiff_id.pow 2).add contDiff_chi |>.sqrt fun v => (den_pos v).ne').inv
      fun v => (Real.sqrt_pos.2 (den_pos v)).ne'
  have hd := ((hk.differentiable (by simp)).differentiableAt (x := 0)).hasDerivAt
  refine ⟨(√((0 : ℝ) ^ 2 + chi 0))⁻¹, inv_ne_zero (Real.sqrt_pos.2 (den_pos 0)).ne', ?_⟩
  have e : phi = fun v => v * (√(v ^ 2 + chi v))⁻¹ := funext fun v => div_eq_mul_inv _ _
  rw [e]; convert (hasDerivAt_id' (0 : ℝ)).fun_mul hd using 1 <;> first | rfl | ring

lemma step_mono : Monotone step := fun a b h => by
  have := smoothTransition.monotone (show 5 / 8 * (a + 4 / 5) ≤ 5 / 8 * (b + 4 / 5) by linarith)
  simp only [step]; linarith

lemma step_of_ge {u : ℝ} (h : 4 / 5 ≤ u) : step u = 1 := by
  rw [step, smoothTransition.one_of_one_le (by linarith)]; norm_num

lemma step_of_le {u : ℝ} (h : u ≤ -4 / 5) : step u = -1 := by
  rw [step, smoothTransition.zero_of_nonpos (by linarith)]; norm_num

lemma abs_step_le (u : ℝ) : |step u| ≤ 1 := by
  have := smoothTransition.nonneg (5 / 8 * (u + 4 / 5))
  have := smoothTransition.le_one (5 / 8 * (u + 4 / 5))
  rw [abs_le]; constructor <;> simp only [step] <;> linarith

lemma step_zero : step 0 = 0 := by
  have h : (5 / 8 * (0 + 4 / 5) : ℝ) = 1 / 2 := by norm_num
  rw [step, h, smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  field_simp; ring

lemma contDiff_step : ContDiff ℝ ∞ step := by
  unfold step; exact (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).sub
    contDiff_const

lemma contDiff_gx (L : ℝ) : ContDiff ℝ ∞ (gx L) :=
  contDiff_id.add (contDiff_const.mul contDiff_step)

lemma gx_strictMono {L : ℝ} (hL : 0 ≤ L) : StrictMono (gx L) := fun a b h => by
  have := mul_le_mul_of_nonneg_left (step_mono h.le) hL
  simp only [gx]; linarith

lemma gx_zero (L : ℝ) : gx L 0 = 0 := by simp [gx, step_zero]

lemma gx_of_ge (L : ℝ) {u : ℝ} (h : 4 / 5 ≤ u) : gx L u = u + L := by simp [gx, step_of_ge h]

lemma gx_of_le (L : ℝ) {u : ℝ} (h : u ≤ -4 / 5) : gx L u = u - L := by
  simp [gx, step_of_le h]; ring

lemma abs_gx_le {L : ℝ} (hL : 0 ≤ L) {u : ℝ} (hu : |u| ≤ 1) : |gx L u| ≤ 1 + L := by
  have := abs_step_le u
  calc |gx L u| ≤ |u| + |L * step u| := abs_add_le _ _
    _ ≤ 1 + L := by rw [abs_mul, abs_of_nonneg hL]; nlinarith [abs_nonneg (step u)]

/-- The derivative of a monotone function is nonnegative. -/
lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {x d : ℝ} (h : HasDerivAt f d x) :
    0 ≤ d := by
  have h' := h.tendsto_slope_zero_right
  refine ge_of_tendsto h' (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => ?_)
  exact smul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (hf (by linarith)))

lemma hasDerivAt_gx {L : ℝ} (hL : 0 ≤ L) (u : ℝ) : ∃ d, 1 ≤ d ∧ HasDerivAt (gx L) d u := by
  have hs := ((contDiff_step.differentiable (by simp)) u).hasDerivAt
  refine ⟨1 + L * deriv step u, ?_, (hasDerivAt_id u).add (hs.const_mul L)⟩
  have := deriv_nonneg_of_monotone step_mono hs
  nlinarith

/-- The stadium centred at `(a, 0)`: straight sides `y = ±1`, rounded ends, in the plane `z = 0`. -/
def st (a L t : ℝ) : (ℝ × ℝ) × ℝ := ((a + gx L (cos (2 * π * t)), phi (sin (2 * π * t))), 0)

lemma contDiff_st (a L : ℝ) : ContDiff ℝ ∞ (st a L) := by
  have := contDiff_gx L; have := contDiff_phi
  unfold st; fun_prop

lemma st_periodic (a L : ℝ) : Function.Periodic (st a L) 1 := fun t => by
  simp only [st, angle_add_one, cos_add_two_pi, sin_add_two_pi]

lemma st_inj {a L : ℝ} (hL : 0 ≤ L) {s t : ℝ} (h : (st a L s).1 = (st a L t).1) :
    ∃ k : ℤ, t = s + k := by
  simp only [st, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hc : cos (2 * π * s) = cos (2 * π * t) := (gx_strictMono hL).injective (by linarith)
  have hs : sin (2 * π * s) = sin (2 * π * t) := by
    have e := sin_sq_add_cos_sq (2 * π * s); have e' := sin_sq_add_cos_sq (2 * π * t)
    have hsq : sin (2 * π * s) ^ 2 = sin (2 * π * t) ^ 2 := by rw [hc] at e; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    rcases lt_trichotomy (sin (2 * π * t)) 0 with ht | ht | ht
    · have := phi_pos (show 0 < sin (2 * π * s) by linarith); have := phi_neg ht; linarith
    · rw [h, ht, neg_zero]
    · have := phi_neg (show sin (2 * π * s) < 0 by linarith); have := phi_pos ht; linarith
  exact exists_int_of_sin_cos hs hc

lemma st_deriv_ne {a L : ℝ} (hL : 0 ≤ L) (t : ℝ) : deriv (fun t => (st a L t).1) t ≠ 0 := by
  obtain ⟨dg, hdg, hg⟩ := hasDerivAt_gx hL (cos (2 * π * t))
  obtain ⟨dp, hdp, hp⟩ := hasDerivAt_phi_zero
  have hp' := ((contDiff_phi.differentiable (by simp)) (sin (2 * π * t))).hasDerivAt
  have hx := (hg.comp t (hasDerivAt_angle t).cos).const_add a
  have hy := hp'.comp t (hasDerivAt_angle t).sin
  have hD : deriv (fun t => (st a L t).1) t = (dg * (-sin (2 * π * t) * (2 * π)),
      deriv phi (sin (2 * π * t)) * (cos (2 * π * t) * (2 * π))) := (hx.prodMk hy).deriv
  rw [hD]; intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hs : sin (2 * π * t) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h | h
      · exact neg_eq_zero.1 h
      · exact absurd h (by positivity)
  rw [hs, hp.deriv] at h2
  have hc : cos (2 * π * t) ≠ 0 := fun hc => by
    have := sin_sq_add_cos_sq (2 * π * t); rw [hs, hc] at this; norm_num at this
  rcases mul_eq_zero.1 h2 with h | h
  · exact hdp h
  · rcases mul_eq_zero.1 h with h | h
    · exact hc h
    · exact absurd h (by positivity)

/-- A diagram of `n` disjoint stadiums centred at `(c i, 0)`, all of straight length `2L`. -/
def stDiagram (n : ℕ) (c : Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hc : ∀ i j, |c i - c j| ≤ 2 + 2 * L → i = j) : PlaneDiagram where
  n := n
  toFun i := st (c i) L
  smooth _ := contDiff_st _ _
  periodic _ := st_periodic _ _
  eq i j s t h := by
    have hx : c i + gx L (cos (2 * π * s)) = c j + gx L (cos (2 * π * t)) :=
      congrArg (fun p => p.1.1) h
    have hij : i = j := hc i j (by
      have h1 := abs_gx_le hL (abs_cos_le_one (2 * π * s))
      have h2 := abs_gx_le hL (abs_cos_le_one (2 * π * t))
      rw [abs_le] at h1 h2 ⊢; constructor <;> linarith)
    subst hij
    exact ⟨rfl, st_inj hL (congrArg Prod.fst h)⟩
  deriv_ne_zero i t := st_deriv_ne hL t
  no_triple i j k s t u h _ := Or.inl (Prod.ext h rfl)
  transverse i j s t h hne := (hne (Prod.ext h rfl)).elim
  finite := Set.finite_empty.subset fun _ ⟨_, _, _, _, hs, ht, hne⟩ =>
    hne (Prod.ext_iff.2 ⟨hs.trans ht.symm, rfl⟩)

section
variable {n : ℕ} {c : Fin n → ℝ} {L : ℝ} {hL : 0 ≤ L} {hc : ∀ i j, |c i - c j| ≤ 2 + 2 * L → i = j}

lemma stDiagram_crossings : (stDiagram n c L hL hc).crossings = ∅ :=
  Set.subset_empty_iff.1 fun _ ⟨_, _, _, _, hp, hq, hpq⟩ =>
    hpq (Prod.ext_iff.2 ⟨hp.trans hq.symm, rfl⟩)

/-- The stadium as a set: the image of the unit circle under `(u, v) ↦ (a + g_L u, φ v)`. -/
def St (a L : ℝ) : Set (ℝ × ℝ) := {p | ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ p = (a + gx L u, phi v)}

lemma range_st (a L : ℝ) : (range fun t => (st a L t).1) = St a L := by
  ext p; constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, _, cos_sq_add_sin_sq _, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    obtain ⟨t, ht⟩ := exists_roundFun (x := ((u, v), 0)) ⟨huv, rfl⟩
    refine ⟨t, ?_⟩
    simp only [roundFun, Prod.mk.injEq] at ht
    simp only [st, ht.1.1, ht.1.2]

lemma stDiagram_image : (stDiagram n c L hL hc).image = ⋃ i, St (c i) L :=
  iUnion_congr fun i => range_st _ _

lemma stDiagram_link :
    (stDiagram n c L hL hc).link = {x | x.1 ∈ (stDiagram n c L hL hc).image ∧ x.2 = 0} := by
  ext x
  simp only [PlaneDiagram.link, PlaneDiagram.image, mem_iUnion, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩; exact ⟨⟨i, t, rfl⟩, rfl⟩
  · rintro ⟨⟨i, t, ht⟩, h0⟩; exact ⟨i, t, Prod.ext ht h0.symm⟩

end

/-- One stadium, `D0 = D(∗01)`: straight sides `y = ±1` over `|x| ≤ 5/2 + 4/5`. -/
def oneStadium : PlaneDiagram :=
  stDiagram 1 (fun _ => 0) (5 / 2) (by norm_num) fun i j _ => Subsingleton.elim i j

/-- Two stadiums centred at `(∓2, 0)`, `D(∗00) = D0 ⊔ O`: the saddle in the disc `x² + y² ≤ 5`
cuts the long stadium in two. -/
def twoStadiums : PlaneDiagram :=
  stDiagram 2 (fun i => 4 * ((i : ℕ) : ℝ) - 2) (1 / 2) (by norm_num) fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h

lemma oneStadium_image : oneStadium.image = St 0 (5 / 2) := by
  exact (stDiagram_image (n := 1)).trans (iUnion_const _)

lemma twoStadiums_image : twoStadiums.image = St (-2) (1 / 2) ∪ St 2 (1 / 2) := by
  rw [show twoStadiums.image = _ from stDiagram_image]; ext p
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two]; norm_num

/-- The closed disc `x² + y² ≤ 5`; it meets both diagrams in two arcs, ending at `(±2, ±1)`. -/
def sDisc : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ 5}

lemma isClosedDisc_sDisc : CurveDiagram.IsClosedDisc (ℝ × ℝ) sDisc := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let E : ℂ ≃ₜ ℝ × ℝ := (Homeomorph.smulOfNeZero (√5 : ℝ) (by positivity)).trans
    Complex.equivRealProdCLM.toHomeomorph
  refine ⟨fun z => E z, E.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  have key : ∀ z : ℂ, (E z).1 ^ 2 + (E z).2 ^ 2 = 5 * ‖z‖ ^ 2 := fun z => by
    simp only [E, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply, Complex.sq_norm,
      Complex.normSq_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring_nf; rw [h5]; ring
  ext p
  simp only [mem_range, Subtype.exists, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    show (E z).1 ^ 2 + (E z).2 ^ 2 ≤ 5
    rw [key]; nlinarith [norm_nonneg z]
  · intro hp
    refine ⟨E.symm p, ?_, E.apply_symm_apply p⟩
    have := key (E.symm p); rw [E.apply_symm_apply] at this
    have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 5 := hp
    nlinarith [norm_nonneg (E.symm p)]

lemma mem_interior_sDisc {q : ℝ × ℝ} : q ∈ interior sDisc ↔ q.1 ^ 2 + q.2 ^ 2 < 5 := by
  constructor
  · intro hq
    by_contra h5; rw [not_lt] at h5
    have hc : Continuous fun r : ℝ => r • q := continuous_id.smul continuous_const
    have hm : {r : ℝ | r • q ∈ interior sDisc} ∈ nhds (1 : ℝ) :=
      hc.continuousAt.preimage_mem_nhds (by rw [one_smul]; exact isOpen_interior.mem_nhds hq)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hm
    have hr := interior_subset (hb (show 1 + ε / 2 ∈ Metric.ball (1 : ℝ) ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
    have hr' : (1 + ε / 2) ^ 2 * (q.1 ^ 2 + q.2 ^ 2) ≤ 5 := by
      have : ((1 + ε / 2) * q.1) ^ 2 + ((1 + ε / 2) * q.2) ^ 2 ≤ 5 := hr
      nlinarith
    have h1 : 1 < (1 + ε / 2) ^ 2 := by nlinarith
    nlinarith
  · intro h
    exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
      ((isOpen_lt (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (g := fun _ => (5 : ℝ)) (by fun_prop)
        continuous_const).mem_nhds h) fun x (hx : _ < _) => show x.1 ^ 2 + x.2 ^ 2 ≤ 5 from hx.le)

lemma mem_frontier_sDisc {q : ℝ × ℝ} : q ∈ frontier sDisc ↔ q.1 ^ 2 + q.2 ^ 2 = 5 := by
  have hcl : IsClosed sDisc := isClosed_le (by fun_prop) continuous_const
  rw [frontier, hcl.closure_eq, mem_sdiff, mem_interior_sDisc, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

lemma phi_side {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (hu : u ^ 2 ≤ 16 / 25) :
    (0 < v ∧ phi v = 1) ∨ (v < 0 ∧ phi v = -1) := by
  rcases le_or_gt 0 v with h | h
  · left; have : 3 / 5 ≤ v := by nlinarith
    exact ⟨by linarith, phi_of_ge this⟩
  · right; have : v ≤ -3 / 5 := by nlinarith
    exact ⟨h, phi_of_le this⟩

lemma gx_mem {L u : ℝ} (hL : 0 ≤ L) (hu : u ^ 2 ≤ 16 / 25) :
    -4 / 5 - L ≤ gx L u ∧ gx L u ≤ 4 / 5 + L := by
  have h1 : -4 / 5 ≤ u := by nlinarith
  have h2 : u ≤ 4 / 5 := by nlinarith
  have := (gx_strictMono hL).monotone h1; have := (gx_strictMono hL).monotone h2
  rw [gx_of_le L le_rfl] at *; rw [gx_of_ge L le_rfl] at *
  constructor <;> linarith

lemma u_cases {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    4 / 5 ≤ u ∨ u ≤ -4 / 5 ∨ u ^ 2 ≤ 16 / 25 := by
  by_cases h : u ^ 2 ≤ 16 / 25
  · exact Or.inr (Or.inr h)
  · rw [not_le] at h
    rcases le_or_gt 0 u with hu | hu
    · left; nlinarith
    · right; left; nlinarith

lemma phi_sq_le (v : ℝ) : phi v ^ 2 ≤ 1 := by
  have := abs_phi_le v; nlinarith [abs_nonneg (phi v), sq_abs (phi v)]

lemma mem_St_of {a L x : ℝ} (hL : 0 ≤ L) (h1 : a - 4 / 5 - L ≤ x) (h2 : x ≤ a + 4 / 5 + L)
    {s : ℝ} (hs : s = 1 ∨ s = -1) : (x, s) ∈ St a L := by
  have hcont : ContinuousOn (gx L) (Icc (-4 / 5) (4 / 5)) :=
    (contDiff_gx L).continuous.continuousOn
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc (by norm_num) hcont
    (show x - a ∈ Icc (gx L (-4 / 5)) (gx L (4 / 5)) by
      rw [gx_of_le L le_rfl, gx_of_ge L le_rfl]; constructor <;> linarith)
  have hu2 : u ^ 2 ≤ 16 / 25 := by nlinarith [hu.1, hu.2]
  have h35 : 3 / 5 ≤ √(1 - u ^ 2) := by
    rw [show (3 / 5 : ℝ) = √((3 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨u, s * √(1 - u ^ 2), ?_, Prod.ext (by simp only; linarith) ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by nlinarith)]; rcases hs with rfl | rfl <;> ring
  · show s = phi _
    rcases hs with rfl | rfl
    · rw [phi_of_ge (by linarith)]
    · rw [phi_of_le (by linarith)]

/-- Off the open disc the two diagrams agree. -/
lemma st_off_disc {p : ℝ × ℝ} (hp : 5 ≤ p.1 ^ 2 + p.2 ^ 2) :
    p ∈ St 0 (5 / 2) ↔ p ∈ St (-2) (1 / 2) ∪ St 2 (1 / 2) := by
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    rcases u_cases huv with hu | hu | hu
    · right; refine ⟨u, v, huv, ?_⟩; rw [gx_of_ge _ hu, gx_of_ge _ hu]; ext <;> simp; ring
    · left; refine ⟨u, v, huv, ?_⟩; rw [gx_of_le _ hu, gx_of_le _ hu]; ext <;> simp; ring
    · have hg := gx_mem (L := 5 / 2) (by norm_num) hu
      rcases phi_side huv hu with ⟨-, hv⟩ | ⟨-, hv⟩ <;> simp only [hv] at hp ⊢ <;>
      · rcases le_or_gt 0 (gx (5 / 2) u) with hx | hx
        · right; exact mem_St_of (by norm_num) (by nlinarith) (by linarith) (by simp)
        · left; exact mem_St_of (by norm_num) (by linarith) (by nlinarith) (by simp)
  · rintro (⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩) <;> simp only at hp
    · rcases u_cases huv with hu | hu | hu
      · rw [gx_of_ge _ hu] at hp; nlinarith [phi_sq_le v]
      · refine ⟨u, v, huv, ?_⟩; rw [gx_of_le _ hu, gx_of_le _ hu]; ext <;> simp; ring
      · have hg := gx_mem (L := 1 / 2) (by norm_num) hu
        rcases phi_side huv hu with ⟨-, hv⟩ | ⟨-, hv⟩ <;> simp only [hv] at hp ⊢ <;>
        exact mem_St_of (by norm_num) (by linarith) (by nlinarith) (by simp)
    · rcases u_cases huv with hu | hu | hu
      · refine ⟨u, v, huv, ?_⟩; rw [gx_of_ge _ hu, gx_of_ge _ hu]; ext <;> simp; ring
      · rw [gx_of_le _ hu] at hp; nlinarith [phi_sq_le v]
      · have hg := gx_mem (L := 1 / 2) (by norm_num) hu
        rcases phi_side huv hu with ⟨-, hv⟩ | ⟨-, hv⟩ <;> simp only [hv] at hp ⊢ <;>
        exact mem_St_of (by norm_num) (by nlinarith) (by linarith) (by simp)

/-- The four points `(±2, ±1)` where both diagrams cross the rim of `sDisc`. -/
def rimPts : Set (ℝ × ℝ) := {(2, 1), (2, -1), (-2, 1), (-2, -1)}

lemma ncard_rimPts : rimPts.ncard = 4 := by
  rw [rimPts, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair] <;>
    simp [Prod.ext_iff] <;> norm_num

lemma abs_le_one_of {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) : |u| ≤ 1 :=
  abs_le.2 ⟨by nlinarith, by nlinarith⟩

lemma st_frontier {p : ℝ × ℝ} :
    (p ∈ St (-2) (1 / 2) ∪ St 2 (1 / 2) ∧ p.1 ^ 2 + p.2 ^ 2 = 5) ↔ p ∈ rimPts := by
  simp only [rimPts, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩, hp⟩ <;> simp only at hp <;>
      have h1 := abs_le.1 (abs_le_one_of huv) <;> rcases u_cases huv with hu | hu | hu
    · rw [gx_of_ge _ hu] at hp; nlinarith [phi_sq_le v]
    · rw [gx_of_le _ hu] at hp; nlinarith [phi_sq_le v]
    · have hg := gx_mem (L := 1 / 2) (by norm_num) hu
      have e : (-2 + gx (1 / 2) u + 2) * (-2 + gx (1 / 2) u - 2) = 0 := by
        rcases phi_side huv hu with ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hv] at hp <;> nlinarith
      have hx : -2 + gx (1 / 2) u = -2 := by
        rcases mul_eq_zero.1 e with h | h <;> linarith
      rcases phi_side huv hu with ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hx, hv] <;> simp
    · rw [gx_of_ge _ hu] at hp; nlinarith [phi_sq_le v]
    · rw [gx_of_le _ hu] at hp; nlinarith [phi_sq_le v]
    · have hg := gx_mem (L := 1 / 2) (by norm_num) hu
      have e : (2 + gx (1 / 2) u + 2) * (2 + gx (1 / 2) u - 2) = 0 := by
        rcases phi_side huv hu with ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hv] at hp <;> nlinarith
      have hx : 2 + gx (1 / 2) u = 2 := by
        rcases mul_eq_zero.1 e with h | h <;> linarith
      rcases phi_side huv hu with ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hx, hv] <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨?_, by norm_num⟩
    · exact Or.inr (mem_St_of (by norm_num) (by norm_num) (by norm_num) (by simp))
    · exact Or.inr (mem_St_of (by norm_num) (by norm_num) (by norm_num) (by simp))
    · exact Or.inl (mem_St_of (by norm_num) (by norm_num) (by norm_num) (by simp))
    · exact Or.inl (mem_St_of (by norm_num) (by norm_num) (by norm_num) (by simp))

lemma twoStadiums_frontier : twoStadiums.image ∩ frontier sDisc = rimPts := by
  ext p; rw [mem_inter_iff, twoStadiums_image, mem_frontier_sDisc, st_frontier]

lemma oneStadium_frontier : oneStadium.image ∩ frontier sDisc = rimPts := by
  ext p; rw [mem_inter_iff, oneStadium_image, mem_frontier_sDisc, ← st_frontier]
  exact ⟨fun h => ⟨(st_off_disc h.2.ge).1 h.1, h.2⟩, fun h => ⟨(st_off_disc h.2.ge).2 h.1, h.2⟩⟩

lemma twoStadiums_link : twoStadiums.link = {x | x.1 ∈ twoStadiums.image ∧ x.2 = 0} :=
  stDiagram_link

lemma oneStadium_link : oneStadium.link = {x | x.1 ∈ oneStadium.image ∧ x.2 = 0} :=
  stDiagram_link

lemma stadiums_off_disc : {x ∈ twoStadiums.link | x.1 ∉ interior sDisc} =
    {x ∈ oneStadium.link | x.1 ∉ interior sDisc} := by
  ext x
  simp only [twoStadiums_link, oneStadium_link, mem_ofPred_eq, twoStadiums_image,
    oneStadium_image, mem_interior_sDisc, not_lt]
  exact ⟨fun ⟨⟨h, h0⟩, hp⟩ => ⟨⟨(st_off_disc hp).2 h, h0⟩, hp⟩,
    fun ⟨⟨h, h0⟩, hp⟩ => ⟨⟨(st_off_disc hp).1 h, h0⟩, hp⟩⟩

lemma oneStadium_disc {p : ℝ × ℝ} (hp : p ∈ oneStadium.image ∩ sDisc) :
    (p.2 = 1 ∨ p.2 = -1) ∧ p.1 ^ 2 ≤ 4 := by
  obtain ⟨h, hK⟩ := hp
  rw [oneStadium_image] at h
  obtain ⟨u, v, huv, rfl⟩ := h
  have hK : (0 + gx (5 / 2) u) ^ 2 + phi v ^ 2 ≤ 5 := hK
  rcases u_cases huv with hu | hu | hu
  · rw [gx_of_ge _ hu] at hK; nlinarith [sq_nonneg (phi v)]
  · rw [gx_of_le _ hu] at hK; nlinarith [sq_nonneg (phi v)]
  · rcases phi_side huv hu with ⟨-, hv⟩ | ⟨-, hv⟩ <;> simp only [hv] at hK ⊢ <;>
      exact ⟨by simp, by linarith⟩

lemma oneStadium_disc_sign (s : ℝ) (hs : s = 1 ∨ s = -1) :
    oneStadium.image ∩ sDisc ∩ {p | 0 < s * p.2} = (fun x : ℝ => (x, s)) '' Icc (-2) 2 := by
  ext p; constructor
  · rintro ⟨hp, hy⟩
    obtain ⟨h1, h2⟩ := oneStadium_disc hp
    have hy : 0 < s * p.2 := hy
    have : p.2 = s := by
      rcases hs with rfl | rfl <;> rcases h1 with h | h <;> rw [h] at hy ⊢ <;> norm_num at hy
    exact ⟨p.1, ⟨by nlinarith, by nlinarith⟩, Prod.ext rfl this.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [oneStadium_image]
      exact mem_St_of (by norm_num) (by linarith [hx.1]) (by linarith [hx.2]) hs
    · show x ^ 2 + s ^ 2 ≤ 5
      rcases hs with rfl | rfl <;> nlinarith [hx.1, hx.2]
    · show 0 < s * s
      rcases hs with rfl | rfl <;> norm_num

lemma twoStadiums_x {p : ℝ × ℝ} (hp : p ∈ twoStadiums.image) :
    (p ∈ St (-2) (1 / 2) ∧ p.1 < 0) ∨ (p ∈ St 2 (1 / 2) ∧ 0 < p.1) := by
  rw [twoStadiums_image] at hp
  rcases hp with h | h <;> obtain ⟨u, v, huv, rfl⟩ := h <;>
    have := abs_le.1 (abs_gx_le (L := 1 / 2) (by norm_num) (abs_le_one_of huv))
  · exact Or.inl ⟨⟨u, v, huv, rfl⟩, by simp only; linarith⟩
  · exact Or.inr ⟨⟨u, v, huv, rfl⟩, by simp only; linarith⟩

lemma twoStadiums_disc_neg : twoStadiums.image ∩ sDisc ∩ {p | p.1 < 0} =
    (fun θ => (-2 + gx (1 / 2) (cos θ), phi (sin θ))) '' Icc (-(π / 2)) (π / 2) := by
  ext p; constructor
  · rintro ⟨⟨hp, hK⟩, hx⟩
    have hx : p.1 < 0 := hx
    rcases twoStadiums_x hp with ⟨⟨u, v, huv, rfl⟩, -⟩ | ⟨-, h⟩
    swap; · linarith
    have hK : (-2 + gx (1 / 2) u) ^ 2 + phi v ^ 2 ≤ 5 := hK
    have hu0 : 0 ≤ u := by
      by_contra hneg; rw [not_le] at hneg
      rcases u_cases huv with hu | hu | hu
      · linarith
      · rw [gx_of_le _ hu] at hK; nlinarith [sq_nonneg (phi v)]
      · have := (gx_strictMono (by norm_num : (0 : ℝ) ≤ 1 / 2)) hneg; rw [gx_zero] at this
        have hg := gx_mem (L := 1 / 2) (by norm_num) hu
        rcases phi_side huv hu with ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hv] at hK <;> nlinarith
    refine ⟨arcsin v, ⟨neg_pi_div_two_le_arcsin v, arcsin_le_pi_div_two v⟩, ?_⟩
    beta_reduce
    rw [cos_arcsin, show 1 - v ^ 2 = u ^ 2 by linarith, Real.sqrt_sq hu0,
      sin_arcsin (by nlinarith) (by nlinarith)]
  · rintro ⟨θ, hθ, rfl⟩
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc hθ
    have h0 := (gx_strictMono (L := 1 / 2) (by norm_num)).monotone hc; rw [gx_zero] at h0
    have h1 := abs_le.1 (abs_gx_le (L := 1 / 2) (by norm_num) (abs_cos_le_one θ))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [twoStadiums_image]; exact Or.inl ⟨cos θ, sin θ, cos_sq_add_sin_sq θ, rfl⟩
    · show (-2 + gx (1 / 2) (cos θ)) ^ 2 + phi (sin θ) ^ 2 ≤ 5
      nlinarith [phi_sq_le (sin θ)]
    · show -2 + gx (1 / 2) (cos θ) < 0
      linarith

lemma twoStadiums_disc_pos : twoStadiums.image ∩ sDisc ∩ {p | 0 < p.1} =
    (fun θ => (2 + gx (1 / 2) (cos θ), phi (sin θ))) '' Icc (π / 2) (π + π / 2) := by
  ext p; constructor
  · rintro ⟨⟨hp, hK⟩, hx⟩
    have hx : 0 < p.1 := hx
    rcases twoStadiums_x hp with ⟨-, h⟩ | ⟨⟨u, v, huv, rfl⟩, -⟩
    · linarith
    have hK : (2 + gx (1 / 2) u) ^ 2 + phi v ^ 2 ≤ 5 := hK
    have hu0 : u ≤ 0 := by
      by_contra hpos; rw [not_le] at hpos
      rcases u_cases huv with hu | hu | hu
      · rw [gx_of_ge _ hu] at hK; nlinarith [sq_nonneg (phi v)]
      · linarith
      · have := (gx_strictMono (by norm_num : (0 : ℝ) ≤ 1 / 2)) hpos; rw [gx_zero] at this
        have hg := gx_mem (L := 1 / 2) (by norm_num) hu
        rcases phi_side huv hu with ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hv] at hK <;> nlinarith
    refine ⟨π - arcsin v, ⟨by linarith [arcsin_le_pi_div_two v],
      by linarith [neg_pi_div_two_le_arcsin v]⟩, ?_⟩
    beta_reduce
    rw [cos_pi_sub, sin_pi_sub, cos_arcsin, show 1 - v ^ 2 = u ^ 2 by linarith,
      Real.sqrt_sq_eq_abs, abs_of_nonpos hu0, neg_neg, sin_arcsin (by nlinarith) (by nlinarith)]
  · rintro ⟨θ, hθ, rfl⟩
    have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 hθ.2
    have h0 := (gx_strictMono (L := 1 / 2) (by norm_num)).monotone hc; rw [gx_zero] at h0
    have h1 := abs_le.1 (abs_gx_le (L := 1 / 2) (by norm_num) (abs_cos_le_one θ))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [twoStadiums_image]; exact Or.inr ⟨cos θ, sin θ, cos_sq_add_sin_sq θ, rfl⟩
    · show (2 + gx (1 / 2) (cos θ)) ^ 2 + phi (sin θ) ^ 2 ≤ 5
      nlinarith [phi_sq_le (sin θ)]
    · show 0 < 2 + gx (1 / 2) (cos θ)
      linarith

/-- A set split by two disjoint open sets into two preconnected nonempty parts has two
components. -/
lemma ncomp_eq_two {A U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hA : A ⊆ U ∪ V) (h1 : _root_.IsPreconnected (A ∩ U)) (h2 : _root_.IsPreconnected (A ∩ V))
    {a b : ℝ × ℝ} (ha : a ∈ A ∩ U) (hb : b ∈ A ∩ V) : CurveDiagram.ncomp A = 2 := by
  classical
  let f : A → Bool := fun p => decide (p.1 ∈ U)
  have hf : Continuous f := by
    refine IsLocallyConstant.continuous (IsLocallyConstant.iff_isOpen_fiber.2 fun c => ?_)
    cases c
    · have : f ⁻¹' {false} = Subtype.val ⁻¹' V := by
        ext p
        simp only [f, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not]
        exact ⟨fun h => (hA p.2).resolve_left h, fun h h' => hUV.notMem_of_mem_right h h'⟩
      rw [this]; exact hV.preimage continuous_subtype_val
    · have : f ⁻¹' {true} = Subtype.val ⁻¹' U := by
        ext p; simp [f]
      rw [this]; exact hU.preimage continuous_subtype_val
  have pre : ∀ W : Set (ℝ × ℝ), _root_.IsPreconnected (A ∩ W) →
      _root_.IsPreconnected (Subtype.val ⁻¹' W : Set A) := fun W hW => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    first | exact hW | (rw [inter_comm]; exact hW)
  have hinj : Function.Injective hf.connectedComponentsLift := by
    intro c d hcd
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
    simp only [Continuous.connectedComponentsLift_apply_coe] at hcd
    rw [ConnectedComponents.coe_eq_coe']
    by_cases hp : p.1 ∈ U
    · have hq : q.1 ∈ U := by simpa [f, hp] using hcd.symm
      exact (pre U h1).subset_connectedComponent hq hp
    · have hq : q.1 ∉ U := by simpa [f, hp] using hcd.symm
      exact (pre V h2).subset_connectedComponent ((hA q.2).resolve_left hq)
        ((hA p.2).resolve_left hp)
  have hsurj : Function.Surjective hf.connectedComponentsLift := by
    intro c; cases c
    · exact ⟨ConnectedComponents.mk ⟨b, hb.1⟩, by
        simp [f, hUV.notMem_of_mem_right hb.2]⟩
    · exact ⟨ConnectedComponents.mk ⟨a, ha.1⟩, by simp [f, ha.2]⟩
  unfold CurveDiagram.ncomp
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_bool]

lemma notMem_connectedComponentIn {A U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hA : A ⊆ U ∪ V) {y z : ℝ × ℝ} (hy : y ∈ A) (hyU : y ∈ U)
    (hzV : z ∈ V) : z ∉ connectedComponentIn A y := fun hz =>
  hUV.notMem_of_mem_right hzV
    ((isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
      ((connectedComponentIn_subset A y).trans hA) ⟨y, mem_connectedComponentIn hy, hyU⟩) hz)

lemma isOpen_fst_neg : IsOpen {p : ℝ × ℝ | p.1 < 0} := isOpen_lt continuous_fst continuous_const
lemma isOpen_fst_pos : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
lemma disjoint_fst : Disjoint {p : ℝ × ℝ | p.1 < 0} {p | 0 < p.1} :=
  Set.disjoint_left.2 fun p (h1 : p.1 < 0) (h2 : 0 < p.1) => lt_asymm h1 h2
lemma isOpen_snd (s : ℝ) : IsOpen {p : ℝ × ℝ | 0 < s * p.2} :=
  isOpen_lt continuous_const (continuous_const.mul continuous_snd)
lemma disjoint_snd : Disjoint {p : ℝ × ℝ | 0 < 1 * p.2} {p | 0 < -1 * p.2} :=
  Set.disjoint_left.2 fun p (h1 : 0 < 1 * p.2) (h2 : 0 < -1 * p.2) => by linarith

lemma twoStadiums_sub : twoStadiums.image ∩ sDisc ⊆ {p | p.1 < 0} ∪ {p | 0 < p.1} :=
  fun _ hp => (twoStadiums_x hp.1).imp (·.2) (·.2)

lemma oneStadium_sub : oneStadium.image ∩ sDisc ⊆ {p | 0 < 1 * p.2} ∪ {p | 0 < -1 * p.2} :=
  fun p hp => by
    rcases (oneStadium_disc hp).1 with h | h
    · left; show 0 < 1 * p.2; rw [h]; norm_num
    · right; show 0 < -1 * p.2; rw [h]; norm_num

lemma isPreconnected_leftArc :
    _root_.IsPreconnected (twoStadiums.image ∩ sDisc ∩ {p | p.1 < 0}) := by
  rw [twoStadiums_disc_neg]
  have := (contDiff_gx (1 / 2)).continuous; have := contDiff_phi.continuous
  exact isPreconnected_Icc.image _ (by fun_prop : Continuous _).continuousOn

lemma isPreconnected_rightArc :
    _root_.IsPreconnected (twoStadiums.image ∩ sDisc ∩ {p | 0 < p.1}) := by
  rw [twoStadiums_disc_pos]
  have := (contDiff_gx (1 / 2)).continuous; have := contDiff_phi.continuous
  exact isPreconnected_Icc.image _ (by fun_prop : Continuous _).continuousOn

lemma isPreconnected_chord (s : ℝ) (hs : s = 1 ∨ s = -1) :
    _root_.IsPreconnected (oneStadium.image ∩ sDisc ∩ {p | 0 < s * p.2}) := by
  rw [oneStadium_disc_sign s hs]
  exact isPreconnected_Icc.image _ (by fun_prop : Continuous _).continuousOn

lemma rim_mem {p : ℝ × ℝ} (hp : p ∈ rimPts) :
    p ∈ twoStadiums.image ∩ sDisc ∧ p ∈ oneStadium.image ∩ sDisc := by
  rw [← twoStadiums_frontier] at hp
  have h1 := hp
  rw [twoStadiums_frontier, ← oneStadium_frontier] at h1
  have h5 := mem_frontier_sDisc.1 hp.2
  exact ⟨⟨hp.1, h5.le⟩, ⟨h1.1, h5.le⟩⟩

lemma rim₁ : ((-2 : ℝ), (1 : ℝ)) ∈ rimPts := by simp [rimPts]
lemma rim₂ : ((-2 : ℝ), (-1 : ℝ)) ∈ rimPts := by simp [rimPts]
lemma rim₃ : ((2 : ℝ), (1 : ℝ)) ∈ rimPts := by simp [rimPts]

lemma ncomp_twoStadiums : CurveDiagram.ncomp (twoStadiums.image ∩ sDisc) = 2 :=
  ncomp_eq_two isOpen_fst_neg isOpen_fst_pos disjoint_fst twoStadiums_sub isPreconnected_leftArc
    isPreconnected_rightArc (a := (-2, 1)) (b := (2, 1)) ⟨(rim_mem rim₁).1, by norm_num⟩
    ⟨(rim_mem rim₃).1, by norm_num⟩

lemma ncomp_oneStadium : CurveDiagram.ncomp (oneStadium.image ∩ sDisc) = 2 :=
  ncomp_eq_two (isOpen_snd 1) (isOpen_snd (-1)) disjoint_snd oneStadium_sub
    (isPreconnected_chord 1 (Or.inl rfl)) (isPreconnected_chord (-1) (Or.inr rfl))
    (a := (-2, 1)) (b := (-2, -1)) ⟨(rim_mem rim₁).2, by norm_num⟩
    ⟨(rim_mem rim₂).2, by norm_num⟩

lemma twoStadiums_crossings : twoStadiums.crossings = ∅ := stDiagram_crossings

lemma oneStadium_crossings : oneStadium.crossings = ∅ := stDiagram_crossings

/-- A function bounded by `1` in absolute value has derivative `0` where it is `±1`. -/
lemma deriv_eq_zero_of_abs_le {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) {x : ℝ}
    (h : f x = 1 ∨ f x = -1) : deriv f x = 0 := by
  rcases h with h | h
  · have hm : IsLocalMax f x :=
      Filter.Eventually.of_forall fun y => (abs_le.1 (hf y)).2.trans_eq h.symm
    exact hm.deriv_eq_zero
  · have hm : IsLocalMin f x :=
      Filter.Eventually.of_forall fun y => h.trans_le (abs_le.1 (hf y)).1
    exact hm.deriv_eq_zero

lemma deriv_gx_pos {L : ℝ} (hL : 0 ≤ L) (u : ℝ) : 0 < deriv (gx L) u := by
  obtain ⟨d, hd, h⟩ := hasDerivAt_gx hL u
  rw [h.deriv]; linarith

lemma deriv_gx_one {L u : ℝ} (h : step u = 1 ∨ step u = -1) : deriv (gx L) u = 1 := by
  have hs := ((contDiff_step.differentiable (by simp)) u).hasDerivAt
  rw [deriv_eq_zero_of_abs_le abs_step_le h] at hs
  have h' : HasDerivAt (gx L) (1 + L * 0) u := (hasDerivAt_id u).add (hs.const_mul L)
  rw [h'.deriv]; ring

lemma deriv_st (a L t : ℝ) : deriv (fun t => (st a L t).1) t =
    (deriv (gx L) (cos (2 * π * t)) * (-sin (2 * π * t) * (2 * π)),
      deriv phi (sin (2 * π * t)) * (cos (2 * π * t) * (2 * π))) := by
  have hg := (((contDiff_gx L).differentiable (by simp)) (cos (2 * π * t))).hasDerivAt
  have hp := ((contDiff_phi.differentiable (by simp)) (sin (2 * π * t))).hasDerivAt
  have hx := (hg.comp t (hasDerivAt_angle t).cos).const_add a
  have hy := hp.comp t (hasDerivAt_angle t).sin
  exact (hx.prodMk hy).deriv

lemma pos_of_phi_pos {v : ℝ} (h : 0 < phi v) : 0 < v := by
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h' | h'
  · have := phi_neg h'; linarith
  · rw [h'] at h; simp [phi] at h

lemma neg_of_phi_neg {v : ℝ} (h : phi v < 0) : v < 0 := by
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h' | h'
  · have := phi_pos h'; linarith
  · rw [← h'] at h; simp [phi] at h

lemma phi_inj_of_sq {v v' : ℝ} (h : v ^ 2 = v' ^ 2) (hy : phi v = phi v') : v = v' := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  rcases lt_trichotomy v' 0 with ht | ht | ht
  · have := phi_pos (show 0 < v by linarith); have := phi_neg ht; linarith
  · rw [h, ht, neg_zero]
  · have := phi_neg (show v < 0 by linarith); have := phi_pos ht; linarith

/-- A common point of the long and a small stadium is on a common round end or on a flat side. -/
lemma st_dir_cases {a u v u' v' : ℝ} (ha : a = -2 ∨ a = 2) (huv : u ^ 2 + v ^ 2 = 1)
    (huv' : u' ^ 2 + v' ^ 2 = 1) (hx : 0 + gx (5 / 2) u = a + gx (1 / 2) u')
    (hy : phi v = phi v') :
    (u = u' ∧ v = v' ∧ (step u = 1 ∨ step u = -1)) ∨
      ((phi v = 1 ∨ phi v = -1) ∧ 0 < v * v') := by
  have h1 := abs_le.1 (abs_gx_le (L := 1 / 2) (by norm_num) (abs_le_one_of huv'))
  rcases u_cases huv with hu | hu | hu
  · rw [gx_of_ge _ hu] at hx
    rcases ha with rfl | rfl
    · exfalso; linarith [h1.2]
    · have hu' : 4 / 5 ≤ u' := by
        by_contra hn; rw [not_le] at hn
        have := gx_strictMono (L := 1 / 2) (by norm_num) hn
        rw [gx_of_ge (1 / 2) (le_refl (4 / 5 : ℝ))] at this
        linarith
      rw [gx_of_ge _ hu'] at hx
      have e : u = u' := by linarith
      subst e
      exact Or.inl ⟨rfl, phi_inj_of_sq (by linarith) hy, Or.inl (step_of_ge hu)⟩
  · rw [gx_of_le _ hu] at hx
    rcases ha with rfl | rfl
    · have hu' : u' ≤ -4 / 5 := by
        by_contra hn; rw [not_le] at hn
        have := gx_strictMono (L := 1 / 2) (by norm_num) hn
        rw [gx_of_le (1 / 2) (le_refl (-4 / 5 : ℝ))] at this
        linarith
      rw [gx_of_le _ hu'] at hx
      have e : u = u' := by linarith
      subst e
      exact Or.inl ⟨rfl, phi_inj_of_sq (by linarith) hy, Or.inr (step_of_le hu)⟩
    · exfalso; linarith [h1.1]
  · right
    rcases phi_side huv hu with ⟨h, hv⟩ | ⟨h, hv⟩
    · exact ⟨Or.inl hv, mul_pos h (pos_of_phi_pos (by rw [← hy, hv]; norm_num))⟩
    · exact ⟨Or.inr hv, mul_pos_of_neg_of_neg h (neg_of_phi_neg (by rw [← hy, hv]; norm_num))⟩

lemma dir_scale {g g' v v' : ℝ} (hg : 0 < g) (hg' : 0 < g') (h : 0 < v * v') :
    ∃ c : ℝ, 0 < c ∧ ∀ k, g' * (-v' * k) = c * (g * (-v * k)) := by
  have hv : v ≠ 0 := left_ne_zero_of_mul h.ne'
  have hd : 0 < g * v ^ 2 := mul_pos hg (by positivity)
  refine ⟨g' * (v * v') / (g * v ^ 2), div_pos (mul_pos hg' h) hd, fun k => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hd.ne']; ring

/-- At a common point the long and a small stadium run in the same direction. -/
lemma st_same_dir {a s t : ℝ} (ha : a = -2 ∨ a = 2)
    (h : (st 0 (5 / 2) s).1 = (st a (1 / 2) t).1) :
    ∃ c : ℝ, 0 < c ∧ deriv (fun t => (st a (1 / 2) t).1) t =
      c • deriv (fun t => (st 0 (5 / 2) t).1) s := by
  have hx : 0 + gx (5 / 2) (cos (2 * π * s)) = a + gx (1 / 2) (cos (2 * π * t)) :=
    congrArg Prod.fst h
  have hy : phi (sin (2 * π * s)) = phi (sin (2 * π * t)) := congrArg Prod.snd h
  rw [deriv_st, deriv_st]
  rcases st_dir_cases ha (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) hx hy with
    ⟨e1, e2, h1⟩ | ⟨h1, h2⟩
  · refine ⟨1, one_pos, ?_⟩
    rw [one_smul, ← e1, ← e2, deriv_gx_one (L := 1 / 2) h1, deriv_gx_one (L := 5 / 2) h1]
  · have hd1 : deriv phi (sin (2 * π * s)) = 0 := deriv_eq_zero_of_abs_le abs_phi_le h1
    have hd2 : deriv phi (sin (2 * π * t)) = 0 :=
      deriv_eq_zero_of_abs_le abs_phi_le (by rw [← hy]; exact h1)
    obtain ⟨c, hc, e⟩ := dir_scale (deriv_gx_pos (L := 5 / 2) (by norm_num) (cos (2 * π * s)))
      (deriv_gx_pos (L := 1 / 2) (by norm_num) (cos (2 * π * t))) h2
    refine ⟨c, hc, Prod.ext (e (2 * π)) ?_⟩
    rw [hd1, hd2]; simp

lemma two_centre (i : Fin 2) : 4 * ((i : ℕ) : ℝ) - 2 = -2 ∨ 4 * ((i : ℕ) : ℝ) - 2 = 2 := by
  fin_cases i <;> norm_num

lemma one_sameDirectionAt_two (x) : oneStadium.SameDirectionAt twoStadiums x := by
  unfold PlaneDiagram.SameDirectionAt
  intro i j s t hs ht
  have h : (st 0 (5 / 2) s).1 = (st (4 * ((j : ℕ) : ℝ) - 2) (1 / 2) t).1 :=
    congrArg Prod.fst (hs.trans ht.symm)
  obtain ⟨c, hc, e⟩ := st_same_dir (two_centre j) h
  have e' := (inv_smul_eq_iff₀ hc.ne').2 e
  first
    | exact ⟨c, hc, e⟩
    | exact ⟨c⁻¹, inv_pos.2 hc, e'.symm⟩
    | exact (congrArg (SameRay ℝ _) e).mpr (SameRay.sameRay_pos_smul_right _ hc)

lemma two_sameDirectionAt_one (x) : twoStadiums.SameDirectionAt oneStadium x := by
  unfold PlaneDiagram.SameDirectionAt
  intro i j s t hs ht
  have h : (st 0 (5 / 2) t).1 = (st (4 * ((i : ℕ) : ℝ) - 2) (1 / 2) s).1 :=
    congrArg Prod.fst (ht.trans hs.symm)
  obtain ⟨c, hc, e⟩ := st_same_dir (two_centre i) h
  have e' := (inv_smul_eq_iff₀ hc.ne').2 e
  first
    | exact ⟨c⁻¹, inv_pos.2 hc, e'.symm⟩
    | exact ⟨c, hc, e⟩
    | exact ((congrArg (SameRay ℝ _) e).mpr (SameRay.sameRay_pos_smul_right _ hc)).symm

/-- The points where both diagrams enter `sDisc`. -/
def arcP : Fin 2 → (ℝ × ℝ) × ℝ := fun k => ((![(-2, -1), (2, 1)] : Fin 2 → ℝ × ℝ) k, 0)

/-- The points where both diagrams leave `sDisc`, in the order of the arcs of `twoStadiums`. -/
def arcQ : Fin 2 → (ℝ × ℝ) × ℝ := fun k => ((![(-2, 1), (2, -1)] : Fin 2 → ℝ × ℝ) k, 0)

lemma arcP_frontier : ∀ k : Fin 2, (arcP k).1 ∈ frontier sDisc :=
  Fin.forall_fin_two.2
    ⟨mem_frontier_sDisc.2 (show (-2 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 5 by norm_num),
      mem_frontier_sDisc.2 (show (2 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 5 by norm_num)⟩

lemma arcQ_frontier : ∀ k : Fin 2, (arcQ k).1 ∈ frontier sDisc :=
  Fin.forall_fin_two.2
    ⟨mem_frontier_sDisc.2 (show (-2 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 5 by norm_num),
      mem_frontier_sDisc.2 (show (2 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 5 by norm_num)⟩

/-- The times at which the upper side of the long stadium enters and leaves `sDisc`. -/
lemma exists_chord_times : ∃ a b : ℝ, 0 < a ∧ a < 1 / 4 ∧ 1 / 4 < b ∧ b < 1 / 2 ∧
    gx (5 / 2) (cos (2 * π * a)) = 2 ∧ gx (5 / 2) (cos (2 * π * b)) = -2 := by
  have hc : Continuous fun t : ℝ => gx (5 / 2) (cos (2 * π * t)) :=
    (contDiff_gx _).continuous.comp (by fun_prop)
  have h0 : gx (5 / 2) (cos (2 * π * 0)) = 7 / 2 := by
    rw [mul_zero, cos_zero, gx_of_ge _ (by norm_num)]; norm_num
  have h1 : gx (5 / 2) (cos (2 * π * (1 / 4))) = 0 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two, gx_zero]
  have h2 : gx (5 / 2) (cos (2 * π * (1 / 2))) = -7 / 2 := by
    rw [show 2 * π * (1 / 2) = π by ring, cos_pi, gx_of_le _ (by norm_num)]; norm_num
  obtain ⟨a, ha, ea⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    hc.continuousOn (show (2 : ℝ) ∈ Icc (gx (5 / 2) (cos (2 * π * (1 / 4))))
      (gx (5 / 2) (cos (2 * π * 0))) by rw [h0, h1]; constructor <;> norm_num)
  obtain ⟨b, hb, eb⟩ := intermediate_value_Icc' (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
    hc.continuousOn (show (-2 : ℝ) ∈ Icc (gx (5 / 2) (cos (2 * π * (1 / 2))))
      (gx (5 / 2) (cos (2 * π * (1 / 4)))) by rw [h1, h2]; constructor <;> norm_num)
  have ea : gx (5 / 2) (cos (2 * π * a)) = 2 := ea
  have eb : gx (5 / 2) (cos (2 * π * b)) = -2 := eb
  refine ⟨a, b, lt_of_le_of_ne ha.1 fun h => ?_, lt_of_le_of_ne ha.2 fun h => ?_,
    lt_of_le_of_ne hb.1 fun h => ?_, lt_of_le_of_ne hb.2 fun h => ?_, ea, eb⟩
  · rw [← h, h0] at ea; norm_num at ea
  · rw [h, h1] at ea; norm_num at ea
  · rw [← h, h1] at eb; norm_num at eb
  · rw [h, h2] at eb; norm_num at eb

lemma st_quarter (a L : ℝ) : (st a L (1 / 4)).1 = (a, 1) := by
  show (a + gx L (cos (2 * π * (1 / 4))), phi (sin (2 * π * (1 / 4)))) = (a, 1)
  rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two, sin_pi_div_two, gx_zero, add_zero,
    phi_of_ge (v := 1) (by norm_num)]

lemma st_neg_quarter (a L : ℝ) : (st a L (-1 / 4)).1 = (a, -1) := by
  show (a + gx L (cos (2 * π * (-1 / 4))), phi (sin (2 * π * (-1 / 4)))) = (a, -1)
  rw [show 2 * π * (-1 / 4) = -(π / 2) by ring, cos_neg, sin_neg, cos_pi_div_two,
    sin_pi_div_two, gx_zero, add_zero, phi_of_le (v := -1) (by norm_num)]

lemma st_three_quarters (a L : ℝ) : (st a L (3 / 4)).1 = (a, -1) := by
  have h := st_periodic a L (-1 / 4)
  rw [show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num] at h
  rw [h, st_neg_quarter]

lemma image_angle (f : ℝ → ℝ × ℝ) (a b : ℝ) :
    f '' Icc (2 * π * a) (2 * π * b) = (fun t => f (2 * π * t)) '' Icc a b := by
  have hpi : 0 < 2 * π := by positivity
  ext p; constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨θ / (2 * π), ⟨?_, ?_⟩, congrArg f (by field_simp)⟩
    · rw [le_div_iff₀ hpi]; linarith [hθ.1]
    · rw [div_le_iff₀ hpi]; linarith [hθ.2]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨2 * π * t, ⟨mul_le_mul_of_nonneg_left ht.1 hpi.le,
      mul_le_mul_of_nonneg_left ht.2 hpi.le⟩, rfl⟩

/-- The two arcs of the small stadiums in `sDisc`, by time. -/
lemma twoStadiums_disc_arcs : twoStadiums.image ∩ sDisc =
    (fun t => (st (-2) (1 / 2) t).1) '' Icc (-1 / 4) (1 / 4) ∪
      (fun t => (st 2 (1 / 2) t).1) '' Icc (1 / 4) (3 / 4) := by
  have h1 := image_angle (fun θ => (-2 + gx (1 / 2) (cos θ), phi (sin θ))) (-1 / 4) (1 / 4)
  have h2 := image_angle (fun θ => (2 + gx (1 / 2) (cos θ), phi (sin θ))) (1 / 4) (3 / 4)
  rw [show 2 * π * (-1 / 4) = -(π / 2) by ring, show 2 * π * (1 / 4) = π / 2 by ring] at h1
  rw [show 2 * π * (1 / 4) = π / 2 by ring, show 2 * π * (3 / 4) = π + π / 2 by ring] at h2
  have hA := (inter_eq_left.2 twoStadiums_sub).symm.trans (inter_union_distrib_left _ _ _)
  exact hA.trans (congrArg₂ (· ∪ ·) (twoStadiums_disc_neg.trans h1)
    (twoStadiums_disc_pos.trans h2))

lemma phi_odd (v : ℝ) : phi (-v) = -phi v := by
  unfold phi chi; rw [neg_sq, neg_div]

lemma st_one_sub (t : ℝ) : (st 0 (5 / 2) (1 - t)).1 =
    ((st 0 (5 / 2) t).1.1, -(st 0 (5 / 2) t).1.2) := by
  show (0 + gx (5 / 2) (cos (2 * π * (1 - t))), phi (sin (2 * π * (1 - t)))) =
    (0 + gx (5 / 2) (cos (2 * π * t)), -phi (sin (2 * π * t)))
  rw [show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, cos_two_pi_sub, sin_two_pi_sub, phi_odd]

lemma st_one_sub_of {t x y : ℝ} (h : (st 0 (5 / 2) t).1 = (x, y)) :
    (st 0 (5 / 2) (1 - t)).1 = (x, -y) := by
  have e := congrArg (fun q : ℝ × ℝ => (q.1, -q.2)) h
  exact (st_one_sub t).trans e

lemma st_upper {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) (h2 : -2 ≤ gx (5 / 2) (cos (2 * π * t)))
    (h3 : gx (5 / 2) (cos (2 * π * t)) ≤ 2) :
    (st 0 (5 / 2) t).1 = (gx (5 / 2) (cos (2 * π * t)), 1) := by
  have hs : 0 < sin (2 * π * t) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  rcases u_cases (cos_sq_add_sin_sq (2 * π * t)) with hu | hu | hu
  · rw [gx_of_ge _ hu] at h3; linarith
  · rw [gx_of_le _ hu] at h2; linarith
  · rcases phi_side (cos_sq_add_sin_sq (2 * π * t)) hu with ⟨-, hv⟩ | ⟨h, -⟩
    · exact Prod.ext (zero_add _) hv
    · linarith

lemma st_chord {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2)
    (ea : gx (5 / 2) (cos (2 * π * a)) = 2) (eb : gx (5 / 2) (cos (2 * π * b)) = -2) :
    (fun t => (st 0 (5 / 2) t).1) '' Icc a b = (fun x : ℝ => (x, (1 : ℝ))) '' Icc (-2) 2 := by
  have anti : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 / 2 →
      gx (5 / 2) (cos (2 * π * t)) ≤ gx (5 / 2) (cos (2 * π * s)) := fun s t hs hst ht =>
    (gx_strictMono (by norm_num)).monotone (cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [pi_pos]) (mul_le_mul_of_nonneg_left hst (by positivity)))
  have bnd : ∀ t ∈ Icc a b, -2 ≤ gx (5 / 2) (cos (2 * π * t)) ∧
      gx (5 / 2) (cos (2 * π * t)) ≤ 2 := fun t ht =>
    ⟨eb.ge.trans (anti t b (ha.le.trans ht.1) ht.2 hb.le),
      (anti a t ha.le ht.1 (ht.2.trans hb.le)).trans ea.le⟩
  have key : ∀ t ∈ Icc a b, (st 0 (5 / 2) t).1 = (gx (5 / 2) (cos (2 * π * t)), 1) :=
    fun t ht => st_upper (ha.trans_le ht.1) (ht.2.trans_lt hb) (bnd t ht).1 (bnd t ht).2
  have hc : Continuous fun t : ℝ => gx (5 / 2) (cos (2 * π * t)) :=
    (contDiff_gx _).continuous.comp (by fun_prop)
  ext p; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨gx (5 / 2) (cos (2 * π * t)), bnd t ht, (key t ht).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc' hab.le hc.continuousOn
      (show x ∈ Icc (gx (5 / 2) (cos (2 * π * b))) (gx (5 / 2) (cos (2 * π * a))) by
        rw [ea, eb]; exact hx)
    exact ⟨t, ht, (key t ht).trans (Prod.ext et rfl)⟩

lemma st_chord_lower {a b : ℝ} (h : (fun t => (st 0 (5 / 2) t).1) '' Icc a b =
    (fun x : ℝ => (x, (1 : ℝ))) '' Icc (-2) 2) :
    (fun t => (st 0 (5 / 2) t).1) '' Icc (1 - b) (1 - a) =
      (fun x : ℝ => (x, (-1 : ℝ))) '' Icc (-2) 2 := by
  ext p; constructor
  · rintro ⟨t, ht, rfl⟩
    have h' : (st 0 (5 / 2) (1 - t)).1 ∈ (fun x : ℝ => (x, (1 : ℝ))) '' Icc (-2) 2 := by
      rw [← h]; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    obtain ⟨x, hx, e⟩ := h'
    have e2 := st_one_sub (1 - t)
    rw [sub_sub_cancel, ← e] at e2
    exact ⟨x, hx, e2.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have h' : ((x, 1) : ℝ × ℝ) ∈ (fun t => (st 0 (5 / 2) t).1) '' Icc a b := by
      rw [h]; exact ⟨x, hx, rfl⟩
    obtain ⟨t, ht, e⟩ := h'
    have e' : (st 0 (5 / 2) (1 - t)).1 = (x, -1) := st_one_sub_of e
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, e'⟩

lemma oneStadium_disc_union : oneStadium.image ∩ sDisc =
    (fun x : ℝ => (x, (-1 : ℝ))) '' Icc (-2) 2 ∪ (fun x : ℝ => (x, (1 : ℝ))) '' Icc (-2) 2 := by
  have hA := (inter_eq_left.2 oneStadium_sub).symm.trans (inter_union_distrib_left _ _ _)
  exact (hA.trans (congrArg₂ (· ∪ ·) (oneStadium_disc_sign 1 (Or.inl rfl))
    (oneStadium_disc_sign (-1) (Or.inr rfl)))).trans (union_comm _ _)

/-- A strand of constant height has no double point over less than one period. -/
lemma injOn_of_flat {D : PlaneDiagram} {i : Fin D.n} {a b : ℝ} (h2 : b < a + 1)
    (hz : ∀ t, (D.toFun i t).2 = (D.toFun i a).2) :
    InjOn (fun s => (D.toFun i s).1) (Icc a b) := by
  intro s hs t ht h
  have e : D.toFun i s = D.toFun i t := Prod.ext h ((hz s).trans (hz t).symm)
  have hk : ∀ k : ℤ, (k : ℝ) < 1 → -1 < (k : ℝ) → (k : ℝ) = 0 := fun k u v => by
    have u' : k < 1 := by exact_mod_cast u
    have v' : -1 < k := by exact_mod_cast v
    have k0 : k = 0 := by omega
    rw [k0, Int.cast_zero]
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  clear hz h
  cases D
  try dsimp only at *
  grind

/-- A strand of constant height that runs through the open disc between two points of its rim is
an arc in it. -/
lemma isArcIn_sDisc {D : PlaneDiagram} {i : Fin D.n} {a b : ℝ} {p q : (ℝ × ℝ) × ℝ}
    (h1 : a < b) (h2 : b < a + 1) (hI : ∀ t ∈ Ioo a b, (D.toFun i t).1 ∈ interior sDisc)
    (ha : D.toFun i a = p) (hb : D.toFun i b = q) (hp : p.1 ∈ frontier sDisc)
    (hq : q.1 ∈ frontier sDisc)
    (hz : ∀ t, (D.toFun i t).2 = (D.toFun i a).2 := by exact fun _ => rfl) :
    D.IsArcIn sDisc i a b := by
  have hinj : InjOn (fun s => (D.toFun i s).1) (Icc a b) := injOn_of_flat h2 hz
  subst ha
  subst hb
  have hK : ∀ t ∈ Icc a b, (D.toFun i t).1 ∈ sDisc := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact (mem_frontier_sDisc.1 hp).le
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h']; exact (mem_frontier_sDisc.1 hq).le
      · exact interior_subset (hI t ⟨h, h'⟩)
  have hN : ∀ t ∈ Ioo a b, (D.toFun i t).1 ∉ frontier sDisc := fun t ht h =>
    (mem_interior_sDisc.1 (hI t ht)).ne (mem_frontier_sDisc.1 h)
  repeat' first
    | exact hinj
    | exact h1
    | exact h1.le
    | exact h2
    | exact h2.le
    | exact hp
    | exact hq
    | exact hI
    | exact hK
    | exact hN
    | exact fun t s1 s2 => hI t ⟨s1, s2⟩
    | exact fun t s1 s2 => hK t ⟨s1, s2⟩
    | (rintro _ ⟨t, ht, rfl⟩; first | exact hK t ht | exact hI t ht)
    | constructor

lemma st_interior_left {a t : ℝ} (ha : a = -2) (h1 : -1 / 4 < t) (h2 : t < 1 / 4) :
    (st a (1 / 2) t).1 ∈ interior sDisc := by
  subst ha
  have hc : 0 < cos (2 * π * t) := cos_pos_of_mem_Ioo
    ⟨by nlinarith [mul_pos pi_pos (sub_pos.2 h1)], by nlinarith [mul_pos pi_pos (sub_pos.2 h2)]⟩
  have h0 := gx_strictMono (L := 1 / 2) (by norm_num) hc
  rw [gx_zero] at h0
  have hb := abs_le.1 (abs_gx_le (L := 1 / 2) (by norm_num) (abs_cos_le_one (2 * π * t)))
  have hm : 0 < gx (1 / 2) (cos (2 * π * t)) * (4 - gx (1 / 2) (cos (2 * π * t))) :=
    mul_pos h0 (by linarith [hb.2])
  rw [mem_interior_sDisc]
  show (-2 + gx (1 / 2) (cos (2 * π * t))) ^ 2 + phi (sin (2 * π * t)) ^ 2 < 5
  nlinarith [phi_sq_le (sin (2 * π * t))]

lemma st_interior_right {a t : ℝ} (ha : a = 2) (h1 : 1 / 4 < t) (h2 : t < 3 / 4) :
    (st a (1 / 2) t).1 ∈ interior sDisc := by
  subst ha
  have hc : cos (2 * π * t) < 0 := cos_neg_of_pi_div_two_lt_of_lt
    (by nlinarith [mul_pos pi_pos (sub_pos.2 h1)]) (by nlinarith [mul_pos pi_pos (sub_pos.2 h2)])
  have h0 := gx_strictMono (L := 1 / 2) (by norm_num) hc
  rw [gx_zero] at h0
  have hb := abs_le.1 (abs_gx_le (L := 1 / 2) (by norm_num) (abs_cos_le_one (2 * π * t)))
  have hm : 0 < -gx (1 / 2) (cos (2 * π * t)) * (4 + gx (1 / 2) (cos (2 * π * t))) :=
    mul_pos (neg_pos.2 h0) (by linarith [hb.1])
  rw [mem_interior_sDisc]
  show (2 + gx (1 / 2) (cos (2 * π * t))) ^ 2 + phi (sin (2 * π * t)) ^ 2 < 5
  nlinarith [phi_sq_le (sin (2 * π * t))]

lemma st_interior_upper {a b t : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (ea : gx (5 / 2) (cos (2 * π * a)) = 2) (eb : gx (5 / 2) (cos (2 * π * b)) = -2)
    (h1 : a < t) (h2 : t < b) : (st 0 (5 / 2) t).1 ∈ interior sDisc := by
  have hpi : 0 < 2 * π := by positivity
  have ht : 0 < t := ha.trans h1
  have c1 : cos (2 * π * t) < cos (2 * π * a) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [mul_pos pi_pos (show 0 < 1 / 2 - t by linarith)])
      (mul_lt_mul_of_pos_left h1 hpi)
  have c2 : cos (2 * π * b) < cos (2 * π * t) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [mul_pos pi_pos (show 0 < 1 / 2 - b by linarith)])
      (mul_lt_mul_of_pos_left h2 hpi)
  have g1 := gx_strictMono (L := 5 / 2) (by norm_num) c1
  have g2 := gx_strictMono (L := 5 / 2) (by norm_num) c2
  rw [ea] at g1
  rw [eb] at g2
  rw [st_upper ht (h2.trans hb) g2.le g1.le, mem_interior_sDisc]
  show gx (5 / 2) (cos (2 * π * t)) ^ 2 + (1 : ℝ) ^ 2 < 5
  nlinarith [mul_pos (sub_pos.2 g1) (sub_pos.2 g2)]

lemma twoStadiums_arcs : twoStadiums.HasTwoArcsIn sDisc arcP arcQ := by
  have hlt : ∀ k : Fin 2, (![-1 / 4, 1 / 4] : Fin 2 → ℝ) k < (![1 / 4, 3 / 4] : Fin 2 → ℝ) k :=
    Fin.forall_fin_two.2 ⟨show (-1 / 4 : ℝ) < 1 / 4 by norm_num,
      show (1 / 4 : ℝ) < 3 / 4 by norm_num⟩
  have hlt' : ∀ k : Fin 2,
      (![1 / 4, 3 / 4] : Fin 2 → ℝ) k < (![-1 / 4, 1 / 4] : Fin 2 → ℝ) k + 1 :=
    Fin.forall_fin_two.2 ⟨show (1 / 4 : ℝ) < -1 / 4 + 1 by norm_num,
      show (3 / 4 : ℝ) < 1 / 4 + 1 by norm_num⟩
  have c0 : 4 * ((0 : ℕ) : ℝ) - 2 = -2 := by norm_num
  have c1 : 4 * ((1 : ℕ) : ℝ) - 2 = 2 := by norm_num
  have hP : ∀ k : Fin 2, (st (4 * ((k : ℕ) : ℝ) - 2) (1 / 2)
      ((![-1 / 4, 1 / 4] : Fin 2 → ℝ) k)).1 = (arcP k).1 :=
    Fin.forall_fin_two.2
      ⟨(st_neg_quarter (4 * ((0 : ℕ) : ℝ) - 2) (1 / 2)).trans (Prod.ext c0 rfl),
        (st_quarter (4 * ((1 : ℕ) : ℝ) - 2) (1 / 2)).trans (Prod.ext c1 rfl)⟩
  have hQ : ∀ k : Fin 2, (st (4 * ((k : ℕ) : ℝ) - 2) (1 / 2)
      ((![1 / 4, 3 / 4] : Fin 2 → ℝ) k)).1 = (arcQ k).1 :=
    Fin.forall_fin_two.2
      ⟨(st_quarter (4 * ((0 : ℕ) : ℝ) - 2) (1 / 2)).trans (Prod.ext c0 rfl),
        (st_three_quarters (4 * ((1 : ℕ) : ℝ) - 2) (1 / 2)).trans (Prod.ext c1 rfl)⟩
  have hP' : ∀ k : Fin 2, st (4 * ((k : ℕ) : ℝ) - 2) (1 / 2)
      ((![-1 / 4, 1 / 4] : Fin 2 → ℝ) k) = arcP k :=
    fun k => Prod.ext (hP k) (show (0 : ℝ) = 0 from rfl)
  have hQ' : ∀ k : Fin 2, st (4 * ((k : ℕ) : ℝ) - 2) (1 / 2)
      ((![1 / 4, 3 / 4] : Fin 2 → ℝ) k) = arcQ k :=
    fun k => Prod.ext (hQ k) (show (0 : ℝ) = 0 from rfl)
  have hI : ∀ k : Fin 2, ∀ t ∈ Ioo ((![-1 / 4, 1 / 4] : Fin 2 → ℝ) k)
      ((![1 / 4, 3 / 4] : Fin 2 → ℝ) k),
      (st (4 * ((k : ℕ) : ℝ) - 2) (1 / 2) t).1 ∈ interior sDisc :=
    Fin.forall_fin_two.2 ⟨fun _ ht => st_interior_left c0 ht.1 ht.2,
      fun _ ht => st_interior_right c1 ht.1 ht.2⟩
  have hU : twoStadiums.image ∩ sDisc = ⋃ k : Fin 2,
      (fun t => (st (4 * ((k : ℕ) : ℝ) - 2) (1 / 2) t).1) ''
        Icc ((![-1 / 4, 1 / 4] : Fin 2 → ℝ) k) ((![1 / 4, 3 / 4] : Fin 2 → ℝ) k) := by
    have key : ∀ x y : ℝ, x = -2 → y = 2 → twoStadiums.image ∩ sDisc =
        (fun t => (st x (1 / 2) t).1) '' Icc (-1 / 4) (1 / 4) ∪
          (fun t => (st y (1 / 2) t).1) '' Icc (1 / 4) (3 / 4) := by
      intro x y hx hy
      subst hx
      subst hy
      exact twoStadiums_disc_arcs
    rw [key _ _ c0 c1]
    ext p
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two]
    exact Iff.rfl
  exact ⟨by rw [twoStadiums_frontier, ncard_rimPts], fun k => k, ![-1 / 4, 1 / 4],
    ![1 / 4, 3 / 4], hU, fun k => ⟨isArcIn_sDisc (hlt k) (hlt' k) (hI k) (hP' k) (hQ' k)
      (arcP_frontier k) (arcQ_frontier k), hP' k, hQ' k⟩⟩

lemma oneStadium_arcs : oneStadium.HasTwoArcsIn sDisc arcP (arcQ ∘ Fin.rev) := by
  obtain ⟨a, b, ha, ha', hb, hb', ea, eb⟩ := exists_chord_times
  have hup := st_chord ha (ha'.trans hb) hb' ea eb
  have hlow := st_chord_lower hup
  have hlt : ∀ k : Fin 2, (![1 - b, a] : Fin 2 → ℝ) k < (![1 - a, b] : Fin 2 → ℝ) k :=
    Fin.forall_fin_two.2 ⟨show 1 - b < 1 - a by linarith, show a < b by linarith⟩
  have hlt' : ∀ k : Fin 2, (![1 - a, b] : Fin 2 → ℝ) k < (![1 - b, a] : Fin 2 → ℝ) k + 1 :=
    Fin.forall_fin_two.2 ⟨show 1 - a < 1 - b + 1 by linarith, show b < a + 1 by linarith⟩
  have pa : (st 0 (5 / 2) a).1 = (2, 1) :=
    (st_upper ha (by linarith) (by linarith) ea.le).trans (Prod.ext ea rfl)
  have pb : (st 0 (5 / 2) b).1 = (-2, 1) :=
    (st_upper (by linarith) hb' eb.ge (by linarith)).trans (Prod.ext eb rfl)
  have la : (st 0 (5 / 2) (1 - a)).1 = (2, -1) := st_one_sub_of pa
  have lb : (st 0 (5 / 2) (1 - b)).1 = (-2, -1) := st_one_sub_of pb
  have hP : ∀ k : Fin 2, (st 0 (5 / 2) ((![1 - b, a] : Fin 2 → ℝ) k)).1 = (arcP k).1 :=
    Fin.forall_fin_two.2 ⟨lb, pa⟩
  have hQ : ∀ k : Fin 2, (st 0 (5 / 2) ((![1 - a, b] : Fin 2 → ℝ) k)).1 =
      ((arcQ ∘ Fin.rev) k).1 :=
    Fin.forall_fin_two.2 ⟨la, pb⟩
  have hP' : ∀ k : Fin 2, st 0 (5 / 2) ((![1 - b, a] : Fin 2 → ℝ) k) = arcP k :=
    fun k => Prod.ext (hP k) (show (0 : ℝ) = 0 from rfl)
  have hQ' : ∀ k : Fin 2, st 0 (5 / 2) ((![1 - a, b] : Fin 2 → ℝ) k) = (arcQ ∘ Fin.rev) k :=
    fun k => Prod.ext (hQ k) (show (0 : ℝ) = 0 from rfl)
  have hi : ∀ t ∈ Ioo a b, (st 0 (5 / 2) t).1 ∈ interior sDisc :=
    fun t ht => st_interior_upper ha hb' ea eb ht.1 ht.2
  have hi' : ∀ t ∈ Ioo (1 - b) (1 - a), (st 0 (5 / 2) t).1 ∈ interior sDisc := fun t ht => by
    have h := hi (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e := st_one_sub (1 - t)
    rw [sub_sub_cancel] at e
    rw [mem_interior_sDisc] at h ⊢
    rw [e]
    simpa only [neg_sq] using h
  have hI : ∀ k : Fin 2, ∀ t ∈ Ioo ((![1 - b, a] : Fin 2 → ℝ) k) ((![1 - a, b] : Fin 2 → ℝ) k),
      (st 0 (5 / 2) t).1 ∈ interior sDisc :=
    Fin.forall_fin_two.2 ⟨hi', hi⟩
  have hU : oneStadium.image ∩ sDisc = ⋃ k : Fin 2, (fun t => (st 0 (5 / 2) t).1) ''
      Icc ((![1 - b, a] : Fin 2 → ℝ) k) ((![1 - a, b] : Fin 2 → ℝ) k) := by
    rw [oneStadium_disc_union, ← hlow, ← hup]
    ext p
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two]
    exact Iff.rfl
  exact ⟨by rw [oneStadium_frontier, ncard_rimPts], fun _ => (0 : Fin 1), ![1 - b, a],
    ![1 - a, b], hU, fun k => ⟨isArcIn_sDisc (hlt k) (hlt' k) (hI k) (hP' k) (hQ' k)
      (arcP_frontier k) (arcQ_frontier (Fin.rev k)), hP' k, hQ' k⟩⟩

/-- The saddle `D(∗00) → D0`: the two small stadiums fuse into the long one in `sDisc`. -/
theorem saddle_merge : PlaneDiagram.IsMorseMove 1 sDisc twoStadiums oneStadium := by
  refine ⟨isClosedDisc_sDisc, by rw [twoStadiums_crossings, empty_inter],
    by rw [oneStadium_crossings, empty_inter], ?_, ?_⟩
  · refine Eq.trans ?_ stadiums_off_disc
    exact Set.ext fun x => ⟨fun h => ⟨h.1, h.2.1⟩,
      fun h => ⟨h.1, h.2, two_sameDirectionAt_one x⟩⟩
  · exact ⟨arcP, arcQ, twoStadiums_arcs, oneStadium_arcs⟩

/-- The saddle `D0 → D1`: the long stadium splits into the two small ones in `sDisc`. -/
theorem saddle_split : PlaneDiagram.IsMorseMove 1 sDisc oneStadium twoStadiums := by
  refine ⟨isClosedDisc_sDisc, by rw [oneStadium_crossings, empty_inter],
    by rw [twoStadiums_crossings, empty_inter], ?_, ?_⟩
  · refine Eq.trans ?_ stadiums_off_disc.symm
    exact Set.ext fun x => ⟨fun h => ⟨h.1, h.2.1⟩,
      fun h => ⟨h.1, h.2, one_sameDirectionAt_two x⟩⟩
  · have e : (arcQ ∘ Fin.rev) ∘ Fin.rev = arcQ := funext fun k => congrArg arcQ (Fin.rev_rev k)
    exact ⟨arcP, arcQ ∘ Fin.rev, oneStadium_arcs,
      (congrArg (twoStadiums.HasTwoArcsIn sDisc arcP) e).mpr twoStadiums_arcs⟩

/-- `A = R[X]/(X²)`. -/
abbrev A : Type := DualNumber GroundRing

section Pair

variable {κ : Type} [Fintype κ] [DecidableEq κ] (k₁ k₂ : κ)

/-- `(a, b) ↦ a ⊗ 1 + b ⊗ X` on two circles `k₁, k₂`. -/
def pairMap : A × A →ₗ[GroundRing] ⨂[GroundRing] _ : κ, A :=
  (PiTensorProduct.tprod GroundRing (s := fun _ : κ => A)).toLinearMap (fun _ => 1) k₁ ∘ₗ
      LinearMap.fst GroundRing A A +
    (PiTensorProduct.tprod GroundRing (s := fun _ : κ => A)).toLinearMap
      (Pi.mulSingle k₂ (DualNumber.eps : A)) k₁ ∘ₗ LinearMap.snd GroundRing A A

/-- The coordinate `A → A`, `b ↦ ℓ(b) · 1` through a linear form `ℓ : A → R`. -/
def coordVia (ℓ : A →ₗ[GroundRing] GroundRing) (k : κ) : A →ₗ[GroundRing] A :=
  if k = k₁ then LinearMap.id else Algebra.linearMap GroundRing A ∘ₗ ℓ

/-- `⊗ w ↦ (fst(w k₂) · w k₁, snd(w k₂) · w k₁)`. -/
def pairInv : (⨂[GroundRing] _ : κ, A) →ₗ[GroundRing] A × A :=
  LinearMap.prod
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra GroundRing κ A).compLinearMap
      (coordVia k₁ (TrivSqZeroExt.fstHom GroundRing GroundRing GroundRing).toLinearMap)))
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra GroundRing κ A).compLinearMap
      (coordVia k₁ (TrivSqZeroExt.sndHom GroundRing GroundRing))))

variable {k₁ k₂}

lemma pairInv_tprod (h : k₁ ≠ k₂) (hu : ∀ k, k = k₁ ∨ k = k₂) (w : κ → A) :
    pairInv k₁ (PiTensorProduct.tprod GroundRing w) =
      ((w k₂).fst • w k₁, (w k₂).snd • w k₁) := by
  have hU : (Finset.univ : Finset κ) = {k₁, k₂} := by
    ext k; simpa using hu k
  refine Prod.ext ?_ ?_ <;>
  · show PiTensorProduct.lift _ (PiTensorProduct.tprod GroundRing w) = _
    rw [PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, hU,
      Finset.prod_pair h, coordVia, if_pos rfl, if_neg h.symm, LinearMap.id_apply,
      LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.smul_def]
    exact mul_comm _ _

/-- The two-circle pattern `k ↦ a` at `k₁`, `b` elsewhere. -/
def twoVal (k₁ : κ) (a b : A) : κ → A := fun k => if k = k₁ then a else b

lemma pairMap_apply (h : k₁ ≠ k₂) (hu : ∀ k, k = k₁ ∨ k = k₂) (x : A × A) :
    pairMap k₁ k₂ x = PiTensorProduct.tprod GroundRing (twoVal k₁ x.1 1) +
      PiTensorProduct.tprod GroundRing (twoVal k₁ x.2 DualNumber.eps) := by
  simp only [pairMap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, MultilinearMap.toLinearMap_apply]
  congr 2 <;> funext k <;> rcases hu k with rfl | rfl <;>
    simp [twoVal, Function.update_apply, h, h.symm]

lemma tprod_twoVal_smul (r : GroundRing) (a b : A) :
    PiTensorProduct.tprod GroundRing (twoVal k₁ (r • a) b) =
      r • PiTensorProduct.tprod GroundRing (twoVal k₁ a b) := by
  have e : ∀ c, twoVal k₁ c b = Function.update (twoVal k₁ a b) k₁ c := fun c => by
    funext k; by_cases hk : k = k₁ <;> simp [twoVal, hk]
  rw [e (r • a), MultilinearMap.map_update_smul, ← e a]

lemma tprod_twoVal_right (h : k₁ ≠ k₂) (hu : ∀ k, k = k₁ ∨ k = k₂) (a b : A) :
    PiTensorProduct.tprod GroundRing (twoVal k₁ a b) =
      b.fst • PiTensorProduct.tprod GroundRing (twoVal k₁ a 1) +
        b.snd • PiTensorProduct.tprod GroundRing (twoVal k₁ a DualNumber.eps) := by
  have e : ∀ c, twoVal k₁ a c = Function.update (twoVal k₁ a 1) k₂ c := fun c => by
    funext k; rcases hu k with rfl | rfl <;> simp [twoVal, h, h.symm]
  have hb : b = b.fst • (1 : A) + b.snd • DualNumber.eps := by
    ext <;> simp
  conv_lhs => rw [e, hb, MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
    MultilinearMap.map_update_smul, ← e, ← e]

lemma pairInv_pairMap (h : k₁ ≠ k₂) (hu : ∀ k, k = k₁ ∨ k = k₂) (x : A × A) :
    pairInv k₁ (pairMap k₁ k₂ x) = x := by
  rw [pairMap_apply h hu, map_add, pairInv_tprod h hu, pairInv_tprod h hu]
  simp [twoVal, h.symm]

lemma pairMap_pairInv (h : k₁ ≠ k₂) (hu : ∀ k, k = k₁ ∨ k = k₂)
    (t : ⨂[GroundRing] _ : κ, A) : pairMap k₁ k₂ (pairInv k₁ t) = t := by
  have : pairMap k₁ k₂ ∘ₗ pairInv k₁ = LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [pairInv_tprod h hu, pairMap_apply h hu, tprod_twoVal_smul, tprod_twoVal_smul,
      ← tprod_twoVal_right h hu]
    congr 1; funext k; rcases hu k with rfl | rfl <;> simp [twoVal, h.symm]
  exact congrArg (fun f => f t) this

/-- `A × A ≃ A^{⊗ {k₁, k₂}}`, `(a, b) ↦ a ⊗ 1 + b ⊗ X`. -/
def pairEquiv (h : k₁ ≠ k₂) (hu : ∀ k, k = k₁ ∨ k = k₂) :
    (A × A) ≃ₗ[GroundRing] ⨂[GroundRing] _ : κ, A :=
  LinearEquiv.ofLinearMap (pairMap k₁ k₂) (pairInv k₁)
    (LinearMap.ext (pairMap_pairInv h hu)) (LinearMap.ext (pairInv_pairMap h hu))

lemma pairEquiv_apply (h : k₁ ≠ k₂) (hu : ∀ k, k = k₁ ∨ k = k₂) (x : A × A) :
    pairEquiv h hu x = pairMap k₁ k₂ x := rfl

lemma pairEquiv_symm_apply (h : k₁ ≠ k₂) (hu : ∀ k, k = k₁ ∨ k = k₂) t :
    (pairEquiv h hu).symm t = pairInv k₁ t := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mulAlong_pair [Subsingleton ι] (h : k₁ ≠ k₂) (hu : ∀ k, k = k₁ ∨ k = k₂) (c₀ : ι)
    (f : κ → ι) (x : A × A) :
    PiTensorProduct.subsingletonEquiv (R := GroundRing) (s := fun _ => A) c₀
      (mulAlong GroundRing f (pairMap k₁ k₂ x)) = x.1 + DualNumber.eps * x.2 := by
  have key : ∀ v : κ → A, PiTensorProduct.subsingletonEquiv (R := GroundRing)
      (s := fun _ => A) c₀ (mulAlong GroundRing f (PiTensorProduct.tprod GroundRing v)) =
        ∏ k, v k := by
    intro v
    simp only [mulAlong, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod,
      PiTensorProduct.subsingletonEquiv_apply_tprod, Finset.prod_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Subsingleton.elim (f k) c₀, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  have hU : (Finset.univ : Finset κ) = {k₁, k₂} := by
    ext k; simpa using hu k
  rw [pairMap_apply h hu, map_add, map_add, key, key, hU, Finset.prod_pair h, Finset.prod_pair h]
  simp [twoVal, h.symm, mul_comm]

lemma splitAlong_pair [Subsingleton ι] (h : k₁ ≠ k₂) (hu : ∀ k, k = k₁ ∨ k = k₂) (c₀ : ι)
    (f : κ → ι) (σ : ι → κ) (hσ : ∀ i, σ i = k₁) (a : A) :
    pairInv k₁ (splitAlong f σ ((PiTensorProduct.subsingletonEquiv (R := GroundRing)
      (s := fun _ => A) c₀).symm a)) =
        (DualNumber.eps * a, a + algebraMap GroundRing A GroundRing.c * DualNumber.eps * a) := by
  have e : (PiTensorProduct.subsingletonEquiv (R := GroundRing) (s := fun _ => A) c₀).symm a =
      PiTensorProduct.tprod GroundRing (fun _ => a) := by
    rw [LinearEquiv.symm_apply_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]
  have hf : Finset.univ.filter (fun k => k₁ ≠ k) = {k₂} := by
    ext k; rcases hu k with rfl | rfl <;> simp [h]
  have hm : mulAlong GroundRing σ (PiTensorProduct.tprod GroundRing (fun _ : ι => a)) =
      PiTensorProduct.tprod GroundRing (Pi.mulSingle k₁ a) := by
    have h1 : Fintype.card ι = 1 := Fintype.card_eq_one_iff.2 ⟨c₀, fun i => Subsingleton.elim _ _⟩
    simp [mulAlong, hσ, h1]
  rw [e]
  simp only [splitAlong, LinearMap.coe_comp, Function.comp_apply, hm, hf, Finset.sum_singleton,
    hσ, deformedComul, comul, LinearMap.add_apply, LinearMap.smulRight_apply,
    AlgHom.toLinearMap_apply, map_add, map_smul, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  simp only [hf, Finset.sum_singleton, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.sndHom_apply,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, one_smul, zero_smul, add_zero, add_mul,
    smul_mul_assoc, PiTensorProduct.tprod_mul_tprod, map_add, map_smul]
  simp only [PiTensorProduct.mul_tprod_tprod, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, map_zero, add_zero, map_add, map_smul, pairInv_tprod h hu]
  refine Prod.ext ?_ ?_ <;>
    simp [Pi.mulSingle_apply, h, h.symm, Algebra.smul_def] <;> ring

end Pair

lemma phi_zero : phi 0 = 0 := by simp [phi]

/-- `(∓7/2, 0)`, the far ends of the stadiums, off the saddle disc. -/
def pM : ℝ × ℝ := (-7 / 2, 0)
def pP : ℝ × ℝ := (7 / 2, 0)

lemma pM_mem_St (a L : ℝ) (hL : 0 ≤ L) (h : a - 1 - L = -7 / 2) : pM ∈ St a L :=
  ⟨-1, 0, by norm_num, by rw [gx_of_le L (by norm_num), phi_zero, pM]; ext <;> simp; linarith⟩

lemma pP_mem_St (a L : ℝ) (hL : 0 ≤ L) (h : a + 1 + L = 7 / 2) : pP ∈ St a L :=
  ⟨1, 0, by norm_num, by rw [gx_of_ge L (by norm_num), phi_zero, pP]; ext <;> simp; linarith⟩

lemma pM_two : pM ∈ twoStadiums.image := by
  rw [twoStadiums_image]; exact Or.inl (pM_mem_St _ _ (by norm_num) (by norm_num))
lemma pP_two : pP ∈ twoStadiums.image := by
  rw [twoStadiums_image]; exact Or.inr (pP_mem_St _ _ (by norm_num) (by norm_num))
lemma pM_one : pM ∈ oneStadium.image := by
  rw [oneStadium_image]; exact pM_mem_St _ _ (by norm_num) (by norm_num)
lemma pP_one : pP ∈ oneStadium.image := by
  rw [oneStadium_image]; exact pP_mem_St _ _ (by norm_num) (by norm_num)

lemma isPreconnected_St (a L : ℝ) : _root_.IsPreconnected (St a L) := by
  rw [← range_st]
  exact isPreconnected_range (continuous_fst.comp (contDiff_st a L).continuous)

lemma isConnected_oneStadium : _root_.IsConnected oneStadium.image := by
  refine ⟨⟨pM, pM_one⟩, ?_⟩
  rw [oneStadium_image]; exact isPreconnected_St _ _

instance : PreconnectedSpace oneStadium.image :=
  isPreconnected_iff_preconnectedSpace.1 isConnected_oneStadium.isPreconnected

lemma preimage_isPreconnected {T W : Set (ℝ × ℝ)} (hW : _root_.IsPreconnected W) (h : W ⊆ T) :
    _root_.IsPreconnected (Subtype.val ⁻¹' W : Set T) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 h]
  exact hW

lemma continuous_sideNeg : Continuous fun p : twoStadiums.image => decide (p.1.1 < 0) := by
  refine IsLocallyConstant.continuous (IsLocallyConstant.iff_isOpen_fiber.2 fun c => ?_)
  cases c
  · have : (fun p : twoStadiums.image => decide (p.1.1 < 0)) ⁻¹' {false} =
        Subtype.val ⁻¹' {p : ℝ × ℝ | 0 < p.1} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt, mem_ofPred_eq]
      rcases twoStadiums_x p.2 with h | h
      · exact ⟨fun h' => absurd h.2 (not_lt.2 h'), fun h' => absurd h' (not_lt.2 h.2.le)⟩
      · exact ⟨fun _ => h.2, fun _ => h.2.le⟩
    rw [this]; exact isOpen_fst_pos.preimage continuous_subtype_val
  · have : (fun p : twoStadiums.image => decide (p.1.1 < 0)) ⁻¹' {true} =
        Subtype.val ⁻¹' {p : ℝ × ℝ | p.1 < 0} := by
      ext p; simp
    rw [this]; exact isOpen_fst_neg.preimage continuous_subtype_val

lemma twoComp_iff (p q : twoStadiums.image) :
    (p : ConnectedComponents twoStadiums.image) = q ↔ (p.1.1 < 0 ↔ q.1.1 < 0) := by
  constructor
  · intro h
    have := congrArg continuous_sideNeg.connectedComponentsLift h
    simp only [Continuous.connectedComponentsLift_apply_coe, decide_eq_decide] at this
    exact this
  · intro h
    rw [ConnectedComponents.coe_eq_coe']
    have hT : twoStadiums.image = St (-2) (1 / 2) ∪ St 2 (1 / 2) := twoStadiums_image
    rcases twoStadiums_x p.2 with hp | hp <;> rcases twoStadiums_x q.2 with hq | hq
    · exact (preimage_isPreconnected (isPreconnected_St _ _) (hT ▸ subset_union_left)
        ).subset_connectedComponent hq.1 hp.1
    · exact absurd (h.1 hp.2) (not_lt.2 hq.2.le)
    · exact absurd (h.2 hq.2) (not_lt.2 hp.2.le)
    · exact (preimage_isPreconnected (isPreconnected_St _ _) (hT ▸ subset_union_right)
        ).subset_connectedComponent hq.1 hp.1

/-- The left and right circles of `D(∗00)`. -/
def kM : ConnectedComponents twoStadiums.image := (⟨pM, pM_two⟩ : twoStadiums.image)
def kP : ConnectedComponents twoStadiums.image := (⟨pP, pP_two⟩ : twoStadiums.image)

lemma kM_ne_kP : kM ≠ kP := fun h => by
  have := (twoComp_iff _ _).1 h
  simp [pM, pP] at this; norm_num at this

lemma two_cases (c : ConnectedComponents twoStadiums.image) : c = kM ∨ c = kP := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  rcases twoStadiums_x p.2 with hp | hp
  · left; exact (twoComp_iff _ _).2 ⟨fun _ => by simp [pM]; norm_num, fun _ => hp.2⟩
  · right; exact (twoComp_iff _ _).2 ⟨fun h => absurd h (not_lt.2 hp.2.le),
      fun h => absurd h (by simp [pP]; norm_num)⟩

instance finiteTwo : Finite (ConnectedComponents twoStadiums.image) :=
  Finite.of_surjective (fun b : Bool => if b then kM else kP) fun c => by
    rcases two_cases c with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

noncomputable instance : Fintype (ConnectedComponents twoStadiums.image) := Fintype.ofFinite _

noncomputable instance : Fintype (ConnectedComponents oneStadium.image) :=
  haveI : Finite (ConnectedComponents oneStadium.image) := Finite.of_subsingleton
  Fintype.ofFinite _

lemma twoStadiums_crossingFinset : twoStadiums.crossingFinset = ∅ :=
  Set.Finite.toFinset_eq_empty.2 twoStadiums_crossings

lemma oneStadium_crossingFinset : oneStadium.crossingFinset = ∅ :=
  Set.Finite.toFinset_eq_empty.2 oneStadium_crossings

instance : IsEmpty twoStadiums.crossingFinset :=
  ⟨fun ⟨y, hy⟩ => by rw [twoStadiums_crossingFinset] at hy; exact Finset.notMem_empty _ hy⟩

instance : IsEmpty oneStadium.crossingFinset :=
  ⟨fun ⟨y, hy⟩ => by rw [oneStadium_crossingFinset] at hy; exact Finset.notMem_empty _ hy⟩

/-- The resolution cube of `D(∗00)`: no crossings, the one resolution the two stadiums. -/
abbrev twoResCube : twoStadiums.ResolutionCube where
  disc _ := ∅
  res _ := twoStadiums.image
  pairwiseDisjoint := by rw [twoStadiums_crossings]; exact Set.pairwiseDisjoint_empty
  isResolution J := ⟨fun y hy => by simp [PlaneDiagram.oneResolved] at hy, fun _ => ∅,
    by rw [twoStadiums_crossings]; exact Set.pairwiseDisjoint_empty, rfl,
    fun x hx => absurd hx (by rw [twoStadiums_crossings]; exact Set.notMem_empty x)⟩
  isSmoothingAt _ x := isEmptyElim x
  eq_off _ x := isEmptyElim x
  eq_image_off _ := rfl
  finite _ := inferInstanceAs (Finite (ConnectedComponents twoStadiums.image))

/-- The resolution cube of `D0`: no crossings, the one resolution the long stadium. -/
abbrev oneResCube : oneStadium.ResolutionCube where
  disc _ := ∅
  res _ := oneStadium.image
  pairwiseDisjoint := by rw [oneStadium_crossings]; exact Set.pairwiseDisjoint_empty
  isResolution J := ⟨fun y hy => by simp [PlaneDiagram.oneResolved] at hy, fun _ => ∅,
    by rw [oneStadium_crossings]; exact Set.pairwiseDisjoint_empty, rfl,
    fun x hx => absurd hx (by rw [oneStadium_crossings]; exact Set.notMem_empty x)⟩
  isSmoothingAt _ x := isEmptyElim x
  eq_off _ x := isEmptyElim x
  eq_image_off _ := rfl
  finite _ := Finite.of_subsingleton

instance (J : oneStadium.crossingFinset → Bool) :
    Subsingleton (ConnectedComponents (oneResCube.res J)) :=
  inferInstanceAs (Subsingleton (ConnectedComponents oneStadium.image))

/-- The one circle of `D0`. -/
def kO (J : oneStadium.crossingFinset → Bool) : ConnectedComponents (oneResCube.res J) :=
  ConnectedComponents.mk ⟨pM, pM_one⟩

lemma smul_mem_frob {r : GroundRing} {a : A} {i j k : ℤ} (hr : r ∈ GroundRing.grading i)
    (ha : a ∈ frobeniusGrading j) (h : k = i + j) : r • a ∈ frobeniusGrading k := by
  subst h
  have := smul_mem_shift (s := 0) hr (show a ∈ frobeniusGrading (j + 0) by rwa [add_zero])
  rwa [add_zero] at this

open Classical in
/-- `V_{D(∗00)}`: the one vertex is `A ⊗ A`, written `A × A` (`gradedAA 0`), the first factor
the left circle. -/
def twoCube : twoStadiums.CubeOfResolutions where
  resolutions := twoResCube
  toCommCube := (Functor.const _).obj (gradedAA 0)
  vertexEquiv _ := pairEquiv (κ := ConnectedComponents twoStadiums.image) kM_ne_kP two_cases
  mem_grading L w d hw := by
    have h1 : (L.card : ℤ) = 0 := by simp [card_eq_zero_of_isEmpty]
    have hs : ∑ k, d k + (L.card : ℤ) = d kM + d kP := by
      rw [h1, add_zero]
      exact Fintype.sum_eq_add kM kP kM_ne_kP fun x hx =>
        absurd (two_cases x) (by rintro (h | h) <;> simp_all)
    rw [hs]
    show pairInv kM (PiTensorProduct.tprod GroundRing
      (s := fun _ : ConnectedComponents twoStadiums.image => A) w) ∈ (gradedAA 0).grading _
    rw [pairInv_tprod kM_ne_kP two_cases]
    exact ⟨smul_mem_frob (hw kP).1 (hw kM) (by ring), smul_mem_frob (hw kP).2 (hw kM) (by ring)⟩
  isSaddle _ a := isEmptyElim a

/-- `A ≅ A^{⊗ circles}` at the one vertex of `D0`. -/
def oneVertexEquiv (L : Finset oneStadium.crossingFinset) :
    A ≃ₗ[GroundRing] ⨂[GroundRing] _ : ConnectedComponents
      (oneResCube.res fun x => decide (x ∈ L)), A :=
  (PiTensorProduct.subsingletonEquiv (R := GroundRing) (s := fun _ => A) (kO _)).symm

/-- `V_{D0}`: the one vertex is `A`. -/
def oneCube : oneStadium.CubeOfResolutions where
  resolutions := oneResCube
  toCommCube := (Functor.const _).obj frobeniusModule
  vertexEquiv L := oneVertexEquiv L
  mem_grading L w d hw := by
    have h1 : (L.card : ℤ) = 0 := by simp [card_eq_zero_of_isEmpty]
    have h2 : ∑ k, d k = d (kO fun x => decide (x ∈ L)) := Fintype.sum_subsingleton _ _
    rw [h1, h2, add_zero]
    show (oneVertexEquiv L).symm (⨂ₜ[GroundRing] k, w k) ∈ frobeniusGrading _
    rw [oneVertexEquiv, LinearEquiv.symm_symm, PiTensorProduct.subsingletonEquiv_apply_tprod]
    exact hw _
  isSaddle _ a := isEmptyElim a

section Free

variable {D₀ D₁ : PlaneDiagram} [IsEmpty D₀.crossingFinset] [IsEmpty D₁.crossingFinset]

/-- The map `C(D₀) → C(D₁)` of crossing-free diagrams with vertex components `g`. -/
def freeHom (Q₀ : D₀.CubeOfResolutions) (Q₁ : D₁.CubeOfResolutions)
    (g : ∀ L₀ L₁, Q₀.signedCube.obj L₀ ⟶ Q₁.signedCube.obj L₁) : Q₀.signedCubeComplex ⟶ Q₁.signedCubeComplex where
  f n := biproduct.matrix fun L₀ L₁ => g L₀.1 L₁.1
  comm' i j hij := by
    by_cases hi : i = 0
    · subst hi
      exact (QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth.isZero_complex_X
      Q₁ j (by simp at hij; omega)).eq_of_tgt _ _
    · exact (QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth.isZero_complex_X
      Q₀ i hi).eq_of_src _ _

lemma freeHom_isCubeComplexMap (Q₀ : D₀.CubeOfResolutions) (Q₁ : D₁.CubeOfResolutions) (r)
    (g : ∀ (L₀ : Finset D₀.crossingFinset) (L₁ : Finset D₁.crossingFinset), _)
    (hr : ∀ L₀ L₁, r L₀ L₁ (g L₀ L₁)) :
    PlaneDiagram.IsCubeComplexMap Q₀ Q₁ r (freeHom Q₀ Q₁ fun L₀ L₁ =>
      ModuleCat.ofHom ((Q₁.vertexEquiv L₁).symm.toLinearMap ∘ₗ g L₀ L₁ ∘ₗ
        (Q₀.vertexEquiv L₀).toLinearMap)) := by
  intro n L₀ L₁
  have hL : L₀.1.map (.subtype _) = L₁.1.map (.subtype _) := by
    rw [Finset.eq_empty_of_isEmpty L₀.1, Finset.eq_empty_of_isEmpty L₁.1]; rfl
  refine ⟨fun _ => ⟨g _ _, hr _ _, ?_⟩, fun h => absurd hL h⟩
  have e := biproduct.matrix_components
    (f := fun L : {L : Finset D₀.crossingFinset // (L.card : ℤ) = n} => Q₀.signedCube.obj L.1)
    (g := fun L : {L : Finset D₁.crossingFinset // (L.card : ℤ) = n} => Q₁.signedCube.obj L.1)
    (fun L₀ L₁ => ModuleCat.ofHom ((Q₁.vertexEquiv L₁.1).symm.toLinearMap ∘ₗ g L₀.1 L₁.1 ∘ₗ
        (Q₀.vertexEquiv L₀.1).toLinearMap)) L₀ L₁
  exact congrArg ModuleCat.Hom.hom e

lemma freeHom_mem (Q₀ : D₀.CubeOfResolutions) (Q₁ : D₁.CubeOfResolutions)
    (g : ∀ L₀ L₁, Q₀.signedCube.obj L₀ ⟶ Q₁.signedCube.obj L₁) (s : ℤ)
    (hg : ∀ L₀ L₁ j y, y ∈ (Q₀.toCommCube.obj L₀).grading j →
      (g L₀ L₁).hom y ∈ (Q₁.toCommCube.obj L₁).grading (j + s))
    (n j : ℤ) (x : Q₀.signedCubeComplex.X n) (hx : x ∈ Q₀.chainGrading n j) :
    ((freeHom Q₀ Q₁ g).f n).hom x ∈ Q₁.chainGrading n (j + s) := by
  refine Submodule.iSup_induction _
    (motive := fun z => ((freeHom Q₀ Q₁ g).f n).hom z ∈ Q₁.chainGrading n (j + s)) hx
    (fun L y hy => ?_) (by rw [map_zero]; exact zero_mem _)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  obtain ⟨r, hr, rfl⟩ := hy
  have e : biproduct.ι (fun L : {L : Finset D₀.crossingFinset // (L.card : ℤ) = n} =>
      Q₀.signedCube.obj L.1) L ≫ (freeHom Q₀ Q₁ g).f n =
        ∑ L₁, g L.1 L₁.1 ≫ biproduct.ι
          (fun L : {L : Finset D₁.crossingFinset // (L.card : ℤ) = n} =>
            Q₁.signedCube.obj L.1) L₁ := by
    show _ ≫ biproduct.matrix _ = _
    rw [biproduct.ι_matrix, biproduct.lift_eq]
  let r' : Q₀.signedCube.obj L.1 := r
  have hy : ((freeHom Q₀ Q₁ g).f n).hom ((biproduct.ι (fun L : {L : Finset D₀.crossingFinset //
      (L.card : ℤ) = n} => Q₀.signedCube.obj L.1) L).hom r') = ∑ L₁, (biproduct.ι
      (fun L : {L : Finset D₁.crossingFinset // (L.card : ℤ) = n} =>
        Q₁.signedCube.obj L.1) L₁).hom ((g L.1 L₁.1).hom r') := by
    change (biproduct.ι (fun L : {L : Finset D₀.crossingFinset // (L.card : ℤ) = n} =>
      Q₀.signedCube.obj L.1) L ≫ (freeHom Q₀ Q₁ g).f n).hom r' = _
    rw [e]
    erw [ModuleCat.hom_sum, LinearMap.sum_apply]
    rfl
  show ((freeHom Q₀ Q₁ g).f n).hom ((biproduct.ι (fun L : {L : Finset D₀.crossingFinset //
    (L.card : ℤ) = n} => Q₀.signedCube.obj L.1) L).hom r') ∈ _
  rw [hy]
  exact sum_mem fun L₁ _ => Submodule.mem_iSup_of_mem L₁ (Submodule.mem_map_of_mem
    (hg L.1 L₁.1 j r hr))

end Free

/-- Both circles of `D(∗00)` go to the one circle of `D0`. -/
def fM (J₀ : twoStadiums.crossingFinset → Bool) (J₁ : oneStadium.crossingFinset → Bool) :
    ConnectedComponents (twoResCube.res J₀) → ConnectedComponents (oneResCube.res J₁) :=
  fun _ => kO J₁

/-- The one circle of `D0` to the left circle of `D1`. -/
def σM (J₀ : oneStadium.crossingFinset → Bool) (J₁ : twoStadiums.crossingFinset → Bool) :
    ConnectedComponents (oneResCube.res J₀) → ConnectedComponents (twoResCube.res J₁) :=
  fun _ => kM

lemma pM_notMem : pM ∉ interior sDisc := by
  rw [mem_interior_sDisc, pM]; norm_num

lemma pP_notMem : pP ∉ interior sDisc := by
  rw [mem_interior_sDisc, pP]; norm_num

lemma meetOff_two_one (J₀ J₁) (c : ConnectedComponents (twoResCube.res J₀)) :
    ComponentsMeetOff sDisc c (fM J₀ J₁ c) := by
  rcases two_cases c with rfl | rfl
  · exact ⟨pM, pM_two, pM_one, pM_notMem, rfl, rfl⟩
  · exact ⟨pP, pP_two, pP_one, pP_notMem, rfl, Subsingleton.elim _ _⟩

lemma meetOff_one_two (J₀ J₁) (c : ConnectedComponents (twoResCube.res J₁)) :
    ComponentsMeetOff sDisc (fM J₁ J₀ c) c := by
  rcases two_cases c with rfl | rfl
  · exact ⟨pM, pM_one, pM_two, pM_notMem, rfl, rfl⟩
  · exact ⟨pP, pP_one, pP_two, pP_notMem, Subsingleton.elim _ _, rfl⟩

instance (J : oneStadium.crossingFinset → Bool) :
    Subsingleton (ConnectedComponents (oneCube.resolutions.res J)) :=
  inferInstanceAs (Subsingleton (ConnectedComponents oneStadium.image))

lemma card_two (J) : Fintype.card (ConnectedComponents (twoCube.resolutions.res J)) = 2 := by
  rw [Fintype.card_eq_nat_card]
  exact Nat.card_eq_two_iff.2 ⟨kM, kP, kM_ne_kP, Set.eq_univ_of_forall two_cases⟩

lemma card_one (J) : Fintype.card (ConnectedComponents (oneCube.resolutions.res J)) = 1 := by
  rw [Fintype.card_eq_nat_card]
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨kO J⟩⟩

open Classical in
/-- The merge `m` at the one vertex. -/
def mergeG (L₀ : Finset twoStadiums.crossingFinset) (L₁ : Finset oneStadium.crossingFinset) :=
  mulAlong GroundRing (fM (fun x => decide (x ∈ L₀)) (fun x => decide (x ∈ L₁)))

open Classical in
/-- The deformed split `Δ` at the one vertex. -/
def splitG (L₀ : Finset oneStadium.crossingFinset) (L₁ : Finset twoStadiums.crossingFinset) :=
  splitAlong (fM (fun x => decide (x ∈ L₁)) (fun x => decide (x ∈ L₀)))
    (σM (fun x => decide (x ∈ L₀)) (fun x => decide (x ∈ L₁)))

/-- `u = l′ : C(D(∗00)) → C(D0)`, the merge of the small circle into `D0`. -/
def uMap : twoCube.signedCubeComplex ⟶ oneCube.signedCubeComplex :=
  freeHom twoCube oneCube fun L₀ L₁ => ModuleCat.ofHom ((oneCube.vertexEquiv L₁).symm.toLinearMap
    ∘ₗ mergeG L₀ L₁ ∘ₗ (twoCube.vertexEquiv L₀).toLinearMap)

/-- `w : C(D0) → C(D1)`, the split of `D0` into two circles. -/
def wMap : oneCube.signedCubeComplex ⟶ twoCube.signedCubeComplex :=
  freeHom oneCube twoCube fun L₀ L₁ => ModuleCat.ofHom ((twoCube.vertexEquiv L₁).symm.toLinearMap
    ∘ₗ splitG L₀ L₁ ∘ₗ (oneCube.vertexEquiv L₀).toLinearMap)

lemma mergeG_apply (L₀ L₁) (y : A × A) :
    (oneCube.vertexEquiv L₁).symm (mergeG L₀ L₁ (twoCube.vertexEquiv L₀ y)) =
      y.1 + DualNumber.eps * y.2 := by
  letI : ∀ J, DecidableEq (ConnectedComponents (oneResCube.res J)) :=
    fun _ a b => Classical.propDecidable (a = b)
  letI : DecidableEq (ConnectedComponents twoStadiums.image) :=
    fun a b => Classical.propDecidable (a = b)
  exact mulAlong_pair kM_ne_kP two_cases (kO (fun x => decide (x ∈ L₁)))
    (fM (fun x => decide (x ∈ L₀)) (fun x => decide (x ∈ L₁))) y

lemma splitG_apply (L₀ L₁) (a : A) :
    (twoCube.vertexEquiv L₁).symm (splitG L₀ L₁ (oneCube.vertexEquiv L₀ a)) =
      splitHom.toLinearMap a := by
  letI : ∀ J, DecidableEq (ConnectedComponents (oneResCube.res J)) :=
    fun _ a b => Classical.propDecidable (a = b)
  letI : DecidableEq (ConnectedComponents twoStadiums.image) :=
    fun a b => Classical.propDecidable (a = b)
  exact splitAlong_pair kM_ne_kP two_cases (kO (fun x => decide (x ∈ L₀)))
    (fM (fun x => decide (x ∈ L₁)) (fun x => decide (x ∈ L₀)))
    (σM (fun x => decide (x ∈ L₀)) (fun x => decide (x ∈ L₁))) (fun _ => rfl) a

lemma uMap_mem (n j : ℤ) (x : twoCube.signedCubeComplex.X n) (hx : x ∈ twoCube.chainGrading n j) :
    (uMap.f n).hom x ∈ oneCube.chainGrading n (j - 1) := by
  rw [sub_eq_add_neg]
  refine freeHom_mem twoCube oneCube _ (-1) (fun L₀ L₁ j y hy => ?_) n j x hx
  show (oneCube.vertexEquiv L₁).symm (mergeG L₀ L₁ (twoCube.vertexEquiv L₀ y)) ∈
    frobeniusGrading (j + -1)
  have m := mergeHom.map_mem hy
  rw [zero_add] at m
  exact (congrArg (· ∈ frobeniusGrading (j + -1)) (mergeG_apply L₀ L₁ y)).mpr m

lemma wMap_mem (n j : ℤ) (x : oneCube.signedCubeComplex.X n) (hx : x ∈ oneCube.chainGrading n j) :
    (wMap.f n).hom x ∈ twoCube.chainGrading n (j - 1) := by
  rw [sub_eq_add_neg]
  refine freeHom_mem oneCube twoCube _ (-1) (fun L₀ L₁ j y hy => ?_) n j x hx
  show (twoCube.vertexEquiv L₁).symm (splitG L₀ L₁ (oneCube.vertexEquiv L₀ y)) ∈
    (gradedAA 0).grading (j + -1)
  obtain ⟨h1, h2⟩ := splitHom.map_mem (show y ∈ frobeniusGrading (j + 0) by rwa [add_zero])
  refine (congrArg (· ∈ (gradedAA 0).grading (j + -1)) (splitG_apply L₀ L₁ y)).mpr
    ⟨?_, ?_⟩
  · convert h1 using 2; ring
  · convert h2 using 2; ring

/-- `a ⊗ b ↦ (fst b · a, snd b · a)`, inverse `(p, q) ↦ p ⊗ 1 + q ⊗ X`. -/
def tensorAA : (A ⊗[GroundRing] A) ≃ₗ[GroundRing] A × A :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ GroundRing (fun a b : A => (b.fst • a, b.snd • a))
      (fun _ _ _ => Prod.ext (smul_add _ _ _) (smul_add _ _ _))
      (fun _ _ _ => Prod.ext (smul_comm _ _ _) (smul_comm _ _ _))
      (fun _ _ _ => Prod.ext (add_smul _ _ _) (add_smul _ _ _))
      (fun _ _ _ => Prod.ext (mul_smul _ _ _) (mul_smul _ _ _))))
    ((TensorProduct.mk GroundRing A A).flip 1 ∘ₗ LinearMap.fst GroundRing A A +
      (TensorProduct.mk GroundRing A A).flip DualNumber.eps ∘ₗ LinearMap.snd GroundRing A A)
    (LinearMap.ext fun x => by ext <;> simp)
    (TensorProduct.ext' fun a b => by
      have hb : b = b.fst • (1 : A) + b.snd • DualNumber.eps := by ext <;> simp
      simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, LinearMap.id_apply]
      rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add, ← hb])

lemma tensorAA_tmul (a b : A) : tensorAA (a ⊗ₜ b) = (b.fst • a, b.snd • a) := rfl

lemma tensorAA_symm (x : A × A) :
    tensorAA.symm x = x.1 ⊗ₜ 1 + x.2 ⊗ₜ DualNumber.eps := rfl

/-- The functor `- ⊗ A`. -/
abbrev tA : ModuleCat.{0} GroundRing ⥤ ModuleCat.{0} GroundRing :=
  MonoidalCategory.tensorRight (ModuleCat.of GroundRing (DualNumber GroundRing))

/-- The vertices of both cubes in degree `n` (none for `n ≠ 0`, `∅` for `n = 0`). -/
def vertEquiv (n : ℤ) : {L : Finset oneStadium.crossingFinset // (L.card : ℤ) = n} ≃
    {L : Finset twoStadiums.crossingFinset // (L.card : ℤ) = n} :=
  (Equiv.finsetCongr (Equiv.equivOfIsEmpty _ _)).subtypeEquiv fun L => by simp

/-- `V_{D(∗00)}(L) = A × A ≅ A ⊗ A = V_{D0}(L) ⊗ A`. -/
def wIso (n : ℤ) (L : {L : Finset oneStadium.crossingFinset // (L.card : ℤ) = n}) :
    twoCube.signedCube.obj (vertEquiv n L).1 ≅ tA.obj (oneCube.signedCube.obj L.1) :=
  tensorAA.symm.toModuleIso

/-- `⨁ (C(D0) ⊗ A) ≅ C(D(∗00))` in degree `n`, vertexwise `tensorAA`. -/
def whiskerX (n : ℤ) :=
  biproduct.whiskerEquiv (f := fun L : {L : Finset oneStadium.crossingFinset //
      (L.card : ℤ) = n} => tA.obj (oneCube.signedCube.obj L.1))
    (g := fun L : {L : Finset twoStadiums.crossingFinset // (L.card : ℤ) = n} =>
      twoCube.signedCube.obj L.1) (vertEquiv n) (wIso n)

/-- `C^n(D(∗00)) ≅ C^n(D0) ⊗ A`, vertexwise `tensorAA`. -/
def tensorIsoX (n : ℤ) : twoCube.signedCubeComplex.X n ≅ tA.obj (oneCube.signedCubeComplex.X n) where
  hom := (whiskerX n).inv ≫ (tA.mapBiproduct _).inv
  inv := (tA.mapBiproduct _).hom ≫ (whiskerX n).hom
  hom_inv_id := ((whiskerX n).symm ≪≫ (tA.mapBiproduct _).symm).hom_inv_id
  inv_hom_id := ((whiskerX n).symm ≪≫ (tA.mapBiproduct _).symm).inv_hom_id

lemma tensorIsoX_hom (n : ℤ) :
    (tensorIsoX n).hom = (whiskerX n).inv ≫ (tA.mapBiproduct _).inv := rfl

lemma tensorIsoX_inv (n : ℤ) :
    (tensorIsoX n).inv = (tA.mapBiproduct _).hom ≫ (whiskerX n).hom := rfl

lemma isZero_tA (n : ℤ) (hn : n ≠ 0) : IsZero (tA.obj (oneCube.signedCubeComplex.X n)) :=
  tA.map_isZero (QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth.isZero_complex_X
      oneCube n hn)

/-- `C(D(∗00)) ≅ C(D0) ⊗ A`. -/
def tensorIso : twoCube.signedCubeComplex ≅ (tA.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    oneCube.signedCubeComplex :=
  HomologicalComplex.Hom.isoOfComponents tensorIsoX fun i j hij => by
    by_cases hi : i = 0
    · subst hi
      exact (isZero_tA j (by simp at hij; omega)).eq_of_tgt _ _
    · exact (QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth.isZero_complex_X
      twoCube i hi).eq_of_src _ _

lemma tensorIsoX_hom_ι (n : ℤ) (k : {L : Finset oneStadium.crossingFinset // (L.card : ℤ) = n})
    (z : A × A) :
    (tensorIsoX n).hom.hom ((biproduct.ι (fun L : {L : Finset twoStadiums.crossingFinset //
      (L.card : ℤ) = n} => twoCube.signedCube.obj L.1) (vertEquiv n k)).hom z) =
      (tA.map (biproduct.ι (fun L : {L : Finset oneStadium.crossingFinset //
        (L.card : ℤ) = n} => oneCube.signedCube.obj L.1) k)).hom (tensorAA.symm z) := by
  have e1 : biproduct.ι (fun L : {L : Finset twoStadiums.crossingFinset // (L.card : ℤ) = n} =>
      twoCube.signedCube.obj L.1) (vertEquiv n k) ≫ (whiskerX n).inv ≫ (tA.mapBiproduct _).inv =
        (wIso n k).hom ≫ tA.map (biproduct.ι (fun L : {L : Finset oneStadium.crossingFinset //
          (L.card : ℤ) = n} => oneCube.signedCube.obj L.1) k) := by
    rw [whiskerX, biproduct.whiskerEquiv_inv_eq_lift, Functor.mapBiproduct_inv, biproduct.lift_desc,
      Preadditive.comp_sum, Fintype.sum_subsingleton _ k, Category.assoc,
      biproduct.ι_π_self_assoc]
  exact congrArg (fun f => f.hom z) e1

lemma tensorIsoX_inv_map (n : ℤ) (k : {L : Finset oneStadium.crossingFinset // (L.card : ℤ) = n})
    (w : A ⊗[GroundRing] A) :
    (tensorIsoX n).inv.hom ((tA.map (biproduct.ι (fun L : {L : Finset oneStadium.crossingFinset //
        (L.card : ℤ) = n} => oneCube.signedCube.obj L.1) k)).hom w) =
      (biproduct.ι (fun L : {L : Finset twoStadiums.crossingFinset //
        (L.card : ℤ) = n} => twoCube.signedCube.obj L.1) (vertEquiv n k)).hom (tensorAA w) := by
  have h1 : tA.map (biproduct.ι (fun L : {L : Finset oneStadium.crossingFinset //
      (L.card : ℤ) = n} => oneCube.signedCube.obj L.1) k) =
        biproduct.ι (fun L : {L : Finset oneStadium.crossingFinset // (L.card : ℤ) = n} =>
          tA.obj (oneCube.signedCube.obj L.1)) k ≫ (tA.mapBiproduct (fun L : {L : Finset
            oneStadium.crossingFinset // (L.card : ℤ) = n} => oneCube.signedCube.obj L.1)).inv := by
    rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
  have e2 : tA.map (biproduct.ι (fun L : {L : Finset oneStadium.crossingFinset //
      (L.card : ℤ) = n} => oneCube.signedCube.obj L.1) k) ≫ (tA.mapBiproduct _).hom ≫
        (whiskerX n).hom = (wIso n k).inv ≫ biproduct.ι (fun L : {L : Finset
          twoStadiums.crossingFinset // (L.card : ℤ) = n} => twoCube.signedCube.obj L.1)
          (vertEquiv n k) := by
    rw [h1, Category.assoc, Iso.inv_hom_id_assoc, whiskerX, biproduct.whiskerEquiv_hom,
      biproduct.ι_desc]
  exact congrArg (fun f => f.hom w) e2

lemma one_mem_frob : (1 : A) ∈ frobeniusGrading 1 :=
  ⟨by simpa using (SetLike.GradedOne.one_mem : (1 : GroundRing) ∈ GroundRing.grading 0),
    by simp⟩

lemma eps_mem_frob : (DualNumber.eps : A) ∈ frobeniusGrading (-1) :=
  ⟨by simp,
    by simpa using (SetLike.GradedOne.one_mem : (1 : GroundRing) ∈ GroundRing.grading 0)⟩

lemma tensorIso_inv_mem (n j₁ j₂ : ℤ) (t : oneCube.signedCubeComplex.X n) (x : DualNumber GroundRing)
    (ht : t ∈ oneCube.chainGrading n j₁) (hx : x ∈ frobeniusGrading j₂) :
    (tensorIso.inv.f n).hom (t ⊗ₜ[GroundRing] x) ∈ twoCube.chainGrading n (j₁ + j₂) := by
  show (tensorIsoX n).inv.hom (t ⊗ₜ[GroundRing] x) ∈ _
  refine Submodule.iSup_induction _
    (motive := fun t => (tensorIsoX n).inv.hom (t ⊗ₜ[GroundRing] x) ∈
      twoCube.chainGrading n (j₁ + j₂)) ht (fun k y hy => ?_)
    (by rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _)
    (fun a b ha hb => by rw [TensorProduct.add_tmul, map_add]; exact add_mem ha hb)
  obtain ⟨y, hy, rfl⟩ := hy
  have e := tensorIsoX_inv_map n k (y ⊗ₜ[GroundRing] x)
  refine (congrArg (· ∈ twoCube.chainGrading n (j₁ + j₂)) e).mpr
    (Submodule.mem_iSup_of_mem (vertEquiv n k) (Submodule.mem_map_of_mem ?_))
  exact ⟨smul_mem_frob hx.1 hy (by ring), smul_mem_frob hx.2 hy (by ring)⟩

lemma tensorIso_hom_mem (n j : ℤ) (y : twoCube.signedCubeComplex.X n)
    (hy : y ∈ twoCube.chainGrading n j) : (tensorIso.hom.f n).hom y ∈
      Submodule.span ℤ {z | ∃ (j₁ j₂ : ℤ) (t : oneCube.signedCubeComplex.X n) (x : DualNumber GroundRing),
        j₁ + j₂ = j ∧ t ∈ oneCube.chainGrading n j₁ ∧ x ∈ frobeniusGrading j₂ ∧
          z = t ⊗ₜ[GroundRing] x} := by
  show (tensorIsoX n).hom.hom y ∈ _
  refine Submodule.iSup_induction _ (motive := fun y => (tensorIsoX n).hom.hom y ∈ _) hy
    (fun L z hz => ?_) (by rw [map_zero]; exact zero_mem _)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
  obtain ⟨z, hz, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := (vertEquiv n).surjective L
  have e := tensorIsoX_hom_ι n k z
  refine (congrArg (· ∈ Submodule.span ℤ _) e).mpr ?_
  have e' := map_add (tA.map (biproduct.ι (fun L : {L : Finset oneStadium.crossingFinset //
    (L.card : ℤ) = n} => oneCube.signedCube.obj L.1) k)).hom
    ((z : A × A).1 ⊗ₜ[GroundRing] (1 : A)) ((z : A × A).2 ⊗ₜ[GroundRing] DualNumber.eps)
  refine (congrArg (· ∈ Submodule.span ℤ _) e').mpr ?_
  obtain ⟨h1, h2⟩ := hz
  refine add_mem (Submodule.subset_span ⟨j - 1, 1, _, 1, by ring,
    Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem (show z.1 ∈ frobeniusGrading (j - 1)
      by rw [show j - 1 = j + (0 - 1) by ring]; exact h1)), one_mem_frob, rfl⟩)
    (Submodule.subset_span ⟨j + 1, -1, _, DualNumber.eps, by ring,
    Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem (show z.2 ∈ frobeniusGrading (j + 1)
      by rw [show j + 1 = j + (0 + 1) by ring]; exact h2)), eps_mem_frob, rfl⟩)

/-- The closed unit disc about `(10, 0)`, disjoint from `D0`. -/
def fDisc : Set (ℝ × ℝ) := {q | (q.1 - 10) ^ 2 + q.2 ^ 2 ≤ 1}

lemma isClosedDisc_fDisc : CurveDiagram.IsClosedDisc (ℝ × ℝ) fDisc := by
  let E : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.trans
    (Homeomorph.addRight ((10 : ℝ), (0 : ℝ)))
  refine ⟨fun z => E z, E.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  have key : ∀ z : ℂ, ((E z).1 - 10) ^ 2 + (E z).2 ^ 2 = ‖z‖ ^ 2 := fun z => by
    simp only [E, Homeomorph.trans_apply, Homeomorph.coe_addRight,
      ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply, Prod.fst_add,
      Prod.snd_add, Complex.sq_norm, Complex.normSq_apply, add_zero, add_sub_cancel_right]
    ring
  ext p
  simp only [mem_range, Subtype.exists, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    show ((E z).1 - 10) ^ 2 + (E z).2 ^ 2 ≤ 1
    rw [key]; nlinarith [norm_nonneg z]
  · intro hp
    refine ⟨E.symm p, ?_, E.apply_symm_apply p⟩
    have := key (E.symm p); rw [E.apply_symm_apply] at this
    have hp' : (p.1 - 10) ^ 2 + p.2 ^ 2 ≤ 1 := hp
    nlinarith [norm_nonneg (E.symm p)]

lemma notMem_fDisc {p : ℝ × ℝ} (hp : p ∈ oneStadium.image) : p ∉ fDisc := by
  rw [oneStadium_image] at hp
  obtain ⟨u, v, huv, rfl⟩ := hp
  have := abs_le.1 (abs_gx_le (L := 5 / 2) (by norm_num) (abs_le_one_of huv))
  intro h
  have h' : (0 + gx (5 / 2) u - 10) ^ 2 + phi v ^ 2 ≤ 1 := h
  nlinarith [sq_nonneg (phi v)]

lemma isClosed_fDisc : IsClosed fDisc := isClosed_le (by fun_prop) continuous_const

lemma capping : PlaneDiagram.IsCappingPair fDisc oneStadium oneStadium := by
  have h0 : oneStadium.image ∩ frontier fDisc = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx => notMem_fDisc hx.1
      (frontier_subset_closure.trans isClosed_fDisc.closure_subset hx.2)
  refine ⟨isClosedDisc_fDisc, by rw [oneStadium_crossings, empty_inter],
    by rw [oneStadium_crossings, empty_inter], rfl, fun P hP => ?_⟩
  rcases hP with rfl | rfl
  all_goals exact ⟨h0 ▸ finite_empty, fun x hx => absurd (h0 ▸ hx) (notMem_empty x)⟩

lemma isotopy_reindex : PlaneDiagram.IsCubeComplexMap oneCube oneCube (fun L₀ L₁ g =>
      ∃ e : ConnectedComponents (oneCube.resolutions.res fun x => decide (x ∈ L₀)) ≃
          ConnectedComponents (oneCube.resolutions.res fun x => decide (x ∈ L₁)),
        (∀ c, ComponentsMeetOff fDisc c (e c)) ∧
          g = (PiTensorProduct.reindex GroundRing (fun _ => DualNumber GroundRing) e).toLinearMap)
      (𝟙 oneCube.signedCubeComplex) := by
  intro n L₀ L₁
  obtain rfl : L₀ = L₁ := Subsingleton.elim _ _
  refine ⟨fun _ => ⟨_, ⟨Equiv.refl _, fun c => ?_, rfl⟩, ?_⟩, fun h => absurd rfl h⟩
  · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨p.1, p.2, p.2, fun h => notMem_fDisc p.2 (interior_subset h), rfl, rfl⟩
  · have e : biproduct.ι (fun L : {L : Finset oneStadium.crossingFinset // (L.card : ℤ) = n} =>
        oneCube.signedCube.obj L.1) L₀ ≫ biproduct.π _ L₀ = 𝟙 _ := biproduct.ι_π_self _ _
    rw [PiTensorProduct.reindex_refl, HomologicalComplex.id_f]
    erw [Category.id_comp, e]
    ext x
    simp
    rfl

open Classical in
/-- The circles of `D(∗00)` against `Option` (the circle of `D0`): the left circle `kM` to the
circle of `D0`, the right circle `kP` (the factor `A` of `C(D0) ⊗ A`) to `none`. -/
def circleEquiv (J₀ : twoStadiums.crossingFinset → Bool) (J₁ : oneStadium.crossingFinset → Bool) :
    ConnectedComponents (twoResCube.res J₀) ≃ Option (ConnectedComponents (oneResCube.res J₁)) where
  toFun c := if c = kM then some (kO J₁) else none
  invFun o := o.elim kP fun _ => kM
  left_inv c := by
    rcases two_cases c with rfl | rfl
    · simp
    · simp [kM_ne_kP.symm]
  right_inv o := by
    rcases o with _ | o
    · simp [kM_ne_kP.symm]
    · simp only [Option.elim_some, if_pos rfl]
      exact congrArg some (Subsingleton.elim _ _)

open Classical in
lemma tprod_circleEquiv (J₀ J₁) (w : ConnectedComponents (oneResCube.res J₁) → A) (x : A) :
    PiTensorProduct.tprod GroundRing (fun c => (circleEquiv J₀ J₁ c).elim x w) =
      PiTensorProduct.tprod GroundRing (s := fun _ : ConnectedComponents twoStadiums.image => A)
        (twoVal kM (w (kO J₁)) x) := by
  congr 1
  funext c
  rcases two_cases c with rfl | rfl
  · simp [circleEquiv, twoVal]
  · simp [circleEquiv, twoVal, kM_ne_kP.symm]

lemma tensorIso_inv_vertex (n : ℤ)
    (L₀ : {L : Finset oneStadium.crossingFinset // (L.card : ℤ) = n}) (y x : A) :
    (tensorIso.inv.f n ≫ biproduct.π (fun L : {L : Finset twoStadiums.crossingFinset //
        (L.card : ℤ) = n} => twoCube.signedCube.obj L.1) (vertEquiv n L₀)).hom
      ((biproduct.ι (fun L : {L : Finset oneStadium.crossingFinset // (L.card : ℤ) = n} =>
        oneCube.signedCube.obj L.1) L₀).hom y ⊗ₜ[GroundRing] x) = tensorAA (y ⊗ₜ x) := by
  have h1 := congrArg (biproduct.π (fun L : {L : Finset twoStadiums.crossingFinset //
    (L.card : ℤ) = n} => twoCube.signedCube.obj L.1) (vertEquiv n L₀)).hom
      (tensorIsoX_inv_map n L₀ (y ⊗ₜ[GroundRing] x))
  have h2 : ∀ z, (biproduct.π (fun L : {L : Finset twoStadiums.crossingFinset //
      (L.card : ℤ) = n} => twoCube.signedCube.obj L.1) (vertEquiv n L₀)).hom
        ((biproduct.ι (fun L : {L : Finset twoStadiums.crossingFinset //
          (L.card : ℤ) = n} => twoCube.signedCube.obj L.1) (vertEquiv n L₀)).hom z) = z :=
    fun z => by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_self]
      rfl
  exact h1.trans (h2 _)

end

end QT.Witnesses.Topology.Knot.Khovanov.Invariance.Twist
