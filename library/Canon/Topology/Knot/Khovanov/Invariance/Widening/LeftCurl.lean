import Canon.Topology.Knot.Khovanov.Invariance
import Mathlib.Tactic.LinearCombination

noncomputable section

open CategoryTheory Khovanov

namespace Khovanov.InvarianceWidening.LeftCurl

abbrev Alg : Type := DualNumber GroundRing

theorem c_mem_grading : GroundRing.c ∈ GroundRing.grading 2 :=
  (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
    (MvPolynomial.isWeightedHomogeneous_X _ _ _)

theorem isInternal_shift (s : ℤ) :
    DirectSum.IsInternal fun j : ℤ => frobeniusGrading (j + s) := by
  have h : DirectSum.IsInternal frobeniusGrading := frobeniusModule.isInternal
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨h.1.comp (add_left_injective s), ?_⟩
  rw [← h.2]
  exact (Equiv.addRight s).iSup_comp (g := frobeniusGrading)

theorem smul_mem_shift {s i j : ℤ} {r : GroundRing} {a : Alg} (hr : r ∈ GroundRing.grading i)
    (ha : a ∈ frobeniusGrading (j + s)) : r • a ∈ frobeniusGrading (i + j + s) := by
  have := frobeniusModule.gradedSMul.smul_mem hr ha
  rw [vadd_eq_add, ← add_assoc] at this
  exact this

abbrev gradedA (s : ℤ) : GradedModule.{0} where
  carrier := Alg
  grading j := frobeniusGrading (j + s)
  isInternal := isInternal_shift s
  gradedSMul := ⟨fun _ _ _ _ hr ha => by rw [vadd_eq_add]; exact smul_mem_shift hr ha⟩

theorem isInternal_prod (s : ℤ) : DirectSum.IsInternal fun j : ℤ =>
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

abbrev gradedAA (s : ℤ) : GradedModule.{0} where
  carrier := Alg × Alg
  grading j := (frobeniusGrading (j + (s - 1))).prod (frobeniusGrading (j + (s + 1)))
  isInternal := isInternal_prod s
  gradedSMul := ⟨fun i j r x hr hx => by
    rw [vadd_eq_add]
    refine ⟨?_, ?_⟩
    · have := smul_mem_shift (s := s - 1) hr hx.1; exact this
    · have := smul_mem_shift (s := s + 1) hr hx.2; exact this⟩

theorem eps_mul_mem {k l : ℤ} {a : Alg} (ha : a ∈ frobeniusGrading k) (h : k = l + 2) :
    DualNumber.eps * a ∈ frobeniusGrading l := by
  subst h
  refine ⟨?_, ?_⟩
  · simp only [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]; exact zero_mem _
  · have h2 := ha.1
    simp only [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, zero_mul, zero_add]
    convert h2 using 2; ring

def mergeHom : gradedAA 0 ⟶ gradedA (-1) where
  toLinearMap := LinearMap.fst GroundRing Alg Alg +
    LinearMap.mulLeft GroundRing DualNumber.eps ∘ₗ LinearMap.snd GroundRing Alg Alg
  map_mem j x hx := by
    show x.1 + DualNumber.eps * x.2 ∈ frobeniusGrading (0 + j + -1)
    have h1 := hx.1
    have h2 := hx.2
    rw [show j + (0 - 1) = 0 + j + -1 by ring] at h1
    exact add_mem h1 (eps_mul_mem h2 (by ring))

theorem mergeHom_apply (x : Alg × Alg) :
    mergeHom.toLinearMap x = x.1 + DualNumber.eps * x.2 := rfl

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

def edgeCube {M₀ M₁ : GradedModule.{0}} (f : M₀ ⟶ M₁) : CommCube (Fin 1) GradedModule.{0} :=
  Monotone.functor (f := fun L : Finset (Fin 1) => decide ((0 : Fin 1) ∈ L))
    (fun L L' h => by
      simp only [Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h0 => h h0) ⋙ boolFunctor f

theorem fin1_cases (L : Finset (Fin 1)) : L = ∅ ∨ L = {0} := by
  revert L; decide

theorem graded_of_proj (M : GradedModule.{0}) (P : Submodule GroundRing M.carrier)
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

theorem graded_bot (M : GradedModule.{0}) :
    (⊥ : Submodule GroundRing M.carrier).restrictScalars ℤ =
      ⨆ j, (⊥ : Submodule GroundRing M.carrier).restrictScalars ℤ ⊓ M.grading j :=
  graded_of_proj M ⊥ 0 (fun _ => zero_mem _) (fun _ hx => ((Submodule.mem_bot _).1 hx).symm)
    fun _ _ _ => zero_mem _

theorem graded_top (M : GradedModule.{0}) :
    (⊤ : Submodule GroundRing M.carrier).restrictScalars ℤ =
      ⨆ j, (⊤ : Submodule GroundRing M.carrier).restrictScalars ℤ ⊓ M.grading j :=
  graded_of_proj M ⊤ LinearMap.id (fun _ => Submodule.mem_top) (fun _ _ => rfl)
    fun _ _ hx => hx

theorem ker_merge_graded : (LinearMap.ker mergeHom.toLinearMap).restrictScalars ℤ =
    ⨆ j, (LinearMap.ker mergeHom.toLinearMap).restrictScalars ℤ ⊓ (gradedAA 0).grading j :=
  graded_of_proj (gradedAA 0) _
    (LinearMap.prod (-(LinearMap.mulLeft GroundRing DualNumber.eps ∘ₗ
      LinearMap.snd GroundRing Alg Alg)) (LinearMap.snd GroundRing Alg Alg))
    (fun x => (mergeHom_apply _).trans (by simp))
    (fun x hx => Prod.ext (by
      have h : x.1 + DualNumber.eps * x.2 = 0 := hx
      exact (eq_neg_of_add_eq_zero_left h).symm) rfl)
    fun j x hx => ⟨neg_mem (eps_mul_mem hx.2 (by ring)), hx.2⟩

abbrev leftCurlCube : CommCube (Fin 1) GradedModule.{0} := edgeCube mergeHom

abbrev inlA : Alg →ₗ[GroundRing] Alg × Alg := LinearMap.inl GroundRing Alg Alg

def twistInl (t : GroundRing) : Alg →ₗ[GroundRing] Alg × Alg :=
  LinearMap.prod LinearMap.id (LinearMap.mulLeft GroundRing (algebraMap GroundRing Alg t))

theorem twistInl_apply (t : GroundRing) (a : Alg) :
    twistInl t a = (a, algebraMap GroundRing Alg t * a) := rfl

theorem ker_merge_isCompl_twist (t : GroundRing) :
    IsCompl (LinearMap.ker mergeHom.toLinearMap) (LinearMap.range (twistInl t)) := by
  have e := DualNumber.eps_mul_eps (R := GroundRing)
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨p, rfl⟩
    have h : p + DualNumber.eps * (algebraMap GroundRing Alg t * p) = 0 := hx
    have hp : p = 0 := by
      linear_combination (1 - DualNumber.eps * algebraMap GroundRing Alg t) * h +
        (algebraMap GroundRing Alg t) ^ 2 * p * e
    rw [hp, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    rintro x -
    set T := algebraMap GroundRing Alg t
    set y : Alg := x.1 + DualNumber.eps * x.2 - T * (DualNumber.eps * x.1)
    have hx : x = (x - twistInl t y) + twistInl t y := by abel
    rw [hx]
    refine Submodule.add_mem_sup ?_ (LinearMap.mem_range_self _ _)
    show (x - twistInl t y).1 + DualNumber.eps * (x - twistInl t y).2 = 0
    simp only [Prod.fst_sub, Prod.snd_sub, twistInl_apply, y]
    linear_combination (T ^ 2 * x.1 - T * x.2) * e

theorem range_twistInl_graded {t : GroundRing} (ht : t ∈ GroundRing.grading 2) :
    (LinearMap.range (twistInl t)).restrictScalars ℤ =
      ⨆ j, (LinearMap.range (twistInl t)).restrictScalars ℤ ⊓ (gradedAA 0).grading j := by
  have e := DualNumber.eps_mul_eps (R := GroundRing)
  set T := algebraMap GroundRing Alg t with hT
  have key2 : ∀ (k : ℤ) (z : Alg), z ∈ frobeniusGrading k → T * z ∈ frobeniusGrading (k + 2) := by
    intro k z hz
    rw [hT, ← Algebra.smul_def]
    have := smul_mem_shift (s := 0) ht (show z ∈ frobeniusGrading (k + 0) by simpa using hz)
    rwa [show 2 + k + 0 = k + 2 by ring] at this
  have key1 : ∀ (k : ℤ) (z : Alg), z ∈ frobeniusGrading k →
      T * (DualNumber.eps * z) ∈ frobeniusGrading k := by
    intro k z hz
    have := key2 (k - 2) _ (eps_mul_mem hz (by ring))
    rwa [show k - 2 + 2 = k by ring] at this
  refine graded_of_proj (gradedAA 0) _
    (twistInl t ∘ₗ (LinearMap.id - LinearMap.mulLeft GroundRing T ∘ₗ
      LinearMap.mulLeft GroundRing DualNumber.eps) ∘ₗ mergeHom.toLinearMap)
    (fun x => LinearMap.mem_range_self _ _) (fun x hx => ?_) (fun j x hx => ?_)
  · obtain ⟨p, rfl⟩ := hx
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.mulLeft_apply, twistInl_apply]
    refine Prod.ext ?_ ?_
    · show p + DualNumber.eps * (T * p) - T * (DualNumber.eps * (p + DualNumber.eps * (T * p))) = p
      linear_combination (-(T ^ 2 * p)) * e
    · show T * (p + DualNumber.eps * (T * p) -
          T * (DualNumber.eps * (p + DualNumber.eps * (T * p)))) = T * p
      linear_combination (-(T ^ 3 * p)) * e
  · have hw : mergeHom.toLinearMap x ∈ frobeniusGrading (j + (0 - 1)) := by
      have : mergeHom.toLinearMap x ∈ frobeniusGrading (0 + j + -1) := mergeHom.map_mem hx
      rwa [show (0 : ℤ) + j + -1 = j + (0 - 1) by ring] at this
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.mulLeft_apply, twistInl_apply]
    have hy := sub_mem hw (key1 _ _ hw)
    refine ⟨hy, ?_⟩
    have := key2 _ _ hy
    rwa [show j + (0 - 1) + 2 = j + (0 + 1) by ring] at this

def leftFst : ∀ b : Bool, Submodule GroundRing ((boolFunctor mergeHom).obj b).carrier
  | false => LinearMap.ker mergeHom.toLinearMap
  | true => ⊥

def sndAt (t : GroundRing) : ∀ b : Bool, Submodule GroundRing ((boolFunctor mergeHom).obj b).carrier
  | false => LinearMap.range (twistInl t)
  | true => ⊤

def splitAt (t : GroundRing) (ht : t ∈ GroundRing.grading 2) : leftCurlCube.Splitting where
  fst L := leftFst (decide ((0 : Fin 1) ∈ L))
  snd L := sndAt t (decide ((0 : Fin 1) ∈ L))
  isCompl L := by
    have H : ∀ b, IsCompl (leftFst b) (sndAt t b) := fun b => by
      cases b
      · exact ker_merge_isCompl_twist t
      · exact isCompl_bot_top
    exact H _
  fst_graded L := by
    have H : ∀ b, (leftFst b).restrictScalars ℤ =
        ⨆ j, (leftFst b).restrictScalars ℤ ⊓ ((boolFunctor mergeHom).obj b).grading j :=
      fun b => by
        cases b
        · exact ker_merge_graded
        · exact graded_bot _
    exact H _
  snd_graded L := by
    have H : ∀ b, (sndAt t b).restrictScalars ℤ =
        ⨆ j, (sndAt t b).restrictScalars ℤ ⊓ ((boolFunctor mergeHom).obj b).grading j :=
      fun b => by
        cases b
        · exact range_twistInl_graded ht
        · exact graded_top _
    exact H _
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

def lcurlAt (t : GroundRing) (ht : t ∈ GroundRing.grading 2) :
    leftCurlCube.LeftCurlSplitting 0 where
  toSplitting := splitAt t ht
  fst_eq_ker L h := by
    rcases fin1_cases L with rfl | rfl
    · rfl
    · exact absurd (Finset.mem_singleton_self 0) h
  fst_eq_bot L h := by
    rcases fin1_cases L with rfl | rfl
    · exact absurd h (Finset.notMem_empty 0)
    · rfl

def lcurlC : leftCurlCube.LeftCurlSplitting 0 := lcurlAt GroundRing.c c_mem_grading

theorem lcurlAt_zero_snd :
    (lcurlAt 0 (zero_mem _)).snd ∅ = LinearMap.range inlA := by
  show LinearMap.range (twistInl 0) = LinearMap.range inlA
  congr 1

theorem lcurlAt_c_snd_ne : lcurlC.snd ∅ ≠ LinearMap.range inlA := by
  intro h
  have h' : LinearMap.range (twistInl GroundRing.c) = LinearMap.range inlA := h
  have hmem : twistInl GroundRing.c 1 ∈ LinearMap.range (twistInl GroundRing.c) :=
    LinearMap.mem_range_self _ _
  rw [h'] at hmem
  obtain ⟨p, hp⟩ := hmem
  have h2 : (0 : Alg) = algebraMap GroundRing Alg GroundRing.c * 1 := congrArg Prod.snd hp
  have h3 := congrArg TrivSqZeroExt.fst h2
  simp only [mul_one, TrivSqZeroExt.fst_zero] at h3
  have h4 : GroundRing.c = 0 := by simpa [TrivSqZeroExt.algebraMap_eq_inl] using h3.symm
  exact MvPolynomial.X_ne_zero () h4

theorem lcurlAt_fst_ne_bot : ∃ x : (leftCurlCube.obj ∅).carrier, x ∈ lcurlC.fst ∅ ∧ x ≠ 0 :=
  ⟨(show Alg × Alg from (-DualNumber.eps, 1)), (mergeHom_apply _).trans (by simp),
    fun h => one_ne_zero (congrArg Prod.snd h)⟩

end Khovanov.InvarianceWidening.LeftCurl
