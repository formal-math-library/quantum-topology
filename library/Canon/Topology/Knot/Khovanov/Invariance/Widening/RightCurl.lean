import Canon.Topology.Knot.Khovanov.Invariance
import Mathlib.Tactic.LinearCombination

noncomputable section

open CategoryTheory Khovanov

namespace Khovanov.InvarianceWidening.RightCurl

abbrev Alg : Type := DualNumber GroundRing

abbrev cA : Alg := algebraMap GroundRing Alg GroundRing.c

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

theorem algebraMap_mul_mem {t : GroundRing} (ht : t ∈ GroundRing.grading 2) {k : ℤ} {z : Alg}
    (hz : z ∈ frobeniusGrading k) : algebraMap GroundRing Alg t * z ∈ frobeniusGrading (k + 2) := by
  rw [← Algebra.smul_def]
  have := smul_mem_shift (s := 0) ht (show z ∈ frobeniusGrading (k + 0) by simpa using hz)
  rwa [show 2 + k + 0 = k + 2 by ring] at this

def splitHom : gradedA 0 ⟶ gradedAA (-1) where
  toLinearMap := LinearMap.prod (LinearMap.mulLeft GroundRing DualNumber.eps)
    (LinearMap.id + LinearMap.mulLeft GroundRing (cA * DualNumber.eps))
  map_mem j a ha := by
    have ha' : a ∈ frobeniusGrading j := by
      simpa using (ha : a ∈ frobeniusGrading (j + 0))
    have h1 : DualNumber.eps * a ∈ frobeniusGrading (0 + j + (-1 - 1)) :=
      eps_mul_mem ha' (by ring)
    have h3 : cA * DualNumber.eps * a ∈ frobeniusGrading (0 + j + (-1 + 1)) := by
      rw [mul_assoc]
      have := algebraMap_mul_mem c_mem_grading
        (show DualNumber.eps * a ∈ frobeniusGrading (j - 2) from eps_mul_mem ha' (by ring))
      rwa [show j - 2 + 2 = 0 + j + (-1 + 1) by ring] at this
    have h2 : a ∈ frobeniusGrading (0 + j + (-1 + 1)) := by
      rwa [show 0 + j + (-1 + 1) = j by ring]
    exact ⟨h1, add_mem h2 h3⟩

theorem splitHom_apply (a : Alg) :
    splitHom.toLinearMap a = (DualNumber.eps * a, a + cA * DualNumber.eps * a) := rfl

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

theorem range_split_graded : (LinearMap.range splitHom.toLinearMap).restrictScalars ℤ =
    ⨆ j, (LinearMap.range splitHom.toLinearMap).restrictScalars ℤ ⊓ (gradedAA (-1)).grading j := by
  have e := DualNumber.eps_mul_eps (R := GroundRing)
  refine graded_of_proj (gradedAA (-1)) _
    (LinearMap.prod (LinearMap.mulLeft GroundRing DualNumber.eps ∘ₗ
      LinearMap.snd GroundRing Alg Alg) (LinearMap.snd GroundRing Alg Alg))
    (fun x => ⟨x.2 - cA * DualNumber.eps * x.2, ?_⟩) (fun x hx => ?_)
    fun j x hx => ⟨eps_mul_mem hx.2 (by ring), hx.2⟩
  · rw [splitHom_apply]
    refine Prod.ext ?_ ?_
    · show DualNumber.eps * (x.2 - cA * DualNumber.eps * x.2) = DualNumber.eps * x.2
      linear_combination (-(cA * x.2)) * e
    · show x.2 - cA * DualNumber.eps * x.2 +
          cA * DualNumber.eps * (x.2 - cA * DualNumber.eps * x.2) = x.2
      linear_combination (-(cA * cA * x.2)) * e
  · obtain ⟨a, rfl⟩ := hx
    rw [splitHom_apply]
    refine Prod.ext ?_ rfl
    show DualNumber.eps * (a + cA * DualNumber.eps * a) = DualNumber.eps * a
    linear_combination (cA * a) * e

abbrev rightCurlCube : CommCube (Fin 1) GradedModule.{0} := edgeCube splitHom

abbrev inlA : Alg →ₗ[GroundRing] Alg × Alg := LinearMap.inl GroundRing Alg Alg

def alephA : Alg →ₗ[GroundRing] Alg × Alg :=
  inlA ∘ₗ LinearMap.mulLeft GroundRing (1 - 2 * (cA * DualNumber.eps))

theorem range_alephA : LinearMap.range alephA = LinearMap.range inlA := by
  have e := DualNumber.eps_mul_eps (R := GroundRing)
  refine LinearMap.range_comp_of_range_eq_top inlA (LinearMap.range_eq_top.2 fun y => ?_)
  refine ⟨(1 + 2 * (cA * DualNumber.eps)) * y, ?_⟩
  show (1 - 2 * (cA * DualNumber.eps)) * ((1 + 2 * (cA * DualNumber.eps)) * y) = y
  linear_combination (-(4 * cA ^ 2 * y)) * e

def twistInl (t : GroundRing) : Alg →ₗ[GroundRing] Alg × Alg :=
  LinearMap.prod LinearMap.id (LinearMap.mulLeft GroundRing (algebraMap GroundRing Alg t))

theorem twistInl_apply (t : GroundRing) (a : Alg) :
    twistInl t a = (a, algebraMap GroundRing Alg t * a) := rfl

theorem range_twist_split_isCompl (t : GroundRing) :
    IsCompl (LinearMap.range (twistInl t)) (LinearMap.range splitHom.toLinearMap) := by
  have e := DualNumber.eps_mul_eps (R := GroundRing)
  set T := algebraMap GroundRing Alg t
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨p, rfl⟩ ⟨a, ha⟩
    rw [splitHom_apply, twistInl_apply] at ha
    have H1 : DualNumber.eps * a = p := congrArg Prod.fst ha
    have H2 : a + cA * DualNumber.eps * a = T * p := congrArg Prod.snd ha
    have ha0 : a = 0 := by
      linear_combination (-((T - cA) * DualNumber.eps * T + T)) * H1 +
        ((T - cA) * DualNumber.eps + 1) * H2 + (T - cA) ^ 2 * a * e
    rw [twistInl_apply, ← H1, ha0, mul_zero, mul_zero]
    rfl
  · rw [codisjoint_iff, eq_top_iff]
    rintro x -
    set a : Alg := x.2 - T * x.1 - (cA - T) * DualNumber.eps * (x.2 - T * x.1)
    have hx : x = twistInl t (x.1 - DualNumber.eps * a) + splitHom.toLinearMap a := by
      rw [twistInl_apply, splitHom_apply]
      refine Prod.ext ?_ ?_
      · show x.1 = x.1 - DualNumber.eps * a + DualNumber.eps * a
        ring
      · show x.2 = T * (x.1 - DualNumber.eps * a) + (a + cA * DualNumber.eps * a)
        simp only [a]
        linear_combination (x.2 - T * x.1) * (cA - T) ^ 2 * e
    rw [hx]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

theorem range_twistInl_graded {t : GroundRing} (ht : t ∈ GroundRing.grading 2) :
    (LinearMap.range (twistInl t)).restrictScalars ℤ =
      ⨆ j, (LinearMap.range (twistInl t)).restrictScalars ℤ ⊓ (gradedAA (-1)).grading j := by
  set T := algebraMap GroundRing Alg t
  refine graded_of_proj (gradedAA (-1)) _
    (twistInl t ∘ₗ (LinearMap.fst GroundRing Alg Alg -
      LinearMap.mulLeft GroundRing DualNumber.eps ∘ₗ LinearMap.snd GroundRing Alg Alg +
      LinearMap.mulLeft GroundRing T ∘ₗ LinearMap.mulLeft GroundRing DualNumber.eps ∘ₗ
        LinearMap.fst GroundRing Alg Alg))
    (fun x => LinearMap.mem_range_self _ _) (fun x hx => ?_) (fun j x hx => ?_)
  · obtain ⟨q, rfl⟩ := hx
    refine Prod.ext ?_ ?_
    · show q - DualNumber.eps * (T * q) + T * (DualNumber.eps * q) = q
      ring
    · show T * (q - DualNumber.eps * (T * q) + T * (DualNumber.eps * q)) = T * q
      ring
  · have h1 : x.1 ∈ frobeniusGrading (j + (-1 - 1)) := hx.1
    have h2 : DualNumber.eps * x.2 ∈ frobeniusGrading (j + (-1 - 1)) :=
      eps_mul_mem hx.2 (by ring)
    have h3 : T * (DualNumber.eps * x.1) ∈ frobeniusGrading (j + (-1 - 1)) := by
      have := algebraMap_mul_mem ht (eps_mul_mem h1 (l := j + (-1 - 1) - 2) (by ring))
      rwa [show j + (-1 - 1) - 2 + 2 = j + (-1 - 1) by ring] at this
    have hp := add_mem (sub_mem h1 h2) h3
    refine ⟨hp, ?_⟩
    have := algebraMap_mul_mem ht hp
    rwa [show j + (-1 - 1) + 2 = j + (-1 + 1) by ring] at this

def fstAt (t : GroundRing) : ∀ b : Bool, Submodule GroundRing ((boolFunctor splitHom).obj b).carrier
  | false => ⊥
  | true => LinearMap.range (twistInl t)

def rightSnd : ∀ b : Bool, Submodule GroundRing ((boolFunctor splitHom).obj b).carrier
  | false => ⊤
  | true => LinearMap.range splitHom.toLinearMap

def splitAt (t : GroundRing) (ht : t ∈ GroundRing.grading 2) : rightCurlCube.Splitting where
  fst L := fstAt t (decide ((0 : Fin 1) ∈ L))
  snd L := rightSnd (decide ((0 : Fin 1) ∈ L))
  isCompl L := by
    have H : ∀ b, IsCompl (fstAt t b) (rightSnd b) := fun b => by
      cases b
      · exact isCompl_bot_top
      · exact range_twist_split_isCompl t
    exact H _
  fst_graded L := by
    have H : ∀ b, (fstAt t b).restrictScalars ℤ =
        ⨆ j, (fstAt t b).restrictScalars ℤ ⊓ ((boolFunctor splitHom).obj b).grading j :=
      fun b => by
        cases b
        · exact graded_bot _
        · exact range_twistInl_graded ht
    exact H _
  snd_graded L := by
    have H : ∀ b, (rightSnd b).restrictScalars ℤ =
        ⨆ j, (rightSnd b).restrictScalars ℤ ⊓ ((boolFunctor splitHom).obj b).grading j :=
      fun b => by
        cases b
        · exact graded_top _
        · exact range_split_graded
    exact H _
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

def rcurlAt (t : GroundRing) (ht : t ∈ GroundRing.grading 2) :
    rightCurlCube.RightCurlSplitting 0 where
  toSplitting := splitAt t ht
  fst_eq_bot L h := by
    rcases fin1_cases L with rfl | rfl
    · rfl
    · exact absurd (Finset.mem_singleton_self 0) h
  snd_eq_range L h := by
    rcases fin1_cases L with rfl | rfl
    · rfl
    · exact absurd (Finset.mem_singleton_self 0) h

def rcurlC : rightCurlCube.RightCurlSplitting 0 := rcurlAt GroundRing.c c_mem_grading

theorem rcurlAt_zero_fst :
    (rcurlAt 0 (zero_mem _)).fst {0} = LinearMap.range alephA := by
  rw [range_alephA]
  show LinearMap.range (twistInl 0) = LinearMap.range inlA
  congr 1

theorem rcurlAt_c_fst_ne : rcurlC.fst {0} ≠ LinearMap.range alephA := by
  intro h
  have h' : LinearMap.range (twistInl GroundRing.c) = LinearMap.range inlA :=
    h.trans range_alephA
  have hmem : twistInl GroundRing.c 1 ∈ LinearMap.range (twistInl GroundRing.c) :=
    LinearMap.mem_range_self _ _
  rw [h'] at hmem
  obtain ⟨p, hp⟩ := hmem
  have h2 : (0 : Alg) = algebraMap GroundRing Alg GroundRing.c * 1 := congrArg Prod.snd hp
  have h3 := congrArg TrivSqZeroExt.fst h2
  simp only [mul_one, TrivSqZeroExt.fst_zero] at h3
  have h4 : GroundRing.c = 0 := by simpa [TrivSqZeroExt.algebraMap_eq_inl] using h3.symm
  exact MvPolynomial.X_ne_zero () h4

theorem rcurlAt_fst_ne_bot :
    ∃ x : (rightCurlCube.obj {0}).carrier, x ∈ rcurlC.fst {0} ∧ x ≠ 0 :=
  ⟨(show Alg × Alg from (1, cA)), ⟨1, Prod.ext rfl (mul_one _)⟩,
    fun h => one_ne_zero (congrArg Prod.fst h)⟩

end Khovanov.InvarianceWidening.RightCurl
