/-
Tests for rigid disks and broken flow lines.
-/
import Canon.FloerAnalysis.Domain
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.Lemmas.FloerAnalysis.Grid.RectangleDiskCount
import Canon.Lemmas.HeegaardFloer.BigonCount
import Canon.Published3.HeegaardFloer.FlowLines

/-!
# Tests for `Published3.rigidDisks` and `Published3.IsFlowLineChain`

* For curves on a Riemann surface the rigid disks are those of the classes of Maslov index one with
  the given multiplicity.
* Where index and multiplicity of a class are unique and the rigid disks are finitely many, their
  number modulo two is the coefficient of the Heegaard Floer differential.
* Between the real axis and the unit circle without `-i` the bigon is the one rigid disk from `-1`
  to `1`.  It has multiplicity one at a point inside it, so none has multiplicity zero there, and
  there is none from `1` to `-1`.
* Two disks are a broken flow line when one runs from `x` to some `y` and the other from `y` to `w`;
  broken flow lines can be put one after the other, and begin and end at intersection points.
* The upper half of the unit disc, from `-1` to `1`, and the lower one, from `1` to `-1`, are a
  broken flow line from `-1` to `-1`, and from no other point.  A constant disc is none.
-/

namespace Published3.FlowLinesTests

open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.PlaneModel Metric Complex

section Rigid

/-- The source's form: on a Riemann surface, with the tori in its symmetric product. -/
theorem mem_rigidDisks_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : SymmetricProductSpace S d) (n : ℤ)
    (O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    O ∈ rigidDisks SymmetricProductSpace.mk a b z J x y n ↔
      ∃ φ : WhitneyClass (torus a) (torus b) x y, IsMaslovIndex a b φ 1 ∧
        FloerAnalysis.IsClassMultiplicity a b z φ n ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ :=
  Iff.rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S} {z : S}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {x y : X} {n : ℤ}

/-- **The count.** The number of rigid disks modulo two is the coefficient of `[y, i - n]` in the
differential of `[x, i]`. -/
theorem levelCount_eq_ncard (hn : 0 ≤ n) (hfin : (rigidDisks q a b z J x y n).Finite)
    (hμ : ∀ (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (μ : ℤ),
      HasClassMaslovIndex q a b φ 1 → HasClassMaslovIndex q a b φ μ → μ = 1)
    (hz : ∀ (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (k : ℤ),
      HasClassMultiplicity q a b z φ n → HasClassMultiplicity q a b z φ k → k = n) :
    levelCount q a b z J x y n = ((rigidDisks q a b z J x y n).ncard : ZMod 2) := by
  classical
  set M := unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y with hM
  set Φ : Set (WhitneyClass (torus.model q a) (torus.model q b) x y) :=
    {φ | HasClassMaslovIndex q a b φ 1 ∧ HasClassMultiplicity q a b z φ n ∧ (M φ).Nonempty}
  have hU : rigidDisks q a b z J x y n = ⋃ φ ∈ Φ, M φ := by
    ext O
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨φ, h1, h2, h3⟩ => ⟨φ, ⟨h1, h2, O, h3⟩, h3⟩, fun ⟨φ, h, h3⟩ => ⟨φ, h.1, h.2.1, h3⟩⟩
  have hsub (φ) (hφ : φ ∈ Φ) : M φ ⊆ rigidDisks q a b z J x y n := fun O hO =>
    ⟨φ, hφ.1, hφ.2.1, hO⟩
  have hΦ : Φ.Finite := by
    have hinj : Set.InjOn (fun φ => if h : (M φ).Nonempty then h.some else ∅) Φ := by
      intro φ hφ ψ hψ he
      by_contra hne
      simp only [dif_pos hφ.2.2, dif_pos hψ.2.2] at he
      exact Set.disjoint_left.1 (FloerAnalysis.Grid.disjoint_unparametrizedModuli hne)
        hφ.2.2.some_mem (he ▸ hψ.2.2.some_mem)
    refine Set.Finite.of_finite_image (hfin.subset ?_) hinj
    rintro _ ⟨φ, hφ, rfl⟩
    simp only [dif_pos hφ.2.2]
    exact hsub φ hφ hφ.2.2.some_mem
  have hone {s : Set (Set C(closedBall (0 : ℂ) 1, X))} (hs : s.Finite) :
      ∑ᶠ O ∈ s, (1 : ZMod 2) = s.ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, nsmul_one,
      Set.ncard_eq_toFinset_card _ hs]
  rw [levelCount, if_neg hn.not_gt, diskCount, ← hone hfin, hU, finsum_mem_biUnion
    (fun φ _ ψ _ h => FloerAnalysis.Grid.disjoint_unparametrizedModuli h) hΦ
    fun φ hφ => hfin.subset (hsub φ hφ), finsum_mem_def]
  refine finsum_congr fun φ => ?_
  by_cases hφ : φ ∈ Φ
  · rw [Set.indicator_of_mem hφ, if_pos ⟨hφ.1, fun μ => hμ φ μ hφ.1, fun k =>
      ⟨hz φ k hφ.2.1, fun hk => hk ▸ hφ.2.1⟩⟩, hone (hfin.subset (hsub φ hφ))]
  · rw [Set.indicator_of_notMem hφ]
    split_ifs with h
    · have h0 : M φ = ∅ := Set.not_nonempty_iff_eq_empty.1 fun hne =>
        hφ ⟨h.1, (h.2.2 n).2 rfl, hne⟩
      rw [← hM, h0, Set.ncard_empty, Nat.cast_zero]
    · rfl

/-- **Value.** From `-1` to `1` the bigon is the one rigid disk with multiplicity one at the point
`i / 2` inside it. -/
theorem rigidDisks_bigon :
    rigidDisks (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (I / 2) standardStructure (fun _ => -1) (fun _ => 1) 1 =
      {{v | IsTranslate (planeDisk bigonDisk) v}} := by
  have hI : ‖I / 2‖ < 1 ∧ 0 < (I / 2).im := by norm_num
  ext O
  rw [← unparametrizedModuli_bigonClass]
  constructor
  · rintro ⟨φ, -, -, hO⟩
    by_cases hφ : φ = bigonClass
    · exact hφ ▸ hO
    · rw [unparametrizedModuli_eq_empty_of_ne_bigonClass hφ] at hO
      exact hO.elim
  · exact fun hO => ⟨bigonClass, (hasClassMaslovIndex_bigon_iff _ 1).2 rfl,
      (hasClassMultiplicity_bigonClass_iff_of_im_pos hI.1 hI.2).2 rfl, hO⟩

/-- There is no rigid disk from `-1` to `1` with multiplicity zero at `i / 2`. -/
theorem rigidDisks_bigon_zero :
    rigidDisks (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (I / 2) standardStructure (fun _ => -1) (fun _ => 1) 0 =
      ∅ := by
  have hI : ‖I / 2‖ < 1 ∧ 0 < (I / 2).im := by norm_num
  refine Set.eq_empty_of_forall_notMem ?_
  rintro O ⟨φ, -, h, -⟩
  exact zero_ne_one (eq_one_of_hasClassMultiplicity_of_im_pos hI.1 hI.2 h)

/-- There is no rigid disk from `1` to `-1`. -/
theorem rigidDisks_reversed (z : ℂ) (n : ℤ) :
    rigidDisks (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure (fun _ => 1) (fun _ => -1) n =
      ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro O ⟨φ, -, -, hO⟩
  rw [unparametrizedModuli_reversed_eq_empty φ] at hO
  exact hO

end Rigid

section FlowLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I₀ : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I₀ ∞ X] {J : ℝ → ∀ p : X, TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p} {Tα Tβ : Set X}
  {x y w : X} {u v : C(closedBall (0 : ℂ) 1, X)} {l l' : List C(closedBall (0 : ℂ) 1, X)}

/-- A disk begins at an intersection point. -/
theorem left_mem_inter {φ : WhitneyClass Tα Tβ x y} (hu : u ∈ moduliSpace I₀ J Tα Tβ x y φ) :
    x ∈ Tα ∩ Tβ := by
  obtain ⟨-, h, -⟩ := hu
  have h0 := h.1 ⟨-I, by simp⟩ rfl
  exact h0 ▸ ⟨h.2.2.1 _ (by simp) (by simp), h.2.2.2 _ (by simp) (by simp)⟩

/-- A disk ends at an intersection point. -/
theorem right_mem_inter {φ : WhitneyClass Tα Tβ x y} (hu : u ∈ moduliSpace I₀ J Tα Tβ x y φ) :
    y ∈ Tα ∩ Tβ := by
  obtain ⟨-, h, -⟩ := hu
  have h0 := h.2.1 ⟨I, by simp⟩ rfl
  exact h0 ▸ ⟨h.2.2.1 _ (by simp) (by simp), h.2.2.2 _ (by simp) (by simp)⟩

/-- Flow lines begin and end at intersection points. -/
theorem IsFlowLineChain.mem_inter (h : IsFlowLineChain I₀ J Tα Tβ x y l) :
    x ∈ Tα ∩ Tβ ∧ y ∈ Tα ∩ Tβ := by
  induction h with
  | nil hx => exact ⟨hx, hx⟩
  | cons φ hu _ _ ih => exact ⟨left_mem_inter hu, ih.2⟩

/-- **Once broken flow lines.** Two disks are a broken flow line from `x` to `w` when one runs from
`x` to an intersection point `y` and the other from `y` to `w`. -/
theorem isFlowLineChain_pair_iff :
    IsFlowLineChain I₀ J Tα Tβ x w [u, v] ↔ (∃ p p', u p ≠ u p') ∧ (∃ p p', v p ≠ v p') ∧
      ∃ (y : X) (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y w),
        u ∈ moduliSpace I₀ J Tα Tβ x y φ ∧ v ∈ moduliSpace I₀ J Tα Tβ y w ψ := by
  constructor
  · rintro (_ | ⟨φ, hu, hu', _ | ⟨ψ, hv, hv', _ | _⟩⟩)
    exact ⟨hu', hv', _, φ, ψ, hu, hv⟩
  · rintro ⟨hu', hv', y, φ, ψ, hu, hv⟩
    exact .cons φ hu hu' (.cons ψ hv hv' (.nil (right_mem_inter hv)))

/-- Flow lines from `x` to `y` and from `y` to `w` are together one from `x` to `w`. -/
theorem IsFlowLineChain.append (h : IsFlowLineChain I₀ J Tα Tβ x y l)
    (h' : IsFlowLineChain I₀ J Tα Tβ y w l') : IsFlowLineChain I₀ J Tα Tβ x w (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons φ hu hne _ ih => exact .cons φ hu hne (ih h')

end FlowLines

section Plane

/-- The unit circle in the model. -/
abbrev circleTorus : Set (Fin 1 → ℂ) :=
  torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1})

/-- The upper half of the unit disc runs from `-1` to `1`. -/
theorem exists_mem_moduliSpace_upper :
    ∃ φ : WhitneyClass realAxisTorus circleTorus (fun _ => -1) (fun _ => 1), planeDisk bigonDisk ∈
      moduliSpace 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus circleTorus _ _ φ := by
  have h := isWhitneyDisk_bigonDisk_punctured
  exact ⟨_, isAlmostComplexPath_standardStructure, isWhitneyDisk_planeDisk_iff.2
    ⟨h.1, h.2.1, h.2.2.1, fun z hz hre => (h.2.2.2 z hz hre).1⟩, rfl,
    isHolomorphicDisk_planeDisk_bigonDisk⟩

/-- The lower half of the unit disc runs from `1` to `-1`. -/
theorem exists_mem_moduliSpace_lower :
    ∃ φ : WhitneyClass realAxisTorus circleTorus (fun _ => 1) (fun _ => -1),
      planeDisk (-bigonDisk) ∈
        moduliSpace 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus circleTorus _ _ φ := by
  have h := isWhitneyDisk_bigonDisk_punctured
  have hd : DifferentiableOn ℂ (diskExtension (-bigonDisk)) (ball 0 1) :=
    differentiableOn_diskExtension_bigonDisk.neg.congr fun z hz => by
      rw [Pi.neg_apply, diskExtension_of_mem _ (ball_subset_closedBall hz),
        diskExtension_of_mem _ (ball_subset_closedBall hz)]
      rfl
  refine ⟨_, isAlmostComplexPath_standardStructure, isWhitneyDisk_planeDisk_iff.2
    ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩, rfl,
    (isHolomorphicDisk_planeDisk_iff _).2 hd⟩
  · exact (congrArg Neg.neg (h.1 z hz)).trans (neg_neg 1)
  · exact congrArg Neg.neg (h.2.1 z hz)
  · exact (neg_im _).trans (neg_eq_zero.2 (h.2.2.1 z hz hre))
  · exact (norm_neg _).trans (h.2.2.2 z hz hre).1

/-- **Example.** Between the real axis and the unit circle, the upper half of the unit disc, which
runs from `-1` to `1`, and the lower one, which runs back, are a broken flow line from `-1` to
`-1`. -/
theorem isFlowLineChain_halfDisks :
    IsFlowLineChain 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus circleTorus
      (fun _ => -1) (fun _ => -1) [planeDisk bigonDisk, planeDisk (-bigonDisk)] := by
  obtain ⟨φ, hu⟩ := exists_mem_moduliSpace_upper
  obtain ⟨ψ, hv⟩ := exists_mem_moduliSpace_lower
  have h1 : bigonMap (-I) ≠ bigonMap I := by
    rw [bigonMap_neg_I, bigonMap_I]
    norm_num
  exact isFlowLineChain_pair_iff.2
    ⟨⟨⟨-I, by simp⟩, ⟨I, by simp⟩, fun h => h1 (congrFun h 0)⟩,
      ⟨⟨-I, by simp⟩, ⟨I, by simp⟩, fun h => h1 (neg_injective (congrFun h 0))⟩, _, φ, ψ, hu, hv⟩

/-- In the other order they are not: the lower half begins at `1`. -/
theorem not_isFlowLineChain_halfDisks :
    ¬IsFlowLineChain 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus circleTorus
      (fun _ => -1) (fun _ => -1) [planeDisk (-bigonDisk), planeDisk bigonDisk] := by
  intro h
  obtain ⟨-, -, y, φ, ψ, ⟨-, hu, -⟩, -⟩ := isFlowLineChain_pair_iff.1 h
  have h1 : -bigonMap (-I) = -1 := congrFun (hu.1 ⟨-I, by simp⟩ rfl) 0
  rw [bigonMap_neg_I, neg_neg] at h1
  norm_num at h1

/-- **Non-example.** A constant disc is no flow line. -/
theorem not_isFlowLineChain_const :
    ¬IsFlowLineChain 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus circleTorus
      (fun _ => -1) (fun _ => -1) [ContinuousMap.const _ (fun _ => -1)] := by
  rintro (_ | ⟨-, -, ⟨_, _, h⟩, -⟩)
  exact h rfl

end Plane

end Published3.FlowLinesTests
