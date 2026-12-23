import Canon.Lemmas.Checks.MarkedSurface.LaminationDiagram
import Canon.MarkedSurface.LoopBangle.Sanity
import Canon.Published2.MarkedSurface.ParallelCopies

/-!
# Tests for `Published2.MarkedSurface.IsParallelCopies`

* One copy of one curve is a set isotopic to the curve, the empty lamination has the empty set of
  copies, and the curves of a lamination with weights `1` are copies of themselves.
* For a simple loop the copies are the bangles `MarkedSurface.IsBangle` of the loop.
* The copies of an integer lamination form an irreducible diagram with the bangle of the lamination
  as its class.  On a compact oriented marked surface they exist, and every irreducible diagram is
  isotopic to the copies of a lamination.
* Two copies of a loop are not connected, so a loop is not its own double.
* On the torus the `k` parallel loops `Circle × {exp (2 π i j / k)}` are `k` copies of the loop
  `Circle × {1}`, and in the plane `k` parabolas through two marked points are `k` copies of the
  segment between them.
-/

namespace Published2.MarkedSurface.ParallelCopiesSanity

open Set _root_.MarkedSurface
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] {M : Set S}

omit [TopologicalSpace S] in
/-- There are finitely many copies. -/
theorem finite_copies (μ : Set S →₀ ℕ) : Finite (Σ C, Fin (μ C)) := by
  refine Finite.of_injective (β := ↥(μ.support.sigma fun C => Finset.range (μ C)))
    (fun x => ⟨⟨x.1, x.2⟩, Finset.mem_sigma.2 ⟨Finsupp.mem_support_iff.2 x.2.pos.ne',
      Finset.mem_range.2 x.2.2⟩⟩) ?_
  rintro ⟨C, i⟩ ⟨D, j⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val h)
  exact congrArg _ (Fin.ext (eq_of_heq h))

/-- The empty lamination has no copies. -/
theorem isParallelCopies_zero_iff {K : Set S} : IsParallelCopies M 0 K ↔ K = ∅ := by
  constructor
  · rintro ⟨P, -, -, rfl⟩
    exact iUnion_eq_empty.2 fun x => Fin.elim0 x.2
  · rintro rfl
    exact ⟨fun _ => ∅, fun x => Fin.elim0 x.2, fun x => Fin.elim0 x.2,
      (iUnion_eq_empty.2 fun _ => rfl).symm⟩

/-- A single curve of weight `k` has `k` copies, which meet at most in marked points. -/
theorem isParallelCopies_single_iff {C K : Set S} {k : ℕ} :
    IsParallelCopies M (Finsupp.single C k) K ↔ ∃ P : Fin k → Set S,
      (∀ i, AmbientIsotopic M C (P i)) ∧ (Pairwise fun i j => P i ∩ P j ⊆ M) ∧ K = ⋃ i, P i := by
  let e : Fin k ≃ Σ D, Fin (Finsupp.single C k D) := Equiv.ofBijective
    (fun i => ⟨C, i.cast (by simp)⟩) ⟨fun i j h => by simpa [Fin.ext_iff] using h, fun ⟨D, i⟩ => by
      obtain rfl : C = D := by
        by_contra h
        exact Fin.elim0 (i.cast (Finsupp.single_eq_of_ne' h))
      exact ⟨i.cast (by simp), rfl⟩⟩
  constructor
  · rintro ⟨P, hP, hd, rfl⟩
    exact ⟨P ∘ e, fun i => hP (e i), fun i j h => hd (e.injective.ne h),
      (e.surjective.iUnion_comp P).symm⟩
  · rintro ⟨P, hP, hd, rfl⟩
    refine ⟨P ∘ e.symm, fun x => ?_, fun x y h => hd (e.symm.injective.ne h),
      (e.symm.surjective.iUnion_comp P).symm⟩
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [Function.comp_apply, e.symm_apply_apply]
    exact hP i

/-- **One copy** of a curve is a set isotopic to the curve. -/
theorem isParallelCopies_single_one_iff {C K : Set S} :
    IsParallelCopies M (Finsupp.single C 1) K ↔ AmbientIsotopic M C K := by
  rw [isParallelCopies_single_iff]
  constructor
  · rintro ⟨P, hP, -, rfl⟩
    have h : ⋃ i, P i = P 0 := by
      ext x
      simp [Fin.exists_fin_one]
    exact h ▸ hP 0
  · exact fun h => ⟨fun _ => K, fun _ => h, fun i j hij => absurd (Subsingleton.elim i j) hij,
      (iUnion_const K).symm⟩

/-- **Copies of a loop are bangles.** -/
theorem isParallelCopies_single_iff_isBangle {L K : Set S} (hL : IsSimpleLoop M L) {k : ℕ}
    (hk : 0 < k) : IsParallelCopies M (Finsupp.single L k) K ↔ IsBangle M L k K := by
  rw [isParallelCopies_single_iff]
  refine ⟨fun ⟨P, hP, hd, h⟩ => ⟨hL, hk, P, hP, fun i j hij => disjoint_left.2 fun x hi hj => ?_,
    h⟩, fun ⟨_, _, P, hP, hd, h⟩ => ⟨P, hP, fun i j hij x hx =>
      (disjoint_left.1 (hd hij) hx.1 hx.2).elim, h⟩⟩
  have hx : x ∈ P i ∩ M := ⟨hi, hd hij ⟨hi, hj⟩⟩
  rwa [(hL.of_ambientIsotopic (hP i)).2.2.1] at hx

/-- **Two copies of a loop are not connected.**  So a loop is not its own double. -/
theorem not_isPreconnected_of_two [T2Space S] {L K : Set S} (hL : IsCompact L) (hne : L.Nonempty)
    (hLM : Disjoint L M) (h : IsParallelCopies M (Finsupp.single L 2) K) : ¬ IsPreconnected K := by
  obtain ⟨P, hP, hd, rfl⟩ := isParallelCopies_single_iff.1 h
  have hPi : ∀ i, IsClosed (P i) ∧ (P i).Nonempty ∧ Disjoint (P i) M := fun i => by
    obtain ⟨g, -, -, hg, hi⟩ := hP i
    rw [← hi]
    refine ⟨(hL.image (g 1).continuous).isClosed, hne.image _, disjoint_left.2 ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hM
    exact disjoint_left.1 hLM hy ((g 1).injective (hg 1 _ hM) ▸ hM)
  intro hK
  obtain ⟨x, -, h0, h1⟩ := isPreconnected_closed_iff.1 hK (P 0) (P 1) (hPi 0).1 (hPi 1).1
    (iUnion_subset fun i => by fin_cases i; exacts [subset_union_left, subset_union_right])
    ((hPi 0).2.1.mono (subset_inter (subset_iUnion P 0) subset_rfl))
    ((hPi 1).2.1.mono (subset_inter (subset_iUnion P 1) subset_rfl))
  exact disjoint_left.1 (hPi 0).2.2 h0 (hd Fin.zero_ne_one ⟨h0, h1⟩)

/-- **The diagram of a lamination** is irreducible, and its class is the bangle of the
lamination. -/
theorem isIrreducible_and_mk_eq_bangle [T2Space S] (hM : M.Finite) {μ : Set S →₀ ℕ}
    (hμ : IsIntegerLamination M μ) {K : Set S} (hK : IsParallelCopies M μ K) :
    IsIrreducible M K ∧ SkeinAlgebra.mk M K = bangle M μ := by
  obtain ⟨P, hP, hd, rfl⟩ := hK
  have := finite_copies μ
  have hirr : ∀ x, IsIrreducible M (P x) := fun x =>
    (hP x).isIrreducible (hμ.1 x.1 (Finsupp.mem_support_iff.2 x.2.pos.ne')).1
  refine ⟨isIrreducible_iUnion hirr hd, ?_⟩
  cases nonempty_fintype (Σ C, Fin (μ C))
  have hmk : ∀ x, SkeinAlgebra.mk M (P x) = SkeinAlgebra.mk M x.1 := fun x =>
    (SkeinAlgebra.mk_eq_of_ambientIsotopic
      (hμ.1 x.1 (Finsupp.mem_support_iff.2 x.2.pos.ne')).1.1 (hirr x).1 (hP x)).symm
  have h := mk_biUnion_eq_prod hM Finset.univ (fun x _ => (hirr x).1) fun x _ y _ h => hd h
  simp only [Finset.mem_univ, iUnion_true, hmk] at h
  have hsum : ∏ x : Σ C, Fin (μ C), SkeinAlgebra.mk M x.1 =
      ∏ a ∈ μ.support.sigma fun C => Finset.range (μ C), SkeinAlgebra.mk M a.1 := by
    refine Finset.prod_bij (fun x _ => ⟨x.1, x.2⟩) (fun x _ => Finset.mem_sigma.2
      ⟨Finsupp.mem_support_iff.2 x.2.pos.ne', Finset.mem_range.2 x.2.2⟩) ?_ ?_ fun _ _ => rfl
    · rintro ⟨C, i⟩ - ⟨D, j⟩ - h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      exact congrArg _ (Fin.ext (eq_of_heq h))
    · rintro ⟨C, i⟩ h
      exact ⟨⟨C, i, Finset.mem_range.1 (Finset.mem_sigma.1 h).2⟩, Finset.mem_univ _, rfl⟩
  rw [h, hsum, Finset.prod_sigma, bangle, Finsupp.prod]
  exact Finset.prod_congr rfl fun C _ =>
    (Finset.prod_const (SkeinAlgebra.mk M C)).trans (congrArg _ (Finset.card_range (μ C)))

/-- A set isotopic to parallel copies consists of parallel copies. -/
theorem isParallelCopies_of_ambientIsotopic {μ : Set S →₀ ℕ} {K K' : Set S}
    (h : IsParallelCopies M μ K) (hK : AmbientIsotopic M K K') : IsParallelCopies M μ K' := by
  obtain ⟨P, hP, hd, rfl⟩ := h
  obtain ⟨g, hg, hg0, hgM, rfl⟩ := hK
  refine ⟨fun x => g 1 '' P x, fun x => (hP x).trans ⟨g, hg, hg0, hgM, rfl⟩, fun x y hxy => ?_,
    image_iUnion⟩
  rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
  obtain rfl := (g 1).injective hab
  have hM := hd hxy ⟨ha, hb⟩
  rwa [hgM 1 _ hM]

/-- A choice of parallel copies made by one isotopy of all curves is a family of parallel copies. -/
theorem isParallelCopies_copiesDiagram {μ : Set S →₀ ℕ} {P : Set S → ℕ → Set S}
    (h : IsCopies M μ P) : IsParallelCopies M μ (copiesDiagram μ P) := by
  have hsupp : ∀ x : Σ C, Fin (μ C), x.1 ∈ μ.support := fun x =>
    Finsupp.mem_support_iff.2 x.2.pos.ne'
  refine ⟨fun x => P x.1 x.2, fun x => h.ambientIsotopic (hsupp x) x.2, fun x y hxy =>
    h.inter_subset _ (hsupp x) _ (hsupp y) _ _ ?_, ?_⟩
  · by_contra hne
    obtain ⟨C, i⟩ := x
    obtain ⟨D, j⟩ := y
    obtain ⟨rfl, hij⟩ : C = D ∧ (i : ℕ) = j := by simpa [not_or] using hne
    exact hxy (congrArg _ (Fin.ext hij))
  · ext x
    simp only [mem_copiesDiagram, mem_iUnion]
    constructor
    · rintro ⟨C, -, i, hi, hx⟩
      exact ⟨⟨C, i, hi⟩, hx⟩
    · rintro ⟨y, hx⟩
      exact ⟨y.1, hsupp y, y.2, y.2.2, hx⟩

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Integer laminations are the irreducible diagrams.**  On a compact oriented marked surface, no
component of which is a sphere with exactly one marked point, every integer lamination has parallel
copies; two laminations are isotopic exactly when their copies are, and every irreducible diagram
consists of parallel copies of the curves of a lamination. -/
theorem exists_isParallelCopies (o : Manifold.Orientation I S) (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    (∀ μ, IsIntegerLamination M μ → ∃ K, IsParallelCopies M μ K) ∧
      (∀ μ ν K K', IsIntegerLamination M μ → IsIntegerLamination M ν → IsParallelCopies M μ K →
        IsParallelCopies M ν K' → (LaminationIsotopic M μ ν ↔ AmbientIsotopic M K K')) ∧
      ∀ K, IsIrreducible M K → ∃ μ, IsIntegerLamination M μ ∧ IsParallelCopies M μ K := by
  obtain ⟨P, hP, hiff, hirr⟩ := Checks.MarkedSurface.exists_copiesDiagram o hSM hS
  have hK : ∀ μ K, IsIntegerLamination M μ → IsParallelCopies M μ K →
      AmbientIsotopic M K (copiesDiagram μ (P μ)) := fun μ K hμ hK => by
    have h := isIrreducible_and_mk_eq_bangle hSM.finite hμ hK
    exact ((irreducible_basis hSM hS).2.2 _ _ h.1 (hP μ hμ).2.1).1
      (h.2.trans (hP μ hμ).2.2.symm)
  refine ⟨fun μ hμ => ⟨_, isParallelCopies_copiesDiagram (hP μ hμ).1⟩,
    fun μ ν K K' hμ hν h h' => (hiff μ ν hμ hν).trans ⟨fun hi => ?_, fun hi => ?_⟩, fun K h => ?_⟩
  · exact ((hK μ K hμ h).trans hi).trans (hK ν K' hν h').symm
  · exact ((hK μ K hμ h).symm.trans hi).trans (hK ν K' hν h')
  · obtain ⟨μ, hμ, hi⟩ := hirr K h
    exact ⟨μ, hμ, isParallelCopies_of_ambientIsotopic
      (isParallelCopies_copiesDiagram (hP μ hμ).1) hi.symm⟩

end Surface

/-- **An example**: on the torus the loops `Circle × {exp (2 π i j / k)}`, `j < k`, are `k` parallel
copies of the loop `Circle × {1}`. -/
theorem isParallelCopies_torus {k : ℕ} (hk : 0 < k) :
    IsParallelCopies (∅ : Set (Circle × Circle)) (Finsupp.single {q | q.2 = 1} k)
      {q | ∃ j : Fin k, q.2 = Circle.exp (2 * Real.pi * (j / k))} :=
  (isParallelCopies_single_iff_isBangle isSimpleLoop_torus_loop hk).2 (isBangle_torus_parallel hk)

/-- **Copies of an arc share its ends**: in the plane with the marked points `(-1, 0)` and `(1, 0)`
the parabolas `y = j (1 - x ^ 2)` between these points, `j < k`, are `k` parallel copies of the
segment. -/
theorem isParallelCopies_parabola (k : ℕ) :
    IsParallelCopies {(-1, 0), (1, 0)} (Finsupp.single {p : ℝ × ℝ | |p.1| ≤ 1 ∧ p.2 = 0} k)
      {p : ℝ × ℝ | |p.1| ≤ 1 ∧ ∃ j : Fin k, p.2 = j * (1 - p.1 ^ 2)} := by
  refine isParallelCopies_single_iff.2
    ⟨fun j => {p | |p.1| ≤ 1 ∧ p.2 = j * (1 - p.1 ^ 2)}, fun j => ?_, fun i j hij => ?_, ?_⟩
  · refine ⟨fun t =>
      { toFun := fun p => (p.1, p.2 + t * j * (1 - p.1 ^ 2))
        invFun := fun p => (p.1, p.2 - t * j * (1 - p.1 ^ 2))
        left_inv := fun p => by simp
        right_inv := fun p => by simp }, ?_, ?_, ?_, ?_⟩
    · change Continuous fun x : unitInterval × (ℝ × ℝ) =>
        (x.2.1, x.2.2 + (x.1 : ℝ) * j * (1 - x.2.1 ^ 2))
      fun_prop
    · ext p <;> simp
    · rintro t x (rfl | rfl) <;> simp
    · ext p
      constructor
      · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
        exact ⟨hq, by simp [hq']⟩
      · rintro ⟨hp, hp'⟩
        exact ⟨(p.1, 0), ⟨hp, rfl⟩, Prod.ext rfl (by simp [hp'])⟩
  · rintro ⟨x, y⟩ ⟨⟨-, h1⟩, -, h2⟩
    have h : ((i : ℝ) - j) * ((1 - x) * (1 + x)) = 0 := by linear_combination h2 - h1
    have hne : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 fun e => hij (Fin.ext (Nat.cast_injective e))
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hne) with h | h
    · obtain rfl : x = 1 := by linarith
      exact Or.inr (Prod.ext rfl (by simpa using h1))
    · obtain rfl : x = -1 := by linarith
      exact Or.inl (Prod.ext rfl (by simpa using h1))
  · ext p
    simp

/-- **A non-example**: the loop `{1} × Circle` of the torus is not a copy of the loop
`Circle × {1}`. -/
theorem not_isParallelCopies_torus :
    ¬ IsParallelCopies (∅ : Set (Circle × Circle)) (Finsupp.single {q | q.2 = 1} 1) {q | q.1 = 1} :=
  fun h => not_isBangle_one_torus_axes
    ((isParallelCopies_single_iff_isBangle isSimpleLoop_torus_loop one_pos).1 h)

end Published2.MarkedSurface.ParallelCopiesSanity
