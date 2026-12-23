/-
Tests for surgery along a family of disjoint framed spheres.
-/
import Canon.Published2.Surgery.Family
import Canon.Manifold.Surgery.Sanity
import Canon.Lemmas.Links2.Surgery.SphereHalves
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Tests for `Published2.Surgery.IsFamilySurgery`

* For one framed sphere the notion is `Manifold.FramedSphere.Embedding.IsSurgery`; for the empty
  family the results are the manifolds diffeomorphic to `M`.
* Surgery along a family is surgery along one framed sphere after the other: a framed sphere
  disjoint from the family lies in the result of surgery along the family, and surgery along it
  there is surgery on `M` along the larger family.
* Surgery on one summand of a disjoint union leaves the other alone.
* Closed surfaces: a sphere cut along its equator and closed with discs is two spheres, and not a
  sphere; a sphere cut along its equator and a parallel of it is three spheres.
* Framed spheres with a common point have no simultaneous surgery.
-/

namespace Published2.Surgery.FamilyTests

open scoped Manifold ContDiff Topology
open Set Metric Manifold Manifold.FramedSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {o : Manifold.Orientation I M}

omit [IsManifold I ∞ N] [T2Space N] in
/-- The belt sphere of a handle depends only on the values of the map `i` off the belt sphere. -/
theorem isBeltSphere_congr {k m : ℕ} {S : Embedding o k m} {i j : N → M} {B : Set N}
    (hB : S.IsBeltSphere i B) (hij : EqOn i j Bᶜ) : S.IsBeltSphere j B := by
  cases m with
  | zero => exact hB
  | succ m' =>
    obtain ⟨g, hg, hs, hb, rfl, h⟩ := hB
    refine ⟨g, hg, hs, hb, rfl, fun u v w θ hθ hw => ?_⟩
    rw [← h u v w θ hθ hw]
    refine (hij ?_).symm
    rintro ⟨⟨x, v'⟩, ⟨hx, -⟩, he⟩
    obtain rfl : x = 0 := hx
    have h1 := hg (x₁ := (0, v')) ⟨mem_closedBall_self zero_le_one, mem_univ _⟩
      (x₂ := (θ • (u : EuclideanSpace ℝ (Fin (k + 1))), v)) ⟨by
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg hθ.1.le]
        exact hθ.2, mem_univ _⟩ he
    have h2 := congrArg (fun p => ‖p.1‖) h1
    simp only [norm_zero, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hθ.1.le] at h2
    exact hθ.1.ne h2

/-- A union over an index type with one element. -/
theorem iUnion_eq_default {ι α : Type*} [Unique ι] (B : ι → Set α) : ⋃ a, B a = B default :=
  iSup_unique B

/-- The identification of a surgery can be chosen to carry the belt sphere into the core. -/
theorem exists_mapsTo_core {k m : ℕ} {S : Embedding o k m} {o' : Manifold.Orientation I N}
    {i : N → M} {B : Set N} (hB : S.IsBeltSphere i B) (hi : IsLocalDiffeomorphOn I I ∞ i Bᶜ)
    (hinj : InjOn i Bᶜ)
    (ho : ∀ y ∈ Bᶜ, o'.PreservesAt o i y) (himg : i '' Bᶜ = S.coreᶜ) :
    ∃ j : N → M, EqOn j i Bᶜ ∧ (S.IsBeltSphere j B ∧ MapsTo j B S.core) ∧
      IsLocalDiffeomorphOn I I ∞ j Bᶜ ∧ InjOn j Bᶜ ∧ (∀ y ∈ Bᶜ, o'.PreservesAt o j y) ∧
      j '' Bᶜ = S.coreᶜ := by
  classical
  let c : M := S.toFun (⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  let j : N → M := fun y => if y ∈ B then c else i y
  have hij : EqOn i j Bᶜ := fun y hy => (if_neg hy).symm
  have hev : ∀ y ∈ Bᶜ, i =ᶠ[𝓝 y] j := fun y hy => by
    filter_upwards [hB.isClosed.isOpen_compl.mem_nhds hy] with z hz using hij hz
  refine ⟨j, hij.symm, ⟨isBeltSphere_congr hB hij, fun y hy => ?_⟩,
    fun y => isLocalDiffeomorphAt_congr_of_eventuallyEq (hi y) (hev y y.2), hinj.congr hij,
    fun y hy => (ho y hy).congr_of_eventuallyEq (hev y hy), hij.image_eq.symm.trans himg⟩
  have hj : j y = c := if_pos hy
  exact hj ▸ ⟨_, rfl⟩

/-- For one framed sphere the notion is surgery along it. -/
theorem isFamilySurgery_unique_iff {ι : Type*} [Unique ι] {k m : ι → ℕ}
    (S : ∀ a, Embedding o (k a) (m a)) (o' : Manifold.Orientation I N) :
    IsFamilySurgery S o' ↔ (S default).IsSurgery o' := by
  constructor
  · rintro ⟨-, i, B, hB, hi, hinj, ho, himg⟩
    rw [iUnion_eq_default B] at hi hinj ho himg
    rw [iUnion_eq_default] at himg
    exact ⟨i, B default, (hB default).1, hi, hinj, ho, himg⟩
  · rintro ⟨i, B, hB, hi, hinj, ho, himg⟩
    obtain ⟨j, -, hjB, hj, hjinj, hjo, hjimg⟩ := exists_mapsTo_core hB hi hinj ho himg
    refine ⟨fun a b hab => (hab (Subsingleton.elim a b)).elim, j, fun _ => B, fun a => ?_, ?_⟩
    · obtain rfl := Unique.eq_default a
      exact hjB
    · rw [iUnion_const, iUnion_eq_default]
      exact ⟨hj, hjinj, hjo, hjimg⟩

/-- Surgery along the empty family changes nothing: the results are the oriented manifolds
diffeomorphic to `M` by an orientation-preserving diffeomorphism. -/
theorem isFamilySurgery_isEmpty_iff {ι : Type*} [IsEmpty ι] {k m : ι → ℕ}
    (S : ∀ a, Embedding o (k a) (m a)) (o' : Manifold.Orientation I N) :
    IsFamilySurgery S o' ↔ o.Diffeomorphic o' := by
  constructor
  · rintro ⟨-, i, B, -, hi, hinj, ho, himg⟩
    rw [iUnion_of_empty, compl_empty] at hi hinj ho himg
    rw [iUnion_of_empty, compl_empty, image_univ] at himg
    have hi' := isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.2 hi
    have hbij : Function.Bijective i := ⟨injOn_univ.1 hinj, range_eq_univ.1 himg⟩
    let φ : N ≃ₘ^∞⟮I, I⟯ M := hi'.diffeomorphOfBijective hbij
    have hφ : o'.Preserves o φ := fun y => ho y (mem_univ y)
    exact ⟨φ.symm, hφ.diffeomorph_symm⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨fun a => isEmptyElim a, φ.symm, fun a => isEmptyElim a, fun a => isEmptyElim a,
      fun y => φ.symm.isLocalDiffeomorph y, φ.symm.injective.injOn,
      fun y _ => hφ.diffeomorph_symm y, ?_⟩
    rw [iUnion_of_empty, iUnion_of_empty, compl_empty, compl_empty, image_univ]
    exact φ.symm.surjective.range_eq

/-! ### One surgery after the other -/

omit [IsManifold I ∞ N] [T2Space N] in
/-- A handle can be moved by a map that is an injective local diffeomorphism on a set that holds
the belt sphere and the points over the framed sphere. -/
theorem isBeltSphere_image {P : Type*} [TopologicalSpace P] [ChartedSpace H P] {k m : ℕ}
    {S : Embedding o k m} {i : N → M} {B W : Set N} (hB : S.IsBeltSphere i B) (hBW : B ⊆ W)
    (hSW : i ⁻¹' range S.toFun ⊆ W) {σ : N → P}
    (hσ : ∀ y ∈ W, IsLocalDiffeomorphAt I I ∞ σ y) (hinj : InjOn σ W) {j : P → M}
    (hj : ∀ y ∈ W, j (σ y) = i y) : S.IsBeltSphere j (σ '' B) := by
  cases m with
  | zero =>
    obtain rfl : B = ∅ := hB
    exact image_empty σ
  | succ m' =>
    obtain ⟨g, hg, hs, hb, rfl, h⟩ := hB
    have hW : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
        (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1)), g q ∈ W := by
      rintro ⟨w, v⟩ ⟨hw, -⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · exact hBW ⟨(0, v), ⟨rfl, mem_univ _⟩, rfl⟩
      · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
        have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
        have hu : ‖w‖⁻¹ • w ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
        have hv : ‖w‖ • (v : EuclideanSpace ℝ (Fin (m' + 1))) ∈ closedBall 0 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_norm]
          exact hw1
        have h1 := h ⟨_, hu⟩ v ⟨_, hv⟩ ‖w‖ ⟨hn, hw1⟩ rfl
        rw [smul_inv_smul₀ hn.ne'] at h1
        exact hSW ⟨_, h1.symm⟩
    have hsub : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
        (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1)) ⊆ closedBall 0 1 ×ˢ univ :=
      prod_mono ball_subset_closedBall Subset.rfl
    refine ⟨σ ∘ g, hinj.comp hg hW, fun q hq => ?_, fun q hq => ?_, (image_comp σ g _).symm,
      fun u v w θ hθ hw => ?_⟩
    · exact (hσ _ (hW q (hsub hq))).contMDiffAt.comp_contMDiffWithinAt q (hs q hq)
    · have hgd : MDifferentiableAt ((𝓡 (k + 1)).prod (𝓡 m')) I g q :=
        (hs.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hq)).mdifferentiableAt (by simp)
      have hσd := hσ _ (hW q (hsub hq))
      rw [mfderiv_comp q (hσd.mdifferentiableAt (by simp)) hgd]
      exact (hσd.mfderivToContinuousLinearEquiv (by simp)).bijective.comp (hb q hq)
    · refine (hj _ (hW _ ⟨?_, mem_univ _⟩)).trans (h u v w θ hθ hw)
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hθ.1.le]
      exact hθ.2

omit [IsManifold I ∞ N] [T2Space N] in
/-- A handle is carried to a manifold `P` by the inverse of an injective local diffeomorphism of
an open set of `P` onto a set that holds the handle. -/
theorem isBeltSphere_preimage {P : Type*} [TopologicalSpace P] [ChartedSpace H P] {k m : ℕ}
    {S : Embedding o k m} {i : N → M} {B : Set N} (hB : S.IsBeltSphere i B) {i' : P → N} {U : Set P}
    (hU : IsOpen U) (hi' : IsLocalDiffeomorphOn I I ∞ i' U) (hinj : InjOn i' U)
    (hBU : B ⊆ i' '' U) (hSU : i ⁻¹' range S.toFun ⊆ i' '' U) {j : P → M}
    (hj : ∀ y ∈ U, j y = i (i' y)) : S.IsBeltSphere j (U ∩ i' ⁻¹' B) := by
  rcases isEmpty_or_nonempty P with hP | hP
  · obtain rfl : B = ∅ := subset_empty_iff.1 (hBU.trans (by
      rintro _ ⟨y, -⟩
      exact isEmptyElim y))
    cases m with
    | zero => exact eq_empty_of_isEmpty _
    | succ m' =>
      obtain ⟨g, -, -, -, h, -⟩ := hB
      have hv : g (0, ⟨EuclideanSpace.single 0 1, by simp⟩) ∈ g '' ({0} ×ˢ univ) :=
        mem_image_of_mem g ⟨mem_singleton _, mem_univ _⟩
      rw [← h] at hv
      exact hv.elim
  · obtain ⟨σ, hσ, hσd⟩ := SphereHalves.exists_inverse hU hi' hinj
    have hB' : U ∩ i' ⁻¹' B = σ '' B := by
      ext y
      constructor
      · rintro ⟨hy, hyB⟩
        exact ⟨i' y, hyB, hσ y hy⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨y, hy, rfl⟩ := hBU hz
        rw [hσ y hy]
        exact ⟨hy, hz⟩
    rw [hB']
    refine isBeltSphere_image hB hBU hSU ?_ ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hσd y hy
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
      rw [hσ y hy, hσ z hz] at h
      rw [h]
    · rintro _ ⟨y, hy, rfl⟩
      rw [hσ y hy]
      exact hj y hy

/-- A handle glued along a framed sphere `T` in `N` is glued along its image under a map of `N`. -/
theorem isBeltSphere_comp {P : Type*} {_ : TopologicalSpace P} {_ : ChartedSpace H P} {k m : ℕ}
    {o' : Manifold.Orientation I N} {T : Embedding o' k m} {S : Embedding o k m} {i : N → M}
    {i' : P → N} {B : Set P} (hB : T.IsBeltSphere i' B) (hTS : ∀ p, i (T.toFun p) = S.toFun p) :
    S.IsBeltSphere (i ∘ i') B := by
  cases m with
  | zero => exact hB
  | succ m' =>
    obtain ⟨g, hg, hs, hb, hgB, h⟩ := hB
    exact ⟨g, hg, hs, hb, hgB, fun u v w θ hθ hw =>
      (congrArg i (h u v w θ hθ hw)).trans (hTS (u, w))⟩

/-- The family of framed spheres with one more member. -/
def cons {ι : Type*} {k m : ι → ℕ} {k' m' : ℕ} (T : Embedding o k' m')
    (S : ∀ a, Embedding o (k a) (m a)) : ∀ a : Option ι, Embedding o (a.elim k' k) (a.elim m' m)
  | none => T
  | some a => S a

/-- Surgery along one more framed sphere: the parts of a surgery on `M` along a family and a surgery
on its result `N` along `T` give a surgery on `M` along the family together with the image `S'` of
`T`. -/
theorem isFamilySurgery_cons {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] [T2Space P] {ι : Type*} [Finite ι] {k m : ι → ℕ}
    {S : ∀ a, Embedding o (k a) (m a)} {o' : Manifold.Orientation I N} {i : N → M} {B : ι → Set N}
    (hd : Pairwise fun a b => Disjoint (range (S a).toFun) (range (S b).toFun))
    (hB : ∀ a, (S a).IsBeltSphere i (B a) ∧ MapsTo i (B a) (S a).core)
    (hi : IsLocalDiffeomorphOn I I ∞ i (⋃ a, B a)ᶜ) (hinj : InjOn i (⋃ a, B a)ᶜ)
    (ho : ∀ y ∈ (⋃ a, B a)ᶜ, o'.PreservesAt o i y)
    (himg : i '' (⋃ a, B a)ᶜ = (⋃ a, (S a).core)ᶜ) {k' m' : ℕ} {S' : Embedding o k' m'}
    {T : Embedding o' k' m'} (hS' : ∀ a, Disjoint (range S'.toFun) (range (S a).toFun))
    (hT : ∀ p, T.toFun p ∉ ⋃ a, B a) (hTS : ∀ p, i (T.toFun p) = S'.toFun p)
    {o'' : Manifold.Orientation I P} (h : T.IsSurgery o'') : IsFamilySurgery (cons S' S) o'' := by
  classical
  obtain ⟨i', B', hB', hi', hinj', ho', himg'⟩ := h
  have hc' : IsClosed B' := hB'.isClosed
  have hc : IsClosed (⋃ a, B a) := isClosed_iUnion_of_finite fun a => (hB a).1.isClosed
  let c : M := S'.toFun (⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  let j : P → M := fun y => if y ∈ B' then c else i (i' y)
  have hj : ∀ y ∈ B'ᶜ, j y = i (i' y) := fun y hy => if_neg hy
  have hj' : ∀ y ∈ B', j y = c := fun y hy => if_pos hy
  have hev : ∀ y ∈ B'ᶜ, i ∘ i' =ᶠ[𝓝 y] j := fun y hy => by
    filter_upwards [hc'.isOpen_compl.mem_nhds hy] with z hz using (hj z hz).symm
  have hcore : ∀ {y}, y ∈ T.core → i y ∈ S'.core ∧ y ∉ ⋃ a, B a := by
    rintro _ ⟨u, rfl⟩
    exact ⟨⟨u, (hTS _).symm⟩, hT _⟩
  have hdisj : ∀ {x a}, x ∈ S'.core → x ∉ range (S a).toFun := by
    rintro _ a ⟨u, rfl⟩ h
    exact (hS' a).le_bot ⟨mem_range_self _, h⟩
  let B'' : Option ι → Set P := fun a => a.elim B' fun a => B'ᶜ ∩ i' ⁻¹' B a
  have hB'' : (⋃ a, B'' a)ᶜ = B'ᶜ ∩ i' ⁻¹' (⋃ a, B a)ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_iUnion, Option.exists, B'', Option.elim, mem_inter_iff,
      mem_preimage, not_or, not_exists]
    exact and_congr_right fun hy => forall_congr' fun a => by simp [hy]
  refine ⟨?_, j, B'', ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | a) (_ | b) hab
    · exact (hab rfl).elim
    · exact hS' b
    · exact (hS' a).symm
    · exact hd fun h => hab (congrArg some h)
  · rintro (_ | a)
    · exact ⟨isBeltSphere_congr (isBeltSphere_comp hB' hTS) fun y hy => (hj y hy).symm,
        fun y hy => (hj' y hy).symm ▸ ⟨_, rfl⟩⟩
    · refine ⟨isBeltSphere_preimage (hB a).1 hc'.isOpen_compl hi' hinj' ?_ ?_ hj, ?_⟩
      · rw [himg']
        exact fun y hy h => (hcore h).2 (mem_iUnion.2 ⟨a, hy⟩)
      · rw [himg']
        exact fun y hy h => hdisj (hcore h).1 hy
      · rintro y ⟨hy, hya⟩
        rw [hj y hy]
        exact (hB a).2 hya
  · rw [hB'']
    rintro ⟨y, hy, hya⟩
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hi' ⟨y, hy⟩).comp I M (hi ⟨i' y, hya⟩)) (hev y hy)
  · rw [hB'']
    rintro y ⟨hy, hya⟩ z ⟨hz, hza⟩ h
    rw [hj y hy, hj z hz] at h
    exact hinj' hy hz (hinj hya hza h)
  · rw [hB'']
    rintro y ⟨hy, hya⟩
    exact ((ho _ hya).comp (ho' y hy) ((hi ⟨i' y, hya⟩).mdifferentiableAt (by simp))
      ((hi' ⟨y, hy⟩).mdifferentiableAt (by simp))).congr_of_eventuallyEq (hev y hy)
  · rw [hB'', iUnion_option, compl_union]
    change _ = S'.coreᶜ ∩ (⋃ a, (S a).core)ᶜ
    rw [← himg]
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hya⟩, rfl⟩
      rw [hj y hy]
      refine ⟨?_, mem_image_of_mem i hya⟩
      rintro ⟨u, hu⟩
      have h1 : i' y ∈ T.coreᶜ := himg' ▸ mem_image_of_mem i' hy
      exact h1 ⟨u, hinj (hT _) hya ((hTS _).trans hu)⟩
    · rintro ⟨hx, z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ : z ∈ i' '' B'ᶜ := himg' ▸ fun h => hx (hcore h).1
      exact ⟨y, ⟨hy, hz⟩, hj y hy⟩

/-- A smooth map of `ℝᵐ` into a given neighbourhood of the closed unit ball that is the identity
near that ball. -/
theorem exists_shrink {m : ℕ} {v : Set (EuclideanSpace ℝ (Fin m))} (hv : IsOpen v)
    (h : closedBall 0 1 ⊆ v) :
    ∃ r : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m), ContDiff ℝ ∞ r ∧ (∀ w, r w ∈ v) ∧
      ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, r =ᶠ[𝓝 w] id := by
  obtain ⟨δ, hδ, hδv⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open hv h
  rw [thickening_closedBall hδ zero_le_one] at hδv
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
    ⟨1 + δ / 2, 1 + δ, by positivity, by linarith⟩
  refine ⟨fun w => χ w • w, χ.contDiff.smul contDiff_id, fun w => hδv ?_, fun w hw => ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hw : ‖w‖ < 1 + δ
    · calc χ w * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg w)
        _ < δ + 1 := by linarith
    · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.1 hw), zero_mul]
      positivity
  · have hw' : w ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (1 + δ / 2) :=
      closedBall_subset_ball (by linarith) hw
    filter_upwards [isOpen_ball.mem_nhds hw'] with z hz
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul, id]

/-- A framed sphere in an open set is carried to a framed sphere by an injective local
diffeomorphism of that set that preserves orientation. -/
theorem exists_embedding_comp {k m : ℕ} (S : Embedding o k m) {o' : Manifold.Orientation I N}
    {U : Set M} (hU : IsOpen U) (hS : ∀ p, S.toFun p ∈ U) {σ : M → N}
    (hσ : ∀ x ∈ U, IsLocalDiffeomorphAt I I ∞ σ x) (ho : ∀ x ∈ U, o.PreservesAt o' σ x)
    (hinj : InjOn σ U) : ∃ T : Embedding o' k m, ∀ p, T.toFun p = σ (S.toFun p) := by
  obtain ⟨F, hF, hFS, hFo⟩ := S.exists_extension'
  obtain ⟨u, v, -, hv, hu1, hv1, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) (hU.preimage hF.continuous)
    (fun p hp => mem_preimage.2 ((hFS (p.1, ⟨p.2, hp.2⟩)).symm ▸ hS (p.1, ⟨p.2, hp.2⟩)))
  obtain ⟨r, hr, hrv, hrid⟩ := exists_shrink hv hv1
  have hFr : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m),
      F (p.1, r p.2) ∈ U := fun p =>
    huv (a := (p.1, r p.2)) ⟨hu1 (mem_univ _), hrv p.2⟩
  refine ⟨⟨fun p => σ (S.toFun p), fun p q h => S.injective' (hinj (hS p) (hS q) h),
    fun p => σ (F (p.1, r p.2)), fun p => ?_, fun p => ?_, fun p => ?_⟩, fun _ => rfl⟩
  · refine (hσ _ (hFr p)).contMDiffAt.comp p ?_
    exact (hF.comp (contMDiff_fst.prodMk (hr.contMDiff.comp contMDiff_snd))) p
  · change σ (F (p.1, r p.2)) = _
    rw [(hrid p.2 p.2.2).self_of_nhds]
    exact congrArg σ (hFS p)
  · have h1 := hσ _ (hS p)
    have h2 := ho _ (hS p)
    rw [← hFS p] at h1 h2
    refine ((Manifold.Orientation.preservesAt_neg_neg_iff.2 h2).comp (hFo p)
      (h1.mdifferentiableAt (by simp)) (hF.mdifferentiable (by simp) _)).congr_of_eventuallyEq ?_
    have h3 := (continuous_snd.tendsto ((p.1, (p.2 : EuclideanSpace ℝ (Fin m))) :
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × _)).eventually (hrid p.2 p.2.2)
    filter_upwards [h3] with q hq
    change σ (F q) = σ (F (q.1, r q.2))
    rw [hq]
    rfl

/-- Simultaneous surgery is surgery along one framed sphere after the other.  Let `N` be the result
of surgery on `M` along a family, and let `S'` be a further framed sphere in `M` that is disjoint
from the family.  Then `S'` is also a framed sphere `T` in `N`, and each result of surgery on `N`
along `T` is a result of surgery on `M` along the family with `S'` added. -/
theorem exists_successive {ι : Type*} [Finite ι] {k m : ι → ℕ} {S : ∀ a, Embedding o (k a) (m a)}
    {o' : Manifold.Orientation I N} (h : IsFamilySurgery S o') {k' m' : ℕ} (S' : Embedding o k' m')
    (hS' : ∀ a, Disjoint (range S'.toFun) (range (S a).toFun)) :
    ∃ T : Embedding o' k' m', ∀ {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
      [IsManifold I ∞ P] [T2Space P] (o'' : Manifold.Orientation I P),
      T.IsSurgery o'' → IsFamilySurgery (cons S' S) o'' := by
  obtain ⟨hd, i, B, hB, hi, hinj, ho, himg⟩ := h
  have hc : IsClosed (⋃ a, B a) := isClosed_iUnion_of_finite fun a => (hB a).1.isClosed
  have hK : IsOpen (⋃ a, (S a).core)ᶜ := by
    rw [← himg, isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    rw [← hi.isLocalHomeomorphOn.map_nhds_eq hy]
    exact Filter.image_mem_map (hc.isOpen_compl.mem_nhds hy)
  have hSK : ∀ p, S'.toFun p ∈ (⋃ a, (S a).core)ᶜ := fun p h => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    exact (hS' a).le_bot ⟨mem_range_self p, (S a).core_subset_range ha⟩
  have : Nonempty N := by
    obtain ⟨y, -, -⟩ := himg.symm ▸ hSK (⟨EuclideanSpace.single 0 1, by simp⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
    exact ⟨y⟩
  obtain ⟨σ, hσ, hσd⟩ := SphereHalves.exists_inverse hc.isOpen_compl hi hinj
  have hσ' : ∀ x ∈ (⋃ a, (S a).core)ᶜ, σ x ∈ (⋃ a, B a)ᶜ ∧ i (σ x) = x ∧
      IsLocalDiffeomorphAt I I ∞ σ x ∧ o.PreservesAt o' σ x := by
    rw [← himg]
    rintro _ ⟨y, hy, rfl⟩
    rw [hσ y hy]
    refine ⟨hy, rfl, hσd y hy, (ho y hy).of_comp_right ?_ ((hσd y hy).mdifferentiableAt (by simp))
      ((hi ⟨y, hy⟩).mdifferentiableAt (by simp))⟩
    refine (o'.preservesAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hy] with z hz using (hσ z hz).symm
  obtain ⟨T, hT⟩ := exists_embedding_comp S' hK hSK (fun x hx => (hσ' x hx).2.2.1)
    (fun x hx => (hσ' x hx).2.2.2) fun x hx y hy h => by
      rw [← (hσ' x hx).2.1, ← (hσ' y hy).2.1, h]
  refine ⟨T, fun o'' => isFamilySurgery_cons hd hB hi hinj ho himg hS' (fun p => ?_) fun p => ?_⟩
  · rw [hT]
    exact (hσ' _ (hSK p)).1
  · rw [hT]
    exact (hσ' _ (hSK p)).2.1

/-! ### A sphere cut along parallel circles -/

/-- Surgery on one summand of a disjoint union leaves the other summand alone. -/
theorem isSurgery_inl {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
    [T2Space M'] {u : Manifold.Orientation I M'} {k m : ℕ} {S : Embedding o k m}
    {T : Embedding (o.sum u) k m} (hT : ∀ p, Sum.inl (S.toFun p) = T.toFun p)
    {o' : Manifold.Orientation I N} (h : S.IsSurgery o') : T.IsSurgery (o'.sum u) := by
  obtain ⟨i, B, hB, hi, hinj, ho, himg⟩ := h
  have hmem : ∀ {y : N}, Sum.inl y ∈ (Sum.inl '' B : Set (N ⊕ M'))ᶜ ↔ y ∈ Bᶜ := by
    intro y
    simp
  have hcore : T.core = Sum.inl '' S.core := by
    rw [Embedding.core, Embedding.core, ← range_comp]
    exact congrArg range (funext fun u => (hT _).symm)
  refine ⟨Sum.map i id, Sum.inl '' B, ?_, ?_, ?_, ?_, ?_⟩
  · exact isBeltSphere_image (isBeltSphere_comp hB hT) (subset_univ B) (subset_univ _)
      (fun y _ => isLocalDiffeomorphAt_inl y) Sum.inl_injective.injOn fun y _ => rfl
  · rintro ⟨y | y, hy⟩
    · exact isLocalDiffeomorphAt_sumMap_inl_iff.2 (hi ⟨y, hmem.1 hy⟩)
    · exact isLocalDiffeomorphAt_sumMap_inr_iff.2 ((Diffeomorph.refl I M' ∞).isLocalDiffeomorph y)
  · rintro (y | y) hy (z | z) hz h
    · exact congrArg Sum.inl (hinj (hmem.1 hy) (hmem.1 hz) (Sum.inl_injective h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Sum.inr_injective h)
  · rintro (y | y) hy
    · exact (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ _).2 (ho y (hmem.1 hy))
    · exact (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ _).2 (u.preservesAt_id y)
  · rw [hcore]
    ext x
    constructor
    · rintro ⟨y | y, hy, rfl⟩ ⟨z, hz, h⟩
      · have h1 : i y ∈ S.coreᶜ := himg ▸ mem_image_of_mem i (hmem.1 hy)
        exact h1 (Sum.inl_injective h ▸ hz)
      · exact Sum.inl_ne_inr h
    · intro hx
      rcases x with x | x
      · obtain ⟨y, hy, rfl⟩ : x ∈ i '' Bᶜ := himg ▸ fun h => hx ⟨x, h, rfl⟩
        exact ⟨Sum.inl y, hmem.2 hy, rfl⟩
      · exact ⟨Sum.inr x, by simp, rfl⟩

open SphereHalves in
/-- Example (closed surfaces, for `k = 1`).  A sphere `Sᵏ⁺¹` is cut along its equator and each side
is closed with a disc: the result is two spheres. -/
theorem exists_isSurgery_equator {k : ℕ} (hk : 0 < k)
    (o : Manifold.Orientation (𝓡 (k + 1)) (Sph (k + 1))) :
    ∃ (S : Embedding o k 1) (o₁ o₂ : Manifold.Orientation (𝓡 (k + 1)) (Sph (k + 1))),
      S.core = {p : Sph (k + 1) | (p : EuclideanSpace ℝ (Fin (k + 2))) 0 = 0} ∧
        S.IsSurgery (o₁.sum o₂) := by
  obtain ⟨A, S, hS⟩ := exists_band hk o
  obtain ⟨o₁, o₂, i, -, hB, hi, hinj, ho, himg⟩ := exists_surgery S A hS
  exact ⟨S, o₁, o₂, core_eq_equator S A hS, i, _, hB, hi, hinj, ho, himg⟩

open SphereHalves in
/-- Example (closed surfaces, for `k = 1`).  A sphere `Sᵏ⁺¹` is cut along two disjoint spheres of
dimension `k`, its equator and a parallel of it, and the four sides are closed with discs: the
result is three spheres. -/
theorem exists_isFamilySurgery_parallels {k : ℕ} (hk : 0 < k)
    (o : Manifold.Orientation (𝓡 (k + 1)) (Sph (k + 1))) :
    ∃ (S S' : Embedding o k 1) (o₁ o₂ o₃ : Manifold.Orientation (𝓡 (k + 1)) (Sph (k + 1))),
      S.core = {p : Sph (k + 1) | (p : EuclideanSpace ℝ (Fin (k + 2))) 0 = 0} ∧
        IsFamilySurgery (cons S' fun _ : Unit => S) ((o₁.sum o₂).sum o₃) := by
  obtain ⟨A, S, hS⟩ := exists_band hk o
  obtain ⟨o₁, o₂, i₀, hhalf₀, hB₀, hi₀, hinj₀, ho₀, himg₀⟩ := exists_surgery S A hS
  obtain ⟨i, hii₀, hB, hi, hinj, ho, himg⟩ := exists_mapsTo_core hB₀ hi₀ hinj₀ ho₀ himg₀
  obtain ⟨A', T₀, hT₀⟩ := exists_band hk o₁
  obtain ⟨o₃, o₄, i', -, hB', hi', hinj', ho', himg'⟩ := exists_surgery T₀ A' hT₀
  obtain ⟨T, hT⟩ := exists_embedding_comp T₀ (o' := o₁.sum o₂) isOpen_univ (fun _ => mem_univ _)
    (fun x _ => isLocalDiffeomorphAt_inl x) (fun x _ => Manifold.Orientation.preserves_inl o₁ o₂ x)
    Sum.inl_injective.injOn
  have hT' : T.IsSurgery ((o₃.sum o₄).sum o₂) :=
    isSurgery_inl (fun p => (hT p).symm) ⟨i', _, hB', hi', hinj', ho', himg'⟩
  have hball : ∀ w : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (1 / 2 * (w : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 ≤ 1 / 4 := fun w => by
    have hw := mem_closedBall_zero_iff.1 w.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs] at hw
    have := (sq_le_one_iff_abs_le_one _).2 hw
    linarith
  have hlow : ∀ q, (T₀.toFun q : EuclideanSpace ℝ (Fin (k + 2))) 0 ^ 2 ≤ 1 / 5 := fun q => by
    have hq := hball q.2
    rw [hT₀, band_zero, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    linarith
  have hTB : ∀ q, T.toFun q ∈ (centres (k + 1))ᶜ := fun q h => by
    rw [hT] at h
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin (k + 2)) => y 0) h
    have h2 := hlow q
    simp only [Sum.elim_inl, PiLp.neg_apply, pole_zero] at h1
    rw [h1] at h2
    norm_num at h2
  obtain ⟨S', hS'⟩ := exists_embedding_comp T hB.1.isClosed.isOpen_compl hTB
    (fun x hx => hi ⟨x, hx⟩) ho hinj
  refine ⟨S, S', o₃, o₄, o₂, core_eq_equator S A hS, ?_⟩
  refine isFamilySurgery_cons (i := i) (B := fun _ => centres (k + 1))
    (fun a b hab => (hab rfl).elim) (fun _ => hB) ?_ ?_ ?_ ?_ (fun _ => ?_) ?_
    (fun p => (hS' p).symm) hT'
  · rwa [iUnion_const]
  · rwa [iUnion_const]
  · rwa [iUnion_const]
  · rwa [iUnion_const, iUnion_const]
  · rw [disjoint_iff_forall_ne]
    rintro _ ⟨q, rfl⟩ _ ⟨p, rfl⟩ h
    obtain ⟨x, hx, hxq⟩ : T.toFun q ∈ halves '' {p | (p : EuclideanSpace ℝ (Fin (k + 2))) 0 = 0}ᶜ :=
      halves_image ▸ hTB q
    have hxp : x = S.toFun p := by
      rw [← h, hS' q, ← hxq, hii₀ (hxq ▸ hTB q), hhalf₀ x hx]
    have hd : double x = T₀.toFun q := by
      rw [hT, halves] at hxq
      split_ifs at hxq
      exact Sum.inl_injective hxq
    have h1 := hlow q
    have h2 := hball p.2
    rw [← hd, hxp, hS, double_band, cap_apply_zero, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
    nlinarith
  · rwa [iUnion_const]

/-! ### What is not the result -/

/-- Non-example.  Framed spheres with a common point cannot be cut out at the same time. -/
theorem not_isFamilySurgery_twice {k m : ℕ} (S : Embedding o k m) (o' : Manifold.Orientation I N) :
    ¬ IsFamilySurgery (fun _ : Bool => S) o' := fun h =>
  disjoint_left.1 (h.1 Bool.false_ne_true) (mem_range_self
    (⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) (mem_range_self _)

open SphereHalves in
/-- A sphere of dimension at least two without two points is connected. -/
theorem isPreconnected_compl_pair {k : ℕ} (hk : 0 < k) (a b : Sph (k + 1)) :
    IsPreconnected ({a, b}ᶜ : Set (Sph (k + 1))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 2))
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hk
  let σ := stereographic' (k + 1) a
  have hs : σ.source = {a}ᶜ := stereographic'_source a
  have ht : σ.target = univ := stereographic'_target a
  have himg : σ.symm '' (univ \ σ '' ({b} ∩ σ.source)) = {a, b}ᶜ := by
    ext y
    constructor
    · rintro ⟨w, ⟨-, hw⟩, rfl⟩ h
      have hmem : σ.symm w ∈ σ.source := σ.map_target (ht ▸ mem_univ w)
      rcases h with h | h
      · exact (hs ▸ hmem : σ.symm w ∈ ({a}ᶜ : Set _)) h
      · exact hw ⟨_, ⟨h, hmem⟩, σ.right_inv (ht ▸ mem_univ w)⟩
    · intro hy
      have hmem : y ∈ σ.source := hs ▸ fun h => hy (Or.inl h)
      refine ⟨σ y, ⟨mem_univ _, ?_⟩, σ.left_inv hmem⟩
      rintro ⟨z, ⟨hz, hzs⟩, h⟩
      exact hy (Or.inr (σ.injOn hzs hmem h ▸ hz))
  rw [← himg]
  refine IsPreconnected.image ?_ _ (σ.continuousOn_symm.mono fun w _ => ht ▸ mem_univ w)
  rw [← compl_eq_univ_sdiff]
  have hc : (σ '' ({b} ∩ σ.source)).Countable :=
    ((countable_singleton b).mono inter_subset_left).image σ
  exact (hc.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected

open SphereHalves in
/-- Non-example.  Cutting a sphere of dimension at least two along its equator and closing the two
sides does not give a sphere again: a sphere without the two points of the belt sphere is connected,
but the sphere without its equator is not. -/
theorem not_isSurgery_equator_self {k : ℕ} (hk : 0 < k)
    {o : Manifold.Orientation (𝓡 (k + 1)) (Sph (k + 1))} (S : Embedding o k 1)
    (hS : S.core = {p : Sph (k + 1) | (p : EuclideanSpace ℝ (Fin (k + 2))) 0 = 0})
    (o' : Manifold.Orientation (𝓡 (k + 1)) (Sph (k + 1))) : ¬ S.IsSurgery o' := by
  rintro ⟨i, B, ⟨g, -, -, -, rfl, -⟩, hi, -, -, himg⟩
  have hB : g '' ({0} ×ˢ univ) = {g (0, sphereZeroPos), g (0, sphereZeroNeg)} := by
    rw [← image_pair]
    refine congrArg (image g) (Subset.antisymm ?_ ?_)
    · rintro ⟨w, v⟩ ⟨hw, -⟩
      obtain rfl : w = 0 := hw
      rcases coe_sphere_zero_apply_eq_one_or v with hv | hv
      · exact Or.inl (Prod.ext rfl (sphere_zero_ext (by rw [hv, coe_sphereZeroPos_apply])))
      · exact Or.inr (Prod.ext rfl (sphere_zero_ext (by rw [hv, coe_sphereZeroNeg_apply])))
    · rintro _ (rfl | rfl) <;> exact ⟨rfl, mem_univ _⟩
  rw [hB] at hi himg
  have h1 : IsPreconnected S.coreᶜ := himg ▸ (isPreconnected_compl_pair hk _ _).image i
    hi.contMDiffOn.continuousOn
  have hm : ∀ p : Sph (k + 1), (p : EuclideanSpace ℝ (Fin (k + 2))) 0 ≠ 0 → p ∈ S.coreᶜ :=
    fun p hp h => by
      rw [hS] at h
      exact hp h
  have h2 : (0 : ℝ) ∈ (fun p : Sph (k + 1) => (p : EuclideanSpace ℝ (Fin (k + 2))) 0) '' S.coreᶜ :=
    (h1.image _ continuous_zero.continuousOn).Icc_subset
      ⟨cap 0, hm _ (by simp [cap_zero]), rfl⟩ ⟨-cap 0, hm _ (by simp [cap_zero]), rfl⟩
      ⟨by simp [cap_zero], by simp [cap_zero]⟩
  obtain ⟨p, hp, hp0⟩ := h2
  rw [hS] at hp
  exact hp hp0

end Published2.Surgery.FamilyTests
