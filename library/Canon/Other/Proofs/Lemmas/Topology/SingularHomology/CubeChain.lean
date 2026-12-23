import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LocalBall
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism
import Mathlib.Topology.Order.ProjIcc

/-!
# The fundamental chain of a cube

The cube `[0, 1]ᴺ` carries the chain obtained by iterating straight prisms. Its boundary is the
signed sum of the chains of its facets, modulo the chains missing the centre it generates, and
modulo the chains missing the centres of finitely many disjoint sub-boxes it is the sum of the
chains of these boxes.
-/

noncomputable section

open Set Metric

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A cycle modulo the chains missing two disjoint closed sets that is null for each of them is
null for their union. -/
theorem IsNullAway.union_of_disjoint {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) {z : singularChains X n} (ha : IsNullAway A z) (hb : IsNullAway B z) :
    IsNullAway (A ∪ B) z := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  rw [← neg_sub, neg_mem_iff] at ha hb
  have hab : IsNullAway (A ∩ B) (a - b) := by
    rw [disjoint_iff_inter_eq_empty.1 hAB]
    exact isNullAway_empty _
  obtain ⟨c, hc, -, -⟩ := hab.exists_glue hA hB ha hb
  exact ⟨c, by rwa [← neg_sub, neg_mem_iff]⟩

/-- A chain that is null away from every point of a finite set is null away from the set. -/
theorem IsNullAway.of_finite [T1Space X] {P : Set X} (hP : P.Finite) {z : singularChains X n}
    (h : ∀ p ∈ P, IsNullAway {p} z) : IsNullAway P z := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact isNullAway_empty z
  | @insert p Q hp hQ ih =>
    rw [Set.insert_eq]
    exact (h p (mem_insert _ _)).union_of_disjoint isClosed_singleton hQ.isClosed
      (disjoint_singleton_left.2 hp) (ih fun q hq => h q (mem_insert_of_mem _ hq))

/-- The straight prisms are natural in the space. -/
theorem pushChain_prismChain (f : C(X, Y)) (h : ℝ) (c : singularChains X n) :
    pushChain (f.prodMap (ContinuousMap.id ℝ)) (n + 1) (prismChain X h n c) =
      prismChain Y h n (pushChain f n c) := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (pushChain (f.prodMap (ContinuousMap.id ℝ)) (n + 1)).comp (prismChain X h n))
    (g := (prismChain Y h n).comp (pushChain f n)) fun τ => ?_) c
  simp only [AddMonoidHom.comp_apply, prismChain_toChain, pushChain_toChain,
    FiniteGauge.prismSum, map_sum, map_zsmul]
  rfl

/-- The boundary of a prism over a chain of degree zero. -/
theorem singularBoundary_prismChain_zero (h : ℝ) (c : singularChains X 0) :
    singularBoundary (X × ℝ) 0 (prismChain X h 0 c) =
      pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ h)) 0 c -
      pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ (0 : ℝ))) 0 c := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary (X × ℝ) 0).comp (prismChain X h 0))
    (g := pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ h)) 0 -
      pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ (0 : ℝ))) 0) fun τ => ?_) c
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, prismChain_toChain,
    FiniteGauge.prismSum_zero, singularBoundary_prismSimplex, pushChain_toChain,
    FiniteGauge.tupleCoboundary]
  rw [show (∑ j : Fin 2, _) = _ from Fin.sum_univ_two _]
  show _ = SingularSimplex.toChain (τ.prodMk (ContinuousMap.const _ h)) -
    SingularSimplex.toChain (τ.prodMk (ContinuousMap.const _ 0))
  rw [← prismSimplex_levelVertices, ← prismSimplex_levelVertices]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_zsmul]
  rw [← sub_eq_add_neg]
  refine congrArg₂ (fun v w => (prismSimplex τ v).toChain - (prismSimplex τ w).toChain) ?_ ?_ <;>
    funext i <;> fin_cases i <;> rfl

/-- The prism of height one over a chain in `A` lies over `A` and between the heights zero and
one. -/
theorem prismChain_one_mem_chainsWithin {A : Set X} {c : singularChains X n}
    (hc : c ∈ chainsWithin A n) :
    prismChain X 1 n c ∈ chainsWithin (A ×ˢ Icc (0 : ℝ) 1) (n + 1) := by
  refine map_mem_of_mem_chainsOf _ (fun τ hτ => ?_) hc
  rw [prismChain_toChain]
  refine sum_mem fun i _ => zsmul_mem (toChain_mem_chainsOf ?_) _
  rintro _ ⟨t, rfl⟩
  refine ⟨hτ ⟨_, rfl⟩, straightSimplex_mem (convex_Icc 0 1) (fun j => ?_) t⟩
  simp only [Function.comp_apply, FiniteGauge.prismVertices, levelVertices]
  split_ifs <;> simp

/-- The map putting the prism coordinate first. -/
def consMap (N : ℕ) : C((Fin N → ℝ) × ℝ, Fin (N + 1) → ℝ) :=
  ⟨fun p => Fin.cons p.2 p.1, continuous_pi fun i => by
    cases i using Fin.cases with
    | zero => simpa using continuous_snd
    | succ i => simpa using (continuous_apply i).comp' continuous_fst⟩

/-- The facet of the cube on which coordinate number `i` has the value `ε`. -/
def facetMap (N : ℕ) (i : Fin (N + 1)) (ε : ℝ) : C(Fin N → ℝ, Fin (N + 1) → ℝ) :=
  ⟨fun x => i.insertNth ε x, continuous_pi fun j => by
    cases j using Fin.succAboveCases i with
    | x => simpa using continuous_const
    | p k => simpa using continuous_apply k⟩

theorem facetMap_apply_same (N : ℕ) (i : Fin (N + 1)) (ε : ℝ) (x : Fin N → ℝ) :
    facetMap N i ε x i = ε := by
  simp [facetMap]

/-- The fundamental chain of the cube `[0, 1]ᴺ`: a point for `N = 0`, and the straight prism over
the chain of one dimension less for the following `N`. -/
def cubeChain : ∀ N : ℕ, singularChains (Fin N → ℝ) N
  | 0 => SingularSimplex.toChain (ContinuousMap.const _ 0)
  | N + 1 => pushChain (consMap N) (N + 1) (prismChain (Fin N → ℝ) 1 N (cubeChain N))

/-- The fundamental chain lies in the cube. -/
theorem cubeChain_mem_chainsWithin : ∀ N, cubeChain N ∈ chainsWithin (Icc (0 : Fin N → ℝ) 1) N
  | 0 => toChain_mem_chainsOf (by
      rintro _ ⟨t, rfl⟩
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩)
  | N + 1 => by
    refine pushChain_mem_chainsWithin _ ?_
      (prismChain_one_mem_chainsWithin (cubeChain_mem_chainsWithin N))
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> cases i using Fin.cases with
      | zero => simp [consMap, hs.1, hs.2]
      | succ i =>
        first
        | simpa [consMap] using hx.1 i
        | simpa [consMap] using hx.2 i

theorem consMap_comp_level (N : ℕ) (ε : ℝ) :
    (consMap N).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ ε)) =
      facetMap N 0 ε :=
  ContinuousMap.ext fun x => (Fin.insertNth_zero' ε x).symm

theorem consMap_comp_facetMap (N : ℕ) (i : Fin (N + 1)) (ε : ℝ) :
    (consMap (N + 1)).comp ((facetMap N i ε).prodMap (ContinuousMap.id ℝ)) =
      (facetMap (N + 1) i.succ ε).comp (consMap N) :=
  ContinuousMap.ext fun p => (Fin.insertNth_succ_cons i ε p.2 p.1).symm

/-- The boundary of the fundamental chain: the signed sum of the chains of its facets. -/
theorem singularBoundary_cubeChain : ∀ N, singularBoundary _ N (cubeChain (N + 1)) =
    ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) •
      (pushChain (facetMap N i 1) N (cubeChain N) - pushChain (facetMap N i 0) N (cubeChain N))
  | 0 => by
    rw [show cubeChain (0 + 1) = pushChain (consMap 0) 1 (prismChain (Fin 0 → ℝ) 1 0 (cubeChain 0))
        from rfl, ← pushChain_singularBoundary, singularBoundary_prismChain_zero, map_sub,
      ← pushChain_comp, ← pushChain_comp, consMap_comp_level, consMap_comp_level]
    simp
  | N + 1 => by
    rw [cubeChain, ← pushChain_singularBoundary, singularBoundary_prismChain, map_sub, map_sub,
      ← pushChain_comp, ← pushChain_comp, consMap_comp_level, consMap_comp_level,
      singularBoundary_cubeChain N, Fin.sum_univ_succ (n := N + 1)]
    simp only [Fin.val_zero, pow_zero, one_smul, map_sum, map_zsmul, map_sub, Fin.val_succ,
      ← pushChain_prismChain, ← pushChain_comp, consMap_comp_facetMap]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [pushChain_comp, pow_succ, mul_neg_one, neg_zsmul]
    rfl

/-- The centre of the cube. -/
def cubeCenter (N : ℕ) : Fin N → ℝ := fun _ => 1 / 2

theorem facetMap_ne_cubeCenter {N : ℕ} (i : Fin (N + 1)) {ε : ℝ} (hε : ε = 0 ∨ ε = 1)
    (x : Fin N → ℝ) : facetMap N i ε x ≠ cubeCenter (N + 1) := fun h => by
  have := congrFun h i
  rw [facetMap_apply_same] at this
  rcases hε with rfl | rfl <;> simp [cubeCenter] at this

/-- The boundary of the fundamental chain lies in the boundary of the cube. -/
theorem isCycleAway_cubeChain {N : ℕ} {A : Set (Fin N → ℝ)}
    (hA : ∀ x ∈ A, ∀ i, 0 < x i ∧ x i < 1) : IsCycleAway A (cubeChain N) := by
  cases N with
  | zero => exact isCycleAway_zero _
  | succ N =>
    rw [isCycleAway_succ, singularBoundary_cubeChain]
    refine sum_mem fun i _ => zsmul_mem (sub_mem ?_ ?_) _ <;>
    · refine pushChain_mem _ (B := Aᶜ) (fun x (h : _ ∈ A) => ?_) _
      have := hA _ h i
      rw [facetMap_apply_same] at this
      linarith [this.1, this.2]

theorem isCycleAway_cubeChain_center (N : ℕ) : IsCycleAway {cubeCenter N} (cubeChain N) :=
  isCycleAway_cubeChain fun x (hx : x = cubeCenter N) i => by
    subst hx; norm_num [cubeCenter]

/-- If a multiple of the fundamental chain differs from `p` times a cycle by a chain null away
from the centre, then `p` divides the multiplier. -/
theorem dvd_of_isNullAway_cubeChain_sub : ∀ (N : ℕ) (m p : ℤ)
    (z : singularChains (Fin N → ℝ) N), IsCycleAway {cubeCenter N} z →
    IsNullAway {cubeCenter N} (m • cubeChain N - p • z) → p ∣ m
  | 0, m, p, c, _, h => by
    obtain ⟨a, ha⟩ := (h.mono (A := (univ : Set (Fin 0 → ℝ))) fun y _ ↦
      mem_singleton_iff.2 (Subsingleton.elim y _)).exists_eq_boundary
    have := congrArg (chainAugmentation _) ha
    rw [chainAugmentation_boundary, map_sub, map_zsmul, map_zsmul, cubeChain,
      chainAugmentation_toChain] at this
    exact ⟨chainAugmentation _ c, by simpa [sub_eq_zero] using this.symm⟩
  | N + 1, m, p, z, hz, h => by
    obtain ⟨a, ha⟩ := h
    obtain ⟨r, hr⟩ := exists_pushChain_eq ha
    obtain ⟨w, hw⟩ := exists_pushChain_eq (isCycleAway_succ.1 hz)
    let S : Set (Fin (N + 1) → ℝ) := {cubeCenter (N + 1)}ᶜ
    let face (i : Fin (N + 1)) (ε : ℝ) (hε : ε = 0 ∨ ε = 1) : C(Fin N → ℝ, S) :=
      ⟨fun x => ⟨facetMap N i ε x, facetMap_ne_cubeCenter i hε x⟩,
        (facetMap N i ε).continuous.subtype_mk _⟩
    let top (i : Fin (N + 1)) := pushChain (face i 1 (Or.inr rfl)) N (cubeChain N)
    let bottom (i : Fin (N + 1)) := pushChain (face i 0 (Or.inl rfl)) N (cubeChain N)
    have hd : singularBoundary S N r =
        m • (∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) • (top i - bottom i)) - p • w := by
      refine pushChain_subtypeInclusion_injective _ ?_
      rw [pushChain_singularBoundary, hr, map_sub, singularBoundary_boundary, sub_zero, map_sub,
        map_sub, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hw, singularBoundary_cubeChain,
        map_sum]
      simp only [map_zsmul, map_sub, top, bottom, ← pushChain_comp]
      rfl
    have hc : ∀ i : Fin (N + 1), Continuous fun y : S => (y : Fin (N + 1) → ℝ) i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    let ray : Set S := (⋂ i : Fin N, {y : S | (y : Fin (N + 1) → ℝ) i.succ = 1 / 2}) ∩
      {y : S | 1 / 2 ≤ (y : Fin (N + 1) → ℝ) 0}
    have hrayc : IsClosed ray :=
      (isClosed_iInter fun i => isClosed_eq (hc _) continuous_const).inter
        (isClosed_le continuous_const (hc 0))
    let upper : Set S := {y : S | 1 / 2 < (y : Fin (N + 1) → ℝ) 0}
    have hupper : IsOpen upper := isOpen_lt continuous_const (hc 0)
    have hray : ray ⊆ upper := fun y hy => by
      refine lt_of_le_of_ne (show (1 : ℝ) / 2 ≤ (y : Fin (N + 1) → ℝ) 0 from hy.2)
        fun e => y.2 (funext fun i => ?_)
      cases i using Fin.cases with
      | zero => exact e.symm
      | succ i => exact mem_iInter.1 hy.1 i
    have hwc : IsCycleAway ray w := by
      cases N with
      | zero => exact isCycleAway_zero _
      | succ N =>
        rw [isCycleAway_succ, show singularBoundary _ N w = 0 from
          pushChain_subtypeInclusion_injective _ (by
            rw [pushChain_singularBoundary, hw, singularBoundary_boundary, map_zero])]
        exact zero_mem _
    have hside : ∀ i : Fin N, ∀ ε (hε : ε = 0 ∨ ε = 1),
        pushChain (face i.succ ε hε) N (cubeChain N) ∈ chainsWithin rayᶜ N := fun i ε hε =>
      pushChain_mem _ (B := rayᶜ) (fun x hx => by
        have : facetMap N i.succ ε x i.succ = 1 / 2 := mem_iInter.1 hx.1 i
        rw [facetMap_apply_same] at this
        rcases hε with rfl | rfl <;> norm_num at this) _
    have hbottom : bottom 0 ∈ chainsWithin rayᶜ N := pushChain_mem _ (B := rayᶜ) (fun x hx => by
      have : (1 : ℝ) / 2 ≤ facetMap N 0 0 x 0 := hx.2
      rw [facetMap_apply_same] at this
      norm_num at this) _
    have h0 : IsNullAway ray (m • top 0 - p • w) := by
      have h1 : IsNullAway ray (m • (∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) • (top i - bottom i))
          - p • w) := hd ▸ isNullAway_boundary r
      have h2 : IsNullAway ray (m • (∑ i : Fin N, (-1 : ℤ) ^ (i.succ : ℕ) •
          (top i.succ - bottom i.succ) - bottom 0)) :=
        isNullAway_of_mem (zsmul_mem (sub_mem (sum_mem fun i _ =>
          zsmul_mem (sub_mem (hside i 1 (Or.inr rfl)) (hside i 0 (Or.inl rfl))) _) hbottom) _)
      convert h1.sub h2 using 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul]
      generalize (∑ i : Fin N, (-1 : ℤ) ^ (i.succ : ℕ) • (top i.succ - bottom i.succ)) = T
      simp only [zsmul_sub, zsmul_add]
      abel
    have hf : ∀ x, face 0 1 (Or.inr rfl) x ∈ upper := fun x => by
      show (1 : ℝ) / 2 < facetMap N 0 1 x 0
      rw [facetMap_apply_same]
      norm_num
    let f : C(Fin N → ℝ, upper) :=
      ⟨fun x => ⟨face 0 1 (Or.inr rfl) x, hf x⟩,
        (face 0 1 (Or.inr rfl)).continuous.subtype_mk hf⟩
    let proj : C(upper, Fin N → ℝ) :=
      ⟨fun y i => ((y : S) : Fin (N + 1) → ℝ) i.succ,
        continuous_pi fun i => (hc i.succ).comp continuous_subtype_val⟩
    have hproj : MapsTo proj (Subtype.val ⁻¹' ray)ᶜ ({cubeCenter N}ᶜ : Set (Fin N → ℝ)) :=
      fun y hy he => hy ⟨mem_iInter.2 fun i => congrFun he i,
        show (1 : ℝ) / 2 ≤ ((y : S) : Fin (N + 1) → ℝ) 0 from le_of_lt y.2⟩
    have hfc : IsCycleAway (Subtype.val ⁻¹' ray) (pushChain f N (cubeChain N)) :=
      (isCycleAway_cubeChain_center N).pushChain f fun x hx h' => hx (funext fun i => by
        have : facetMap N 0 1 x i.succ = 1 / 2 := mem_iInter.1 h'.1 i
        simpa [facetMap, cubeCenter] using this)
    have hsub : ray ⊆ interior upper := hupper.interior_eq.symm ▸ hray
    obtain ⟨w', hw', hww'⟩ := exists_pushChain_isNullAway_sub (U := upper) hrayc hsub hwc
    have h3 := (IsNullAway.of_pushChain (U := upper) hrayc hsub
      ((hfc.zsmul m).sub (hw'.zsmul p)) (by
        have := h0.add (hww'.zsmul p)
        rw [zsmul_sub, sub_add_sub_cancel] at this
        rw [map_sub, map_zsmul, map_zsmul, ← pushChain_comp]
        exact this)).pushChain proj hproj
    have e : proj.comp f = ContinuousMap.id _ := ContinuousMap.ext fun x => funext fun i => by
      simp [proj, f, face, facetMap]
    rw [map_sub, map_zsmul, map_zsmul, ← pushChain_comp, e, pushChain_id] at h3
    exact dvd_of_isNullAway_cubeChain_sub N m p _ (hw'.pushChain proj hproj) h3

/-- The chain of the closed ball of the maximum norm that comes from the cube by the affine map
between them, continued constantly beyond. -/
def cubeToBall (N : ℕ) : C(Fin N → ℝ, closedBall (0 : Fin N → ℝ) 1) :=
  ⟨fun x => ⟨fun i => 2 * (projIcc (0 : ℝ) 1 zero_le_one (x i) : ℝ) - 1, by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have := (projIcc (0 : ℝ) 1 zero_le_one (x i)).2
    constructor <;> linarith [this.1, this.2]⟩,
    Continuous.subtype_mk (continuous_pi fun i => (continuous_const.mul
      (continuous_subtype_val.comp (continuous_projIcc.comp (continuous_apply i)))).sub
        continuous_const) _⟩

/-- The affine map from the closed ball of the maximum norm onto the cube. -/
def ballToCube (N : ℕ) : C(closedBall (0 : Fin N → ℝ) 1, Fin N → ℝ) :=
  ⟨fun v i => ((v : Fin N → ℝ) i + 1) / 2, continuous_pi fun i =>
    (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2⟩

theorem cubeToBall_eq_zero {N : ℕ} {x : Fin N → ℝ} :
    (cubeToBall N x : Fin N → ℝ) = 0 ↔ x = cubeCenter N := by
  refine ⟨fun h => funext fun i => ?_, fun h => funext fun i => ?_⟩
  · have hi : 2 * (projIcc (0 : ℝ) 1 zero_le_one (x i) : ℝ) - 1 = 0 := congrFun h i
    rcases le_total (x i) 0 with h0 | h0
    · rw [projIcc_of_le_left _ h0] at hi; norm_num at hi
    rcases le_total 1 (x i) with h1 | h1
    · rw [projIcc_of_right_le _ h1] at hi; norm_num at hi
    rw [projIcc_of_mem _ ⟨h0, h1⟩] at hi
    simp only [cubeCenter]
    linarith
  · subst h
    simp [cubeToBall, cubeCenter, projIcc]
    norm_num

theorem ballToCube_cubeToBall {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ Icc (0 : Fin N → ℝ) 1) :
    ballToCube N (cubeToBall N x) = x := funext fun i => by
  simp only [ballToCube, cubeToBall, ContinuousMap.coe_mk,
    projIcc_of_mem zero_le_one (show x i ∈ Icc (0 : ℝ) 1 from ⟨hx.1 i, hx.2 i⟩)]
  ring

/-- The centre of the closed ball of the maximum norm. -/
def ballOrigin (N : ℕ) : closedBall (0 : Fin N → ℝ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩

theorem eq_ballOrigin_iff {N : ℕ} {v : closedBall (0 : Fin N → ℝ) 1} :
    v = ballOrigin N ↔ (v : Fin N → ℝ) = 0 :=
  Subtype.ext_iff

/-- The open ball as a subset of the closed ball. -/
def openPart (N : ℕ) : Set (closedBall (0 : Fin N → ℝ) 1) := {v | ‖(v : Fin N → ℝ)‖ < 1}

theorem isOpen_openPart (N : ℕ) : IsOpen (openPart N) :=
  isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

theorem ballOrigin_mem_openPart (N : ℕ) : ballOrigin N ∈ openPart N := by
  simp [openPart, ballOrigin]

/-- The open part of the closed ball, as the open ball. -/
def openPartToBall (N : ℕ) : C(openPart N, ball (0 : Fin N → ℝ) 1) :=
  ⟨fun v => ⟨(v.1 : Fin N → ℝ), mem_ball_zero_iff.2 v.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

theorem isCycleAway_cubeToBall (N : ℕ) :
    IsCycleAway {ballOrigin N} (pushChain (cubeToBall N) N (cubeChain N)) := by
  refine (isCycleAway_cubeChain_center N).pushChain _ fun x hx h => hx ?_
  rw [mem_singleton_iff, eq_ballOrigin_iff] at h
  exact cubeToBall_eq_zero.1 h

/-- The fundamental chain, carried to the closed ball, is a multiple of the radial simplex modulo
the chains missing the centre. -/
theorem exists_isNullAway_cubeToBall_sub_zsmul (N : ℕ) : ∃ u : ℤ,
    IsNullAway {ballOrigin N} (pushChain (cubeToBall N) N (cubeChain N) -
      u • SingularSimplex.toChain (simplexToCube N)) := by
  have ho : ({ballOrigin N} : Set (closedBall (0 : Fin N → ℝ) 1)) ⊆ interior (openPart N) := by
    rw [(isOpen_openPart N).interior_eq, singleton_subset_iff]
    exact ballOrigin_mem_openPart N
  obtain ⟨z', hz', hzz⟩ :=
    exists_pushChain_isNullAway_sub isClosed_singleton ho (isCycleAway_cubeToBall N)
  have hmap : MapsTo (openPartToBall N) (Subtype.val ⁻¹' {ballOrigin N})ᶜ
      ({(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin N → ℝ) 1)}ᶜ) := fun v hv h => hv (by
    rw [mem_singleton_iff, Subtype.ext_iff] at h
    rw [mem_preimage, mem_singleton_iff, eq_ballOrigin_iff]
    exact h)
  obtain ⟨u, hu⟩ := exists_isNullAway_sub_zsmul_shrunkCubeSimplex N (hz'.pushChain _ hmap)
  let ι : C(ball (0 : Fin N → ℝ) 1, closedBall (0 : Fin N → ℝ) 1) :=
    ⟨Set.inclusion ball_subset_closedBall, continuous_inclusion ball_subset_closedBall⟩
  have hιmap : MapsTo ι ({(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin N → ℝ) 1)}ᶜ)
      ({ballOrigin N}ᶜ) := fun v hv h => hv (by
    rw [mem_singleton_iff, eq_ballOrigin_iff] at h
    rw [mem_singleton_iff, Subtype.ext_iff]
    exact h)
  have h1 := hu.pushChain ι hιmap
  have hιg : ι.comp (openPartToBall N) = subtypeInclusion (openPart N) :=
    ContinuousMap.ext fun v => Subtype.ext rfl
  rw [map_sub, map_zsmul, ← pushChain_comp, hιg] at h1
  have h2 := ((isNullAway_sub_shrunkCubeSimplex N).zsmul u)
  refine ⟨u, ?_⟩
  have h3 : IsNullAway {ballOrigin N} (u • (SingularSimplex.toChain (simplexToCube N) -
      pushChain ι N (shrunkCubeSimplex N).toChain)) := h2
  have := (hzz.add h1).sub h3
  rwa [zsmul_sub, sub_add_sub_cancel, sub_sub, add_sub_cancel] at this

/-- Maps that agree on a set push the chains in it alike. -/
theorem pushChain_congr {f g : C(X, Y)} {A : Set X} (h : EqOn f g A) {c : singularChains X n}
    (hc : c ∈ chainsWithin A n) : pushChain f n c = pushChain g n c := by
  refine sub_eq_zero.1 (map_mem_of_mem_chainsOf (H := (⊥ : AddSubgroup (singularChains Y n)))
    (pushChain f n - pushChain g n) (fun σ hσ => ?_) hc)
  rw [AddSubgroup.mem_bot, AddMonoidHom.sub_apply, pushChain_toChain, pushChain_toChain,
    show f.comp σ = g.comp σ from ContinuousMap.ext fun t => h (hσ ⟨t, rfl⟩), sub_self]

theorem mapsTo_ballToCube (N : ℕ) :
    MapsTo (ballToCube N) ({ballOrigin N}ᶜ) ({cubeCenter N}ᶜ : Set (Fin N → ℝ)) :=
  fun v hv h => hv (by
    rw [mem_singleton_iff, eq_ballOrigin_iff]
    funext i
    have := congrFun h i
    simp only [ballToCube, ContinuousMap.coe_mk, cubeCenter] at this
    show (v : Fin N → ℝ) i = 0
    linarith)

theorem isCycleAway_simplexToCube (N : ℕ) :
    IsCycleAway {ballOrigin N} (SingularSimplex.toChain (simplexToCube N)) := by
  cases N with
  | zero => exact isCycleAway_zero _
  | succ N =>
    have hmap : MapsTo (simplexToCube (N + 1)) (simplexFrontier (N + 1))
        ({ballOrigin (N + 1)}ᶜ) := fun t ht h => by
      rw [mem_singleton_iff, eq_ballOrigin_iff] at h
      exact simplexToCube_ne_zero ht h
    rw [isCycleAway_succ, ← ContinuousMap.comp_id (simplexToCube (N + 1)),
      ← pushChain_toChain, ← pushChain_singularBoundary]
    exact pushChain_mem_chainsWithin _ hmap (singularBoundary_id_mem_simplexFrontier N)

/-- The fundamental chain, carried to the closed ball, is a unit times the radial simplex modulo
the chains missing the centre. -/
theorem exists_isNullAway_cubeToBall_sub (N : ℕ) : ∃ u : ℤˣ,
    IsNullAway {ballOrigin N} (pushChain (cubeToBall N) N (cubeChain N) -
      (u : ℤ) • SingularSimplex.toChain (simplexToCube N)) := by
  obtain ⟨u, h2⟩ := exists_isNullAway_cubeToBall_sub_zsmul N
  have h3 := h2.pushChain (ballToCube N) (mapsTo_ballToCube N)
  rw [map_sub, map_zsmul, ← pushChain_comp,
    pushChain_congr (g := ContinuousMap.id _) (fun x hx => ballToCube_cubeToBall hx)
      (cubeChain_mem_chainsWithin N), pushChain_id, ← one_smul ℤ (cubeChain N)] at h3
  obtain ⟨w, rfl⟩ : IsUnit u := isUnit_of_dvd_one (dvd_of_isNullAway_cubeChain_sub N 1 u _
    ((isCycleAway_simplexToCube N).pushChain _ (mapsTo_ballToCube N)) h3)
  exact ⟨w, h2⟩

end Canon

end
