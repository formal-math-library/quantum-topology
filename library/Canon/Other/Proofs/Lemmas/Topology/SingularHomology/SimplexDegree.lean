import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplexCube
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CocycleLabels
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SphereWedgeDegree

/-!
# Degrees of simplices with frontier at the base point

A simplex of a sphere with frontier at the base point is a cycle away from the centre, and its
multiplier classifies it up to homotopy keeping the frontier fixed. A degree passes along an
embedding into which simplices and prisms compress, keeping what is already inside fixed.

## Main statements

* `Canon.exists_isSimplexDegree_sphereWedge`
* `Canon.exists_isSimplexDegree_of_compression`
-/

noncomputable section

open Set Metric
open scoped Topology Topology.Homotopy

namespace Canon

open LinkHomology CubeLoop

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {M N : ℕ}

/-- A null chain away from the centre of the cube with boundary outside the open cube is null away
from the open cube: stretch it about the centre. -/
theorem isNullAway_openCube_of_isNullAway_cubeCenter
    {z : singularChains (Fin (M + 1) → ℝ) (M + 1)} (hz : IsCycleAway (openCube (M + 1)) z)
    (h : IsNullAway {cubeCenter (M + 1)} z) : IsNullAway (openCube (M + 1)) z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨C, hC, hCc, hzC⟩ := exists_isCompact_chainsWithin ha
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl (cubeCenter (M + 1))
    fun h => hCc h rfl
  let k : ℝ := max 1 (1 / δ)
  have hk : 1 ≤ k := le_max_left _ _
  let H : C((Fin (M + 1) → ℝ) × ℝ, Fin (M + 1) → ℝ) :=
    ⟨fun p i => 1 / 2 + (1 + p.2 * (k - 1)) * (p.1 i - 1 / 2), by fun_prop⟩
  let D := H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (1 : ℝ)))
  have h0 : H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (0 : ℝ))) =
      ContinuousMap.id _ := ContinuousMap.ext fun y => funext fun i => by
    show (1 : ℝ) / 2 + (1 + 0 * (k - 1)) * (y i - 1 / 2) = y i
    ring
  have hb := congrArg (pushChain H (M + 1)) (singularBoundary_prismChain 1 z)
  rw [pushChain_singularBoundary, map_sub, map_sub, ← pushChain_comp, ← pushChain_comp, h0,
    pushChain_id] at hb
  refine ⟨pushChain D (M + 1 + 1) a - pushChain H (M + 1 + 1) (prismChain _ 1 (M + 1) z), ?_⟩
  rw [map_sub, ← pushChain_singularBoundary, hb, show ∀ z u v w : singularChains
      (Fin (M + 1) → ℝ) (M + 1), z - (u - (v - z - w)) = v - u - w from fun z u v w => by abel,
    ← map_sub]
  refine sub_mem (pushChain_mem_chainsWithin D (fun y hy => ?_) hzC)
    (pushChain_mem_chainsWithin H (A := (openCube (M + 1))ᶜ ×ˢ Icc (0 : ℝ) 1) ?_
      (prismChain_one_mem_chainsWithin (isCycleAway_succ.1 hz)))
  · show ¬ ∀ i, 0 < D y i ∧ D y i < 1
    intro hin
    refine hball ((dist_pi_lt_iff hδ).2 fun i => ?_) hy
    obtain ⟨hl, hu⟩ : 0 < 1 / 2 + (1 + 1 * (k - 1)) * (y i - 1 / 2) ∧
        1 / 2 + (1 + 1 * (k - 1)) * (y i - 1 / 2) < 1 := hin i
    rw [Real.dist_eq, cubeCenter]
    have hkd : 1 ≤ k * δ := (div_le_iff₀ hδ).1 (le_max_right _ _)
    exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨y, s⟩ ⟨hy, hs⟩ hin
    refine hy fun i => ?_
    have := hin i
    simp only [H, ContinuousMap.coe_mk] at this
    have hs0 : 0 ≤ s * (k - 1) := mul_nonneg hs.1 (by linarith)
    constructor <;> nlinarith

/-- The simplex is the cube, along the radial homeomorphism onto the closed ball of the maximum
norm. -/
def simplexUnitCube (N : ℕ) : ClosedSimplex N ≃ₜ (Fin N → unitInterval) :=
  (simplexCubeHomeomorph N).trans
    { toFun := fun v => toUnitCube N (ballToCube N v)
      invFun := fun y => cubeToBall N fun i => (y i : ℝ)
      left_inv := fun v => Subtype.ext (funext fun i => by
        have hv := abs_le.1 ((norm_le_pi_norm (v : Fin N → ℝ) i).trans
          (mem_closedBall_zero_iff.1 v.2))
        simp only [cubeToBall, toUnitCube, ballToCube, ContinuousMap.coe_mk, projIcc_val]
        rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
        ring)
      right_inv := fun y => funext fun i => Subtype.ext (by
        simp only [cubeToBall, toUnitCube, ballToCube, ContinuousMap.coe_mk, projIcc_val]
        rw [show (2 * (y i : ℝ) - 1 + 1) / 2 = y i by ring, projIcc_val])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

theorem simplexUnitCube_mem_boundary_iff {t : ClosedSimplex N} :
    simplexUnitCube N t ∈ Cube.boundary (Fin N) ↔ t ∈ simplexFrontier N := by
  have hball := simplexToCube_mem_ball_iff t
  have hle := fun i => abs_le.1 ((norm_le_pi_norm (simplexToCube N t : Fin N → ℝ) i).trans
    (mem_closedBall_zero_iff.1 (simplexToCube N t).2))
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hball
  have hc : ∀ i, (simplexUnitCube N t i : ℝ) = ((simplexToCube N t : Fin N → ℝ) i + 1) / 2 :=
    fun i => congrArg Subtype.val (projIcc_of_mem zero_le_one
      (show ((simplexToCube N t : Fin N → ℝ) i + 1) / 2 ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [(hle i).1], by linarith [(hle i).2]⟩))
  rw [← not_iff_not]
  constructor
  · intro h hf
    obtain ⟨k, hk⟩ := hf
    refine (hball.1 (fun i => abs_lt.2 ?_) k).ne' hk
    have h0 : (simplexUnitCube N t i : ℝ) ≠ 0 := fun e => h ⟨i, .inl (Subtype.ext e)⟩
    have h1 : (simplexUnitCube N t i : ℝ) ≠ 1 := fun e => h ⟨i, .inr (Subtype.ext e)⟩
    rw [hc] at h0 h1
    exact ⟨(hle i).1.lt_of_ne' fun e => h0 (by rw [e]; norm_num),
      (hle i).2.lt_of_ne fun e => h1 (by rw [e]; norm_num)⟩
  · intro hf h
    obtain ⟨i, hi⟩ := h
    have hlt := abs_lt.1 (hball.2 (fun j => lt_of_le_of_ne (t.2.1 j) fun e => hf ⟨j, e.symm⟩) i)
    rcases hi with hi | hi <;>
    · have := (hc i).symm.trans (congrArg Subtype.val hi)
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at this
      linarith [hlt.1, hlt.2]

/-- A simplex with frontier at the base point, read as a loop. -/
def simplexLoop {x₀ : X} {σ : SingularSimplex X N} (hσ : ∀ t ∈ simplexFrontier N, σ t = x₀) :
    Ω^ (Fin N) X x₀ :=
  ⟨σ.comp (simplexUnitCube N).symm,
    fun y hy => hσ _ (simplexUnitCube_mem_boundary_iff.1 (by simpa using hy))⟩

/-- The chain of the loop of a simplex is a fixed unit times the simplex, away from the centre. -/
theorem exists_isNullAway_loopChain_simplexLoop (M : ℕ) : ∃ u : ℤˣ,
    ∀ (σ : SingularSimplex (SphereWedge (M + 1) Unit) (M + 1))
      (hσ : ∀ t ∈ simplexFrontier (M + 1), σ t = SphereWedge.base),
      IsNullAway {centre (M + 1)} (loopChain (simplexLoop hσ) - (u : ℤ) • σ.toChain) := by
  obtain ⟨u, hu⟩ := exists_isNullAway_cubeToBall_sub (M + 1)
  refine ⟨u, fun σ hσ => ?_⟩
  have h := hu.pushChain (ballToCube (M + 1)) (mapsTo_ballToCube (M + 1))
  rw [map_sub, map_zsmul, ← pushChain_comp, pushChain_congr (g := ContinuousMap.id _)
    (fun x hx => ballToCube_cubeToBall hx) (cubeChain_mem_chainsWithin _), pushChain_id,
    pushChain_toChain] at h
  have hcy : IsCycleAway (openCube (M + 1)) (cubeChain (M + 1) -
      (u : ℤ) • SingularSimplex.toChain ((ballToCube (M + 1)).comp (simplexToCube (M + 1)))) := by
    refine (isCycleAway_cubeChain (A := openCube (M + 1)) fun x hx => hx).sub
      (IsCycleAway.zsmul ?_ _)
    rw [isCycleAway_succ, ← ContinuousMap.comp_id ((ballToCube (M + 1)).comp (simplexToCube _)),
      ← pushChain_toChain, ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin _ (B := (openCube (M + 1))ᶜ) (fun t ht hin => ?_)
      (singularBoundary_id_mem_simplexFrontier M)
    obtain ⟨i, hi⟩ := simplexUnitCube_mem_boundary_iff.2 ht
    have hm := hin i
    have e : (simplexUnitCube (M + 1) t i : ℝ) = _ :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hm.1.le, hm.2.le⟩)
    rcases hi with hi | hi <;> rw [hi] at e
    · exact hm.1.ne e
    · exact hm.2.ne' e
  have h' := (isNullAway_openCube_of_isNullAway_cubeCenter hcy h).pushChain
    (extend (simplexLoop hσ)) (B := {centre (M + 1)})
    fun y hy e => hy (mem_interior_of_extend_eq_centre e)
  rw [map_sub, map_zsmul, pushChain_toChain] at h'
  have e : (extend (simplexLoop hσ)).comp ((ballToCube (M + 1)).comp (simplexToCube (M + 1))) = σ :=
    ContinuousMap.ext fun t => congrArg σ ((simplexUnitCube (M + 1)).symm_apply_apply t)
  rw [e] at h'
  exact h'

/-- A simplex with frontier at the base point is a cycle away from the centre. -/
theorem isCycleAway_toChain_of_frontier {σ : SingularSimplex (SphereWedge (M + 1) Unit) (M + 1)}
    (hσ : ∀ t ∈ simplexFrontier (M + 1), σ t = SphereWedge.base) :
    IsCycleAway {centre (M + 1)} σ.toChain := by
  rw [isCycleAway_succ, ← ContinuousMap.comp_id σ, ← pushChain_toChain,
    ← pushChain_singularBoundary]
  exact pushChain_mem_chainsWithin σ (B := {centre (M + 1)}ᶜ)
    (fun t ht e => base_ne_centre _ ((hσ t ht).symm.trans e))
    (singularBoundary_id_mem_simplexFrontier M)

/-- The multipliers of the simplices with frontier at the base point are a degree. -/
theorem exists_isSimplexDegree_sphereWedge (M : ℕ) :
    ∃ deg, IsSimplexDegree (SphereWedge.base : SphereWedge (M + 1) Unit) (M + 1) deg := by
  classical
  let deg : SingularSimplex (SphereWedge (M + 1) Unit) (M + 1) → ℤ := fun σ =>
    if h : IsCycleAway {centre (M + 1)} σ.toChain then (existsUnique_isNullAway_sub_zsmul h).choose
    else 0
  have hdeg : ∀ σ, (∀ t ∈ simplexFrontier (M + 1), σ t = SphereWedge.base) →
      IsNullAway {centre (M + 1)} (σ.toChain - deg σ • loopChain (identityLoop (M + 1))) :=
    fun σ hσ => by
    simp only [deg, dif_pos (isCycleAway_toChain_of_frontier hσ)]
    exact (existsUnique_isNullAway_sub_zsmul
      (isCycleAway_toChain_of_frontier hσ)).choose_spec.1
  have huniq : ∀ {a b : ℤ}, IsNullAway {centre (M + 1)}
      (a • loopChain (identityLoop (M + 1)) - b • loopChain (identityLoop (M + 1))) → a = b :=
    fun h => sub_eq_zero.1 (eq_zero_of_isNullAway (by rwa [sub_zsmul, ← sub_eq_add_neg]))
  obtain ⟨u, hu⟩ := exists_isNullAway_loopChain_simplexLoop M
  have hloop : ∀ σ hσ, IsNullAway {centre (M + 1)} (loopChain (simplexLoop (σ := σ) hσ) -
      ((u : ℤ) * deg σ) • loopChain (identityLoop (M + 1))) := fun σ hσ => by
    have h := (hu σ hσ).add ((hdeg σ hσ).zsmul u)
    rwa [zsmul_sub, sub_add_sub_cancel, ← mul_zsmul] at h
  refine ⟨deg, ⟨fun σ hσ => ?_, fun m => ?_, fun σ τ hσ hτ e => ?_⟩⟩
  · refine huniq (b := 0) ?_
    have hf : ∀ i, ∀ t ∈ simplexFrontier (M + 1), σ.face i t = SphereWedge.base := fun i =>
      isBasedBelow_iff_frontier.1 (hσ.face i)
    let G : AddSubgroup (singularChains (SphereWedge (M + 1) Unit) (M + 1)) :=
      { carrier := {z | IsNullAway {centre (M + 1)} z}
        zero_mem' := isNullAway_of_mem (zero_mem _)
        add_mem' := IsNullAway.add
        neg_mem' := IsNullAway.neg }
    have h1 : ∑ i : Fin (M + 1 + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((σ.face i).toChain - deg (σ.face i) • loopChain (identityLoop (M + 1))) ∈ G :=
      sum_mem fun i _ => zsmul_mem (show _ ∈ G from hdeg _ (hf i)) _
    have h2 : singularBoundary _ (M + 1) σ.toChain ∈ G := isNullAway_boundary _
    have h3 := sub_mem h2 h1
    simp only [singularBoundary_toChain, zsmul_sub, Finset.sum_sub_distrib, sub_sub_cancel,
      ← mul_zsmul] at h3
    rw [zero_zsmul, sub_zero, ← zmultiplesHom_apply, map_sum]
    simp only [zmultiplesHom_apply]
    exact h3
  · obtain ⟨f, hf⟩ := exists_loop_of_isCycleAway
      ((isCycleAway_loopChain (identityLoop (M + 1))).zsmul ((u : ℤ) * m))
    let σ : SingularSimplex (SphereWedge (M + 1) Unit) (M + 1) :=
      f.1.comp (simplexUnitCube (M + 1))
    have hσ : ∀ t ∈ simplexFrontier (M + 1), σ t = SphereWedge.base :=
      fun t ht => f.2 _ (simplexUnitCube_mem_boundary_iff.2 ht)
    refine ⟨σ, isBasedBelow_iff_frontier.2 hσ, mul_left_cancel₀ u.ne_zero (huniq ?_).symm⟩
    have hfe : simplexLoop hσ = f := GenLoop.ext _ _ fun y =>
      congrArg f ((simplexUnitCube (M + 1)).apply_symm_apply y)
    have h := hf.add (hloop σ hσ)
    rw [hfe, sub_add_sub_cancel] at h
    exact h
  · rw [isBasedBelow_iff_frontier] at hσ hτ
    have h := (hloop τ hτ).sub (hloop σ hσ)
    rw [e, sub_sub_sub_cancel_right] at h
    obtain ⟨K⟩ := homotopic_iff_isNullAway_sub.2 h
    refine ⟨⟨fun p => K (p.2, simplexUnitCube (M + 1) p.1), by fun_prop⟩, fun t => ?_, fun t => ?_,
      fun t ht v => ?_⟩
    · exact (K.apply_zero _).trans (congrArg σ ((simplexUnitCube (M + 1)).symm_apply_apply t))
    · exact (K.apply_one _).trans (congrArg τ ((simplexUnitCube (M + 1)).symm_apply_apply t))
    · have hb := simplexUnitCube_mem_boundary_iff.2 ht
      exact (K.eq_fst v hb).trans ((simplexLoop hσ).2 _ hb)

/-- A simplex with based faces is based. -/
theorem isBasedBelow_of_faces {x₀ : X} {σ : SingularSimplex X (N + 1)}
    (h : ∀ i, IsBasedBelow x₀ N (σ.face i)) : IsBasedBelow x₀ N σ := fun t ht => by
  obtain ⟨i, hi⟩ : ∃ i, t i = 0 := by
    by_contra h
    simp only [not_exists] at h
    rw [Set.eq_univ_of_forall (s := {k | t k ≠ 0}) h, Set.ncard_univ, Nat.card_fin] at ht
    omega
  obtain ⟨s, rfl⟩ := exists_facetInclusion_eq hi
  exact h i s (ncard_support_facetInclusion i s ▸ ht)

/-- Based simplices that are homotopic keeping the frontier fixed have equal degrees. -/
theorem IsSimplexDegree.eq_of_homotopy {x₀ : X} {deg : SingularSimplex X N → ℤ}
    (hdeg : IsSimplexDegree x₀ N deg) {σ τ : SingularSimplex X N} (hσ : IsBasedBelow x₀ N σ)
    (h : σ.HomotopicRel τ (simplexFrontier N)) : deg σ = deg τ := by
  classical
  obtain ⟨K⟩ := h
  rw [isBasedBelow_iff_frontier] at hσ
  let G : C(ClosedSimplex N × unitInterval, X) := ⟨fun p => K (p.2, p.1), by fun_prop⟩
  let σ' : SingularSimplex X (N + 1) :=
    σ.comp ⟨stdSimplex.map (Fin.predAbove 0), stdSimplex.continuous_map _⟩
  have hface : ∀ i : Fin (N + 2), i = 0 ∨ i = 1 → σ'.face i = σ := fun i hi =>
    ContinuousMap.ext fun s => congrArg σ ((stdSimplex.map_comp_apply ..).trans (by
      rw [show Fin.predAbove 0 ∘ i.succAbove = id from funext fun j => by
        rcases hi with rfl | rfl
        · simp
        · cases j using Fin.cases <;> simp]
      exact stdSimplex.map_id_apply s))
  have hrest : ∀ i : Fin (N + 2), i ≠ 0 → i ≠ 1 → ∀ s, σ'.face i s = x₀ := fun i h0 h1 s => by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h0
    refine hσ _ ⟨j, ?_⟩
    show stdSimplex.map (Fin.predAbove 0) (facetInclusion j.succ s) j = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain rfl : k = j.succ := by
      rw [Finset.mem_filter] at hk
      have := hk.2
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨l, rfl⟩
      · simp at this
        exact absurd (by rw [← this]; rfl) h1
      · simp at this
        rw [this]
    exact facetInclusion_apply_self _ s
  let F : Fin (N + 2) → C(ClosedSimplex N × unitInterval, X) := fun i =>
    if i = 1 then G else (σ'.face i).comp ContinuousMap.fst
  have hF₀ : ∀ i s, F i (s, 0) = σ'.face i s := fun i s => by
    by_cases hi : i = 1
    · subst hi; simp [F, G, hface 1 (.inr rfl)]
    · simp [F, hi]
  have hval : ∀ i, ∀ s ∈ simplexFrontier N, ∀ u, F i (s, u) = x₀ := fun i s hs u => by
    by_cases hi : i = 1
    · simp [F, G, hi, K.eq_fst u hs, hσ s hs]
    · by_cases h0 : i = 0
      · subst h0
        simp [F, hi, hface 0 (.inl rfl), hσ s hs]
      · simp [F, hi, hrest i h0 hi]
  have hFc : IsFaceCoherent F := fun i j s s' e u => by
    rcases eq_or_ne i j with rfl | hij
    · rw [injective_facetInclusion i e]
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
    rw [hval i s ⟨k, by rw [← facetInclusion_apply_succAbove i, hk, e, facetInclusion_apply_self]⟩,
      hval j s' ⟨l, by
        rw [← facetInclusion_apply_succAbove j, hl, ← e, facetInclusion_apply_self]⟩]
  obtain ⟨E, -, hE⟩ := exists_homotopy_of_faces σ' hFc hF₀
  have hsame : ∀ i, i ≠ 1 → (endSimplex E).face i = σ'.face i := fun i hi =>
    ContinuousMap.ext fun s => (hE i s 1).trans (by simp [F, hi])
  have hone : (endSimplex E).face 1 = τ :=
    ContinuousMap.ext fun s => (hE 1 s 1).trans (by simp [F, G])
  have hb : IsBasedBelow x₀ N (endSimplex E) := isBasedBelow_of_faces fun i =>
    isBasedBelow_iff_frontier.2 fun s hs => (hE i s 1).trans (hval i s hs 1)
  have hb' : IsBasedBelow x₀ N σ' := isBasedBelow_of_faces fun i =>
    isBasedBelow_iff_frontier.2 fun s hs => (hF₀ i s).symm.trans (hval i s hs 0)
  have h1 := hdeg.sum_eq_zero _ hb
  have h2 := hdeg.sum_eq_zero _ hb'
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h1 h2
  have hne : ∀ j : Fin N, (j.succ.succ : Fin (N + 2)) ≠ 1 := fun j e =>
    Fin.succ_ne_zero j (Fin.succ_injective _ (e.trans Fin.succ_zero_eq_one.symm))
  simp only [Fin.succ_zero_eq_one, hone, hsame 0 zero_ne_one, fun j => hsame _ (hne j),
    hface 1 (.inr rfl)] at h1 h2
  simp only [Fin.val_one, pow_one] at h1 h2
  linarith

/-- Compressions of maps of a cube compress the maps of a space homeomorphic to it. -/
theorem exists_lift_of_compression {ι : C(Y, X)} (hι : Topology.IsEmbedding ι) {j : ℕ}
    (hcomp : ∀ f : C(Fin j → unitInterval, X),
      ∃ H : C(unitInterval × (Fin j → unitInterval), X), (∀ y, H (0, y) = f y) ∧
        (∀ y, H (1, y) ∈ range ι) ∧ ∀ t y, f y ∈ range ι → H (t, y) = f y)
    {K : Type} [TopologicalSpace K] (e : K ≃ₜ (Fin j → unitInterval)) (g : C(K, X)) :
    ∃ g' : C(K, Y), (∀ k, g k ∈ range ι → ι (g' k) = g k) ∧
      g.HomotopicRel (ι.comp g') {k | g k ∈ range ι} := by
  obtain ⟨H, h0, h1, hfix⟩ := hcomp (g.comp e.symm)
  let g' : C(K, Y) := ⟨fun k => hι.toHomeomorph.symm ⟨H (1, e k), h1 _⟩,
    hι.toHomeomorph.symm.continuous.comp
      ((H.continuous.comp (continuous_const.prodMk e.continuous)).subtype_mk _)⟩
  have hg' : ∀ k, ι (g' k) = H (1, e k) := fun k =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨H (1, e k), h1 _⟩)
  have hH : ∀ t k, g k ∈ range ι → H (t, e k) = g k := fun t k hk =>
    (hfix t (e k) (by simpa using hk)).trans (by simp)
  refine ⟨g', fun k hk => (hg' k).trans (hH 1 k hk), ⟨?_⟩⟩
  exact
    { toFun := fun p => H (p.1, e p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun k => (h0 _).trans (by simp)
      map_one_left := fun k => (hg' k).symm
      prop' := fun t k hk => hH t k hk }

/-- A degree passes along an embedding into which the maps of cubes of dimension at most one more
compress. -/
theorem exists_isSimplexDegree_of_compression {ι : C(Y, X)} (hι : Topology.IsEmbedding ι) {y₀ : Y}
    {deg : SingularSimplex Y N → ℤ} (hdeg : IsSimplexDegree y₀ N deg)
    (hcomp : ∀ j ≤ N + 1, ∀ f : C(Fin j → unitInterval, X),
      ∃ H : C(unitInterval × (Fin j → unitInterval), X), (∀ y, H (0, y) = f y) ∧
        (∀ y, H (1, y) ∈ range ι) ∧ ∀ t y, f y ∈ range ι → H (t, y) = f y) :
    ∃ deg', IsSimplexDegree (ι y₀) N deg' := by
  classical
  have hlift : ∀ σ : SingularSimplex X N, ∃ τ : SingularSimplex Y N,
      IsBasedBelow (ι y₀) N σ →
        IsBasedBelow y₀ N τ ∧ σ.HomotopicRel (ι.comp τ) (simplexFrontier N) := fun σ => by
    obtain ⟨τ, hτ, ⟨G⟩⟩ := exists_lift_of_compression hι (hcomp N N.le_succ) (simplexUnitCube N) σ
    refine ⟨τ, fun hσ => ⟨isBasedBelow_iff_frontier.2 fun t ht => ?_, ⟨⟨G.toHomotopy, fun u t ht =>
      G.eq_fst u ?_⟩⟩⟩⟩
    · have := isBasedBelow_iff_frontier.1 hσ t ht
      exact hι.injective ((hτ t ⟨y₀, this.symm⟩).trans this)
    · exact ⟨y₀, (isBasedBelow_iff_frontier.1 hσ t ht).symm⟩
  choose L hL using hlift
  have hwd : ∀ {τ τ' : SingularSimplex Y N}, IsBasedBelow y₀ N τ → IsBasedBelow y₀ N τ' →
      (ι.comp τ).HomotopicRel (ι.comp τ') (simplexFrontier N) →
        deg τ = deg τ' := fun {τ τ'} hτ hτ' h => by
    obtain ⟨G⟩ := h
    let e : unitInterval × ClosedSimplex N ≃ₜ (Fin (N + 1) → unitInterval) :=
      { toFun := fun p => Fin.cons p.1 (simplexUnitCube N p.2)
        invFun := fun y => (y 0, (simplexUnitCube N).symm (Fin.tail y))
        left_inv := fun p => by simp
        right_inv := fun y => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    obtain ⟨G', hG', -⟩ := exists_lift_of_compression hι (hcomp (N + 1) le_rfl) e G.toContinuousMap
    refine hdeg.eq_of_homotopy hτ ⟨⟨⟨G', fun t => hι.injective ?_, fun t => hι.injective ?_⟩,
      fun u t ht => hι.injective ?_⟩⟩
    · exact (hG' (0, t) ⟨τ t, (G.apply_zero t).symm⟩).trans (G.apply_zero t)
    · exact (hG' (1, t) ⟨τ' t, (G.apply_one t).symm⟩).trans (G.apply_one t)
    · exact (hG' (u, t) ⟨τ t, (G.eq_fst u ht).symm⟩).trans (G.eq_fst u ht)
  refine ⟨fun σ => deg (L σ), ⟨fun σ hσ => ?_, fun m => ?_, fun σ τ hσ hτ e => ?_⟩⟩
  · let G := fun i => (hL (σ.face i) (hσ.face i)).2.some
    let F : Fin (N + 2) → C(ClosedSimplex N × unitInterval, X) := fun i =>
      ⟨fun p => G i (p.2, p.1), by fun_prop⟩
    have hval : ∀ i, ∀ s ∈ simplexFrontier N, ∀ u, F i (s, u) = ι y₀ := fun i s hs u =>
      ((G i).eq_fst u hs).trans (isBasedBelow_iff_frontier.1 (hσ.face i) s hs)
    have hFc : IsFaceCoherent F := fun i j s s' e u => by
      rcases eq_or_ne i j with rfl | hij
      · rw [injective_facetInclusion i e]
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
      rw [hval i s ⟨k, by
          rw [← facetInclusion_apply_succAbove i, hk, e, facetInclusion_apply_self]⟩,
        hval j s' ⟨l, by
          rw [← facetInclusion_apply_succAbove j, hl, ← e, facetInclusion_apply_self]⟩]
    obtain ⟨E, -, hE⟩ := exists_homotopy_of_faces σ hFc fun i s => (G i).apply_zero s
    obtain ⟨τ', hτ, -⟩ := exists_lift_of_compression hι (hcomp (N + 1) le_rfl)
      (simplexUnitCube (N + 1)) (endSimplex E)
    let τ : SingularSimplex Y (N + 1) := τ'
    have hf : ∀ i, τ.face i = L (σ.face i) := fun i => ContinuousMap.ext fun s => hι.injective <|
      (hτ _ ⟨_, ((hE i s 1).trans ((G i).apply_one s)).symm⟩).trans
        ((hE i s 1).trans ((G i).apply_one s))
    have := hdeg.sum_eq_zero τ (isBasedBelow_of_faces fun i => hf i ▸ (hL _ (hσ.face i)).1)
    simpa only [hf] using this
  · obtain ⟨τ, hτ, rfl⟩ := hdeg.exists_eq m
    have hb : IsBasedBelow (ι y₀) N (ι.comp τ) := fun t ht => congrArg ι (hτ t ht)
    exact ⟨ι.comp τ, hb, (hwd hτ (hL _ hb).1 (hL _ hb).2).symm⟩
  · obtain ⟨hσ', h1⟩ := hL σ hσ
    obtain ⟨hτ', h2⟩ := hL τ hτ
    obtain ⟨G, hG0, hG1, hGb⟩ := hdeg.homotopic _ _ hσ' hτ' e
    have h3 : (ι.comp (L σ)).HomotopicRel (ι.comp (L τ)) (simplexFrontier N) :=
      ⟨{ toFun := fun p => ι (G (p.2, p.1))
         continuous_toFun := by fun_prop
         map_zero_left := fun t => congrArg ι (hG0 t)
         map_one_left := fun t => congrArg ι (hG1 t)
         prop' := fun u t ht => congrArg ι ((hGb t ht u).trans
           (isBasedBelow_iff_frontier.1 hσ' t ht).symm) }⟩
    obtain ⟨K⟩ := h1.trans (h3.trans h2.symm)
    exact ⟨⟨fun p => K (p.2, p.1), by fun_prop⟩, K.apply_zero, K.apply_one,
      fun t ht u => (K.eq_fst u ht).trans (isBasedBelow_iff_frontier.1 hσ t ht)⟩

end Canon

end
