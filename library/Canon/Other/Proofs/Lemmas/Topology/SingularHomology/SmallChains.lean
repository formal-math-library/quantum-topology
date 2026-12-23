import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.AffineChains
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Small chains

Barycentric subdivision of singular chains, and the theorem of small chains: for an open cover,
every cycle is homologous to a cycle of small simplices, and a cycle of small simplices that bounds
also bounds a chain of small simplices.
-/

noncomputable section

open Finsupp Filter Topology

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n k : ℕ}

/-- The singular chain of an affine chain. -/
def realizeAffine (n k : ℕ) : AffineChains n k →ₗ[ℤ] singularChains (ClosedSimplex n) k :=
  linearCombination ℤ fun v ↦ SingularSimplex.toChain (affineSimplex v)

@[simp]
lemma realizeAffine_single (v : Fin (k + 1) → ClosedSimplex n) (a : ℤ) :
    realizeAffine n k (single v a) = a • SingularSimplex.toChain (affineSimplex v) := by
  simp only [realizeAffine, linearCombination_single]
  exact int_smul_eq_zsmul _ a _

lemma realizeAffine_boundary (c : AffineChains n (k + 1)) :
    realizeAffine n k (affineBoundary n k c) =
      singularBoundary _ k (realizeAffine n (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    simp only [affineBoundary, linearCombination_single, map_zsmul, map_sum, realizeAffine_single,
      one_smul, singularBoundary_toChain, affineSimplex_face]

lemma realizeAffine_map {m : ℕ} (w : Fin (m + 1) → ClosedSimplex n) (c : AffineChains m k) :
    realizeAffine n k (mapAffine w k c) = pushChain (affineSimplex w) k (realizeAffine m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    simp only [mapAffine_single, realizeAffine_single, map_zsmul, pushChain_toChain]
    congr 2
    exact ContinuousMap.ext fun t ↦ (affineSimplex_affineSimplex w v t).symm

/-- The identity simplex as an affine chain. -/
def idAffine (k : ℕ) : AffineChains k k := single simplexVertex 1

lemma realizeAffine_idAffine :
    realizeAffine k k (idAffine k) = SingularSimplex.toChain (ContinuousMap.id (ClosedSimplex k)) := by
  rw [idAffine, realizeAffine_single, one_smul]
  exact congrArg SingularSimplex.toChain (ContinuousMap.ext affineSimplex_simplexVertex)

lemma mapAffine_idAffine (w : Fin (k + 1) → ClosedSimplex n) :
    mapAffine w k (idAffine k) = single w 1 := by
  rw [idAffine, mapAffine_single]
  congr 1
  exact funext fun i ↦ affineSimplex_vertex w i

/-- Barycentric subdivision of singular chains. -/
def subdivideChain (X : Type) [TopologicalSpace X] (k : ℕ) :
    singularChains X k →+ singularChains X k :=
  evalChain fun σ ↦ pushChain σ k (realizeAffine k k (subdivideAffine k k (idAffine k)))

/-- The chain homotopy between the identity and barycentric subdivision. -/
def chainHomotopy (X : Type) [TopologicalSpace X] (k : ℕ) :
    singularChains X k →+ singularChains X (k + 1) :=
  evalChain fun σ ↦ pushChain σ (k + 1) (realizeAffine k (k + 1)
    (subdivisionHomotopy k k (idAffine k)))

lemma subdivideChain_toChain (σ : SingularSimplex X k) :
    subdivideChain X k σ.toChain =
      pushChain σ k (realizeAffine k k (subdivideAffine k k (idAffine k))) :=
  evalChain_toChain _ σ

lemma chainHomotopy_toChain (σ : SingularSimplex X k) :
    chainHomotopy X k σ.toChain =
      pushChain σ (k + 1) (realizeAffine k (k + 1) (subdivisionHomotopy k k (idAffine k))) :=
  evalChain_toChain _ σ

lemma subdivideChain_pushChain (f : C(X, Y)) (c : singularChains X k) :
    subdivideChain Y k (pushChain f k c) = pushChain f k (subdivideChain X k c) :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := (subdivideChain Y k).comp (pushChain f k))
      (g := (pushChain f k).comp (subdivideChain X k)) fun σ ↦ by
      simp [subdivideChain_toChain, pushChain_comp]) c

lemma subdivideChain_realizeAffine (c : AffineChains n k) :
    subdivideChain _ k (realizeAffine n k c) = realizeAffine n k (subdivideAffine n k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    rw [← smul_single_one v a]
    simp only [map_zsmul, realizeAffine_single, one_smul, subdivideChain_toChain]
    rw [← mapAffine_idAffine v, ← mapAffine_subdivide, realizeAffine_map]

lemma chainHomotopy_realizeAffine (c : AffineChains n k) :
    chainHomotopy _ k (realizeAffine n k c) =
      realizeAffine n (k + 1) (subdivisionHomotopy n k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    rw [← smul_single_one v a]
    simp only [map_zsmul, realizeAffine_single, one_smul, chainHomotopy_toChain]
    rw [← mapAffine_idAffine v, ← mapAffine_homotopy, realizeAffine_map]

lemma chainHomotopy_pushChain (f : C(X, Y)) (c : singularChains X k) :
    chainHomotopy Y k (pushChain f k c) = pushChain f (k + 1) (chainHomotopy X k c) :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := (chainHomotopy Y k).comp (pushChain f k))
      (g := (pushChain f (k + 1)).comp (chainHomotopy X k)) fun σ ↦ by
      simp [chainHomotopy_toChain, pushChain_comp]) c

lemma singularBoundary_subdivideChain (c : singularChains X (k + 1)) :
    singularBoundary X k (subdivideChain X (k + 1) c) =
      subdivideChain X k (singularBoundary X k c) :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := (singularBoundary X k).comp (subdivideChain X (k + 1)))
      (g := (subdivideChain X k).comp (singularBoundary X k)) fun σ ↦ by
      simp only [AddMonoidHom.comp_apply, subdivideChain_toChain]
      rw [← pushChain_singularBoundary, ← realizeAffine_boundary, affineBoundary_subdivide,
        ← subdivideChain_realizeAffine, ← subdivideChain_pushChain, realizeAffine_boundary,
        pushChain_singularBoundary, realizeAffine_idAffine, pushChain_toChain,
        ContinuousMap.comp_id]) c

lemma singularBoundary_chainHomotopy (c : singularChains X (k + 1)) :
    singularBoundary X (k + 1) (chainHomotopy X (k + 1) c) +
        chainHomotopy X k (singularBoundary X k c) = c - subdivideChain X (k + 1) c :=
  DFunLike.congr_fun
    (singularChains_addHom_ext
      (f := (singularBoundary X (k + 1)).comp (chainHomotopy X (k + 1)) +
        (chainHomotopy X k).comp (singularBoundary X k))
      (g := AddMonoidHom.id _ - subdivideChain X (k + 1)) fun σ ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
        AddMonoidHom.id_apply, subdivideChain_toChain, chainHomotopy_toChain]
      have hσ : σ.toChain = pushChain σ (k + 1) (realizeAffine _ _ (idAffine (k + 1))) := by
        rw [realizeAffine_idAffine, pushChain_toChain, ContinuousMap.comp_id]
      rw [hσ, ← pushChain_singularBoundary, ← pushChain_singularBoundary, chainHomotopy_pushChain,
        ← realizeAffine_boundary, ← realizeAffine_boundary, chainHomotopy_realizeAffine,
        ← map_add, ← map_add, affineBoundary_homotopy, map_sub, map_sub]) c

lemma subdivideChain_zero (c : singularChains X 0) : subdivideChain X 0 c = c :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := subdivideChain X 0) (g := AddMonoidHom.id _) fun σ ↦ by
      simp only [subdivideChain_toChain, subdivideAffine, LinearMap.id_apply,
        realizeAffine_idAffine, pushChain_toChain, ContinuousMap.comp_id, AddMonoidHom.id_apply]) c

/-- The chains made of simplices each lying in one member of a family of sets. -/
def smallChains {ι : Type*} (U : ι → Set X) (k : ℕ) : AddSubgroup (singularChains X k) :=
  chainsOf fun σ ↦ ∃ i, Set.range σ ⊆ U i

lemma chainsWithin_le_smallChains {ι : Type*} (U : ι → Set X) (i : ι) :
    chainsWithin (U i) k ≤ smallChains U k :=
  chainsOf_le fun _ hσ ↦ toChain_mem_chainsOf ⟨i, hσ⟩

lemma mem_smallChains_pair {A B : Set X} {c : singularChains X k}
    (hc : c ∈ smallChains (fun b : Bool ↦ cond b A B) k) :
    ∃ a ∈ chainsWithin A k, ∃ b ∈ chainsWithin B k, a + b = c := by
  rw [← AddSubgroup.mem_sup]
  refine chainsOf_le (H := chainsWithin A k ⊔ chainsWithin B k) ?_ hc
  rintro σ ⟨(_ | _), hσ⟩
  · exact AddSubgroup.mem_sup_right (toChain_mem_chainsOf hσ)
  · exact AddSubgroup.mem_sup_left (toChain_mem_chainsOf hσ)

variable {ι : Type*} {U : ι → Set X}

lemma chainsWithin_range_le_smallChains {m : ℕ} (σ : SingularSimplex X m) {i : ι}
    (h : Set.range σ ⊆ U i) (c : singularChains (stdSimplex ℝ (Fin (m + 1))) k) :
    pushChain σ k c ∈ smallChains U k :=
  chainsWithin_le_smallChains U i (pushChain_mem σ (fun t ↦ h ⟨t, rfl⟩) c)

lemma subdivideChain_mem_smallChains {c : singularChains X k} (hc : c ∈ smallChains U k) :
    subdivideChain X k c ∈ smallChains U k := by
  refine map_mem_of_mem_chainsOf _ (fun σ hσ ↦ ?_) hc
  rw [subdivideChain_toChain]
  exact chainsWithin_range_le_smallChains σ hσ.choose_spec _

lemma chainHomotopy_mem_smallChains {c : singularChains X k} (hc : c ∈ smallChains U k) :
    chainHomotopy X k c ∈ smallChains U (k + 1) := by
  refine map_mem_of_mem_chainsOf _ (fun σ hσ ↦ ?_) hc
  rw [chainHomotopy_toChain]
  exact chainsWithin_range_le_smallChains σ hσ.choose_spec _

lemma iterate_subdivideChain_mem_smallChains {c : singularChains X k} (hc : c ∈ smallChains U k)
    (r : ℕ) : (subdivideChain X k)^[r] c ∈ smallChains U k := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact subdivideChain_mem_smallChains ih

lemma eventually_iterate_subdivideChain_toChain_mem (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (σ : SingularSimplex X k) :
    ∀ᶠ r in atTop, (subdivideChain X k)^[r] σ.toChain ∈ smallChains U k := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := ClosedSimplex k))
    (fun i ↦ (hU i).preimage σ.continuous) fun t _ ↦ Set.mem_iUnion.2 (hcover (σ t))
  have hsmall : IsTupleSmall 1 (simplexVertex : Fin (k + 1) → ClosedSimplex k) := by
    intro i j
    refine (dist_pi_le_iff zero_le_one).2 fun a ↦ ?_
    simp only [simplexVertex, stdSimplex.vertex_coe, Pi.single_apply, Real.dist_eq]
    split_ifs <;> norm_num
  have hq : (k : ℝ) / (k + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlim : ∀ᶠ r : ℕ in atTop, ((k : ℝ) / (k + 1)) ^ r * 1 < δ := by
    simp only [mul_one]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).eventually (gt_mem_nhds hδ)
  filter_upwards [hlim] with r hr
  have hiter : (subdivideChain X k)^[r] σ.toChain =
      pushChain σ k (realizeAffine k k ((subdivideAffine k k)^[r] (idAffine k))) := by
    clear hr
    induction r with
    | zero => simp [realizeAffine_idAffine]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        subdivideChain_pushChain, subdivideChain_realizeAffine]
  rw [hiter]
  have hmem := iterate_subdivideAffine_mem_supported r k 1 _ hsmall
  rw [← idAffine] at hmem
  rw [← Finsupp.sum_single ((subdivideAffine k k)^[r] (idAffine k)), Finsupp.sum, map_sum, map_sum]
  refine sum_mem fun u hu ↦ ?_
  rw [realizeAffine_single, map_zsmul, pushChain_toChain]
  refine zsmul_mem ?_ _
  obtain ⟨i, hi⟩ := hball (u 0) (Set.mem_univ _)
  refine toChain_mem_chainsOf ⟨i, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine hi (Metric.mem_ball.2 ?_)
  exact lt_of_le_of_lt (affineSimplex_mem_closedBall (fun a ↦ hmem hu a 0) t) hr

lemma eventually_iterate_subdivideChain_mem (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (c : singularChains X k) :
    ∀ᶠ r in atTop, (subdivideChain X k)^[r] c ∈ smallChains U k := by
  let H : AddSubgroup (singularChains X k) :=
    { carrier := {c | ∀ᶠ r in atTop, (subdivideChain X k)^[r] c ∈ smallChains U k}
      zero_mem' := .of_forall fun r ↦ by simp
      add_mem' := fun {a b} ha hb ↦ by
        filter_upwards [ha, hb] with r h1 h2
        rw [iterate_map_add]
        exact add_mem h1 h2
      neg_mem' := fun {a} ha ↦ by
        filter_upwards [ha] with r h1
        rw [iterate_map_neg]
        exact neg_mem h1 }
  exact chainsOf_le (H := H) (fun σ _ ↦ eventually_iterate_subdivideChain_toChain_mem hU hcover σ)
    (by rw [chainsOf_true]; exact AddSubgroup.mem_top c)

lemma singularBoundary_iterate_subdivideChain (r : ℕ) (c : singularChains X (k + 1)) :
    singularBoundary X k ((subdivideChain X (k + 1))^[r] c) =
      (subdivideChain X k)^[r] (singularBoundary X k c) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', singularBoundary_subdivideChain, ih,
      Function.iterate_succ_apply']

lemma exists_boundary_eq_sub_iterate {S : AddSubgroup (singularChains X (k + 1))}
    (hS : ∀ c ∈ S, subdivideChain X (k + 1) c ∈ S)
    {T : AddSubgroup (singularChains X (k + 2))} (hT : ∀ c ∈ S, chainHomotopy X (k + 1) c ∈ T)
    {z : singularChains X (k + 1)} (hz : z ∈ S) (hzc : singularBoundary X k z = 0) (r : ℕ) :
    ∃ w ∈ T, singularBoundary X (k + 1) w = z - (subdivideChain X (k + 1))^[r] z := by
  induction r with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ r ih =>
    obtain ⟨w, hw, hwz⟩ := ih
    set y := (subdivideChain X (k + 1))^[r] z with hy
    have hyS : y ∈ S := by
      clear hwz
      rw [hy]
      clear hy y
      induction r with
      | zero => simpa
      | succ r ihr => rw [Function.iterate_succ_apply']; exact hS _ ihr
    refine ⟨w + chainHomotopy X (k + 1) y, add_mem hw (hT _ hyS), ?_⟩
    have h := singularBoundary_chainHomotopy y
    rw [hy, singularBoundary_iterate_subdivideChain, hzc, iterate_map_zero, map_zero, add_zero] at h
    rw [Function.iterate_succ_apply', map_add, hwz, h]
    abel

/-- Every cycle is homologous to a cycle of small simplices. -/
theorem exists_smallChains_homologous (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    {z : singularChains X (k + 1)} (hz : singularBoundary X k z = 0) :
    ∃ w, z - singularBoundary X (k + 1) w ∈ smallChains U (k + 1) := by
  obtain ⟨r, hr⟩ := (eventually_iterate_subdivideChain_mem hU hcover z).exists
  obtain ⟨w, -, hw⟩ := exists_boundary_eq_sub_iterate (S := ⊤) (T := ⊤) (fun c _ ↦ trivial)
    (fun c _ ↦ trivial) (AddSubgroup.mem_top z) hz r
  exact ⟨w, by rw [hw, sub_sub_cancel]; exact hr⟩

/-- A small cycle that bounds, bounds a chain of small simplices. -/
theorem exists_smallChains_boundary_eq (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    {z : singularChains X k} (hz : z ∈ smallChains U k) {c : singularChains X (k + 1)}
    (hc : singularBoundary X k c = z) :
    ∃ w ∈ smallChains U (k + 1), singularBoundary X k w = z := by
  obtain ⟨r, hr⟩ := (eventually_iterate_subdivideChain_mem hU hcover c).exists
  cases k with
  | zero =>
    refine ⟨_, hr, ?_⟩
    rw [singularBoundary_iterate_subdivideChain, hc]
    clear hr
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, subdivideChain_zero]
  | succ k =>
    obtain ⟨w, hw, hwz⟩ := exists_boundary_eq_sub_iterate
      (S := smallChains U (k + 1)) (T := smallChains U (k + 2))
      (fun _ h ↦ subdivideChain_mem_smallChains h) (fun _ h ↦ chainHomotopy_mem_smallChains h) hz
      (by rw [← hc]; exact singularBoundary_boundary c) r
    refine ⟨w + (subdivideChain X (k + 2))^[r] c, add_mem hw hr, ?_⟩
    rw [map_add, hwz, singularBoundary_iterate_subdivideChain, hc, sub_add_cancel]

end Canon
