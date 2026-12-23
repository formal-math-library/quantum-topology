import Canon.Other.Proofs.Lemmas.Topology.MatrixPath
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Straight simplices around a point

Straight simplices around a point give, modulo the chains missing it, a class depending only on
the sign of the frame of their edges, and a differentiable map carries them to straight ones.
-/

noncomputable section

open Set Module

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

/-- The union of the proper faces of the standard simplex. -/
def simplexFrontier (n : ℕ) : Set (stdSimplex ℝ (Fin (n + 1))) :=
  {t | ∃ k, t k = 0}

theorem singularBoundary_id_mem_simplexFrontier (m : ℕ) :
    singularBoundary _ m (SingularSimplex.toChain
      (ContinuousMap.id _ : SingularSimplex (stdSimplex ℝ (Fin (m + 2))) (m + 1))) ∈
      chainsWithin (simplexFrontier (m + 1)) m := by
  rw [singularBoundary_toChain]
  refine sum_mem fun i _ ↦ zsmul_mem (toChain_mem_chainsOf ?_) _
  rintro _ ⟨t, rfl⟩
  refine ⟨i, ?_⟩
  show stdSimplex.map i.succAbove t i = 0
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]

/-- Simplices in a contractible space joined by a homotopy that keeps the frontier away from `p`
agree modulo the chains missing `p`. -/
theorem isNullAway_sub_of_homotopy [ContractibleSpace X] {p : X} {σ τ : SingularSimplex X (m + 1)}
    (H : C(unitInterval × stdSimplex ℝ (Fin (m + 2)), X)) (h0 : ∀ t, H (0, t) = σ t)
    (h1 : ∀ t, H (1, t) = τ t) (hne : ∀ s, ∀ t ∈ simplexFrontier (m + 1), H (s, t) ≠ p) :
    IsNullAway {p} (τ.toChain - σ.toChain) := by
  obtain ⟨y, hy⟩ := exists_pushChain_eq (singularBoundary_id_mem_simplexFrontier m)
  have hyc : y ∈ reducedCycles (simplexFrontier (m + 1)) m :=
    mem_reducedCycles_of_pushChain (by rw [hy]; exact singularBoundary_mem_reducedCycles _)
  let F : unitInterval → C(simplexFrontier (m + 1), ↥({p}ᶜ : Set X)) := fun s ↦
    ⟨fun t ↦ ⟨H (s, t), hne s t t.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hF : (F 0).Homotopic (F 1) :=
    ⟨{ toFun := fun q ↦ ⟨H (q.1, q.2), hne _ _ q.2.2⟩
       continuous_toFun := Continuous.subtype_mk (by fun_prop) _
       map_zero_left := fun t ↦ rfl
       map_one_left := fun t ↦ rfl }⟩
  have hF' : reducedClass (reducedCyclesMap (F 1) m ⟨y, hyc⟩) =
      reducedClass (reducedCyclesMap (F 0) m ⟨y, hyc⟩) := by
    rw [← reducedMap_reducedClass, ← reducedMap_reducedClass, reducedMap_eq_of_homotopic hF]
  rw [← sub_eq_zero, ← map_sub, reducedClass_eq_zero] at hF'
  obtain ⟨w, hw⟩ := hF'
  let incl := subtypeInclusion ({p}ᶜ : Set X)
  have hb : ∀ (s : unitInterval) (ρ : SingularSimplex X (m + 1)), (∀ t, H (s, t) = ρ t) →
      singularBoundary X m ρ.toChain = pushChain incl m (pushChain (F s) m y) := by
    intro s ρ hρ
    rw [← pushChain_comp, show incl.comp (F s) = ρ.comp (subtypeInclusion _) from
        ContinuousMap.ext fun t ↦ hρ t,
      pushChain_comp, hy, pushChain_singularBoundary, pushChain_toChain, ContinuousMap.comp_id]
  have hz : singularBoundary X m (τ.toChain - σ.toChain - pushChain incl (m + 1) w) = 0 := by
    rw [map_sub, map_sub, hb 1 τ h1, hb 0 σ h0, ← pushChain_singularBoundary, hw, ← map_sub,
      sub_eq_zero]
    rfl
  have := subsingleton_reducedHomology_of_contractible (X := X) (n := m + 1)
  obtain ⟨a, ha⟩ := reducedClass_eq_zero.1
    (Subsingleton.elim (reducedClass (⟨_, hz⟩ : reducedCycles X (m + 1))) 0)
  refine ⟨a, ?_⟩
  rw [ha, sub_sub_cancel]
  exact pushChain_mem _ (fun z ↦ z.2) _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The straight simplex with given vertices. -/
def straightSimplex (v : Fin (n + 1) → E) : SingularSimplex E n where
  toFun t := ∑ k, t k • v k
  continuous_toFun := continuous_finsetSum _ fun k _ ↦
    ((continuous_apply k).comp continuous_subtype_val).smul continuous_const

theorem straightSimplex_apply (v : Fin (n + 1) → E) (t : stdSimplex ℝ (Fin (n + 1))) :
    straightSimplex v t = ∑ k, t k • v k :=
  rfl

theorem straightSimplex_mem {V : Set E} (hV : Convex ℝ V) {v : Fin (n + 1) → E}
    (hv : ∀ k, v k ∈ V) (t : stdSimplex ℝ (Fin (n + 1))) : straightSimplex v t ∈ V :=
  hV.sum_mem (fun k _ ↦ t.2.1 k) t.2.2 fun k _ ↦ hv k

theorem straightSimplex_homothety (p : E) (s : ℝ) (v : Fin (n + 1) → E)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    straightSimplex (fun k ↦ p + s • (v k - p)) t = p + s • (straightSimplex v t - p) := by
  simp only [straightSimplex_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    stdSimplex.sum_eq_one, one_smul, smul_sub, smul_comm (s : ℝ), Finset.sum_sub_distrib,
    Finset.smul_sum]

/-- The edges at the first vertex. -/
def simplexEdges (v : Fin (n + 1) → E) (k : Fin n) : E :=
  v k.succ - v 0

theorem straightSimplex_eq_edges (v : Fin (n + 1) → E) (t : stdSimplex ℝ (Fin (n + 1))) :
    straightSimplex v t = v 0 + ∑ k : Fin n, t k.succ • simplexEdges v k := by
  rw [straightSimplex_apply, Fin.sum_univ_succ]
  simp only [simplexEdges, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have h : t 0 + ∑ k : Fin n, t k.succ = 1 := by
    rw [← Fin.sum_univ_succ (fun k ↦ t k)]
    exact stdSimplex.sum_eq_one t
  rw [show t 0 = 1 - ∑ k : Fin n, t k.succ by linarith, sub_smul, one_smul]
  abel

/-- An inner point of a non-degenerate straight simplex is on none of its faces. -/
theorem straightSimplex_ne_of_interior {v : Fin (n + 1) → E}
    (hind : LinearIndependent ℝ (simplexEdges v)) {t₀ : stdSimplex ℝ (Fin (n + 1))}
    (ht₀ : ∀ k, 0 < t₀ k) {t : stdSimplex ℝ (Fin (n + 1))} (ht : t ∈ simplexFrontier n) :
    straightSimplex v t ≠ straightSimplex v t₀ := by
  intro h
  rw [straightSimplex_eq_edges, straightSimplex_eq_edges, add_right_inj, ← sub_eq_zero,
    ← Finset.sum_sub_distrib] at h
  simp only [← sub_smul] at h
  have hs : ∀ k : Fin n, t k.succ = t₀ k.succ := fun k ↦
    sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind _ h k)
  have h0 : t 0 = t₀ 0 := by
    have h1 := (stdSimplex.sum_eq_one t).trans (stdSimplex.sum_eq_one t₀).symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ ↦ hs k] at h1
    linarith
  obtain ⟨k, hk⟩ := ht
  cases k using Fin.cases with
  | zero => exact (ht₀ 0).ne' (h0 ▸ hk)
  | succ k => exact (ht₀ k.succ).ne' (hs k ▸ hk)

/-- The inner points of a straight simplex spanning the space form a neighbourhood of each. -/
theorem eventually_exists_straightSimplex_eq [FiniteDimensional ℝ E] (hn : finrank ℝ E = n)
    [NeZero n] {v : Fin (n + 1) → E} (hind : LinearIndependent ℝ (simplexEdges v))
    {t₀ : stdSimplex ℝ (Fin (n + 1))} (ht₀ : ∀ k, 0 < t₀ k) :
    ∀ᶠ z in nhds (straightSimplex v t₀), ∃ t : stdSimplex ℝ (Fin (n + 1)),
      (∀ k, 0 < t k) ∧ straightSimplex v t = z := by
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by rw [Fintype.card_fin, hn])
  let a : E → Fin (n + 1) → ℝ := fun z ↦
    Fin.cons (1 - ∑ k, B.repr (z - v 0) k) fun k ↦ B.repr (z - v 0) k
  have hk : ∀ k, Continuous fun z ↦ B.repr (z - v 0) k := fun k ↦
    (B.coord k).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have ha : Continuous a := continuous_pi fun k ↦ by
    cases k using Fin.cases with
    | zero =>
      simp only [a, Fin.cons_zero]
      exact continuous_const.sub (continuous_finsetSum _ fun k _ ↦ hk k)
    | succ k => simpa [a] using hk k
  have h0 : a (straightSimplex v t₀) = t₀ := by
    have h : ∀ k, B.repr (straightSimplex v t₀ - v 0) k = t₀ k.succ := fun k ↦ by
      rw [straightSimplex_eq_edges, add_sub_cancel_left]
      simp [← show ⇑B = simplexEdges v from coe_basisOfLinearIndependentOfCardEqFinrank hind _,
        Finsupp.single_apply]
    funext k
    cases k using Fin.cases with
    | zero =>
      simp only [a, Fin.cons_zero, h]
      linarith [(Fin.sum_univ_succ fun k ↦ t₀ k).symm.trans (stdSimplex.sum_eq_one t₀)]
    | succ k => exact (by simp only [a, Fin.cons_succ]; exact h k)
  have hopen : IsOpen {f : Fin (n + 1) → ℝ | ∀ k, 0 < f k} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (continuous_apply k)
  filter_upwards [ha.continuousAt.preimage_mem_nhds (hopen.mem_nhds (h0 ▸ ht₀))] with z hz
  refine ⟨⟨a z, fun k ↦ (hz k).le, by simp [a, Fin.sum_univ_succ]⟩, hz, ?_⟩
  rw [straightSimplex_eq_edges]
  show v 0 + ∑ k : Fin n, a z k.succ • simplexEdges v k = z
  simp only [a, Fin.cons_succ,
    ← show ⇑B = simplexEdges v from coe_basisOfLinearIndependentOfCardEqFinrank hind _, B.sum_repr,
    add_sub_cancel]

/-- The straight simplex inside a convex set holding its vertices. -/
def straightSimplexIn {V : Set E} (hV : Convex ℝ V) (v : Fin (n + 1) → E) (hv : ∀ k, v k ∈ V) :
    SingularSimplex V n :=
  ⟨fun t ↦ ⟨straightSimplex v t, straightSimplex_mem hV hv t⟩,
    (straightSimplex v).continuous.subtype_mk _⟩

@[simp]
theorem coe_straightSimplexIn {V : Set E} (hV : Convex ℝ V) (v : Fin (n + 1) → E)
    (hv : ∀ k, v k ∈ V) (t : stdSimplex ℝ (Fin (n + 1))) :
    (straightSimplexIn hV v hv t : E) = straightSimplex v t :=
  rfl

/-- Straight simplices joined by a path of non-degenerate straight simplices around `p` agree
modulo the chains missing `p`. -/
theorem isNullAway_straight_of_path {V : Set E} (hV : Convex ℝ V) {p : V}
    (v : unitInterval → Fin (m + 2) → E) (hvc : Continuous v) (hv : ∀ s k, v s k ∈ V)
    (hind : ∀ s, LinearIndependent ℝ (simplexEdges (v s)))
    (hp : ∀ s, ∃ t : stdSimplex ℝ (Fin (m + 2)), (∀ k, 0 < t k) ∧ straightSimplex (v s) t = p) :
    IsNullAway {p} ((straightSimplexIn hV (v 1) (hv 1)).toChain -
      (straightSimplexIn hV (v 0) (hv 0)).toChain) := by
  have : ContractibleSpace V := hV.contractibleSpace ⟨p, p.2⟩
  refine isNullAway_sub_of_homotopy
    ⟨fun q ↦ ⟨straightSimplex (v q.1) q.2, straightSimplex_mem hV (hv q.1) q.2⟩,
      Continuous.subtype_mk (show Continuous fun q : unitInterval × stdSimplex ℝ (Fin (m + 2)) ↦
          ∑ k, (q.2 : Fin (m + 2) → ℝ) k • v q.1 k from continuous_finsetSum _ fun k _ ↦ by
        refine Continuous.smul ?_ ?_
        · exact ((continuous_apply k).comp continuous_subtype_val).comp continuous_snd
        · exact ((continuous_apply k).comp hvc).comp continuous_fst) _⟩
    (fun t ↦ rfl) (fun t ↦ rfl) fun s t ht h ↦ ?_
  obtain ⟨t₀, ht₀, hpt⟩ := hp s
  exact straightSimplex_ne_of_interior (hind s) ht₀ ht ((congrArg Subtype.val h).trans hpt.symm)

/-- A straight simplex around `p` agrees with the ones homothetic to it about `p`. -/
theorem isNullAway_homothety {V : Set E} (hV : Convex ℝ V) {p : V} {v : Fin (m + 2) → E}
    (hv : ∀ k, v k ∈ V) (hind : LinearIndependent ℝ (simplexEdges v))
    {t₀ : stdSimplex ℝ (Fin (m + 2))} (ht₀ : ∀ k, 0 < t₀ k) (hp : straightSimplex v t₀ = p)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hv' : ∀ k, (p : E) + c • (v k - p) ∈ V) :
    IsNullAway {p} ((straightSimplexIn hV v hv).toChain -
      (straightSimplexIn hV (fun k ↦ (p : E) + c • (v k - p)) hv').toChain) := by
  let r : unitInterval → ℝ := fun s ↦ c + (s : ℝ) * (1 - c)
  have hr : ∀ s, 0 < r s ∧ r s ≤ 1 := fun s ↦ ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  have hmem : ∀ s k, (p : E) + r s • (v k - p) ∈ V := fun s k ↦ by
    have := hV p.2 (hv k) (sub_nonneg.2 (hr s).2) (hr s).1.le (sub_add_cancel 1 _)
    convert this using 1
    rw [sub_smul, one_smul, smul_sub]
    abel
  have key := isNullAway_straight_of_path hV (p := p) (fun s k ↦ (p : E) + r s • (v k - p))
    (continuous_pi fun k ↦ by fun_prop) hmem
    (fun s ↦ by
      have := hind.units_smul fun _ ↦ Units.mk0 (r s) (hr s).1.ne'
      convert this using 1
      funext k
      simp [simplexEdges, smul_sub, Units.smul_def])
    (fun s ↦ ⟨t₀, ht₀, by rw [straightSimplex_homothety, hp, sub_self, smul_zero, add_zero]⟩)
  have e1 : straightSimplexIn hV v hv = straightSimplexIn hV _ (hmem 1) :=
    ContinuousMap.ext fun t ↦ Subtype.ext (by simp [r])
  have e0 : straightSimplexIn hV (fun k ↦ (p : E) + c • (v k - p)) hv' =
      straightSimplexIn hV _ (hmem 0) :=
    ContinuousMap.ext fun t ↦ Subtype.ext (by simp [r])
  rwa [e1, e0]

section Frames

variable (b : Basis (Fin (m + 1)) ℝ E)

theorem linearIndependent_of_det_ne_zero {e : Fin (m + 1) → E} (h : b.det e ≠ 0) :
    LinearIndependent ℝ e :=
  ((b.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 h)).1

/-- Two simplices around `p` whose edge frames have the same orientation are joined by such
simplices. -/
theorem exists_path_straight {p : E} {v w : Fin (m + 2) → E}
    (hvw : 0 < b.det (simplexEdges v) * b.det (simplexEdges w))
    {t t' : stdSimplex ℝ (Fin (m + 2))} (ht : ∀ k, 0 < t k) (ht' : ∀ k, 0 < t' k)
    (hp : straightSimplex v t = p) (hp' : straightSimplex w t' = p) :
    ∃ u : unitInterval → Fin (m + 2) → E, Continuous u ∧ u 0 = v ∧ u 1 = w ∧
      (∀ s, LinearIndependent ℝ (simplexEdges (u s))) ∧
      ∀ s, ∃ a : stdSimplex ℝ (Fin (m + 2)), (∀ k, 0 < a k) ∧ straightSimplex (u s) a = p := by
  set A := b.toMatrix (simplexEdges v) with hA
  set B := b.toMatrix (simplexEdges w) with hB
  have hvd : b.det (simplexEdges v) = A.det := by rw [b.det_apply]
  have hwd : b.det (simplexEdges w) = B.det := by rw [b.det_apply]
  have hA0 : A.det ≠ 0 := fun h ↦ by simp [hvd, h] at hvw
  have hpos : 0 < (A⁻¹ * B).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_mul_eq_div]
    rw [hvd, hwd] at hvw
    rcases hA0.lt_or_gt with h | h
    · exact div_pos_of_neg_of_neg (by nlinarith) h
    · exact div_pos (by nlinarith) h
  obtain ⟨P, hP⟩ := (joinedIn_det_ne_zero_one hpos).symm
  let γ : unitInterval → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun s ↦ A * P s
  let e : unitInterval → Fin (m + 1) → E := fun s k ↦ ∑ i, γ s i k • b i
  let a : unitInterval → Fin (m + 2) → ℝ := fun s k ↦ (1 - (s : ℝ)) * t k + s * t' k
  let u : unitInterval → Fin (m + 2) → E := fun s ↦
    Fin.cons (p - ∑ k, a s k.succ • e s k)
      fun k ↦ p - (∑ l, a s l.succ • e s l) + e s k
  have hγc : Continuous γ := continuous_const.matrix_mul P.continuous
  have hγd : ∀ s, (γ s).det ≠ 0 := fun s ↦ by
    rw [Matrix.det_mul]
    exact mul_ne_zero hA0 (hP s)
  have hedges : ∀ s, simplexEdges (u s) = e s := fun s ↦ funext fun k ↦ by
    simp [simplexEdges, u]
  have hmat : ∀ s, b.toMatrix (e s) = γ s := fun s ↦ by
    ext i k
    simp [Basis.toMatrix_apply, e, Finsupp.single_apply]
  have hpos' : ∀ s k, 0 < a s k := fun s k ↦ by
    rcases s.2.1.eq_or_lt with h | h
    · simp [a, ← h, ht k]
    · have := mul_nonneg (sub_nonneg.2 s.2.2) (ht k).le
      have := mul_pos h (ht' k)
      show 0 < _ + _
      linarith
  refine ⟨u, ?_, ?_, ?_, fun s ↦ linearIndependent_of_det_ne_zero b ?_, fun s ↦
    ⟨⟨a s, fun k ↦ (hpos' s k).le, ?_⟩, hpos' s, ?_⟩⟩
  · have he : ∀ k, Continuous fun s ↦ e s k := fun k ↦ continuous_finsetSum _ fun i _ ↦
      (continuous_apply_apply i k |>.comp hγc).smul continuous_const
    have ha : ∀ k, Continuous fun s ↦ a s k := fun k ↦ by fun_prop
    refine continuous_pi fun k ↦ ?_
    cases k using Fin.cases with
    | zero => simp only [u, Fin.cons_zero]; fun_prop
    | succ k => simp only [u, Fin.cons_succ]; fun_prop
  · have he : e 0 = simplexEdges v := funext fun k ↦ by
      simp only [e, γ, P.source, mul_one, hA]
      exact b.sum_toMatrix_smul_self _ k
    have h0 : p - ∑ k : Fin (m + 1), a 0 k.succ • e 0 k = v 0 := by
      rw [← hp, straightSimplex_eq_edges, he]
      simp [a]
    funext k
    cases k using Fin.cases with
    | zero => simpa [u] using h0
    | succ k =>
      simp only [u, Fin.cons_succ]
      rw [h0, he]
      exact add_sub_cancel _ _
  · have he : e 1 = simplexEdges w := funext fun k ↦ by
      simp only [e, γ, P.target, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA0), one_mul, hB]
      exact b.sum_toMatrix_smul_self _ k
    have h1 : p - ∑ k : Fin (m + 1), a 1 k.succ • e 1 k = w 0 := by
      rw [← hp', straightSimplex_eq_edges, he]
      simp [a]
    funext k
    cases k using Fin.cases with
    | zero => simpa [u] using h1
    | succ k =>
      simp only [u, Fin.cons_succ]
      rw [h1, he]
      exact add_sub_cancel _ _
  · rw [b.det_apply, hedges, hmat]
    exact hγd s
  · simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one,
      sub_add_cancel]
  · rw [straightSimplex_eq_edges, hedges]
    simp only [u, Fin.cons_zero]
    exact sub_add_cancel _ _

/-- Straight simplices around `p` with edge frames of the same orientation agree modulo the chains
missing `p`, inside any convex neighbourhood. -/
theorem isNullAway_straight {V : Set E} (hV : Convex ℝ V) {p : V} (hVp : V ∈ nhds (p : E))
    {v w : Fin (m + 2) → E} (hv : ∀ k, v k ∈ V) (hw : ∀ k, w k ∈ V)
    (hvw : 0 < b.det (simplexEdges v) * b.det (simplexEdges w))
    {t t' : stdSimplex ℝ (Fin (m + 2))} (ht : ∀ k, 0 < t k) (ht' : ∀ k, 0 < t' k)
    (hp : straightSimplex v t = p) (hp' : straightSimplex w t' = p) :
    IsNullAway {p} ((straightSimplexIn hV v hv).toChain -
      (straightSimplexIn hV w hw).toChain) := by
  obtain ⟨u, huc, hu0, hu1, huind, hup⟩ := exists_path_straight b hvw ht ht' hp hp'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hVp
  obtain ⟨C, hC⟩ := (isCompact_range
    (continuous_norm.comp (huc.sub (continuous_const (y := fun _ ↦ (p : E)))))).bddAbove
  obtain ⟨c, hc, hc1, hcr⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * C < r := by
    refine ⟨min 1 (r / (2 * (|C| + 1))), by positivity, min_le_left _ _, ?_⟩
    calc min 1 (r / (2 * (|C| + 1))) * C ≤ r / (2 * (|C| + 1)) * |C| :=
          (mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg C))
      _ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg C]
  have hmem : ∀ s k, (p : E) + c • (u s k - p) ∈ V := fun s k ↦ hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc.le) hcr
    exact (norm_le_pi_norm (u s - fun _ ↦ (p : E)) k).trans (hC ⟨s, rfl⟩))
  have hvu : ∀ k, (p : E) + c • (v k - p) ∈ V := hu0 ▸ hmem 0
  have hwu : ∀ k, (p : E) + c • (w k - p) ∈ V := hu1 ▸ hmem 1
  have h1 := isNullAway_homothety hV hv (hu0 ▸ huind 0) ht hp hc hc1 hvu
  have h2 := isNullAway_homothety hV hw (hu1 ▸ huind 1) ht' hp' hc hc1 hwu
  have h3 := isNullAway_straight_of_path hV (p := p) (fun s k ↦ (p : E) + c • (u s k - p))
    (continuous_pi fun k ↦ by fun_prop) hmem
    (fun s ↦ by
      have := (huind s).units_smul fun _ ↦ Units.mk0 c hc.ne'
      convert this using 1
      funext k
      simp [simplexEdges, smul_sub, Units.smul_def])
    (fun s ↦ by
      obtain ⟨a, ha, hap⟩ := hup s
      exact ⟨a, ha, by rw [straightSimplex_homothety, hap, sub_self, smul_zero, add_zero]⟩)
  simp only [hu0, hu1] at h3
  have := h1.sub (h2.add h3)
  convert this using 1
  abel

end Frames

section Swap

theorem straightSimplex_comp (v : Fin (n + 1) → E) {k : ℕ} (f : Fin (k + 1) → Fin (n + 1))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    straightSimplex (v ∘ f) t = straightSimplex v (stdSimplex.map f t) := by
  simp only [straightSimplex_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_smul, Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (fun l _ ↦ Finset.mem_univ (f l))
    fun l ↦ t l • v (f l)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l hl ↦ by
    rw [(Finset.mem_filter.1 hl).2]

theorem face_straightSimplexIn {V : Set E} (hV : Convex ℝ V) (v : Fin (n + 2) → E)
    (hv : ∀ k, v k ∈ V) (i : Fin (n + 2)) :
    (straightSimplexIn hV v hv).face i =
      straightSimplexIn hV (v ∘ i.succAbove) fun _ ↦ hv _ :=
  ContinuousMap.ext fun t ↦ Subtype.ext (straightSimplex_comp v i.succAbove t).symm

/-- A straight simplex with a vertex left out of the map of indices misses the inner points. -/
theorem straightSimplexIn_mem_of_ne {V : Set E} (hV : Convex ℝ V) {v : Fin (n + 1) → E}
    (hind : LinearIndependent ℝ (simplexEdges v)) {p : V} {t₀ : stdSimplex ℝ (Fin (n + 1))}
    (ht₀ : ∀ k, 0 < t₀ k) (hp : straightSimplex v t₀ = p) (f : Fin (n + 1) → Fin (n + 1))
    (hv : ∀ k, v (f k) ∈ V) {l : Fin (n + 1)} (hl : ∀ k, f k ≠ l) :
    (straightSimplexIn hV (v ∘ f) hv).toChain ∈ chainsWithin ({p}ᶜ : Set V) n := by
  refine toChain_mem_chainsOf ?_
  rintro _ ⟨t, rfl⟩ h
  refine straightSimplex_ne_of_interior hind ht₀ (t := stdSimplex.map f t) ⟨l, ?_⟩ ?_
  · simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hl]
  · rw [hp, ← straightSimplex_comp]
    exact congrArg Subtype.val h

/-- Exchanging the first two vertices changes the sign modulo the chains missing an inner
point. -/
theorem isNullAway_swap {V : Set E} (hV : Convex ℝ V) {p : V} {v : Fin (m + 2) → E}
    (hv : ∀ k, v k ∈ V) (hind : LinearIndependent ℝ (simplexEdges v))
    {t₀ : stdSimplex ℝ (Fin (m + 2))} (ht₀ : ∀ k, 0 < t₀ k) (hp : straightSimplex v t₀ = p) :
    IsNullAway {p} ((straightSimplexIn hV v hv).toChain +
      (straightSimplexIn hV (v ∘ Equiv.swap 0 1) fun _ ↦ hv _).toChain) := by
  let g : Fin (m + 3) → Fin (m + 2) := fun j ↦
    ⟨if (j : ℕ) < 2 then j else if (j : ℕ) = 2 then 0 else (j : ℕ) - 1, by split_ifs <;> omega⟩
  have hsucc : ∀ (i : Fin (m + 3)) (k : Fin (m + 2)), (i.succAbove k : ℕ) =
      if (k : ℕ) < i then (k : ℕ) else k + 1 := fun i k ↦ by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp
  have h2 : 2 % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  let e : SingularSimplex V (m + 2) := straightSimplexIn hV (v ∘ g) fun k ↦ hv _
  refine ⟨e.toChain, ?_⟩
  rw [singularBoundary_toChain, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have f0 : e.face 0 = straightSimplexIn hV (v ∘ Equiv.swap 0 1) fun k ↦ hv _ := by
    rw [face_straightSimplexIn]
    refine ContinuousMap.ext fun t ↦ Subtype.ext (congrArg (fun w ↦ straightSimplex w t)
      (funext fun k ↦ congrArg v ?_))
    refine Fin.ext ?_
    rcases k with ⟨_ | _ | k, hk⟩ <;> simp [g, Equiv.swap_apply_def, Fin.ext_iff, h2]
  have f2 : e.face 2 = straightSimplexIn hV v hv := by
    rw [face_straightSimplexIn]
    refine ContinuousMap.ext fun t ↦ Subtype.ext (congrArg (fun w ↦ straightSimplex w t)
      (funext fun k ↦ congrArg v ?_))
    refine Fin.ext ?_
    rcases k with ⟨_ | _ | k, hk⟩ <;> simp [g, hsucc, h2]
  have hrest : ∀ i : Fin (m + 3), i ≠ 0 → i ≠ 2 →
      (-1 : ℤ) ^ (i : ℕ) • (e.face i).toChain ∈ chainsWithin ({p}ᶜ : Set V) (m + 1) := by
    intro i hi0 hi2
    refine zsmul_mem ?_ _
    rw [face_straightSimplexIn]
    refine straightSimplexIn_mem_of_ne hV hind ht₀ hp (g ∘ i.succAbove) (fun k ↦ hv _)
      (l := g i) fun k h ↦ ?_
    simp only [g, Function.comp_apply, hsucc, Fin.ext_iff] at h
    rw [Ne, Fin.ext_iff] at hi0 hi2
    rw [show ((2 : Fin (m + 3)) : ℕ) = 2 from h2] at hi2
    rw [Fin.val_zero] at hi0
    split_ifs at h <;> omega
  rw [f0, show (Fin.succ (Fin.succ (0 : Fin (m + 1)))) = (2 : Fin (m + 3)) from rfl, f2]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_two, neg_one_sq]
  have h1 := hrest (Fin.succ 0) (Fin.succ_ne_zero _) (by simp [Fin.ext_iff, h2])
  have hS : ∑ i : Fin m, (-1 : ℤ) ^ (i.succ.succ.succ : ℕ) • (e.face i.succ.succ.succ).toChain ∈
      chainsWithin ({p}ᶜ : Set V) (m + 1) :=
    sum_mem fun i _ ↦ hrest _ (Fin.succ_ne_zero _) (by simp [Fin.ext_iff, h2])
  convert neg_mem (add_mem h1 hS) using 1
  abel

/-- Exchanging the first two vertices reverses the frame of edges. -/
theorem det_simplexEdges_swap (b : Basis (Fin (m + 1)) ℝ E) (v : Fin (m + 2) → E) :
    b.det (simplexEdges (v ∘ Equiv.swap 0 1)) = -b.det (simplexEdges v) := by
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i k ↦
    if i = 0 then -1 else if i = k then 1 else 0
  have hT : T.det = -1 := by
    rw [Matrix.det_of_isUpperTriangular (show T.BlockTriangular id from fun i k (hik : k < i) ↦ by
      simp [T, hik.ne', (lt_of_le_of_lt (Fin.zero_le k) hik).ne'])]
    simp [T]
  have key : b.toMatrix (simplexEdges (v ∘ Equiv.swap 0 1)) = b.toMatrix (simplexEdges v) * T := by
    ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases k using Fin.cases with
    | zero =>
      simp [Basis.toMatrix_apply, T, simplexEdges, Fin.succ_ne_zero]
    | succ k =>
      rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [T, Fin.succ_ne_zero, hl])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      have h2 : Equiv.swap (0 : Fin (m + 2)) 1 k.succ.succ = k.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun h ↦ Fin.succ_ne_zero k (Fin.succ_injective _ h))
      simp [Basis.toMatrix_apply, T, simplexEdges, Fin.succ_ne_zero, h2]
  rw [b.det_apply, b.det_apply, key, Matrix.det_mul, hT, mul_neg_one]

end Swap

section Linearisation

variable [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near a point with invertible derivative, a map carries straight simplices around the point to
simplices agreeing with straight ones modulo the chains missing the image. -/
theorem exists_isNullAway_linearisation {f : E → F} {p : E} {L : E ≃L[ℝ] F}
    (hf : HasFDerivAt f (L : E →L[ℝ] F) p) {U : Set E} (hU : U ∈ nhds p) (hfU : ContinuousOn f U)
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball p ρ ⊆ U ∧ ∀ v : Fin (m + 2) → E,
      (∀ k, v k ∈ Metric.ball p ρ) → LinearIndependent ℝ (simplexEdges v) →
      ∀ t₀ : stdSimplex ℝ (Fin (m + 2)), (∀ k, 0 < t₀ k) → straightSimplex v t₀ = p →
      ∃ (hw : ∀ k, f p + L (v k - p) ∈ Metric.ball (f p) r)
        (σ : SingularSimplex (Metric.ball (f p) r) (m + 1)),
        (∀ t, (σ t : F) = f (straightSimplex v t)) ∧
        IsNullAway {⟨f p, Metric.mem_ball_self hr⟩}
          ((straightSimplexIn (convex_ball (f p) r) _ hw).toChain - σ.toChain) := by
  obtain ⟨K, hKpos, hK⟩ := (L.toContinuousLinearMap.toLinearMap).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 L.injective)
  have hKpos' : (0 : ℝ) < K := NNReal.coe_pos.2 hKpos
  have hKle : ∀ h, ‖h‖ ≤ K * ‖L h‖ := fun h ↦ by simpa using hK.le_mul_dist h 0
  let N := ‖(L : E →L[ℝ] F)‖
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU
    (hf.isLittleO.bound (c := (2 * (K : ℝ))⁻¹) (by positivity)))
  refine ⟨min ρ₁ (r / (N + (2 * (K : ℝ))⁻¹ + 1)), by positivity,
    fun y hy ↦ (hball (Metric.ball_subset_ball (min_le_left _ _) hy)).1,
    fun v hv hind t₀ ht₀ hp ↦ ?_⟩
  set ρ := min ρ₁ (r / (N + (2 * (K : ℝ))⁻¹ + 1))
  have hρr : ρ * (N + (2 * (K : ℝ))⁻¹) < r := by
    have h1 : ρ * (N + (2 * (K : ℝ))⁻¹ + 1) ≤ r := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    have : 0 < ρ := by positivity
    nlinarith
  have hb : ∀ y ∈ Metric.ball p ρ, ‖f y - f p - L (y - p)‖ ≤ (2 * (K : ℝ))⁻¹ * ‖y - p‖ :=
    fun y hy ↦ (hball (Metric.ball_subset_ball (min_le_left _ _) hy)).2
  have hL : ∀ y ∈ Metric.ball p ρ, ‖L (y - p)‖ ≤ N * ρ ∧ ‖y - p‖ ≤ ρ := fun y hy ↦ by
    have h : ‖y - p‖ ≤ ρ := (dist_eq_norm y p ▸ Metric.mem_ball.1 hy).le
    exact ⟨((L : E →L[ℝ] F).le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)), h⟩
  have hσ : ∀ t, straightSimplex v t ∈ Metric.ball p ρ :=
    straightSimplex_mem (convex_ball _ _) hv
  have hmix : ∀ y ∈ Metric.ball p ρ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      f p + (L (y - p) + s • (f y - f p - L (y - p))) ∈ Metric.ball (f p) r := by
    intro y hy s hs
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have h2 : ‖s • (f y - f p - L (y - p))‖ ≤ (2 * (K : ℝ))⁻¹ * ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
        ((hb y hy).trans (mul_le_mul_of_nonneg_left (hL y hy).2 (by positivity)))
    have h1 := (hL y hy).1
    have h3 := norm_add_le (L (y - p)) (s • (f y - f p - L (y - p)))
    linarith
  have hw : ∀ k, f p + L (v k - p) ∈ Metric.ball (f p) r := fun k ↦ by
    simpa using hmix (v k) (hv k) 0 ⟨le_rfl, zero_le_one⟩
  have hfc : Continuous fun t ↦ f (straightSimplex v t) :=
    hfU.comp_continuous (straightSimplex v).continuous
      fun t ↦ (hball (Metric.ball_subset_ball (min_le_left _ _) (hσ t))).1
  have hfr : ∀ t, f (straightSimplex v t) ∈ Metric.ball (f p) r := fun t ↦ by
    simpa using hmix _ (hσ t) 1 ⟨zero_le_one, le_rfl⟩
  let σ : SingularSimplex (Metric.ball (f p) r) (m + 1) :=
    ⟨fun t ↦ ⟨f (straightSimplex v t), hfr t⟩, hfc.subtype_mk hfr⟩
  refine ⟨hw, σ, fun t ↦ rfl, ?_⟩
  have : ContractibleSpace (Metric.ball (f p) r) :=
    (convex_ball (f p) r).contractibleSpace ⟨f p, Metric.mem_ball_self hr⟩
  refine isNullAway_sub_of_homotopy
    ⟨fun q ↦ ⟨_, hmix _ (hσ q.2) (1 - (q.1 : ℝ))
        ⟨sub_nonneg.2 q.1.2.2, by linarith [q.1.2.1]⟩⟩,
      Continuous.subtype_mk ?_ _⟩ (fun t ↦ Subtype.ext ?_) (fun t ↦ Subtype.ext ?_)
    fun s t ht h ↦ ?_
  · have h1 := hfc.comp (continuous_snd (X := unitInterval))
    have h2 : Continuous fun q : unitInterval × stdSimplex ℝ (Fin (m + 2)) ↦
        straightSimplex v q.2 := (straightSimplex v).continuous.comp continuous_snd
    have h3 : Continuous fun q : unitInterval × stdSimplex ℝ (Fin (m + 2)) ↦
        L (straightSimplex v q.2 - p) := L.continuous.comp (h2.sub continuous_const)
    exact continuous_const.add (h3.add (((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst))).smul ((h1.sub continuous_const).sub h3)))
  · simp [σ]
  · show f p + _ = straightSimplex _ t
    simp only [Set.Icc.coe_one, sub_self, zero_smul, add_zero, straightSimplex_apply,
      Finset.sum_add_distrib, smul_add, ← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul,
      map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  · have hne : straightSimplex v t - p ≠ 0 :=
      sub_ne_zero.2 (hp ▸ straightSimplex_ne_of_interior hind ht₀ ht)
    have h0 : L (straightSimplex v t - p) =
        -((1 - (s : ℝ)) • (f (straightSimplex v t) - f p - L (straightSimplex v t - p))) :=
      eq_neg_of_add_eq_zero_left (by simpa using congrArg Subtype.val h)
    have h1 : ‖L (straightSimplex v t - p)‖ ≤
        (2 * (K : ℝ))⁻¹ * ‖straightSimplex v t - p‖ := by
      rw [h0, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.2.1])).trans (hb _ (hσ t))
    have h2 := hKle (straightSimplex v t - p)
    have h3 : 0 < ‖straightSimplex v t - p‖ := norm_pos_iff.2 hne
    have h4 : (K : ℝ) * ((2 * (K : ℝ))⁻¹ * ‖straightSimplex v t - p‖) =
        ‖straightSimplex v t - p‖ / 2 := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hKpos'.le]

end Linearisation

end Canon

end
