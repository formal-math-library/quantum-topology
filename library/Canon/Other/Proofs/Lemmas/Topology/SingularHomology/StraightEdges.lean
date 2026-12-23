import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Homomorphisms on edges in a set of a vector space

Let a homomorphism of one-chains vanish on the boundaries within a set. It adds on straight
triangles in the set, changes along a straight deformation of an edge by the values of the tracks
of its ends, and vanishes on all cycles of the set once it is, on the members of an open cover,
the difference of one function of the ends.

## Main results

* `Canon.hom_straight_triangle`, `Canon.hom_edge_deformed`, `Canon.hom_piecewise_straight`;
* `Canon.hom_eq_zero_of_potential`.
-/

noncomputable section

open Set

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Type} [AddCommGroup A]
  {Y : Set E} {Φ : singularChains E 1 →+ A}

/-- The straight edge between two points. -/
def straightEdgeChain (p q : E) : singularChains E 1 :=
  SingularSimplex.toChain (straightSimplex ![p, q])

theorem singularBoundary_straightSimplex_three (p q r : E) :
    singularBoundary E 1 (straightSimplex ![p, q, r]).toChain =
      straightEdgeChain q r - straightEdgeChain p r + straightEdgeChain p q := by
  have hf : ∀ i : Fin 3, (straightSimplex ![p, q, r]).face i =
      straightSimplex (![p, q, r] ∘ i.succAbove) := fun i =>
    ContinuousMap.ext fun t => (straightSimplex_comp _ i.succAbove t).symm
  rw [singularBoundary_toChain, Fin.sum_univ_three, hf, hf, hf,
    show ![p, q, r] ∘ (0 : Fin 3).succAbove = ![q, r] by funext k; fin_cases k <;> rfl,
    show ![p, q, r] ∘ (1 : Fin 3).succAbove = ![p, r] by funext k; fin_cases k <;> rfl,
    show ![p, q, r] ∘ (2 : Fin 3).succAbove = ![p, q] by funext k; fin_cases k <;> rfl]
  simp [straightEdgeChain, sub_eq_add_neg]

variable (hΦ : ∀ d ∈ chainsWithin Y 2, Φ (singularBoundary E 1 d) = 0)
include hΦ

/-- The values add on a straight triangle in the set. -/
theorem hom_straight_triangle {S : Set E} (hS : Convex ℝ S) (hSY : S ⊆ Y) {p q r : E}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
    Φ (straightEdgeChain p r) = Φ (straightEdgeChain p q) + Φ (straightEdgeChain q r) := by
  have h := hΦ (straightSimplex ![p, q, r]).toChain (toChain_mem_chainsOf (range_subset_iff.2
    fun t => hSY (straightSimplex_mem hS (fun k => by fin_cases k <;> assumption) t)))
  rw [singularBoundary_straightSimplex_three, map_add, map_sub] at h
  linear_combination (norm := abel) -h

theorem hom_straight_self {p : E} (hp : p ∈ Y) : Φ (straightEdgeChain p p) = 0 := by
  simpa using hom_straight_triangle hΦ (convex_singleton p) (singleton_subset_iff.2 hp)
    (rfl : p ∈ ({p} : Set E)) (rfl : p ∈ ({p} : Set E)) (rfl : p ∈ ({p} : Set E))

/-- Along a straight deformation within the set the value of an edge changes by those of the tracks
of its ends. -/
theorem hom_edge_deformed {σ τ : SingularSimplex E 1}
    (h : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • τ t + r • σ t ∈ Y) :
    Φ σ.toChain - Φ τ.toChain =
      Φ (straightEdgeChain (τ (stdSimplex.vertex 1)) (σ (stdSimplex.vertex 1))) -
        Φ (straightEdgeChain (τ (stdSimplex.vertex 0)) (σ (stdSimplex.vertex 0))) := by
  let e : ℝ → stdSimplex ℝ (Fin 2) := fun a =>
    ⟨![1 - (projIcc 0 1 zero_le_one a : ℝ), projIcc 0 1 zero_le_one a],
      fun k => by fin_cases k <;> simp [(projIcc 0 1 zero_le_one a).2.1,
        (projIcc 0 1 zero_le_one a).2.2], by simp [Fin.sum_univ_two]⟩
  have he : Continuous e := Continuous.subtype_mk (continuous_pi fun k => by
    fin_cases k <;> simp <;> fun_prop) _
  have hec : ∀ t : stdSimplex ℝ (Fin 2), e (t 1) = t := fun t => by
    have hs := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_two] at hs
    have hp : (projIcc 0 1 zero_le_one (t 1) : ℝ) = t 1 := by
      rw [projIcc_of_mem _ ⟨stdSimplex.zero_le t 1, stdSimplex.le_one t 1⟩]
    refine stdSimplex.ext (funext fun k => ?_)
    fin_cases k
    · show 1 - (projIcc 0 1 zero_le_one (t 1) : ℝ) = t 0
      rw [hp]; linarith
    · exact hp
  have hev : ∀ k : Fin 2, e (k : ℕ) = stdSimplex.vertex k := fun k => by
    refine stdSimplex.ext (funext fun i => ?_)
    fin_cases k <;> fin_cases i <;> simp [e, projIcc_left, projIcc_right] <;> rfl
  let c : ℝ → ℝ := fun r => projIcc 0 1 zero_le_one r
  let G : C(ℝ × ℝ, E) := ⟨fun x => (1 - c x.2) • τ (e x.1) + c x.2 • σ (e x.1), by
    have hc : Continuous fun x : ℝ × ℝ => c x.2 :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
    exact ((continuous_const.sub hc).smul (τ.continuous.comp (he.comp continuous_fst))).add
      (hc.smul (σ.continuous.comp (he.comp continuous_fst)))⟩
  have hG : ∀ x, G x ∈ Y := fun x => h _ _ (projIcc 0 1 zero_le_one x.2).2
  let g : ℝ × ℝ → ℝ × ℝ → A := fun P Q => Φ (pushChain G 1 (straightEdgeChain P Q))
  have tri : ∀ P Q R, g P R = g P Q + g Q R := fun P Q R => by
    have h := hΦ _ (pushChain_mem G hG (straightSimplex ![P, Q, R]).toChain)
    rw [← pushChain_singularBoundary, singularBoundary_straightSimplex_three] at h
    simp only [map_add, map_sub] at h
    simp only [g]
    linear_combination (norm := abel) -h
  have hpush : ∀ (P Q : ℝ × ℝ) (f : SingularSimplex E 1),
      (∀ t : stdSimplex ℝ (Fin 2), G (t 0 • P + t 1 • Q) = f t) → g P Q = Φ f.toChain :=
    fun P Q f hf => by
      simp only [g, straightEdgeChain, pushChain_toChain]
      refine congrArg Φ (congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_))
      rw [ContinuousMap.comp_apply, straightSimplex_apply, Fin.sum_univ_two]
      exact hf t
  have ht1 : ∀ t : stdSimplex ℝ (Fin 2), (projIcc 0 1 zero_le_one (t 1) : ℝ) = t 1 := fun t => by
    rw [projIcc_of_mem _ ⟨stdSimplex.zero_le t 1, stdSimplex.le_one t 1⟩]
  have hs1 : ∀ t : stdSimplex ℝ (Fin 2), t 0 = 1 - t 1 := fun t => by
    have := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_two] at this
    linarith
  have top : g (0, 1) (1, 1) = Φ σ.toChain := hpush _ _ _ fun t => by
    simp [G, c, projIcc_right, hec, hs1]
  have bottom : g (0, 0) (1, 0) = Φ τ.toChain := hpush _ _ _ fun t => by
    simp [G, c, projIcc_left, hec]
  have side : ∀ k : Fin 2, g ((k : ℕ), 0) ((k : ℕ), 1) =
      Φ (straightEdgeChain (τ (stdSimplex.vertex k)) (σ (stdSimplex.vertex k))) := fun k =>
    hpush _ _ _ fun t => by
      have e1 : t 0 • ((k : ℕ) : ℝ) + t 1 • ((k : ℕ) : ℝ) = ((k : ℕ) : ℝ) := by
        rw [hs1, smul_eq_mul, smul_eq_mul]; ring
      show (1 - c _) • τ (e _) + c _ • σ (e _) = _
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, e1, hev]
      rw [straightSimplex_apply, Fin.sum_univ_two]
      simp [c, ht1, hs1]
  have h0 := side 0
  have h1 := side 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
  rw [← top, ← bottom, ← h0, ← h1]
  linear_combination (norm := abel) (tri (0, 0) (1, 0) (1, 1)) - tri (0, 0) (0, 1) (1, 1)

/-- The value of a piecewise straight curve is the sum of those of its pieces. -/
theorem hom_piecewise_straight (γ : C(ℝ, E)) (hγ : ∀ t, γ t ∈ Y) {m : ℕ} {u : ℕ → ℝ}
    (haff : ∀ i < m, ∀ θ ∈ Icc (0 : ℝ) 1,
      γ ((1 - θ) * u i + θ * u (i + 1)) = (1 - θ) • γ (u i) + θ • γ (u (i + 1))) :
    Φ (pushChain γ 1 (straightEdgeChain (u 0) (u m))) =
      ∑ i ∈ Finset.range m, Φ (straightEdgeChain (γ (u i)) (γ (u (i + 1)))) := by
  have hpiece : ∀ i < m, Φ (pushChain γ 1 (straightEdgeChain (u i) (u (i + 1)))) =
      Φ (straightEdgeChain (γ (u i)) (γ (u (i + 1)))) := fun i hi => by
    simp only [straightEdgeChain, pushChain_toChain]
    refine congrArg Φ (congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_))
    have hs := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_two] at hs
    rw [ContinuousMap.comp_apply, straightSimplex_apply, straightSimplex_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show t 0 = 1 - t 1 by linarith, smul_eq_mul, smul_eq_mul]
    exact haff i hi _ ⟨stdSimplex.zero_le t 1, stdSimplex.le_one t 1⟩
  have tri : ∀ a b c : ℝ, Φ (pushChain γ 1 (straightEdgeChain a c)) =
      Φ (pushChain γ 1 (straightEdgeChain a b)) + Φ (pushChain γ 1 (straightEdgeChain b c)) :=
    fun a b c => by
      have h := hΦ _ (pushChain_mem γ hγ (straightSimplex ![a, b, c]).toChain)
      rw [← pushChain_singularBoundary, singularBoundary_straightSimplex_three] at h
      simp only [map_add, map_sub] at h
      linear_combination (norm := abel) -h
  induction m with
  | zero => simpa using tri (u 0) (u 0) (u 0)
  | succ m ih =>
    rw [Finset.sum_range_succ, tri (u 0) (u m) (u (m + 1)), hpiece m (by omega),
      ih (fun i hi => haff i (by omega)) fun i hi => hpiece i (by omega)]

omit hΦ [NormedSpace ℝ E] in
/-- A homomorphism that on the small edges of an open cover is the change of one function of the
ends, and that vanishes on boundaries, vanishes on cycles. -/
theorem hom_eq_zero_of_potential {ι : Type*} {U : ι → Set E}
    (hΦ : ∀ d ∈ chainsWithin Y 2, Φ (singularBoundary E 1 d) = 0) (hU : ∀ i, IsOpen (U i))
    (hcover : Y ⊆ ⋃ i, U i) (p : E → A)
    (hp : ∀ σ : SingularSimplex E 1, range σ ⊆ Y → (∃ i, range σ ⊆ U i) →
      Φ σ.toChain = p (σ (stdSimplex.vertex 1)) - p (σ (stdSimplex.vertex 0)))
    {c : singularChains E 1} (hc : c ∈ chainsWithin Y 1) (hc0 : singularBoundary E 0 c = 0) :
    Φ c = 0 := by
  rw [← pushChain_chainRestriction hc] at hc0 ⊢
  set c' := chainRestriction Y 1 c
  rw [← pushChain_singularBoundary] at hc0
  have hc'0 : singularBoundary _ 0 c' = 0 := by
    rw [← chainRestriction_pushChain Y (singularBoundary _ 0 c'), hc0, map_zero]
  obtain ⟨w, hw⟩ := exists_smallChains_homologous (U := fun i => (Subtype.val ⁻¹' U i : Set ↥Y))
    (fun i => (hU i).preimage continuous_subtype_val)
    (fun x => (mem_iUnion.1 (hcover x.2)).imp fun _ h => h) hc'0
  let Φ' := Φ.comp (pushChain (subtypeInclusion Y) 1)
  let p' : singularChains ↥Y 0 →+ A := evalChain fun q => p (q (stdSimplex.vertex 0)).1
  have hΦw : Φ' (singularBoundary _ 1 w) = 0 := by
    show Φ (pushChain _ 1 _) = 0
    rw [pushChain_singularBoundary]
    exact hΦ _ (pushChain_mem _ (fun x => x.2) w)
  have key : Φ' (c' - singularBoundary _ 1 w) =
      p' (singularBoundary _ 0 (c' - singularBoundary _ 1 w)) := by
    refine chainsOf_le (H := Φ'.eqLocus (p'.comp (singularBoundary _ 0))) (fun σ hσ => ?_) hw
    obtain ⟨i, hi⟩ := hσ
    show Φ (pushChain _ 1 σ.toChain) = p' (singularBoundary _ 0 σ.toChain)
    rw [pushChain_toChain, singularBoundary_toChain, Fin.sum_univ_two, hp _
      (range_subset_iff.2 fun t => (σ t).2) ⟨i, range_subset_iff.2 fun t => hi ⟨t, rfl⟩⟩]
    simp only [map_add, map_zsmul, p', evalChain_toChain, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one, one_smul, neg_one_smul, SingularSimplex.face, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, stdSimplex.map_vertex]
    simp [subtypeInclusion, sub_eq_add_neg]
  rw [map_sub, hΦw, sub_zero, map_sub, hc'0, singularBoundary_boundary, sub_zero, map_zero] at key
  exact key

end Canon

end
