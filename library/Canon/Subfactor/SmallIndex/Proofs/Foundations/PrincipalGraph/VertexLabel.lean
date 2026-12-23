import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.LevelLabel
import Canon.Lemmas.Subfactor.ProjectionGraph
import Canon.Lemmas.SmallIndexSubfactors.Foundations.TowerGraphs

/-!
# The bimodules of the new projections

In a Jones tower a new minimal projection of depth `d` of the relative commutants
`(T c)' ∩ T (k + c)`, `c ≤ 1`, times the Jones projection of index `d + c + 1`, cuts out an
irreducible bimodule two levels up. These bimodules label the graph of new projections: every
irreducible bimodule is one of them, up to isomorphism exactly once, and the edges are the bimodule
maps.

## Main results

* `SmallIndexSubfactors.isLabelling_vertexLabel`: the bimodules label the graph of new
  projections.
* `SmallIndexSubfactors.depthLabel_one_iso_unit`: the base is labelled by the unit bimodule.
-/

-- Instances under the binders and subobjects here need the deeper synthesis of pending goals.
set_option maxSynthPendingDepth 3

namespace SmallIndexSubfactors

open Subfactor MulOpposite
open LambdaLattice (IsMinimalProjection ProjectionEquiv)
open scoped TensorProduct

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {c d : ℕ} {P : Subalgebra ℂ (T 1)} {e' : ℕ → B}

/-- The bimodule of an element `p` of depth `d`: what `p * e (d + c + 1)` cuts out at the level
`d + c + 2`. -/
noncomputable def depthLabel (hJ : IsJonesTower N M T e tr) (c : ℕ) (P : Subalgebra ℂ (T 1))
    (d : ℕ) (p : B) : Label (baseLevel T) P :=
  levelLabel hJ P (d + c + 2) (p * e (d + c + 1))

/-- The bimodule of a vertex of the graph of new projections: that of a representative. -/
noncomputable def vertexLabel (hJ : IsJonesTower N M T e tr) (c : ℕ) (e' : ℕ → B)
    (P : Subalgebra ℂ (T 1))
    (v : ProjectionVertex (fun k => relativeCommutant (T c) (T (k + c))) e') :
    Label (baseLevel T) P :=
  depthLabel hJ c P v.1 v.2.out.1

/-- At a positive level the bimodule of a minimal projection is the one of its depth. -/
theorem levelLabel_iso_depthLabel (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (hK : 1 ≤ d + c) {p : B}
    (hp : IsMinimalProjection (relativeCommutant (T c) (T (d + c))) p) :
    (levelLabel hJ P (d + c) p).Iso (depthLabel hJ c P d p) :=
  levelLabel_iso_mul_e hJ hc hP hK hp.1 hp.2.1.isIdempotentElem

/-- The bimodule of a minimal projection of any depth is irreducible. -/
theorem isIrreducible_depthLabel (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) {p : B}
    (hp : IsMinimalProjection (relativeCommutant (T c) (T (d + c))) p) :
    (depthLabel hJ c P d p).IsIrreducible :=
  isIrreducible_levelLabel hJ hc hP (by omega)
    (isMinimalProjection_mul_e hJ.isAlgebraic (Nat.le_add_left c d) hp)

/-- Equivalent minimal projections of one depth have isomorphic bimodules. -/
theorem depthLabel_iso_of_projectionEquiv (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) {p q : B}
    (hp : IsMinimalProjection (relativeCommutant (T c) (T (d + c))) p)
    (hq : IsMinimalProjection (relativeCommutant (T c) (T (d + c))) q)
    (h : ProjectionEquiv (relativeCommutant (T c) (T (d + c))) p q) :
    (depthLabel hJ c P d p).Iso (depthLabel hJ c P d q) :=
  levelLabel_iso_of_projectionEquiv hJ hc hP (by omega)
    (isMinimalProjection_mul_e hJ.isAlgebraic (Nat.le_add_left c d) hp)
    (isMinimalProjection_mul_e hJ.isAlgebraic (Nat.le_add_left c d) hq)
    ((projectionEquiv_mul_e_iff hJ.isAlgebraic (Nat.le_add_left c d) hp hq).2 h)

/-- Minimal projections of one depth with isomorphic bimodules are equivalent. -/
theorem projectionEquiv_of_depthLabel_iso (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) {p q : B}
    (hp : IsMinimalProjection (relativeCommutant (T c) (T (d + c))) p)
    (hq : IsMinimalProjection (relativeCommutant (T c) (T (d + c))) q)
    (h : (depthLabel hJ c P d p).Iso (depthLabel hJ c P d q)) :
    ProjectionEquiv (relativeCommutant (T c) (T (d + c))) p q := by
  have hp' := isMinimalProjection_mul_e hJ.isAlgebraic (Nat.le_add_left c d) hp
  have hq' := isMinimalProjection_mul_e hJ.isAlgebraic (Nat.le_add_left c d) hq
  obtain ⟨x, hx, h0⟩ := exists_mul_mul_ne_zero_of_iso hJ hc hP (by omega) hp' hq'.1
    hq'.2.1.isIdempotentElem h
  exact (projectionEquiv_mul_e_iff hJ.isAlgebraic (Nat.le_add_left c d) hp hq).1
    (projectionEquiv_of_mul_mul_ne_zero (tr_pos_relativeCommutant hJ)
      hp' hq' hx h0)

/-- **The bimodule higher up.** At every level of its parity from two on above it, the bimodule
of a minimal projection is that of a minimal projection in the ideal of the Jones projection. -/
theorem exists_depthLabel_iso_mem_span (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) {p : B}
    (hp : IsMinimalProjection (relativeCommutant (T c) (T (d + c))) p) (j : ℕ) :
    ∃ z, IsMinimalProjection (relativeCommutant (T c) (T (d + c + 2 * j + 2))) z ∧
      z ∈ Submodule.span ℂ {a | ∃ x ∈ relativeCommutant (T c) (T (d + c + 2 * j + 2)),
        ∃ y ∈ relativeCommutant (T c) (T (d + c + 2 * j + 2)),
          a = x * e (d + c + 2 * j + 1) * y} ∧
      (depthLabel hJ c P d p).Iso (levelLabel hJ P (d + c + 2 * j + 2) z) := by
  have h := hJ.isAlgebraic
  induction j with
  | zero =>
    refine ⟨p * e (d + c + 1), isMinimalProjection_mul_e h (Nat.le_add_left c d) hp,
      Submodule.subset_span ⟨p, relativeCommutant_le_of_le h (by omega) hp.1, 1, one_mem _, ?_⟩,
      Label.iso_refl _⟩
    rw [mul_one]
  | succ j ih =>
    obtain ⟨z, hz, -, hiso⟩ := ih
    refine ⟨z * e (d + c + 2 * (j + 1) + 1), isMinimalProjection_mul_e h (by omega) hz,
      Submodule.subset_span ⟨z, relativeCommutant_le_of_le h (by omega) hz.1, 1, one_mem _, ?_⟩,
      Label.iso_trans hiso (levelLabel_iso_mul_e hJ hc hP (by omega) hz.1
        hz.2.1.isIdempotentElem)⟩
    rw [mul_one]

/-- The ideal of a Jones projection absorbs multiplication on the right. -/
theorem mul_mem_span_mul_e {S : StarSubalgebra ℂ B} {f z u : B}
    (hz : z ∈ Submodule.span ℂ {a | ∃ x ∈ S, ∃ y ∈ S, a = x * f * y}) (hu : u ∈ S) :
    z * u ∈ Submodule.span ℂ {a | ∃ x ∈ S, ∃ y ∈ S, a = x * f * y} := by
  induction hz using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    exact Submodule.subset_span ⟨x, hx, y * u, mul_mem hy hu, mul_assoc _ _ _⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul s a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ s ha

variable (he0 : e' 0 = 0) (he : ∀ k, e' (k + 1) = e (k + 1 + c))

include he in
/-- The ideal of depth `j + 2` is that of the Jones projection of index `j + c + 1`. -/
theorem projectionIdeal_add_two (j : ℕ) :
    projectionIdeal (fun k => relativeCommutant (T c) (T (k + c))) e' (j + 2) =
      Submodule.span ℂ {a | ∃ x ∈ relativeCommutant (T c) (T (j + c + 2)),
        ∃ y ∈ relativeCommutant (T c) (T (j + c + 2)), a = x * e (j + c + 1) * y} := by
  rw [projectionIdeal, show j + 2 - 1 = j + 1 by omega, he, show j + 1 + c = j + c + 1 by omega]
  show Submodule.span ℂ {a | ∃ x ∈ relativeCommutant (T c) (T (j + 2 + c)),
    ∃ y ∈ relativeCommutant (T c) (T (j + 2 + c)), a = x * e (j + c + 1) * y} = _
  rw [show j + 2 + c = j + c + 2 by omega]

include he0 in
/-- The ideal of depth at most one is zero. -/
theorem projectionIdeal_eq_bot {A : ℕ → StarSubalgebra ℂ B} (hd : d ≤ 1) :
    projectionIdeal A e' d = ⊥ := by
  rw [projectionIdeal, show d - 1 = 0 by omega, he0, Submodule.span_eq_bot]
  rintro a ⟨x, -, y, -, rfl⟩
  simp

include he in
/-- The bimodule of a new projection is not the bimodule of a projection of lower depth. -/
theorem not_depthLabel_iso_of_lt (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) {p q : B} {d' : ℕ} (hd : d < d')
    (hp : IsMinimalProjection (relativeCommutant (T c) (T (d + c))) p)
    (hq : IsMinimalProjection (relativeCommutant (T c) (T (d' + c))) q)
    (hnew : q ∉ projectionIdeal (fun k => relativeCommutant (T c) (T (k + c))) e' d') :
    ¬ (depthLabel hJ c P d p).Iso (depthLabel hJ c P d' q) := by
  intro hiso
  have hpar : (d + c + 2) % 2 = (d' + c + 2) % 2 := mod_two_eq_of_iso hJ hiso
  obtain ⟨j, rfl⟩ : ∃ j, d' = d + 2 * j + 2 := ⟨(d' - d - 2) / 2, by omega⟩
  obtain ⟨z, hz, hzI, hzp⟩ := exists_depthLabel_iso_mem_span hJ hc hP hp j
  have hlev : d + 2 * j + 2 + c = d + c + 2 * j + 2 := by omega
  rw [projectionIdeal_add_two he, show d + 2 * j + c = d + c + 2 * j by omega] at hnew
  have hqiso := levelLabel_iso_depthLabel hJ hc hP (by omega) hq
  rw [hlev] at hq hqiso
  have hzq := Label.iso_trans hqiso (Label.iso_trans (Label.iso_symm hiso) hzp)
  obtain ⟨x, hx, h0⟩ := exists_mul_mul_ne_zero_of_iso hJ hc hP (by omega) hq hz.1
    hz.2.1.isIdempotentElem hzq
  exact h0 (mul_eq_zero_of_notMem_span hJ.isAlgebraic (by omega) hq hnew
    (mul_mem_span_mul_e hzI hx))

include he0 he in
/-- Every minimal projection has the bimodule of a vertex. -/
theorem exists_vertexLabel_iso (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) :
    ∀ d, ∀ p, IsMinimalProjection (relativeCommutant (T c) (T (d + c))) p →
      ∃ v, (depthLabel hJ c P d p).Iso (vertexLabel hJ c e' P v) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p hp
    by_cases hnew : p ∈ projectionIdeal (fun k => relativeCommutant (T c) (T (k + c))) e' d
    · obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := by
        by_contra hcon
        rw [projectionIdeal_eq_bot he0 (show d ≤ 1 by
          by_contra hd
          exact hcon ⟨d - 2, by omega⟩), Submodule.mem_bot] at hnew
        exact hp.2.2.1 hnew
      rw [projectionIdeal_add_two he] at hnew
      have hlev : j + 2 + c = j + c + 2 := by omega
      have hpdepth := levelLabel_iso_depthLabel hJ hc hP (by omega) hp
      rw [hlev] at hp hpdepth
      obtain ⟨r, hr, hpr⟩ :=
        exists_projectionEquiv_mul_e hJ.isAlgebraic (Nat.le_add_left c j) hp hnew
      obtain ⟨v, hv⟩ := ih j (by omega) r hr
      exact ⟨v, Label.iso_trans (Label.iso_symm hpdepth) (Label.iso_trans
        (levelLabel_iso_of_projectionEquiv hJ hc hP (by omega) hp
          (isMinimalProjection_mul_e hJ.isAlgebraic (Nat.le_add_left c j) hr) hpr) hv)⟩
    · refine ⟨⟨d, Quot.mk _ ⟨p, hp, hnew⟩⟩, ?_⟩
      let x : {p : B // IsMinimalProjection (relativeCommutant (T c) (T (d + c))) p ∧
        p ∉ projectionIdeal (fun k => relativeCommutant (T c) (T (k + c))) e' d} := ⟨p, hp, hnew⟩
      have hout := projectionEquiv_quot_out (fun k => relativeCommutant (T c) (T (k + c))) e' d x
      exact depthLabel_iso_of_projectionEquiv hJ hc hP hp (Quot.out (Quot.mk _ x)).2.1 hout.symm

include he in
/-- The edges from a bimodule to that of a new projection of greater depth: the corner one depth
up, and none further up. -/
theorem edges_depthLabel_of_lt (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) {p q : B} {d' : ℕ} (hd : d < d')
    (hp : IsMinimalProjection (relativeCommutant (T c) (T (d + c))) p)
    (hq : IsMinimalProjection (relativeCommutant (T c) (T (d' + c))) q)
    (hnew : q ∉ projectionIdeal (fun k => relativeCommutant (T c) (T (k + c))) e' d') :
    (depthLabel hJ c P d p).edges (depthLabel hJ c P d' q) =
      if d' = d + 1 then Module.finrank ℂ
        (projectionCorner (fun k => relativeCommutant (T c) (T (k + c))) d' p q)
      else 0 := by
  have h := hJ.isAlgebraic
  rcases eq_or_ne d' (d + 1) with rfl | hne
  · rw [if_pos rfl]
    have hqiso := levelLabel_iso_depthLabel hJ hc hP (by omega) hq
    have hp' := isMinimalProjection_mul_e h (Nat.le_add_left c d) hp
    change _ = Module.finrank ℂ
      ((relativeCommutant (T c) (T (d + 1 + c))).toSubalgebra.toSubmodule.map
        ((LinearMap.mulLeft ℂ p).comp (LinearMap.mulRight ℂ q)))
    rw [show d + 1 + c = d + c + 1 by omega] at hq hqiso ⊢
    rw [Label.edges_comm, ← Label.edges_congr hqiso]
    change (levelLabel hJ P (d + c + 1) q).edges (levelLabel hJ P (d + c + 2) (p * e (d + c + 1)))
        = _
    rw [edges_levelLabel hJ hc hP (by omega) hq.1 hq.2.1 hp'.1 hp'.2.1,
      finrank_corner_mul_e h (Nat.le_add_left c d) hp.1 hq.1,
      finrank_corner_comm _ hp.2.1.isSelfAdjoint.star_eq hq.2.1.isSelfAdjoint.star_eq]
  · rw [if_neg hne]
    rcases Nat.even_or_odd (d' - d) with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact edges_levelLabel_of_mod_two_eq hJ (by omega) _ _
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain rfl : d' = d + 2 * j + 1 + 2 := by omega
      obtain ⟨z, hz, hzI, hzp⟩ := exists_depthLabel_iso_mem_span hJ hc hP hp j
      have hqiso := levelLabel_iso_depthLabel hJ hc hP (by omega) hq
      rw [show d + 2 * j + 1 + 2 + c = d + c + 2 * j + 2 + 1 by omega] at hq hqiso
      rw [projectionIdeal_add_two he, show d + 2 * j + 1 + c + 2 = d + c + 2 * j + 2 + 1 by omega,
        show d + 2 * j + 1 + c + 1 = d + c + 2 * j + 2 by omega] at hnew
      rw [Label.edges_congr hzp, Label.edges_comm, ← Label.edges_congr hqiso, Label.edges_comm,
        edges_levelLabel hJ hc hP (by omega) hz.1 hz.2.1 hq.1 hq.2.1]
      have hzI' := span_mul_e_le_succ h (c := c) (j := d + c + 2 * j) (by omega) hzI
      have hbot : (relativeCommutant (T c)
          (T (d + c + 2 * j + 2 + 1))).toSubalgebra.toSubmodule.map
            ((LinearMap.mulLeft ℂ z).comp (LinearMap.mulRight ℂ q)) = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 ?_
        rintro _ ⟨x, hx, rfl⟩
        exact (mul_assoc z x q).symm.trans
          (mul_eq_zero_of_notMem_span h (j := d + c + 2 * j + 1) (by omega) hq hnew
            (mul_mem_span_mul_e hzI' hx))
      rw [hbot, finrank_bot]

include he0 he in
/-- **The labelling of the graph of new projections** by irreducible bimodules. -/
theorem isLabelling_vertexLabel (hJ : IsJonesTower N M T e tr) (hc : c ≤ 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c)
    (h1 : IsMinimalProjection (relativeCommutant (T c) (T (0 + c))) 1 ∧
      (1 : B) ∉ projectionIdeal (fun k => relativeCommutant (T c) (T (k + c))) e' 0) :
    IsLabelling (baseLevel T) P
      (projectionGraph (fun k => relativeCommutant (T c) (T (k + c))) e' h1)
      (vertexLabel hJ c e' P) := by
  refine ⟨fun v => isIrreducible_depthLabel hJ hc hP v.2.out.2.1, ?_, fun X hX => ?_, ?_⟩
  · rintro ⟨d, v⟩ ⟨d', w⟩ hvw
    rcases lt_trichotomy d d' with hlt | rfl | hgt
    · exact (not_depthLabel_iso_of_lt he hJ hc hP hlt v.out.2.1 w.out.2.1 w.out.2.2 hvw).elim
    · refine congrArg (Sigma.mk d) ?_
      rw [← Quot.out_eq v, ← Quot.out_eq w]
      exact Quot.sound (projectionEquiv_of_depthLabel_iso hJ hc hP v.out.2.1 w.out.2.1 hvw)
    · exact (not_depthLabel_iso_of_lt he hJ hc hP hgt w.out.2.1 v.out.2.1 v.out.2.2
        (Label.iso_symm hvw)).elim
  · obtain ⟨K, p, hK, hp, hXp⟩ := exists_levelLabel_iso hJ hc hP X hX
    obtain ⟨d, rfl⟩ : ∃ d, K = d + c := ⟨K - c, by omega⟩
    obtain ⟨v, hv⟩ := exists_vertexLabel_iso he0 he hJ hc hP d p hp
    exact ⟨v, Label.iso_trans hXp (Label.iso_trans (levelLabel_iso_depthLabel hJ hc hP hK hp) hv)⟩
  · rintro ⟨d, v⟩ ⟨d', w⟩
    change (if d' = d + 1 then _ else if d = d' + 1 then _ else 0) =
      (depthLabel hJ c P d v.out.1).edges (depthLabel hJ c P d' w.out.1)
    rcases lt_trichotomy d d' with hlt | rfl | hgt
    · rw [edges_depthLabel_of_lt he hJ hc hP hlt v.out.2.1 w.out.2.1 w.out.2.2,
        if_neg (show ¬ d = d' + 1 by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
      exact (edges_levelLabel_of_mod_two_eq hJ rfl _ _).symm
    · rw [Label.edges_comm, edges_depthLabel_of_lt he hJ hc hP hgt w.out.2.1 v.out.2.1 v.out.2.2,
        if_neg (show ¬ d' = d + 1 by omega)]

/-- The bimodule of the unit at depth zero is the unit bimodule over `T 0`. -/
theorem depthLabel_one_iso_unit (hJ : IsJonesTower N M T e tr) :
    (depthLabel hJ 0 (baseLevel T) 0 1).Iso
      (Sum.inl (unitSubBimodule (baseLevel T) (baseLevel T) (baseLevel T))) := by
  have h := hJ.isAlgebraic
  have hP : ∀ x : T 1, x ∈ baseLevel T ↔ (x : B) ∈ T 0 := fun _ => Iff.rfl
  have h1 := isMinimalProjection_one_of_isJonesTower hJ
  have hirr : (depthLabel hJ 0 (baseLevel T) 0 1).IsIrreducible :=
    isIrreducible_depthLabel hJ zero_le_one hP h1.1
  have he1 : (1 : B) * e (0 + 0 + 1) = e 1 := one_mul _
  rw [depthLabel, he1, show 0 + 0 + 2 = 0 + 2 * (0 + 1) by omega, levelLabel_even] at hirr ⊢
  change IsSimpleModule (↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ)
    (levelSubmodule hJ 0 1 0 (baseLevel T) (baseLevel T) (e 1)) at hirr
  let ξ₀ : TensorPowerSucc (baseLevel T) 0 := TensorPowerSucc.mk (baseLevel T) 0 1
  have hL : idealMap hJ 0 1 0 ξ₀ = e 1 := by
    rw [idealMap_apply, TensorPowerToTowerSanity.tensorPowerToTower_zero,
      TensorPowerSucc.zeroEquiv_mk_one]
    simp [altWord, altProj]
  have hle : Submodule.span (↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ) {ξ₀} ≤
      levelSubmodule hJ 0 1 0 (baseLevel T) (baseLevel T) (e 1) := by
    refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span ?_))
    change e 1 * idealMap hJ 0 1 0 ξ₀ = idealMap hJ 0 1 0 ξ₀
    rw [hL, h.e_mul_self]
  have hne : Submodule.span (↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ) {ξ₀} ≠ ⊥ := fun hbot => by
    have h0 : ξ₀ = 0 := by
      simpa [hbot] using Submodule.mem_span_singleton_self
        (R := ↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ) ξ₀
    exact h.e_ne_zero 0 (hL.symm.trans ((congrArg _ h0).trans (map_zero _)))
  have heq := ((isSimpleModule_iff_isAtom.1 hirr).le_iff.1 hle).resolve_left hne
  exact ⟨LinearEquiv.ofEq _ _ heq.symm⟩

/-- The bimodule of the unit at depth zero of the shifted levels is the unit bimodule over
`T 1`. -/
theorem depthLabel_one_iso_unit_top (hJ : IsJonesTower N M T e tr) :
    (depthLabel hJ 1 ⊤ 0 1).Iso (Sum.inr (unitSubBimodule (baseLevel T) ⊤ ⊤)) := by
  have hP : ∀ x : T 1, x ∈ (⊤ : Subalgebra ℂ (T 1)) ↔ (x : B) ∈ T 1 := mem_top_iff_mem_one
  have h1 : IsMinimalProjection (relativeCommutant (T 1) (T (0 + 1))) (1 : B) :=
    (isMinimalProjection_one_dual hJ).1
  have hlev := levelLabel_iso_depthLabel hJ le_rfl hP (d := 0) le_rfl h1
  refine Label.iso_trans (Label.iso_symm hlev) ?_
  have hirr := isIrreducible_levelLabel hJ le_rfl hP (K := 1) le_rfl h1
  change (levelLabel hJ ⊤ 1 1).Iso _
  have hodd : levelLabel hJ (⊤ : Subalgebra ℂ (T 1)) 1 (1 : B) =
      Sum.inr ⟨(0 : ℕ).succPNat, levelSubmodule hJ 1 0 0 (⊤ : Subalgebra ℂ (T 1)) ⊤ (1 : B)⟩ :=
    levelLabel_odd hJ 0 1
  rw [hodd] at hirr ⊢
  change IsSimpleModule (↥(⊤ : Subalgebra ℂ (T 1)) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ (T 1)))ᵐᵒᵖ)
    (levelSubmodule hJ 1 0 0 (⊤ : Subalgebra ℂ (T 1)) ⊤ (1 : B)) at hirr
  let ξ₀ : TensorPowerSucc (baseLevel T) 0 := TensorPowerSucc.mk (baseLevel T) 0 1
  have hle : Submodule.span (↥(⊤ : Subalgebra ℂ (T 1)) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ (T 1)))ᵐᵒᵖ)
      {ξ₀} ≤ levelSubmodule hJ 1 0 0 (⊤ : Subalgebra ℂ (T 1)) ⊤ (1 : B) :=
    Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span (one_mul _)))
  have hne : Submodule.span (↥(⊤ : Subalgebra ℂ (T 1)) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ (T 1)))ᵐᵒᵖ)
      {ξ₀} ≠ ⊥ := fun hbot => by
    have h0 : ξ₀ = 0 := by
      simpa [hbot] using Submodule.mem_span_singleton_self
        (R := ↥(⊤ : Subalgebra ℂ (T 1)) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ (T 1)))ᵐᵒᵖ) ξ₀
    have h2 := congrArg (fun ξ => (TensorPowerSucc.zeroEquiv (baseLevel T) ξ : B)) h0
    simp only [ξ₀, TensorPowerSucc.zeroEquiv_mk_one, map_zero] at h2
    exact hJ.isAlgebraic.one_ne_zero h2
  have heq := ((isSimpleModule_iff_isAtom.1 hirr).le_iff.1 hle).resolve_left hne
  exact ⟨LinearEquiv.ofEq _ _ heq.symm⟩

end SmallIndexSubfactors
