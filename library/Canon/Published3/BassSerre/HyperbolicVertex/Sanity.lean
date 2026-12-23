/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hyperbolic.Manifold.Sanity
import Canon.Lemmas.Checks.Hyperbolic.ParabolicFixedPoint
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.CommutingParabolic
import Canon.Lemmas.Hyperbolic.Whitehead.Volume
import Canon.Lemmas.Links3.BassSerre.StarEdges
import Canon.Published3.BassSerre.HyperbolicVertex
import Canon.Published3.Hyperbolic.BoundaryAction.Sanity
import Canon.Published3.Hyperbolic.CuspidalMaps
import Mathlib.Algebra.Module.PUnit

/-!
# Tests for hyperbolic vertices

* Example: the exterior of the Whitehead link.  Without its edges the vertex is not hyperbolic.
* The vertex group has no centre; two independent commuting elements of it fix a common edge, and
  each edge is the only one that some element fixes.
* The translates of a hyperbolic vertex are hyperbolic.
-/

namespace Published3.BassSerre.HyperbolicVertexSanity

open Hyperbolic HyperboloidModel MulAction BoundaryActionSanity
open scoped OnePoint MatrixGroups

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V} {v : V}

/-! ### The group of the Whitehead link -/

/-- The group of the Whitehead link permutes its parabolic fixed points. -/
theorem isParabolicFixedPoint_boundaryAction (g : Whitehead.group) {p : OnePoint ℂ}
    (hp : IsParabolicFixedPoint Whitehead.group p) :
    IsParabolicFixedPoint Whitehead.group (boundaryAction g p) := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨A, -, rfl⟩ : g ∈ _ := Whitehead.group_eq_map ▸ hg
  exact (boundaryAction_moebius _ p).symm ▸ isParabolicFixedPoint_moebiusAtInfinity
    (fun γ hγ => mul_mem (mul_mem hg hγ) (inv_mem hg)) hp

/-- The action of the group of the Whitehead link on its parabolic fixed points. -/
noncomputable instance : MulAction Whitehead.group
    {p : OnePoint ℂ // IsParabolicFixedPoint Whitehead.group p} where
  smul g p := ⟨boundaryAction g p, isParabolicFixedPoint_boundaryAction g p.2⟩
  one_smul p := Subtype.ext (congrArg (· p.1) (map_one boundaryAction))
  mul_smul g h p := Subtype.ext (congrArg (· p.1) (map_mul boundaryAction g.1 h.1))

/-- Example.  The exterior of the Whitehead link, with collars cut off along its two boundary tori:
the tree is a star, with one edge for each parabolic fixed point of the group of the link. -/
theorem isHyperbolicVertex_whitehead : IsHyperbolicVertex Whitehead.group (SimpleGraph.starGraph
    (none : Option {p // IsParabolicFixedPoint Whitehead.group p})) none := by
  refine ⟨⟨_, Whitehead.model, ?_⟩, starStabilizerEquiv _ _, starEquiv _, fun k a b =>
    (smul_eq_iff_smul_starEquiv_eq k a b).trans Subtype.ext_iff⟩
  rw [Whitehead.volume_eq_eight_mul_lobachevsky_of_Γ_eq_group _ rfl]
  exact ENNReal.ofReal_lt_top

/-! ### Properties -/

/-- The vertex group has trivial centre and more than one element; so it is not abelian. -/
theorem center_eq_bot (h : IsHyperbolicVertex G T v) :
    Subgroup.center (stabilizer G v) = ⊥ ∧ Nontrivial (stabilizer G v) := by
  obtain ⟨M, e, -⟩ := h
  constructor
  · rw [Subgroup.eq_bot_iff_forall]
    intro z hz
    by_contra hz1
    refine M.volume_lt_top.ne (M.hyperbolicStructure.volume_eq_top_of_central (e z) (e z).2
      (fun h => hz1 (e.map_eq_one_iff.1 (Subtype.ext h))) fun g hg => ?_)
    have := congrArg e (Subgroup.mem_center_iff.1 hz (e.symm ⟨g, hg⟩))
    simpa using congrArg Subtype.val this
  · by_contra hG
    rw [not_nontrivial_iff_subsingleton] at hG
    refine M.volume_lt_top.ne (M.hyperbolicStructure.volume_eq_top_of_Γ_eq_bot ?_)
    exact (Subgroup.eq_bot_iff_forall _).2 fun g hg =>
      congrArg Subtype.val (e.symm.injective (Subsingleton.elim (e.symm ⟨g, hg⟩) (e.symm 1)))

/-- For each edge at the vertex, an element of the vertex group fixes this edge and no other. -/
theorem exists_smul_eq_self_iff (h : IsHyperbolicVertex G T v) (a : T.neighborSet v) :
    ∃ k : stabilizer G v, ∀ b : T.neighborSet v, k • (b : V) = b ↔ b = a := by
  obtain ⟨M, e, c, hc⟩ := h
  obtain ⟨g, hg, hfix⟩ := (Checks.ParabolicFixedPoint.isParabolicFixedPoint_iff _ _).1 (c a).2
  refine ⟨e.symm ⟨_, hg⟩, fun b => ?_⟩
  rw [hc, e.apply_symm_apply, boundaryAction_moebius, hfix, ← Subtype.ext_iff, c.apply_eq_iff_eq]

/-- Two independent commuting elements of the group of a hyperbolic 3-manifold fix a common
parabolic fixed point. -/
theorem exists_boundaryAction_eq_self {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {x y : S.Γ} (hxy : x * y = y * x) (hind : ∀ m n : ℤ, x ^ m * y ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ p, IsParabolicFixedPoint S.Γ p ∧ boundaryAction x p = p ∧ boundaryAction y p = p := by
  obtain ⟨A, hA⟩ := exists_moebius_eq_mul_self x.1
  obtain ⟨B, hB⟩ := exists_moebius_eq_mul_self y.1
  have hc : Commute x y := hxy
  have hAΓ : moebius A ∈ S.Γ := hA ▸ (x * x).2
  have hi : ∀ m n : ℤ, moebius A ^ m * moebius B ^ n = 1 → m = 0 ∧ n = 0 := fun m n h => by
    have := hind (2 * m) (2 * n) (Subtype.ext ?_)
    · omega
    · rw [← hA, ← hB] at h
      simpa [zpow_mul, pow_two, zpow_ofNat] using h
  have htr := trace_eq_two_or_eq_neg_two_of_moebius_commute S.free S.properlyDiscontinuous hAΓ
    (hB ▸ (y * y).2) (by
      rw [← hA, ← hB]
      exact congrArg Subtype.val ((hc.mul_left hc).mul_right (hc.mul_left hc)).eq) hi
  have hA1 : moebius A ≠ 1 := fun h => one_ne_zero (hi 1 0 (by simp [h])).1
  have hpar : (A : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := isParabolic_toGL_of_trace
    (fun h => hA1 (by rw [h, map_one])) (fun h => hA1 ((moebius_eq_one_iff A).2 (.inr h)))
    (by rwa [Matrix.trace_fin_two] at htr)
  obtain ⟨p, hp, hu⟩ := (Checks.ParabolicFixedPoint.isParabolic_iff_existsUnique A).1 hpar
  have key : ∀ z : S.Γ, Commute z x → boundaryAction z p = p := fun z hz => by
    refine hu _ ?_
    rw [← boundaryAction_moebius, ← hA] at hp ⊢
    have h := congrArg (fun w : S.Γ => boundaryAction w p) (hz.mul_right hz).eq
    simp only [Subgroup.coe_mul, map_mul, Homeomorph.mul_apply] at h hp ⊢
    rw [← h, hp]
  exact ⟨p, ⟨A, hAΓ, hpar, hp⟩, key x (.refl x), key y hc.symm⟩

/-- Two independent commuting elements of the vertex group fix a common edge at the vertex: the tori
of the piece lie in its boundary. -/
theorem exists_smul_eq_self_of_commute (h : IsHyperbolicVertex G T v) {x y : stabilizer G v}
    (hxy : x * y = y * x) (hind : ∀ m n : ℤ, x ^ m * y ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ a, T.Adj v a ∧ x • a = a ∧ y • a = a := by
  obtain ⟨M, e, c, hc⟩ := h
  obtain ⟨p, hp, hx, hy⟩ := exists_boundaryAction_eq_self M.hyperbolicStructure (x := e x)
    (y := e y) (by rw [← map_mul, hxy, map_mul])
    fun m n h => hind m n (e.injective (by simpa using h))
  obtain ⟨a, ha⟩ := c.surjective ⟨p, hp⟩
  exact ⟨a, a.2, (hc x a a).2 (by rwa [ha]), (hc y a a).2 (by rwa [ha])⟩

/-- If the group acts by automorphisms of the tree, the translates of a hyperbolic vertex are
hyperbolic. -/
theorem isHyperbolicVertex_smul (hT : ∀ (g : G) (a b : V), T.Adj a b → T.Adj (g • a) (g • b))
    (h : IsHyperbolicVertex G T v) (g : G) : IsHyperbolicVertex G T (g • v) := by
  obtain ⟨M, e, c, hc⟩ := h
  have hg : ∀ a, T.Adj v (g⁻¹ • a) ↔ T.Adj (g • v) a := fun a =>
    ⟨fun h => by simpa using hT g _ _ h, fun h => by simpa using hT g⁻¹ _ _ h⟩
  refine ⟨M, (stabilizerEquivStabilizer rfl).symm.trans e,
    ((MulAction.toPerm g⁻¹).subtypeEquiv fun a => (hg a).symm).trans c, fun k a b => ?_⟩
  have hk : (stabilizerEquivStabilizer rfl).symm k • g⁻¹ • a.1 = g⁻¹ • k • a.1 := by
    rw [Subgroup.smul_def, stabilizerEquivStabilizer_symm_apply, Subgroup.smul_def]
    simp [mul_smul]
  exact (smul_left_cancel_iff g⁻¹).symm.trans (hk ▸ hc _ ⟨_, (hg a).2 a.2⟩ ⟨_, (hg b).2 b.2⟩)

/-! ### A vertex without edges -/

/-- The group of the Whitehead link contains a longitude, the translation by `-1 - 2i`. -/
theorem translation_mem_whitehead : translation (-(1 + 2 * Complex.I)) ∈ Whitehead.group := by
  have ha : translation 1 ∈ Whitehead.group := Subgroup.subset_closure (.inl rfl)
  have hb : moebius (parabolicMatrix 0 (-1 + Complex.I)) ∈ Whitehead.group :=
    Subgroup.subset_closure (.inr rfl)
  rw [← moebius_translationMatrix] at ha ⊢
  have h1 (w : ℂ) : (translationMatrix w : Matrix (Fin 2) (Fin 2) ℂ) = !![1, w; 0, 1] := rfl
  have h2 (w : ℂ) : (parabolicMatrix 0 w : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; w, 1] := by
    simp [parabolicMatrix]
  have e : translationMatrix (-(1 + 2 * Complex.I)) = -1 * (parabolicMatrix 0 (-1 + Complex.I) *
      translationMatrix 1 * (parabolicMatrix 0 (-1 + Complex.I))⁻¹ * (translationMatrix 1)⁻¹ *
      (parabolicMatrix 0 (-1 + Complex.I))⁻¹ * translationMatrix 1 *
      parabolicMatrix 0 (-1 + Complex.I)) := by
    refine Subtype.ext ?_
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_one, h1, h2,
      Matrix.adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff]
  rw [e, map_mul, (moebius_eq_one_iff (-1)).2 (.inr rfl), one_mul]
  simp only [map_mul, map_inv]
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hb ha) (inv_mem hb)) (inv_mem ha))
    (inv_mem hb)) ha) hb

/-- Non-example.  A single vertex whose group is that of the Whitehead link: the edges for the cusps
are missing. -/
theorem not_isHyperbolicVertex_isolated :
    ¬ IsHyperbolicVertex Whitehead.group (⊥ : SimpleGraph Unit) () := by
  intro h
  have hz (m n : ℤ) (h : translation 1 ^ m * translation (-(1 + 2 * Complex.I)) ^ n = 1) :
      m = 0 ∧ n = 0 := by
    rw [translation_zpow, translation_zpow, ← translation_add, ← translation_zero] at h
    have h := Complex.ext_iff.1 (translation_injective h)
    have hn : n = 0 := by simpa using h.2
    exact ⟨by simpa [hn] using h.1, hn⟩
  obtain ⟨a, ha, -⟩ := exists_smul_eq_self_of_commute h
    (x := ⟨⟨translation 1, Subgroup.subset_closure (.inl rfl)⟩, rfl⟩)
    (y := ⟨⟨_, translation_mem_whitehead⟩, rfl⟩)
    (Subtype.ext (Subtype.ext (by
      change translation _ * translation _ = translation _ * translation _
      rw [← translation_add, add_comm, translation_add])))
    fun m n h => hz m n (congrArg (fun z => z.1.1) h)
  exact ha

end Published3.BassSerre.HyperbolicVertexSanity
