import Canon.Other.Proofs.Lemmas.StableHomotopy.PlaneLift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A compact linear group is a retract of a finite union of balls

For a closed group of orthogonal matrices, with tangent space the generators of its one-parameter
subgroups and `p` a complement of it, the product `(g, Y) ↦ g * (1 + Y)` with `Y` in a small closed
ball of `p` is a homeomorphism onto a compact neighbourhood of the group. The inverse gives a
retraction of that neighbourhood to the group.

## Main results

* `Canon.StableHomotopy.exists_retract_iUnion_ball`: a compact group with a faithful continuous
  orthogonal representation is a retract of a finite union of open balls of a Euclidean space.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Filter Topology Metric
open scoped Matrix Matrix.Norms.Operator

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {N : ℕ}
  {φ : G →* orthogonal N}

/-- The generators of the one-parameter subgroups of a compact group of orthogonal matrices. -/
def generatorSubmodule (hφ : Continuous φ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ) where
  carrier := {X | IsGenerator φ (1 : G →* orthogonal 0) X 0}
  add_mem' ha hb := by simpa using ha.add hφ continuous_const hb
  zero_mem' := isGenerator_zero
  smul_mem' c X hX := by simpa using hX.smul c

theorem exists_eq_exp_of_mem {hφ : Continuous φ} {X : Matrix (Fin N) (Fin N) ℝ}
    (hX : X ∈ generatorSubmodule hφ) : ∃ g, (φ g).1 = NormedSpace.exp X := by
  obtain ⟨g, hg, -⟩ := hX 1
  exact ⟨g, by simpa using hg⟩

variable {p : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ)}

/-- The unit is isolated in the group along a complement of the tangent space. -/
theorem exists_pos_eq_zero_of_eq_one_add (hφ : Continuous φ)
    (hp : Disjoint (generatorSubmodule hφ) p) :
    ∃ ε > (0 : ℝ), ∀ (g : G) (Y : p), ‖Y‖ < ε → (φ g).1 = 1 + Y.1 → Y = 0 := by
  by_contra! hne
  choose g Y hY hgY hY0 using fun n : ℕ => hne (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hc : Tendsto (fun n => ‖Y n‖⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (hY n).le) tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => norm_pos_iff.2 (hY0 n)⟩)
  obtain ⟨V, hV, ns, hns, hlim⟩ := (isCompact_sphere (0 : p) 1).tendsto_subseq
    (x := fun n => ‖Y n‖⁻¹ • Y n) fun n => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hY0 n))]
  have hgen : IsGenerator φ (1 : G →* orthogonal 0) V.1 0 := by
    refine isGenerator_of_tendsto hφ continuous_const (g := g ∘ ns) (hc.comp hns.tendsto_atTop)
      ?_ (by simp)
    refine ((continuous_subtype_val.tendsto V).comp hlim).congr fun n => ?_
    simp [hgY]
  have h0 : V.1 = 0 := Submodule.disjoint_def.1 hp V.1 hgen V.2
  rw [Subtype.ext (a2 := (0 : p)) h0, mem_sphere_zero_iff_norm, norm_zero] at hV
  exact zero_ne_one hV

omit [TopologicalSpace G] [CompactSpace G] in
theorem map_inv_mul_map (g : G) : (φ g⁻¹).1 * (φ g).1 = 1 := by
  rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, Submonoid.coe_one]

/-- The exponential of a generator times the unit plus an element of a complement is a chart of the
matrices at the unit. -/
theorem exists_chart (hφ : Continuous φ) (hp : IsCompl (generatorSubmodule hφ) p) :
    ∃ e : OpenPartialHomeomorph (generatorSubmodule hφ × p) (Matrix (Fin N) (Fin N) ℝ),
      (∀ z, e z = NormedSpace.exp z.1.1 * (1 + z.2.1)) ∧ 0 ∈ e.source := by
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℝ) := FiniteDimensional.complete ℝ _
  let a := (generatorSubmodule hφ).subtypeL.comp
    (ContinuousLinearMap.fst ℝ (generatorSubmodule hφ) p)
  let b := p.subtypeL.comp (ContinuousLinearMap.snd ℝ (generatorSubmodule hφ) p)
  have ha : HasStrictFDerivAt (fun z => NormedSpace.exp (a z)) a 0 := by
    have h : HasStrictFDerivAt NormedSpace.exp
        (1 : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ) (a 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    exact h.comp 0 a.hasStrictFDerivAt
  have hF : HasStrictFDerivAt (fun z => NormedSpace.exp (a z) * (1 + b z))
      ((Submodule.prodEquivOfIsCompl _ p hp).toContinuousLinearEquiv :
        (generatorSubmodule hφ × p) →L[ℝ] Matrix (Fin N) (Fin N) ℝ) 0 := by
    refine (ha.mul' (b.hasStrictFDerivAt.const_add 1)).congr_fderiv
      (ContinuousLinearMap.ext fun z => ?_)
    show NormedSpace.exp (a 0) * b z + a z * (1 + b 0) = z.1.1 + z.2.1
    simp [a, b, add_comm]
  exact ⟨hF.toOpenPartialHomeomorph _, fun _ => rfl, hF.mem_toOpenPartialHomeomorph_source⟩

/-- A thin tube around the group along a complement of its tangent space is embedded and fills a
neighbourhood of the unit. -/
theorem exists_tube (hφ : Continuous φ) (hφi : Function.Injective φ)
    (hp : IsCompl (generatorSubmodule hφ) p) :
    ∃ η > (0 : ℝ), (∀ (g : G) (Y Z : p), ‖Y‖ ≤ η → ‖Z‖ ≤ η →
      (φ g).1 * (1 + Y.1) = 1 + Z.1 → g = 1 ∧ Y = Z) ∧
      ∀ᶠ a in 𝓝 (1 : Matrix (Fin N) (Fin N) ℝ),
        ∃ g, ∃ Y : p, ‖Y‖ ≤ η ∧ (φ g).1 * (1 + Y.1) = a := by
  obtain ⟨e, he, he0⟩ := exists_chart hφ hp
  have h1 : e 0 = 1 := by simp [he]
  have ht : e.target ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) ℝ) :=
    e.open_target.mem_nhds (h1 ▸ e.map_source he0)
  have hsymm : Tendsto e.symm (𝓝 1) (𝓝 0) := h1 ▸ e.tendsto_symm he0
  obtain ⟨ε, hε, hiso⟩ := exists_pos_eq_zero_of_eq_one_add hφ hp.disjoint
  obtain ⟨θ, hθ, hθs⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds he0)
  -- near the unit the group consists of exponentials of generators
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > (0 : ℝ), ∀ g, ‖(φ g).1 - 1‖ < δ → ∃ X : generatorSubmodule hφ,
      ‖X‖ < θ ∧ (φ g).1 = NormedSpace.exp X.1 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 <| inter_mem ht <| hsymm <|
      inter_mem ((continuous_snd.tendsto 0) (ball_mem_nhds _ hε)) (ball_mem_nhds _ hθ)
    refine ⟨δ, hδ, fun g hg => ?_⟩
    obtain ⟨hgt, hgs, hgθ⟩ := hball (mem_ball_iff_norm.2 hg)
    have hg' : NormedSpace.exp (e.symm (φ g).1).1.1 * (1 + (e.symm (φ g).1).2.1) = (φ g).1 :=
      (he _).symm.trans (e.right_inv hgt)
    generalize e.symm (φ g).1 = z at hgs hgθ hg'
    refine ⟨z.1, (norm_fst_le _).trans_lt (mem_ball_zero_iff.1 hgθ), ?_⟩
    obtain ⟨a, ha⟩ := exists_eq_exp_of_mem z.1.2
    have h0 := hiso (a⁻¹ * g) z.2 (mem_ball_zero_iff.1 hgs) (by
      rw [map_mul, Submonoid.coe_mul, ← hg', ← ha, ← mul_assoc, map_inv_mul_map, one_mul])
    rw [h0] at hg'
    simpa using hg'.symm
  obtain ⟨C, hC⟩ : ∃ C, ∀ g, ‖(φ g).1‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range (f := fun g => (φ g).1)
      (continuous_subtype_val.comp hφ)).isBounded.exists_norm_le
    exact ⟨C, fun g => hC _ (Set.mem_range_self g)⟩
  obtain ⟨η, hη, hηθ, hηδ⟩ : ∃ η > (0 : ℝ), η < θ ∧ η + |C| * η < δ := by
    refine ⟨min (θ / 2) (δ / 2 / (1 + |C|)), by positivity,
      (min_le_left _ _).trans_lt (half_lt_self hθ), ?_⟩
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + |C|)).1
      (min_le_right (θ / 2) (δ / 2 / (1 + |C|)))
    linarith [h, half_lt_self hδ]
  refine ⟨η, hη, fun g Y Z hY hZ h => ?_, ?_⟩
  · obtain ⟨X, hX, hgX⟩ := hnear g <| by
      have e1 : (φ g).1 - 1 = Z.1 - (φ g).1 * Y.1 := by
        rw [mul_add, mul_one] at h
        rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
      rw [e1]
      have hm : ‖(φ g).1 * Y.1‖ ≤ |C| * η :=
        (norm_mul_le _ _).trans <| mul_le_mul ((hC g).trans (le_abs_self C))
          (show ‖Y.1‖ ≤ η from hY) (norm_nonneg _) (abs_nonneg C)
      have hz : ‖Z.1‖ ≤ η := hZ
      linarith [norm_sub_le Z.1 ((φ g).1 * Y.1)]
    have hsmall : ∀ q : generatorSubmodule hφ × p, ‖q.1‖ < θ → ‖q.2‖ ≤ η → q ∈ e.source :=
      fun q h1 h2 => hθs (mem_ball_zero_iff.2 (max_lt h1 (h2.trans_lt hηθ)))
    have hq := e.injOn (hsmall (X, Y) hX hY) (hsmall (0, Z) (by simpa using hθ) hZ)
      (by simp [he, ← hgX, h])
    obtain ⟨hX0, hYZ⟩ := Prod.ext_iff.1 hq
    simp only at hX0
    exact ⟨hφi (Subtype.ext (by simp [hgX, hX0])), hYZ⟩
  · filter_upwards [ht, hsymm ((continuous_snd.tendsto 0) (closedBall_mem_nhds _ hη))]
      with a hat has
    obtain ⟨b, hb⟩ := exists_eq_exp_of_mem (e.symm a).1.2
    exact ⟨b, _, mem_closedBall_zero_iff.1 has, by rw [hb, ← he, e.right_inv hat]⟩

/-- A compact group of orthogonal matrices is a retract of a compact neighbourhood. -/
theorem exists_retract_nhds (hφ : Continuous φ) (hφi : Function.Injective φ) :
    ∃ D : Set (Matrix (Fin N) (Fin N) ℝ), (∀ g, D ∈ 𝓝 (φ g).1) ∧
      ∃ r : D → G, Continuous r ∧ ∀ g (h : (φ g).1 ∈ D), r ⟨(φ g).1, h⟩ = g := by
  obtain ⟨p, hp⟩ := (generatorSubmodule hφ).exists_isCompl
  obtain ⟨η, hη, hinj, hone⟩ := exists_tube hφ hφi hp
  have : CompactSpace (closedBall (0 : p) η) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 η)
  let Ψ : G × closedBall (0 : p) η → Matrix (Fin N) (Fin N) ℝ :=
    fun q => (φ q.1).1 * (1 + q.2.1.1)
  have hΨc : Continuous Ψ :=
    ((continuous_subtype_val.comp hφ).comp continuous_fst).mul
      (continuous_const.add (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))
  have hΨi : Function.Injective Ψ := fun q q' h => by
    obtain ⟨h1, h2⟩ := hinj (q'.1⁻¹ * q.1) q.2.1 q'.2.1 (mem_closedBall_zero_iff.1 q.2.2)
      (mem_closedBall_zero_iff.1 q'.2.2) <| by
        rw [map_mul, Submonoid.coe_mul, mul_assoc]
        refine (congrArg ((φ q'.1⁻¹).1 * ·) h).trans ?_
        simp only [Ψ, ← mul_assoc, map_inv_mul_map, one_mul]
    exact Prod.ext (inv_mul_eq_one.1 h1).symm (Subtype.ext h2)
  let h := (hΨc.isClosedEmbedding hΨi).isEmbedding.toHomeomorph
  refine ⟨Set.range Ψ, fun g => ?_, fun a => (h.symm a).1, continuous_fst.comp h.symm.continuous,
    fun g ha => congrArg Prod.fst (h.injective ((h.apply_symm_apply ⟨(φ g).1, ha⟩).trans
      (Subtype.ext (show (φ g).1 = Ψ (g, ⟨0, mem_closedBall_self hη.le⟩) by simp [Ψ]))))⟩
  have hc : Continuous fun a => (φ g⁻¹).1 * a := continuous_const.mul continuous_id
  have hg : Tendsto (fun a => (φ g⁻¹).1 * a) (𝓝 (φ g).1) (𝓝 1) :=
    map_inv_mul_map g ▸ hc.tendsto (φ g).1
  filter_upwards [hg.eventually hone] with a ⟨b, Y, hY, hb⟩
  refine ⟨(g * b, ⟨Y, mem_closedBall_zero_iff.2 hY⟩), ?_⟩
  have hgg := map_inv_mul_map (φ := φ) g⁻¹
  rw [inv_inv] at hgg
  show (φ (g * b)).1 * (1 + Y.1) = a
  rw [map_mul, Submonoid.coe_mul, mul_assoc, hb, ← mul_assoc, hgg, one_mul]

/-- A compact group with a faithful continuous orthogonal representation is a retract of a finite
union of open balls of a Euclidean space. -/
theorem exists_retract_iUnion_ball (hφ : Continuous φ) (hφi : Function.Injective φ) :
    ∃ (d : ℕ) (s : Finset (EuclideanSpace ℝ (Fin d) × ℝ))
      (i : C(G, (⋃ b ∈ s, ball b.1 b.2 : Set (EuclideanSpace ℝ (Fin d)))))
      (r : C((⋃ b ∈ s, ball b.1 b.2 : Set (EuclideanSpace ℝ (Fin d))), G)),
      ∀ g, r (i g) = g := by
  obtain ⟨D, hD, r, hr, hrφ⟩ := exists_retract_nhds hφ hφi
  let e := toEuclidean (E := Matrix (Fin N) (Fin N) ℝ)
  have hc : Continuous fun g => e (φ g).1 :=
    e.continuous.comp (continuous_subtype_val.comp hφ)
  have hb : ∀ g, ∃ R > (0 : ℝ), ball (e (φ g).1) R ⊆ e.symm ⁻¹' D := fun g =>
    Metric.mem_nhds_iff.1 (e.symm.continuous.continuousAt (by simpa using hD g))
  choose R hR hsub using hb
  classical
  obtain ⟨t, ht⟩ := (isCompact_range hc).elim_finite_subcover
    (fun g => ball (e (φ g).1) (R g)) (fun _ => isOpen_ball)
    (Set.range_subset_iff.2 fun g => Set.mem_iUnion.2 ⟨g, mem_ball_self (hR g)⟩)
  let s := t.image fun g => (e (φ g).1, R g)
  have hmem : ∀ x : (⋃ b ∈ s, ball b.1 b.2 : Set _), e.symm x.1 ∈ D := fun x => by
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.1 x.2
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hb
    exact hsub g hxb
  have hin : ∀ g, e (φ g).1 ∈ ⋃ b ∈ s, ball b.1 b.2 := fun g => by
    obtain ⟨g', hg', hxb⟩ := Set.mem_iUnion₂.1 (ht ⟨g, rfl⟩)
    exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hg', hxb⟩
  refine ⟨_, s, ⟨fun g => ⟨e (φ g).1, hin g⟩, hc.subtype_mk hin⟩,
    ⟨fun x => r ⟨e.symm x.1, hmem x⟩, hr.comp
      ((e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem)⟩, fun g => ?_⟩
  show r ⟨e.symm (e (φ g).1), hmem ⟨_, hin g⟩⟩ = g
  simpa using hrφ g (mem_of_mem_nhds (hD g))

end StableHomotopy

end Canon

end
