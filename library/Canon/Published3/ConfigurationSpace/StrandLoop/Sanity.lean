/-
Tests for the points of a configuration and the loops given by strands.
-/
import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.ConfigurationSpace.Covering
import Canon.Published3.ConfigurationSpace.StrandLoop
import Canon.SymplecticKhovanov.Braid

/-!
# Tests for the points of a configuration and the loops given by strands

* The unordered configurations of `n` points are the subsets with `n` elements; the base point of
  the configurations of three points of the plane is `{1, 2, 3}`.
* The half twist of two neighbouring points of the plane is the loop of its moving points, and it is
  not constant.
* Strands that do not move give the constant loop, and renumbering the strands does not change the
  loop.
* In a Hausdorff space every loop of configurations of finitely many points is given by strands.
-/

namespace Published3.StrandLoopSanity

open Function Set unitInterval

variable {ι M : Type*} [TopologicalSpace M]

/-! ### The points of a configuration -/

/-- The points of the configuration of an injective family are its members. -/
theorem configurationPoints_mk (w : TopCat.configurationSpace ι M) :
    configurationPoints (UnorderedConfigurationSpace.mk w) = range w.1 :=
  rfl

/-- A configuration is determined by the set of its points. -/
theorem configurationPoints_injective :
    Injective (configurationPoints : UnorderedConfigurationSpace ι M → Set M) := by
  intro c c' h
  obtain ⟨w, rfl⟩ := UnorderedConfigurationSpace.mk_surjective c
  obtain ⟨w', rfl⟩ := UnorderedConfigurationSpace.mk_surjective c'
  have h' : range w'.1 = range w.1 := h.symm
  refine UnorderedConfigurationSpace.mk_eq_mk_iff.2
    ⟨(Equiv.ofInjective w'.1 w'.2).trans ((Equiv.setCongr h').trans
      (Equiv.ofInjective w.1 w.2).symm), funext fun i => ?_⟩
  exact congrArg Subtype.val ((Equiv.ofInjective w.1 w.2).apply_symm_apply
    (Equiv.setCongr h' (Equiv.ofInjective w'.1 w'.2 i))).symm

/-- The configurations of `n` points are the subsets with `n` elements: every such subset is the
set of the points of exactly one configuration. -/
theorem existsUnique_configurationPoints_iff (n : ℕ) (S : Set M) :
    (∃! c : UnorderedConfigurationSpace (Fin n) M, configurationPoints c = S) ↔
      S.encard = n := by
  constructor
  · rintro ⟨c, rfl, -⟩
    obtain ⟨w, rfl⟩ := UnorderedConfigurationSpace.mk_surjective c
    rw [configurationPoints_mk, ← image_univ, w.2.encard_image, encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · intro h
    have := (finite_of_encard_eq_coe h).to_subtype
    have hcard : Nat.card S = n := by
      rw [Nat.card_coe_set_eq, ncard, h, ENat.toNat_natCast]
    let e : Fin n ≃ S := (Finite.equivFinOfCardEq hcard).symm
    have he : range (fun i => (e i : M)) = S :=
      (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
    exact ⟨UnorderedConfigurationSpace.mk ⟨fun i => e i, Subtype.val_injective.comp e.injective⟩,
      he, fun c hc => configurationPoints_injective (hc.trans he.symm)⟩

/-- The base point of the unordered configurations of three points of the plane is the set of the
points `1`, `2` and `3`. -/
theorem configurationPoints_planeBase : configurationPoints (Braid.planeBase 3) = {1, 2, 3} := by
  have h : (Braid.orderedBase 3).1 = ![1, 2, 3] := by
    funext k
    fin_cases k <;> norm_num [Braid.orderedBase, Braid.slot]
  show range (Braid.orderedBase 3).1 = _
  rw [h, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty]
  rfl

/-- A configuration of the plane consists of the values of a tuple `μ` of distinct numbers, in the
sense of `SymplecticKhovanov.IsConfigurationOf`, exactly when these values are its points. -/
theorem isConfigurationOf_iff {m : ℕ} (μ : Fin m → ℂ) (c : UnorderedConfigurationSpace (Fin m) ℂ) :
    SymplecticKhovanov.IsConfigurationOf μ c ↔ Injective μ ∧ configurationPoints c = range μ :=
  ⟨fun ⟨h, hc⟩ => ⟨h, hc ▸ rfl⟩, fun ⟨h, hc⟩ => ⟨h, configurationPoints_injective hc⟩⟩

/-! ### Loops given by strands -/

/-- At the time `t` the loop given by strands is at the configuration of the points of the strands
at that time. -/
theorem configurationPoints_strandLoop (c : UnorderedConfigurationSpace ι M) (b : ι → C(I, M))
    (hb h₀ h₁) (t : I) :
    configurationPoints (strandLoop c b hb h₀ h₁ t) = range fun i => b i t :=
  rfl

/-- Strands that stay at the points of a configuration give the constant loop. -/
theorem strandLoop_const (w : TopCat.configurationSpace ι M) :
    strandLoop (UnorderedConfigurationSpace.mk w) (fun i => ContinuousMap.const I (w.1 i))
      (fun _ => w.2) rfl rfl = Path.refl _ :=
  rfl

/-- The loop does not depend on the numbering of the strands. -/
theorem strandLoop_comp_perm (c : UnorderedConfigurationSpace ι M) (b : ι → C(I, M)) (hb h₀ h₁)
    (τ : Equiv.Perm ι) :
    strandLoop c (b ∘ τ) (fun t => (hb t).comp τ.injective)
      ((UnorderedConfigurationSpace.mk_permute τ ⟨fun i => b i 0, hb 0⟩).trans h₀)
      ((UnorderedConfigurationSpace.mk_permute τ ⟨fun i => b i 1, hb 1⟩).trans h₁) =
        strandLoop c b hb h₀ h₁ :=
  Path.ext (funext fun t => UnorderedConfigurationSpace.mk_permute τ ⟨fun i => b i t, hb t⟩)

/-- In a Hausdorff space every loop of unordered configurations of finitely many points is given by
strands: this is the description of braids as loops, read backwards. -/
theorem exists_eq_strandLoop [T2Space M] [Finite ι] {c : UnorderedConfigurationSpace ι M}
    (γ : Path c c) : ∃ b hb h₀ h₁, γ = strandLoop c b hb h₀ h₁ := by
  obtain ⟨w, hw⟩ := UnorderedConfigurationSpace.mk_surjective c
  have hcov := UnorderedConfigurationSpace.isCoveringMap_mk (ι := ι) (M := M)
  obtain ⟨Γ, hΓ, -⟩ := hcov.exists_path_lifts γ.toContinuousMap w (γ.source.trans hw.symm)
  have hΓ' : ∀ t, UnorderedConfigurationSpace.mk (Γ t) = γ t := congrFun hΓ
  refine ⟨fun i => ⟨fun t => (Γ t).1 i,
    (UnorderedConfigurationSpace.continuous_entry i).comp Γ.continuous⟩, fun t => (Γ t).2,
    (hΓ' 0).trans γ.source, (hΓ' 1).trans γ.target, Path.ext (funext fun t => (hΓ' t).symm)⟩

/-- The half twist of two neighbouring points of the plane is the loop given by the strands of its
moving points. -/
theorem halfTwistLoop_eq_strandLoop {n : ℕ} (j : Fin (n - 1)) :
    ∃ h₀ h₁, Braid.halfTwistLoop j = strandLoop (Braid.planeBase n)
      (fun k => ⟨fun t => Braid.halfTwistPoints j t k, Braid.continuous_halfTwistPoints j k⟩)
      (fun t => Braid.halfTwistPoints_injective j t) h₀ h₁ :=
  ⟨(Braid.halfTwistLoop j).source, (Braid.halfTwistLoop j).target, rfl⟩

/-- The half twist of two points is not the constant loop: after half of the time the points are off
the real line. -/
theorem halfTwistLoop_ne_refl :
    Braid.halfTwistLoop (n := 2) 0 ≠ Path.refl (Braid.planeBase 2) := by
  intro h
  have h1 : Braid.halfTwistPoints (n := 2) 0 (1 / 2) 1 ∈
      configurationPoints (Braid.planeBase 2) := by
    rw [← show Braid.halfTwistLoop 0 ⟨1 / 2, by norm_num, by norm_num⟩ = Braid.planeBase 2 from
      DFunLike.congr_fun h _]
    exact ⟨1, rfl⟩
  obtain ⟨k, hk⟩ := h1
  have h2 := congrArg Complex.im hk
  rw [Braid.halfTwistPoints, show (Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I) =
    Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I] at h2
  simp [Braid.orderedBase, Braid.slot] at h2

end Published3.StrandLoopSanity
