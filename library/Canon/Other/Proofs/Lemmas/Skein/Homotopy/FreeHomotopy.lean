import Canon.Other.Proofs.Skein.LoopClass
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Homotopy.Basic

/-!
# Curves representing one element are freely homotopic

Two closed curves that represent the same element of the fundamental group are joined by a
homotopy through closed curves.
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- The closed curve of period one that runs through a loop. -/
private def periodicLoop {x : X} (ℓ : Path x x) : C(ℝ, X) :=
  ⟨ℓ.extend ∘ Int.fract, ContinuousOn.comp_fract'' ℓ.continuous_extend.continuousOn (by simp)⟩

/-- Homotopy through closed curves of period one. -/
private abbrev IsFreelyHomotopic (f f' : C(ℝ, X)) : Prop :=
  f.HomotopicWith f' fun φ => Periodic φ 1

private lemma periodicLoop_congr {x y : X} {ℓ : Path x x} {ℓ' : Path y y} (h : ∀ u, ℓ u = ℓ' u) :
    periodicLoop ℓ = periodicLoop ℓ' := by
  ext t
  simp only [periodicLoop, ContinuousMap.coe_mk, comp_apply,
    Path.extend_apply _ (⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ : Int.fract t ∈ I)]
  exact h _

private lemma homotopicWith_of_family {a : I → X} (L : ∀ s, Path (a s) (a s))
    (hL : Continuous ↿L) : IsFreelyHomotopic (periodicLoop (L 0)) (periodicLoop (L 1)) := by
  refine ⟨⟨⟨⟨fun y => (L y.1).extend (Int.fract y.2), ?_⟩, fun t => rfl, fun t => rfl⟩,
    fun s t => ?_⟩⟩
  · refine ContinuousOn.comp_fract' (f := fun s => (L s).extend) ?_ fun s => by simp
    exact (hL.comp (continuous_fst.prodMk
      ((continuous_projIcc (h := zero_le_one (α := ℝ))).comp continuous_snd))).continuousOn
  · show (L s).extend (Int.fract (t + 1)) = (L s).extend (Int.fract t)
    rw [Int.fract_add_one]

private lemma homotopicWith_of_homotopic {x : X} {ℓ ℓ' : Path x x} (h : ℓ.Homotopic ℓ') :
    IsFreelyHomotopic (periodicLoop ℓ) (periodicLoop ℓ') := by
  obtain ⟨F⟩ := h
  have := homotopicWith_of_family (fun s : I => F.eval s) F.continuous
  rwa [F.eval_zero, F.eval_one] at this

private lemma homotopicWith_conj {x y : X} (q : Path x y) (ℓ : Path y y) :
    IsFreelyHomotopic (periodicLoop ((q.trans ℓ).trans q.symm)) (periodicLoop ℓ) := by
  let Q : ∀ s : I, Path (q.extend (s : ℝ)) y := fun s =>
    ⟨⟨fun u => q.extend ((s : ℝ) + (1 - s) * u), by fun_prop⟩, by simp, by simp⟩
  have hQ : Continuous ↿Q := q.continuous_extend.comp (by fun_prop)
  have h := homotopicWith_of_family (fun s => ((Q s).trans ℓ).trans (Q s).symm)
    (Path.trans_continuous_family _ (Path.trans_continuous_family _ hQ _
      (ℓ.continuous.comp continuous_snd)) _ (Path.symm_continuous_family _ hQ))
  have hQ0 : ∀ u, Q 0 u = q u := fun u => by simp [Q]
  have e0 : periodicLoop (((Q 0).trans ℓ).trans (Q 0).symm) =
      periodicLoop ((q.trans ℓ).trans q.symm) := periodicLoop_congr fun u => by
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs <;> simp [hQ0]
  have e1 : periodicLoop (((Q 1).trans ℓ).trans (Q 1).symm) =
      periodicLoop (((Path.refl y).trans ℓ).trans (Path.refl y).symm) :=
        periodicLoop_congr fun u => by
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs <;> simp [Q]
  rw [e0, e1] at h
  exact h.trans (homotopicWith_of_homotopic (Path.Homotopic.Quotient.eq.1 (by
    simp [Path.Homotopic.Quotient.mk_trans])))

/-- Two closed curves that represent the same element are joined by a homotopy through closed
curves. -/
theorem LoopRepresents.exists_homotopy {x₀ : X} {γ₀ γ₁ : ℝ → X} {g : FundamentalGroup X x₀}
    (h₀ : LoopRepresents γ₀ g) (h₁ : LoopRepresents γ₁ g) (hp₀ : Periodic γ₀ 1)
    (hp₁ : Periodic γ₁ 1) :
    ∃ H : C(ℝ × ℝ, X), (∀ s, Periodic (fun t => H (s, t)) 1) ∧
      (∀ s ≤ (0 : ℝ), ∀ t, H (s, t) = γ₀ t) ∧ ∀ s, (1 : ℝ) ≤ s → ∀ t, H (s, t) = γ₁ t := by
  obtain ⟨ℓ₀, p₀, hℓ₀, hg₀⟩ := h₀
  obtain ⟨ℓ₁, p₁, hℓ₁, hg₁⟩ := h₁
  have hloop : ∀ {γ : ℝ → X} (ℓ : Path (γ 0) (γ 0)), Periodic γ 1 → (∀ t : I, ℓ t = γ t) →
      ∀ t, periodicLoop ℓ t = γ t := fun {γ} ℓ hp hℓ t => by
    simp only [periodicLoop, ContinuousMap.coe_mk, comp_apply,
      Path.extend_apply _ (⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ : Int.fract t ∈ I), hℓ]
    rw [Int.fract]
    simpa using hp.sub_int_mul_eq (x := t) ⌊t⌋
  have heq : ((p₀.trans ℓ₀).trans p₀.symm).Homotopic ((p₁.trans ℓ₁).trans p₁.symm) :=
    Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath (hg₀.symm.trans hg₁))
  obtain ⟨F⟩ := (homotopicWith_conj p₀ ℓ₀).symm.trans
    ((homotopicWith_of_homotopic heq).trans (homotopicWith_conj p₁ ℓ₁))
  refine ⟨⟨fun y => F (projIcc 0 1 zero_le_one y.1, y.2),
    F.continuous.comp (by fun_prop)⟩, fun s t => F.prop' _ t, fun s hs t => ?_, fun s hs t => ?_⟩
  · show F (projIcc 0 1 zero_le_one s, t) = _
    rw [projIcc_of_le_left _ hs]
    exact (F.apply_zero t).trans (hloop ℓ₀ hp₀ hℓ₀ t)
  · show F (projIcc 0 1 zero_le_one s, t) = _
    rw [projIcc_of_right_le _ hs]
    exact (F.apply_one t).trans (hloop ℓ₁ hp₁ hℓ₁ t)

end Canon
