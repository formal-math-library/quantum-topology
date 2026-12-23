import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.Commutant
import Canon.Lemmas.TensorTower.SpinMatrix
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The fixed spin operators on two sites

A fixed spin operator on the sites `0, 1` is a matrix on pairs of points that is invariant under
the diagonal action, so these operators form a space with one dimension for each orbit of the
group on quadruples of points.

## Main results

* `Subfactor.GroupSpin.mem_fixedSpin_even_iff`: the fixed spin operators of the level `4`.
* `Subfactor.GroupSpin.finrank_fixedSpin_four`: their dimension.
-/

namespace Subfactor

namespace GroupSpin

open TensorTower MulAction

universe v

variable {G : Type v} [Group G] {n : ℕ} {ρ : G →* Equiv.Perm (Fin n)}

/-- A fixed spin operator of an even level is an invariant matrix on the configurations below
it. -/
theorem mem_fixedSpin_even_iff [NeZero n] {m : ℕ} {t : TensorTower n} :
    t ∈ fixedSpin ρ (2 * m) ↔ ∃ x : Loc n (Finset.range m),
      (∀ g p q, x (permuteConfig (ρ g) _ p) (permuteConfig (ρ g) _ q) = x p q) ∧
        of (Finset.range m) x = t := by
  unfold fixedSpin
  rw [FixedTower.mem_level, spinLevel_even]
  constructor
  · rintro ⟨hl, hfix⟩
    obtain ⟨x, rfl⟩ := mem_loc.1 hl
    exact ⟨x, fun g => (permute_of_eq_self_iff (ρ g) x).1 (hfix g), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨of_mem_loc x, fun g => (permute_of_eq_self_iff (ρ g) x).2 (hx g)⟩

/-- The values of two configurations on the sites `0, 1` as a quadruple. -/
def quadEquiv (n : ℕ) :
    Config n (Finset.range 2) × Config n (Finset.range 2) ≃ (Fin 4 → Fin n) where
  toFun pq := ![pq.1 ⟨0, by simp⟩, pq.1 ⟨1, by simp⟩, pq.2 ⟨0, by simp⟩, pq.2 ⟨1, by simp⟩]
  invFun f := (fun m => if m.1 = 0 then f 0 else f 1, fun m => if m.1 = 0 then f 2 else f 3)
  left_inv pq := by
    refine Prod.ext (funext fun m => ?_) (funext fun m => ?_) <;>
      obtain ⟨m, hm⟩ := m <;>
      obtain rfl | rfl : m = 0 ∨ m = 1 := by rw [Finset.mem_range] at hm; omega
    all_goals rfl
  right_inv f := funext fun i => by fin_cases i <;> rfl

/-- The quadruple of a permuted pair of configurations. -/
theorem quadEquiv_permuteConfig (σ : Equiv.Perm (Fin n)) (p q : Config n (Finset.range 2)) :
    quadEquiv n (permuteConfig σ _ p, permuteConfig σ _ q) = σ ∘ quadEquiv n (p, q) :=
  funext fun i => by fin_cases i <;> rfl

/-- **The fixed spin operators of the level `4` are as many as the orbits on quadruples.** -/
theorem finrank_fixedSpin_four [NeZero n] [MulAction G (Fin n)]
    (hρ : ∀ (g : G) x, ρ g x = g • x) :
    Module.finrank ℂ (fixedSpin ρ 4) = Nat.card (orbitRel.Quotient G (Fin 4 → Fin n)) := by
  classical
  let f : (orbitRel.Quotient G (Fin 4 → Fin n) → ℂ) →ₗ[ℂ] TensorTower n :=
    (of (n := n) (Finset.range 2)).toAlgHom.toLinearMap ∘ₗ
      { toFun := fun a => Matrix.of fun p q => a (Quotient.mk'' (quadEquiv n (p, q)))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hinv : ∀ (g : G) p q,
      quadEquiv n (permuteConfig (ρ g) _ p, permuteConfig (ρ g) _ q) =
        g • quadEquiv n (p, q) := fun g p q => by
    rw [quadEquiv_permuteConfig]
    exact funext fun i => hρ g _
  have hf : Function.Injective f := fun a b hab => by
    have h := of_injective (Finset.range 2) hab
    refine funext fun c => Quotient.inductionOn' c fun w => ?_
    obtain ⟨⟨p, q⟩, rfl⟩ := (quadEquiv n).surjective w
    exact congrFun (congrFun h p) q
  have hrange : LinearMap.range f = (fixedSpin ρ 4).toSubalgebra.toSubmodule := by
    refine le_antisymm ?_ fun t ht => ?_
    · rintro t ⟨a, rfl⟩
      refine (mem_fixedSpin_even_iff (m := 2)).2 ⟨_, fun g p q => ?_, rfl⟩
      refine congrArg a (Quotient.sound' ?_)
      exact ⟨g, (hinv g p q).symm⟩
    · obtain ⟨x, hx, rfl⟩ := (mem_fixedSpin_even_iff (m := 2)).1 ht
      let w : (Fin 4 → Fin n) → ℂ := fun i =>
        x ((quadEquiv n).symm i).1 ((quadEquiv n).symm i).2
      refine ⟨fun c => Quotient.liftOn' c w ?_, ?_⟩
      · rintro i j ⟨g, rfl⟩
        obtain ⟨⟨p, q⟩, rfl⟩ := (quadEquiv n).surjective j
        simp only [w, ← hinv g p q, Equiv.symm_apply_apply]
        exact hx g p q
      · show of (Finset.range 2) _ = of (Finset.range 2) x
        congr 1
        funext p q
        show w (quadEquiv n (p, q)) = x p q
        simp only [w, Equiv.symm_apply_apply]
  show Module.finrank ℂ (fixedSpin ρ 4).toSubalgebra.toSubmodule = _
  rw [← hrange, LinearMap.finrank_range_of_inj hf, Module.finrank_pi, Nat.card_eq_fintype_card]

end GroupSpin

end Subfactor
