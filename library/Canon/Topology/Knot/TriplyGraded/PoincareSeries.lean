import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.WellFoundedSet


namespace TriplyGraded

noncomputable def poincareSeries (k : Type*) [Field k] (V : ℤ × ℤ × ℤ → Type*)
    [∀ d, AddCommGroup (V d)] [∀ d, Module k (V d)] [∀ d, FiniteDimensional k (V d)]
    (hV : ∃ m : ℤ × ℤ × ℤ, ∀ d, Nontrivial (V d) → m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2)) :
    HahnSeries (ℤ × ℤ × ℤ) ℤ where
  coeff x := Module.finrank k (V (x.1 - 2 * x.2.1 - x.2.2, x.2.1, x.2.2))
  isPWO_support' := by
    obtain ⟨m, hm⟩ := hV
    have hZ : ∀ b : ℤ, (Set.Ici b).IsPWO := fun b =>
      ((Set.IsWF.of_wellFoundedLT (Set.univ : Set ℕ)).isPWO.image_of_monotone
        (f := fun n : ℕ => b + n) fun _ _ h => by dsimp only; omega).mono fun y hy =>
        ⟨(y - b).toNat, trivial, by have := Set.mem_Ici.1 hy; dsimp only; omega⟩
    refine ((hZ m.1).prod ((hZ m.2.1).prod (hZ m.2.2))).mono fun x hx => ?_
    have hd : Nontrivial (V (x.1 - 2 * x.2.1 - x.2.2, x.2.1, x.2.2)) := by
      by_contra hn
      have := not_nontrivial_iff_subsingleton.1 hn
      have h0 : Module.finrank k (V (x.1 - 2 * x.2.1 - x.2.2, x.2.1, x.2.2)) = 0 :=
        Module.finrank_eq_of_rank_eq (by rw [rank_subsingleton', Nat.cast_zero])
      exact Function.mem_support.1 hx (by simp only [h0, Nat.cast_zero])
    obtain ⟨h1, h2, h3⟩ := hm _ hd
    dsimp only at h1 h2 h3
    exact Set.mem_prod.2 ⟨Set.mem_Ici.2 (by omega), Set.mem_prod.2 ⟨h2, h3⟩⟩

noncomputable def Q : HahnSeries (ℤ × ℤ × ℤ) ℤ := HahnSeries.single (1, 0, 0) 1

noncomputable def A : HahnSeries (ℤ × ℤ × ℤ) ℤ := HahnSeries.single (2, 1, 0) 1

noncomputable def T : HahnSeries (ℤ × ℤ × ℤ) ℤ := HahnSeries.single (1, 0, 1) 1

noncomputable def q : HahnSeries (ℤ × ℤ × ℤ) ℤ := HahnSeries.single (2, 0, 0) 1

noncomputable def a : HahnSeries (ℤ × ℤ × ℤ) ℤ := HahnSeries.single (0, 1, 0) 1

noncomputable def t : HahnSeries (ℤ × ℤ × ℤ) ℤ := HahnSeries.single (0, 0, 2) 1

end TriplyGraded
