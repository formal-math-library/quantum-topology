/-
The size of a spine of a punctured surface.
-/
import Canon.Surface.NielsenThurstonTypes.Statements
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.FatGraph.EulerCount
import Canon.Lemmas.Surface.FatGraph.Represents
import Canon.Lemmas.Surface.PuncturedType

/-!
# The size of a spine

A fat graph whose blown up thickening is a surface of genus `g` with `n` punctures has vertices
less edges equal to `2 - 2 g - n` once blown up; without unmarked vertices of valence one or two
it has at most `6 (2 g - 2 + n)` darts.

* `Surface.FatGraph.two_mul_card_vertex_sub_card_dart_blowUp`: the count.
* `Surface.FatGraph.card_dart_le`: the bound.
-/

noncomputable section

open AlgebraicTopology

namespace Surface

namespace FatGraph

variable {G : FatGraph} {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
  {ι : S → Sbar} {g n : ℕ}

/-- Twice the vertices less the darts of the blown up graph is twice the Euler characteristic of
the surface. -/
theorem two_mul_card_vertex_sub_card_dart_blowUp (hS : IsPuncturedSurface ι g n)
    (θ : G.blowUp.Thickening ≃ₜ S) :
    2 * (Nat.card G.blowUp.Vertex : ℤ) - Nat.card G.blowUp.Dart = 2 * (2 - 2 * g - n) := by
  rw [← two_mul_eulerCharacteristic_thickening, eulerCharacteristic_congr θ,
    hS.isOfType.eulerCharacteristic_eq_of_punctured]

/-- In a blown up normal graph every vertex has three darts or more. -/
theorem three_mul_card_vertex_blowUp_le (hG : G.IsNormal) :
    3 * Nat.card G.blowUp.Vertex ≤ Nat.card G.blowUp.Dart := by
  classical
  set B := G.blowUp
  have hl : ∀ d, B.σ (Sum.inl d) =
      if h : d ∈ G.marked then Sum.inr (⟨d, h⟩, true) else Sum.inl (G.σ d) := fun d => rfl
  have hf : ∀ d, B.σ (Sum.inr (d, false)) = Sum.inl (G.σ d.1) := fun d => rfl
  have hne : ∀ x : B.Dart, B.σ (B.σ x) ≠ x := by
    rintro (d | ⟨d, b⟩)
    · by_cases h : d ∈ G.marked
      · rw [hl, dif_pos h]
        exact fun he => Sum.inr_ne_inl he
      · rw [hl, dif_neg h, hl, dif_neg fun h' => h ((G.σ_mem_marked d).1 h')]
        exact fun he => hG d h (Sum.inl_injective he)
    · cases b
      · rw [hf, hl, dif_pos ((G.σ_mem_marked d.1).2 d.2)]
        exact fun he => Bool.noConfusion (congrArg Prod.snd (Sum.inr_injective he))
      · exact fun he => Sum.inl_ne_inr he
  have h3 : Function.Injective fun p : B.Vertex × Fin 3 => (B.σ ^ (p.2 : ℕ)) p.1.out := by
    rintro ⟨v, i⟩ ⟨w, j⟩ h
    have hv : ∀ (v : B.Vertex) (i : ℕ), B.tail ((B.σ ^ i) v.out) = v := fun v i => by
      induction i with
      | zero => exact v.out_eq
      | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, tail_σ, ih]
    have hvw : v = w := (hv v i).symm.trans ((congrArg B.tail h).trans (hv w j))
    subst hvw
    have key : ∀ a b : ℕ, (B.σ ^ a) v.out = (B.σ ^ b) v.out → a < b → b < 3 → False := by
      intro a b hab hlt hb
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [add_assoc, pow_add, Equiv.Perm.mul_apply, (B.σ ^ a).injective.eq_iff] at hab
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · rw [zero_add, pow_one] at hab
        exact hne _ (by rw [← hab, ← hab])
      · exact hne _ hab.symm
    refine Prod.ext rfl (Fin.ext ?_)
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact (key i j h hij j.2).elim
    · exact hij
    · exact (key j i h.symm hij i.2).elim
  have := Nat.card_le_card_of_injective _ h3
  rwa [Nat.card_prod, Nat.card_fin, mul_comm] at this

/-- **The bound on the size.** A normal fat graph of a surface of genus `g` with `n` punctures
has at most `6 (2 g - 2 + n)` darts. -/
theorem card_dart_le (hS : IsPuncturedSurface ι g n) (θ : G.blowUp.Thickening ≃ₜ S)
    (hG : G.IsNormal) : (Nat.card G.Dart : ℤ) ≤ 6 * (2 * g - 2 + n) := by
  have h1 := two_mul_card_vertex_sub_card_dart_blowUp hS θ
  have h2 := three_mul_card_vertex_blowUp_le hG
  have h3 : Nat.card G.Dart ≤ Nat.card G.blowUp.Dart :=
    Nat.card_le_card_of_injective (Sum.inl : G.Dart → G.blowUp.Dart) Sum.inl_injective
  omega

end FatGraph

end Surface

end
