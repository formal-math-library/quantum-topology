/-
Loops grow at most by the stretch factor under a stretched map.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.SmallSphere
import Canon.Bridge.Proofs.Surface.FlatCover.Universal
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.Surface.FlatCover.StretchGrowth
import Canon.Lemmas.Surface.LoopGrowth

/-!
# Loop growth of stretched maps

In the universal flat cover of the square of a map which stretches a pair by `c > 1`, the
iterated deck transformations are conjugate to words of length at most a multiple of `c ^ (2 m)`.
Read in the fundamental group this bounds the growth of loops under the map by `c`.

## Main results

* `Surface.loopGrowthLE_of_isStretchedBy`: the growth of loops is at most `c`.
-/

open Function FundamentalGroup
open scoped Manifold

namespace Surface

/-- Under a homeomorphism of a punctured surface which stretches a pair of measured foliations by
`c > 1` every free loop grows at most like `c ^ n`. -/
theorem loopGrowthLE_of_isStretchedBy {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (F : TransverseMeasuredFoliations ι) {φ : S ≃ₜ S} {c : ℝ}
    (hc : 1 < c) (hφ : F.IsStretchedBy φ c) : φ.LoopGrowthLE c := by
  by_cases hsmall : g = 0 ∧ n ≤ 2
  · obtain ⟨rfl, hn⟩ := hsmall
    exact absurd hφ (IsPuncturedSurface.not_isStretchedBy_of_sphere hn hS hc)
  obtain ⟨X, _, G, _, _, p, hp, _, _, _, _, D, Φ, θ, hΦ, hst, -⟩ :=
    hS.exists_flatCover_stretch_of_ne_plane (by omega) hc hφ
  have := hp.toContinuousConstSMul
  have : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨W, hW⟩ := FlatCover.exists_word_bound (θ := θ) hst (one_lt_pow₀ hc two_ne_zero)
  intro x q T hT a
  obtain ⟨e, he⟩ := hp.surjective x
  set f : FundamentalGroup S x →* FundamentalGroup S x :=
    (fundamentalGroupMulEquivOfPath q).toMonoidHom.comp (map (φ : C(S, S)) x)
  set E := hp.deckEquiv ⟨e, he⟩
  obtain ⟨δ, hδ⟩ := hp.exists_deckEquiv_map (ψ := (φ : C(S, S)).comp (φ : C(S, S)))
    Φ.continuous hΦ (θ := θ.toMonoidHom) hst.1 ⟨e, he⟩ ((q.map φ.continuous).trans q)
  have hf2 : ∀ b, E (f (f b)) = δ * θ (E b) * δ⁻¹ := fun b => by
    refine Eq.trans ?_ (hδ b)
    show E (fundamentalGroupMulEquivOfPath q (map (φ : C(S, S)) x
      (fundamentalGroupMulEquivOfPath q (map (φ : C(S, S)) x b)))) = _
    rw [map_fundamentalGroupMulEquivOfPath, ← fundamentalGroupMulEquivOfPath_trans,
      map_comp_apply]
    rfl
  have hiter : ∀ (m : ℕ) (b : FundamentalGroup S x),
      IsConj (E (f^[2 * m] b)) ((θ ^ m : MulAut G) (E b)) := by
    intro m
    induction m with
    | zero => exact fun b => IsConj.refl _
    | succ m ih =>
      intro b
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, iterate_add_apply, pow_succ]
      refine (ih _).trans ?_
      show IsConj ((θ ^ m : MulAut G) (E (f (f b)))) _
      rw [hf2, map_mul, map_mul, map_inv]
      exact isConj_iff.2 ⟨((θ ^ m : MulAut G) δ)⁻¹, by simp [mul_assoc]⟩
  -- a bound for the letters
  have hlen : ∀ s : G, ∃ l : List (FundamentalGroup S x),
      (∀ t ∈ l, t ∈ (T : Set (FundamentalGroup S x)) ∨ t⁻¹ ∈ (T : Set (FundamentalGroup S x))) ∧
        l.prod = E.symm s := fun s => by
    have hs : E.symm s ∈ Subgroup.closure (T : Set (FundamentalGroup S x)) :=
      hT ▸ Subgroup.mem_top _
    rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hs
    obtain ⟨l, hl, hl'⟩ := Submonoid.exists_list_of_mem_closure hs
    exact ⟨l, fun t ht => (hl t ht).imp id id, hl'⟩
  choose w hw hwp using hlen
  set K : ℕ := W.sup fun s => (w s).length
  have hbound : ∀ b, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      (Group.conjLength (T : Set (FundamentalGroup S x)) (f^[2 * m] b) : ℝ) ≤ C * c ^ (2 * m) := by
    intro b
    obtain ⟨C, hC0, hC⟩ := hW (E b)
    refine ⟨K * C, by positivity, fun m => ?_⟩
    obtain ⟨β, l, hl, hlW, hlp⟩ := hC m
    have hconj : IsConj (l.flatMap w).prod (f^[2 * m] b) := by
      have hprod : (l.flatMap w).prod = E.symm l.prod := by
        clear hlp hl hlW
        induction l with
        | nil => simp
        | cons s l ih => simp [hwp, ih]
      rw [hprod, hlp]
      obtain ⟨u, hu⟩ := isConj_iff.1 (hiter m b)
      exact isConj_iff.2 ⟨E.symm (u⁻¹ * β⁻¹), E.injective (by
        simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, ← hu]
        group)⟩
    have hle := Group.conjLength_le (T := (T : Set (FundamentalGroup S x))) (fun t ht => by
      obtain ⟨s, -, hts⟩ := List.mem_flatMap.1 ht
      exact hw s t hts) hconj
    have hK : (l.flatMap w).length ≤ K * l.length := by
      clear hlp hl hle hconj
      induction l with
      | nil => simp
      | cons s l ih =>
        have h1 : (w s).length ≤ K :=
          Finset.le_sup (f := fun s => (w s).length) (hlW s (by simp))
        have h2 := ih fun t ht => hlW t (by simp [ht])
        rw [List.flatMap_cons, List.length_append, List.length_cons, mul_add, mul_one]
        omega
    calc (Group.conjLength (T : Set (FundamentalGroup S x)) (f^[2 * m] b) : ℝ)
        ≤ ((K * l.length : ℕ) : ℝ) := by exact_mod_cast hle.trans hK
      _ ≤ (K : ℝ) * (C * (c ^ 2) ^ m) := by push_cast; gcongr
      _ = K * C * c ^ (2 * m) := by rw [pow_mul]; ring
  obtain ⟨C₀, hC₀, h0⟩ := hbound a
  obtain ⟨C₁, hC₁, h1⟩ := hbound (f a)
  have hc0 : 0 < c := one_pos.trans hc
  refine ⟨C₀ + C₁ / c, fun k => ?_⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · refine (h0 m).trans ?_
    have : 0 ≤ C₁ / c := div_nonneg hC₁ hc0.le
    gcongr
    linarith
  · rw [iterate_add_apply, iterate_one]
    refine (h1 m).trans ?_
    rw [pow_succ c (2 * m)]
    have h2 : 0 ≤ C₀ * (c ^ (2 * m) * c) := by positivity
    have h3 : C₁ / c * (c ^ (2 * m) * c) = C₁ * c ^ (2 * m) := by field_simp
    nlinarith

end Surface
