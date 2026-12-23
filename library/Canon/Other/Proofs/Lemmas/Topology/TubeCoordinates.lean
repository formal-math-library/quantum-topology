import Canon.Other.Proofs.Lemmas.Topology.CirclePathTurn
import Mathlib.Analysis.Complex.Basic

/-!
# Coordinates of an open periodic tube

An open map of `ℝ × ℂ`, periodic along the first coordinate and injective up to that period, has
continuous coordinates in `ℝ / ℤ` and `ℂ` on its range. So a map of a simply connected space into
the range lifts to `ℝ × ℂ`, and two lifts on a connected space move along the tube by the same
amount.

## Main results

* `Canon.exists_tube_lift`
* `Canon.tubeLift_fst_sub_eq`
-/

noncomputable section

open Set Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] {Φ : C(ℝ × ℂ, M)}

/-- Points with one image in a tube injective up to its period have one coordinate modulo one. -/
theorem tube_coe_fst_eq (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    {p q : ℝ × ℂ} (h : Φ p = Φ q) : (p.1 : AddCircle (1 : ℝ)) = q.1 := by
  obtain ⟨k, hk⟩ := (hinj p q h).2
  rw [hk, AddCircle.coe_add, left_eq_add, AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp⟩

/-- A periodic open tube, injective up to its period, has continuous coordinates on its range. -/
theorem exists_tube_coordinates (hopen : IsOpenMap Φ)
    (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) :
    ∃ (θ : range Φ → AddCircle (1 : ℝ)) (w : range Φ → ℂ), Continuous θ ∧ Continuous w ∧
      ∀ p, θ ⟨Φ p, mem_range_self p⟩ = p.1 ∧ w ⟨Φ p, mem_range_self p⟩ = p.2 := by
  have key : ∀ {Z : Type} [TopologicalSpace Z] (f : ℝ × ℂ → Z), Continuous f →
      (∀ p q, Φ p = Φ q → f p = f q) →
        ∃ F : range Φ → Z, Continuous F ∧ ∀ p, F ⟨Φ p, mem_range_self p⟩ = f p := by
    intro Z _ f hf hf'
    refine ⟨fun x => f x.2.choose, ⟨fun s hs => ?_⟩,
      fun p => hf' _ _ (mem_range_self (f := Φ) p).choose_spec⟩
    rw [show (fun x : range Φ => f x.2.choose) ⁻¹' s = Subtype.val ⁻¹' (Φ '' (f ⁻¹' s)) from
      Set.ext fun x => ⟨fun h => ⟨_, h, x.2.choose_spec⟩, fun ⟨p, hp, hpx⟩ =>
        show f _ ∈ s from hf' _ _ (hpx.trans x.2.choose_spec.symm) ▸ hp⟩]
    exact (hopen _ (hs.preimage hf)).preimage continuous_subtype_val
  obtain ⟨θ, hθ, hθ'⟩ := key (fun p => (p.1 : AddCircle (1 : ℝ)))
    ((AddCircle.continuous_mk' 1).comp continuous_fst) fun p q h => tube_coe_fst_eq hinj h
  obtain ⟨w, hw, hw'⟩ := key (fun p => p.2) continuous_snd fun p q h => ((hinj p q h).1).symm
  exact ⟨θ, w, hθ, hw, fun p => ⟨hθ' p, hw' p⟩⟩

/-- A map of a simply connected space into an open periodic tube lifts. -/
theorem exists_tube_lift (hper : ∀ (p : ℝ × ℂ) (k : ℤ), Φ (p.1 + k, p.2) = Φ p)
    (hopen : IsOpenMap Φ)
    (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) {A : Type*}
    [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (q : C(A, M))
    (hq : range q ⊆ range Φ) : ∃ ℓ : C(A, ℝ × ℂ), ∀ a, Φ (ℓ a) = q a := by
  obtain ⟨θ, w, hθ, hw, hθw⟩ := exists_tube_coordinates hopen hinj
  let q' : A → range Φ := fun a => ⟨q a, hq (mem_range_self a)⟩
  have hq' : Continuous q' := q.continuous.subtype_mk _
  obtain ⟨Θ, hΘ, hl⟩ := exists_addCircle_lift (hθ.comp hq')
  refine ⟨⟨fun a => (Θ a, w (q' a)), hΘ.prodMk (hw.comp hq')⟩, fun a => ?_⟩
  obtain ⟨p, hp⟩ := hq (mem_range_self a)
  have e : q' a = ⟨Φ p, mem_range_self p⟩ := Subtype.ext hp.symm
  have h1 : ((Θ a - p.1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hl, Function.comp_apply, e, (hθw p).1, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
  show Φ (Θ a, w (q' a)) = q a
  rw [e, (hθw p).2, show Θ a = p.1 + k by simp at hk; linarith, hper, hp]

/-- Two lifts on a connected space into a tube move along it by the same amount. -/
theorem tubeLift_fst_sub_eq
    (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) {A : Type*}
    [TopologicalSpace A] [PreconnectedSpace A] {ℓ ℓ' : A → ℝ × ℂ} (hℓ : Continuous ℓ)
    (hℓ' : Continuous ℓ') (h : ∀ a, Φ (ℓ a) = Φ (ℓ' a)) (a b : A) :
    (ℓ a).1 - (ℓ b).1 = (ℓ' a).1 - (ℓ' b).1 :=
  lift_sub_eq (continuous_fst.comp hℓ) (continuous_fst.comp hℓ')
    (fun x => tube_coe_fst_eq hinj (h x)) a b

end Canon

end
