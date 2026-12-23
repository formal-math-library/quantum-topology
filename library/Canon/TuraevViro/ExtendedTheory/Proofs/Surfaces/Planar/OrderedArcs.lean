/-
Two arcs of one surface numbered in one order.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.MonotoneArcs

/-!
# Two arcs numbered in one order

A surface cut through loops and arcs is renumbered so that the vertices of the circles come first,
in their old order, then those inside one arc and then those inside another arc with the same
ends, both along the arcs.  Two increasing labellings of the renumbered surface then agree on the
circles, and the second takes on the second arc the values of the first on the first arc, which is
what a motion carrying the one arc to the other asks for.

## Main results

* `TuraevViro.Surfaces.IsCutThrough.exists_orderedArcs`: the surface with the two labellings.
-/

open Function Set PreAbstractSimplicialComplex BordismB ShortProofs.TuraevViroExtended
  ShortProofs.TuraevViroExtended.Pieces AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace TuraevViro.Surfaces

variable {n k N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k → ℝ → S.carrier} {κ : Type} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices} {st en : Fin k → Fin n}

/-- **Two arcs with the same ends, numbered in one order.** -/
theorem IsCutThrough.exists_orderedArcs (hcut : IsCutThrough U ℓ γ N φ v)
    (hap : IsApart φ v st en) (hN : 0 < N) (hU : U.IsChordFree)
    {i₀ i₁ : Fin k} (hne : i₀ ≠ i₁) (hst : st i₁ = st i₀) (hen : en i₁ = en i₀) :
    ∃ (U' : SurfaceTriangulation false S q)
      (e : Fin U.triangulation.numVertices ≃ Fin U'.triangulation.numVertices)
      (ρ₀ ρ₁ : Fin U'.triangulation.numVertices → ℕ),
      IsRelabelling U.closure U'.closure e (Equiv.refl κ) ∧
      (∀ s, s.image e ∈ U'.triangulation.faces ↔ s ∈ U.triangulation.faces) ∧
      (∀ (y : U.triangulation.complex.stdRealization)
        (y' : U'.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin U'.triangulation.numVertices → ℝ) (e u) =
          (y : Fin U.triangulation.numVertices → ℝ) u) →
        U'.triangulation.toHomeomorph y' = U.triangulation.toHomeomorph y) ∧
      (∀ a b c, U'.triangulation.IsPositiveOrdering S.orientation ![e a, e b, e c] ↔
        U.triangulation.IsPositiveOrdering S.orientation ![a, b, c]) ∧
      IsCutThrough U' ℓ γ N (e ∘ φ) (fun i a => e (v i a)) ∧
      IsApart (e ∘ φ) (fun i a => e (v i a)) st en ∧ U'.IsChordFree ∧
      StrictMono ρ₀ ∧ StrictMono ρ₁ ∧ (∀ m, ρ₁ (e (φ m)) = ρ₀ (e (φ m))) ∧
      ∀ a ≤ N, ρ₁ (e (v i₁ a)) = ρ₀ (e (v i₀ a)) := by
  classical
  -- the key: circles, the arc `i₀`, the arc `i₁`, the rest
  let P : Fin k → Fin U.triangulation.numVertices → Prop := fun i u =>
    ∃ a, 0 < a ∧ a < N ∧ u = v i a
  let key : Fin U.triangulation.numVertices → ℕ := fun u =>
    if h : u ∈ range φ then (h.choose : ℕ)
    else if h₀ : P i₀ u then (n * N) + h₀.choose
    else if h₁ : P i₁ u then (n * N) + N + h₁.choose
    else (n * N) + 2 * N + u
  have hkφ : ∀ m, key (φ m) = (m : ℕ) := fun m => by
    have h : φ m ∈ range φ := mem_range_self m
    simp only [key, dif_pos h]
    rw [hcut.strictMono.injective h.choose_spec]
  have hkarc : ∀ {i}, ∀ a, 0 < a → a < N → v i a ∉ range φ ∧
      ∀ {b i'}, v i a = v i' b → b < N → i = i' ∧ a = b := fun {i} a h0 h =>
    ⟨hap.notMem_range i a h0 h, fun he hb => hap.eq_of_eq i _ a _ h0 h hb.le he⟩
  have hk0 : ∀ a, 0 < a → a < N → key (v i₀ a) = (n * N) + a := fun a h0 h => by
    have hP : P i₀ (v i₀ a) := ⟨a, h0, h, rfl⟩
    simp only [key, dif_neg (hkarc a h0 h).1, dif_pos hP]
    obtain ⟨-, hb, he⟩ := hP.choose_spec
    rw [← ((hkarc a h0 h).2 he hb).2]
  have hk1 : ∀ a, 0 < a → a < N → key (v i₁ a) = (n * N) + N + a := fun a h0 h => by
    have hP : P i₁ (v i₁ a) := ⟨a, h0, h, rfl⟩
    have hP₀ : ¬ P i₀ (v i₁ a) := fun ⟨b, _, hb, he⟩ => hne ((hkarc a h0 h).2 he hb).1.symm
    simp only [key, dif_neg (hkarc a h0 h).1, dif_neg hP₀, dif_pos hP]
    obtain ⟨-, hb, he⟩ := hP.choose_spec
    rw [← ((hkarc a h0 h).2 he hb).2]
  have hcases : ∀ u, (∃ m, u = φ m ∧ key u = (m : ℕ)) ∨
      (∃ a, a < N ∧ u = v i₀ a ∧ key u = (n * N) + a) ∨
      (∃ a, a < N ∧ u = v i₁ a ∧ key u = (n * N) + N + a) ∨
      key u = (n * N) + 2 * N + u := fun u => by
    by_cases h : u ∈ range φ
    · obtain ⟨m, rfl⟩ := h
      exact Or.inl ⟨m, rfl, hkφ m⟩
    by_cases h₀ : P i₀ u
    · obtain ⟨a, ha0, ha, rfl⟩ := h₀
      exact Or.inr (Or.inl ⟨a, ha, rfl, hk0 a ha0 ha⟩)
    by_cases h₁ : P i₁ u
    · obtain ⟨a, ha0, ha, rfl⟩ := h₁
      exact Or.inr (Or.inr (Or.inl ⟨a, ha, rfl, hk1 a ha0 ha⟩))
    exact Or.inr (Or.inr (Or.inr (by simp only [key, dif_neg h, dif_neg h₀, dif_neg h₁])))
  have hinj : Injective key := fun u w he => by
    rcases hcases u with ⟨m, hu, eu⟩ | ⟨a, ha, hu, eu⟩ | ⟨a, ha, hu, eu⟩ | eu <;>
      rcases hcases w with ⟨m', hw, ew⟩ | ⟨b, hb, hw, ew⟩ | ⟨b, hb, hw, ew⟩ | ew <;>
      rw [eu, ew] at he <;>
      first
        | omega
        | (rw [hu, hw]; exact congrArg _ (Fin.ext he))
        | (rw [hu, hw]; congr 1; omega)
  obtain ⟨σ, hσ⟩ := DefectTQFT.exists_perm_strictMono key hinj
  obtain ⟨U', e, hle, hrel, hfaces, hpt, hpos⟩ := exists_renumberedSurface U σ
  have hlt : ∀ u w, e u < e w ↔ key u < key w := fun u w => by
    rw [← not_le, hle, not_le]
    refine ⟨fun h => ?_, hσ u w⟩
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with hlt | heq
    · exact lt_asymm h (hσ _ _ hlt)
    · exact h.ne (congrArg σ (hinj heq.symm))
  let κ₁ : Fin U'.triangulation.numVertices → ℕ := fun x => key (e.symm x)
  have hκ₁ : StrictMono κ₁ := fun x y h => (hlt _ _).1 (by simpa using h)
  let κ₀ : Fin U'.triangulation.numVertices → ℕ := fun x =>
    if κ₁ x < (n * N) then κ₁ x else κ₁ x + N
  have hκ₀ : StrictMono κ₀ := fun x y h => by
    have := hκ₁ h
    simp only [κ₀]
    split_ifs <;> omega
  have hlab : ∀ m, κ₁ (e (φ m)) = κ₀ (e (φ m)) := fun m => by
    have hm : (m : ℕ) < (n * N) := m.2
    simp only [κ₀, κ₁, e.symm_apply_apply, hkφ, if_pos hm]
  have hφe : StrictMono (e ∘ φ) := fun m m' h => (hlt _ _).2 (by rwa [hkφ, hkφ])
  have hback : ∀ s t : Finset _, s.image e.symm = t → s = t.image e := fun s t ht => by
    rw [← ht, Finset.image_image, e.self_comp_symm, Finset.image_id]
  have hedge : ∀ {a b : Fin U.triangulation.numVertices} {α : ℝ → S.carrier},
      IsParametrisedEdge U.triangulation a b α →
        IsParametrisedEdge U'.triangulation (e a) (e b) α :=
    fun h => isParametrisedEdge_of_equiv e id hfaces hpt h
  refine ⟨U', e, κ₀, κ₁, hrel, hfaces, hpt, hpos,
    ⟨hφe, fun j a ha => hedge (hcut.circle j a ha), fun i a ha => hedge (hcut.arc i a ha),
      fun s hs hx => ?_⟩,
    ⟨fun i a h0 h ⟨m, hm⟩ => hap.notMem_range i a h0 h ⟨m, e.injective hm⟩,
      fun i i' a b h0 h hb he => hap.eq_of_eq i i' a b h0 h hb (e.injective he),
      fun i h => congrArg e (hap.start i h), fun i h => congrArg e (hap.finish i h)⟩,
    isChordFree_of_equiv e hfaces hpt hU, hκ₀, hκ₁, hlab, fun a ha => ?_⟩
  · rcases hcut.full (s.image e.symm) ((hfaces _).1 (hback s _ rfl ▸ hs)) (fun x hx' => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx'
        refine (hx u hu).imp (fun ⟨m, hm⟩ => ⟨m, by rw [← hm]; simp⟩) ?_
        rintro ⟨i, a, ha, rfl⟩
        exact ⟨i, a, ha, e.symm_apply_apply _⟩) with h | ⟨i, a, ha, h⟩ | ⟨j, a, ha, h⟩
    · rw [Finset.card_image_of_injective _ e.symm.injective] at h
      exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, a, ha, by
        rw [hback s _ h, Finset.image_insert, Finset.image_singleton]⟩)
    · exact Or.inr (Or.inr ⟨j, a, ha, by
        rw [hback s _ h, Finset.image_insert, Finset.image_singleton]; rfl⟩)
  · rcases Nat.eq_zero_or_pos a with rfl | h0
    · rw [hap.start i₁ hN, hap.start i₀ hN, hst]
      exact hlab _
    rcases ha.lt_or_eq with h | rfl
    · simp only [κ₀, κ₁, e.symm_apply_apply, hk0 a h0 h, hk1 a h0 h,
        if_neg (show ¬ (n * N) + a < (n * N) by omega)]
      omega
    · rw [hap.finish i₁ hN, hap.finish i₀ hN, hen]
      exact hlab _

end TuraevViro.Surfaces
