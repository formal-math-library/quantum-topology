/-
Tests for two-sided normal surfaces.
-/
import Canon.Lemmas.Links3.NormalSurface.OneTetrahedron
import Canon.Published3.NormalSurface.TransverseOrientation
import Canon.Published3.NormalSurface.TwoSided

/-!
# Tests for two-sided surfaces

* A normal surface is two-sided when it has a transverse orientation in the sense of
  `Published3.NormalSurface.IsTransverseOrientation`.
* A surface of triangles, such as the link of a vertex, is two-sided.
* In the 3-sphere the almost normal sphere of one octagon and the torus of one square are two-sided.
* In the lens space `L(4, 1)` the Klein bottle of one square is not two-sided; the torus of two
  parallel squares is.
-/

namespace Published3.TwoSidedSanity

open _root_.Published3.NormalSurface

/-- Normal coordinates as piece coordinates without octagons. -/
def withoutOctagons {n : ℕ} (x : Fin n × Fin 7 → ℕ) (p : Fin n × Fin 10) : ℕ :=
  if h : p.2.val < 7 then x (p.1, ⟨p.2, h⟩) else 0

theorem arcPieces_withoutOctagons {n : ℕ} (x : Fin n × Fin 7 → ℕ) (t : Fin n) {a b : Fin 4}
    (h : b ≠ a) :
    arcPieces (withoutOctagons x) t a b =
      (arcDiscs x t a b).map fun D => (t, D.1.castLE (by norm_num), D.2.val) := by
  have h10 : List.finRange 10 = (List.finRange 7).map (Fin.castLE (by norm_num)) ++ [7, 8, 9] := by
    decide
  have hk : ∀ a b : Fin 4, b ≠ a → ∀ k : Fin 7, (k.castLE (by norm_num) ∈ arcTypes a b ↔
      k.val = b.val ∨ 4 ≤ k.val ∧ (a ∈ NormalSurfaces.discSide k ↔ b ∈ NormalSurfaces.discSide k)) ∧
      pieceSide (k.castLE (by norm_num)) = NormalSurfaces.discSide k ∧
      (k.val = b.val → b ∈ NormalSurfaces.discSide k) := by decide
  have h7 : ∀ k : Fin 10, 7 ≤ k.val → withoutOctagons x (t, k) = 0 := fun k hk =>
    dif_neg (not_lt.2 hk)
  have hx : ∀ k : Fin 7, withoutOctagons x (t, k.castLE (by norm_num)) = x (t, k) := fun k =>
    dif_pos k.isLt
  rw [arcPieces, arcDiscs, h10, List.flatMap_append, List.flatMap_map, List.map_flatMap,
    (List.flatMap_eq_nil_iff (l := [7, 8, 9])).2 fun k hk => ?_, List.append_nil]
  · refine congrArg (List.flatMap · _) (funext fun k => ?_)
    have hmap : ((List.range (x (t, k))).map fun i => (t, k.castLE (by norm_num : 7 ≤ 10), i)) =
        ((List.finRange (x (t, k))).map (Sigma.mk (β := fun k => Fin (x (t, k))) k)).map
          fun D => (t, D.1.castLE (by norm_num), D.2.val) := by
      rw [← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
      rfl
    obtain ⟨h₁, h₂, h₃⟩ := hk a b h k
    simp only [hx, h₁, h₂, hmap]
    by_cases e : k.val = b.val
    · simp [e, h₃ e]
    · simp only [e, false_or, if_false]
      split_ifs <;> simp
  · have : 7 ≤ k.val := by
      revert hk
      revert k
      decide
    simp [h7 k this]

/-- Property. A normal surface, with equally many arcs on the two sides of each face, is two-sided
when its discs have a transverse orientation. -/
theorem isTwoSided_iff {n : ℕ} (g : TetrahedralGluing (Fin n)) (x : Fin n × Fin 7 → ℕ)
    (h : ∀ t a b, b ≠ a → (arcDiscs x t a b).length =
      (arcDiscs x (g.partner (t, a)).1 (g.partner (t, a)).2 (g.vertexMap (t, a) b)).length) :
    IsTwoSided g (withoutOctagons x) ↔ ∃ s, IsTransverseOrientation g.toPartialGluing x s := by
  have hside : ∀ k : Fin 7, pieceSide (k.castLE (by norm_num)) = NormalSurfaces.discSide k := by
    decide
  have hne : ∀ t a b, b ≠ a → g.vertexMap (t, a) b ≠ (g.partner (t, a)).2 := fun t a b hb e =>
    hb ((g.vertexMap (t, a)).injective (e.trans (g.vertexMap_self (t, a)).symm))
  constructor
  · rintro ⟨side, h₁, h₂⟩
    refine ⟨fun t D => side (t, D.1.castLE (by norm_num), D.2), fun t D => ?_, ?_⟩
    · simpa only [hside] using h₁ (t, D.1.castLE (by norm_num), D.2)
    · rintro t a u σ hp c hc
      obtain ⟨rfl, rfl⟩ : g.partner (t, a) = u ∧ g.vertexMap (t, a) = σ := by
        simpa [TetrahedralGluing.toPartialGluing] using hp
      refine List.forall₂_iff_zip.2 ⟨h t a c hc, fun {D E} hDE => ?_⟩
      have := h₂ t a c hc
      rw [arcPieces_withoutOctagons x t hc, arcPieces_withoutOctagons x _ (hne t a c hc),
        List.zip_map] at this
      exact this _ (List.mem_map_of_mem hDE)
  · rintro ⟨s, h₁, h₂⟩
    let side : Fin n × Fin 10 × ℕ → Finset (Fin 4) := fun p =>
      if h : ∃ D : Σ k, Fin (x (p.1, k)), p.2 = (D.1.castLE (by norm_num), D.2.val) then
        s p.1 h.choose else pieceSide p.2.1
    have hs : ∀ t D, side (t, D.1.castLE (by norm_num), D.2) = s t D := fun t D => by
      have h : ∃ D' : Σ k, Fin (x (t, k)), ((D.1.castLE (by norm_num), D.2.val) : Fin 10 × ℕ) =
        (D'.1.castLE (by norm_num), D'.2.val) := ⟨D, rfl⟩
      refine (dif_pos h).trans (congrArg (s t) ?_)
      have e := h.choose_spec
      generalize h.choose = D' at e
      obtain ⟨k, i⟩ := D
      obtain ⟨k', i'⟩ := D'
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain rfl := Fin.castLE_injective _ e₁
      exact congrArg (Sigma.mk k) (Fin.ext e₂.symm)
    refine ⟨side, fun ⟨t, q⟩ => ?_, fun t a b hb p hp => ?_⟩
    · by_cases h : ∃ D : Σ k, Fin (x (t, k)), q = (D.1.castLE (by norm_num), D.2.val)
      · obtain ⟨D, rfl⟩ := h
        rw [hs]
        simpa only [hside] using h₁ t D
      · exact Or.inl (dif_neg h)
    · rw [arcPieces_withoutOctagons x t hb, arcPieces_withoutOctagons x _ (hne t a b hb),
        List.zip_map, List.mem_map] at hp
      obtain ⟨⟨D, E⟩, hDE, rfl⟩ := hp
      have := (List.forall₂_iff_zip.1 (h₂ t a _ _ rfl b hb)).2 hDE
      simpa only [Prod.map, hs] using this

/-- Property. A normal surface that consists of triangles is two-sided: choose the side of each
triangle with one vertex. -/
theorem isTwoSided_of_triangles {τ : Type*} (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ)
    (hx : ∀ t k, 4 ≤ k → x (t, k) = 0) : IsTwoSided g x := by
  refine ⟨fun D => pieceSide D.2.1, fun _ => Or.inl rfl, fun t a b hb p hp => ?_⟩
  have key : ∀ t (a b : Fin 4), ∀ D ∈ arcPieces x t a b, b ∈ pieceSide D.2.1 := by
    intro t a b D hD
    rw [arcPieces, List.mem_flatMap] at hD
    obtain ⟨k, -, hD⟩ := hD
    have hD' : k ∈ arcTypes a b ∧ ∃ i < x (t, k), (t, k, i) = D := by
      dsimp only at hD
      split_ifs at hD with h₁ <;> simp_all
    obtain ⟨hk, i, hi, rfl⟩ := hD'
    have h4 : k < 4 := by
      by_contra h
      rw [hx t k (not_lt.1 h)] at hi
      exact Nat.not_lt_zero _ hi
    exact (by decide +kernel : ∀ (a b : Fin 4) (k : Fin 10), k ∈ arcTypes a b → k < 4 →
      b ∈ pieceSide k) a b k hk h4
  exact iff_of_true (key _ _ _ _ (List.of_mem_zip hp).1) (key _ _ _ _ (List.of_mem_zip hp).2)

/-- Example. The almost normal 2-sphere of one octagon is two-sided. -/
theorem isTwoSided_octagon : IsTwoSided foldedSphere (Pi.single ((), 7) 1) :=
  ⟨fun D => pieceSide D.2.1, fun _ => Or.inl rfl, by decide +kernel⟩

/-- Example. The torus of one square in the 3-sphere is two-sided. -/
theorem isTwoSided_torus : IsTwoSided foldedSphere (Pi.single ((), 4) 1) :=
  ⟨fun D => pieceSide D.2.1, fun _ => Or.inl rfl, by decide +kernel⟩

/-- Non-example. The Klein bottle of one square in the lens space `L(4, 1)` is one-sided. -/
theorem not_isTwoSided_kleinBottle : ¬IsTwoSided turnedTetrahedron (Pi.single ((), 5) 1) := by
  rintro ⟨side, h, h'⟩
  have := h' () 0 2 (by decide) (((), 5, 0), ((), 5, 0)) (by decide +kernel)
  rcases h ((), 5, 0) with h | h <;> rw [h] at this <;> revert this <;> decide +kernel

/-- Example. The torus of two parallel squares in the lens space `L(4, 1)` is two-sided. -/
theorem isTwoSided_double : IsTwoSided turnedTetrahedron (Pi.single ((), 5) 2) := by
  refine ⟨fun D => if D.2.2 = 0 then pieceSide D.2.1 else (pieceSide D.2.1)ᶜ, fun D => ?_,
    by decide +kernel⟩
  dsimp only
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

end Published3.TwoSidedSanity
