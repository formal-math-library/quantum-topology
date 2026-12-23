import Canon.Bordism.Higher.PBordSimplex

/-!
# Flattened and contracted members in their boxes

The points of a flattened or contracted member are those which an ambient map takes back into the
member.  While over the new span of the axis coordinate the axis and the profile stay inside the
old boxes, these maps take the new boxes into the old ones by convexity.

## Main definitions

* `TangleGeneral.Higher.unflatten`, `TangleGeneral.Higher.uncontract`: the maps back.

## Main results

* `TangleGeneral.Higher.mapsTo_unflatten`, `mapsTo_uncontract`: boxes go into boxes.
-/

open Set HigherBord Function

noncomputable section

namespace TangleGeneral.Higher

variable {r N l : ℕ} {k k' : Fin N → ℕ} {I : ∀ i, IntSimplex (k i) l}
  {J : ∀ i, IntSimplex (k' i) l}

variable {ax last : Fin N} {g : ℝ × ExtSimplex l → ℝ}

/-- The map back from a flattened member: the height `h` goes to the one between it and the
profile whose flattening it is. -/
def unflatten (ax last : Fin N) (g : ℝ × ExtSimplex l → ℝ) (Λ : ExtSimplex l → ℝ)
    (x : Total r N l) : Total r N l :=
  (x.1, update x.2.1 last
    ((x.2.1 last + Λ x.2.2 * g (x.2.1 ax, x.2.2)) / (1 + Λ x.2.2)), x.2.2)

/-- **With the profile between the outer levels it keeps the boxes.** -/
theorem mapsTo_unflatten {Λ : ExtSimplex l → ℝ} (h0 : ∀ s, 0 ≤ Λ s)
    (hJI : boxFamily J ⊆ boxFamily I)
    (hg : ∀ s, ∀ X ∈ Ioo ((J ax).a 0 s) ((J ax).b (Fin.last _) s),
      g (X, s) ∈ Ioo ((I last).a 0 s) ((I last).b (Fin.last _) s))
    (x : Total r N l) (hx : x.2 ∈ boxFamily J) : (unflatten ax last g Λ x).2 ∈ boxFamily I := by
  intro i
  obtain rfl | hi := eq_or_ne i last
  · obtain ⟨h₁, h₂⟩ := hJI hx i
    obtain ⟨g₁, g₂⟩ := hg x.2.2 _ (mem_Ioo.2 (hx ax))
    have hp : 0 < 1 + Λ x.2.2 := by linarith [h0 x.2.2]
    simp only [unflatten, update_self]
    rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith [h0 x.2.2]
  · simpa [unflatten, hi] using hJI hx i

/-- The map back from a member contracted across the axis by the factor `t`: the axis coordinate
stays and the others move towards the axis point over it, the height towards the profile. -/
def uncontract (ax last : Fin N) (g : ℝ × ExtSimplex l → ℝ)
    (c : ℝ × ExtSimplex l → Fin N → ℝ) (t : ExtSimplex l → ℝ) (x : Total r N l) : Total r N l :=
  (x.1, update (c (x.2.1 ax, x.2.2) + t x.2.2 • (x.2.1 - c (x.2.1 ax, x.2.2))) last
    (g (x.2.1 ax, x.2.2) + t x.2.2 ^ 2 * (x.2.1 last - g (x.2.1 ax, x.2.2))), x.2.2)

/-- **With the axis and the profile inside the old boxes it takes the new boxes into them.** -/
theorem mapsTo_uncontract {c : ℝ × ExtSimplex l → Fin N → ℝ} {t : ExtSimplex l → ℝ}
    (ht : ∀ s, t s ∈ Icc (0 : ℝ) 1) (hJI : boxFamily J ⊆ boxFamily I)
    (hc : ∀ s, ∀ X ∈ Ioo ((J ax).a 0 s) ((J ax).b (Fin.last _) s), ∀ i, i ≠ last →
      c (X, s) i ∈ Ioo ((I i).a 0 s) ((I i).b (Fin.last _) s))
    (hg : ∀ s, ∀ X ∈ Ioo ((J ax).a 0 s) ((J ax).b (Fin.last _) s),
      g (X, s) ∈ Ioo ((I last).a 0 s) ((I last).b (Fin.last _) s))
    (x : Total r N l) (hx : x.2 ∈ boxFamily J) : (uncontract ax last g c t x).2 ∈ boxFamily I := by
  have hX := mem_Ioo.2 (hx ax)
  intro i
  obtain rfl | hi := eq_or_ne i last
  · have h2 : t x.2.2 ^ 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg _, pow_le_one₀ (ht _).1 (ht _).2⟩
    simpa [uncontract] using
      (convex_Ioo _ _).add_smul_sub_mem (hg _ _ hX) (mem_Ioo.2 (hJI hx i)) h2
  · simpa [uncontract, hi] using
      (convex_Ioo _ _).add_smul_sub_mem (hc _ _ hX i hi) (mem_Ioo.2 (hJI hx i)) (ht _)

end TangleGeneral.Higher
