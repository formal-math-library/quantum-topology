import Canon.Topology.Knot.Khovanov.CubeComplex

namespace Khovanov.CubeComplexSquareZero

open Khovanov

universe u

variable {X : Type u}

/-- The sign of the edge out of the vertex `β` at the coordinate `k` is `(-1)^{#{l < k : β l = 1}}`.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §3.2, unnumbered
(diagram (3)).

Catalogue: qt-con-khovanov-differential. -/
theorem sign_ofTail [Fintype X] [LinearOrder X] (β : X → Bool) (k : X) :
    (CubeEdge.ofTail β k).sign = (-1) ^ (Finset.univ.filter fun l => l < k ∧ β l = true).card := by
  have h : ∀ l, l < (CubeEdge.ofTail β k).star ∧ (CubeEdge.ofTail β k).label l = some true ↔
      l < k ∧ β l = true := fun l => by
    simp only [CubeEdge.ofTail]
    constructor <;> rintro ⟨hl, h⟩ <;> refine ⟨hl, ?_⟩ <;>
      simpa [Function.update_of_ne hl.ne] using h
  rw [CubeEdge.sign, Finset.filter_congr fun l _ => h l]

/-- A square face of the cube at the vertex `α`, spanned by the coordinates `i < j`, `i` being
`0` at `α` (nothing asked of `j`), anticommutes under the signs `(-1)^ξ`.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §3.2, unnumbered
(diagram (3)).

Catalogue: qt-con-khovanov-differential. -/
theorem sign_ofTail_square_lt [Fintype X] [LinearOrder X] (α : X → Bool) {i j : X}
    (hij : i < j) (hi : α i = false) :
    (CubeEdge.ofTail α i).sign * (CubeEdge.ofTail (Function.update α i true) j).sign =
      -((CubeEdge.ofTail α j).sign * (CubeEdge.ofTail (Function.update α j true) i).sign) := by
  simp only [sign_ofTail]
  have h1 : (Finset.univ.filter fun l => l < j ∧ Function.update α i true l = true) =
      insert i (Finset.univ.filter fun l => l < j ∧ α l = true) := by
    ext l
    rcases eq_or_ne l i with rfl | hl
    · simp [hij]
    · simp [hl]
  have h2 : (Finset.univ.filter fun l => l < i ∧ Function.update α j true l = true) =
      Finset.univ.filter fun l => l < i ∧ α l = true :=
    Finset.filter_congr fun l _ => by
      constructor <;> rintro ⟨hl, h⟩ <;> refine ⟨hl, ?_⟩ <;>
        simpa [Function.update_of_ne (hl.trans hij).ne] using h
  rw [h1, h2, Finset.card_insert_of_notMem (by simp [hi]), pow_succ, mul_neg_one, mul_neg,
    mul_comm]

/-- Every square face of the cube anticommutes under the signs `(-1)^ξ`: for `i ≠ j`, both `0` at
the vertex `α`, the two paths from `α` to `α[i := 1, j := 1]` carry opposite signs.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §3.2, unnumbered
(diagram (3)).

Catalogue: qt-con-khovanov-differential. -/
theorem sign_ofTail_square_anticomm [Fintype X] [LinearOrder X] (α : X → Bool) {i j : X}
    (hij : i ≠ j) (hi : α i = false) (hj : α j = false) :
    (CubeEdge.ofTail α i).sign * (CubeEdge.ofTail (Function.update α i true) j).sign =
      -((CubeEdge.ofTail α j).sign * (CubeEdge.ofTail (Function.update α j true) i).sign) := by
  rcases hij.lt_or_gt with h | h
  · exact sign_ofTail_square_lt α h hi
  · rw [sign_ofTail_square_lt α h hj, neg_neg]

/-- Turning a `0`-coordinate `x` of a vertex of homological degree `i` to `1` gives a vertex of
degree `i + 1`.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §3.2, unnumbered
(diagram (3)).

Catalogue: qt-con-khovanov-differential. -/
theorem card_update_true [Fintype X] [LinearOrder X] {o i : ℤ} (J : Vertex X o i) {x : X}
    (h : J.1 x = false) :
    ((Finset.univ.filter fun y => Function.update J.1 x true y = true).card : ℤ) - o = i + 1 := by
  have hJ := J.2
  have e : (Finset.univ.filter fun y => Function.update J.1 x true y = true) =
      insert x (Finset.univ.filter fun y => J.1 y = true) := by
    ext y
    rcases eq_or_ne y x with rfl | hy
    · simp
    · simp [hy]
  rw [e, Finset.card_insert_of_notMem (by simp [h])]
  push_cast
  omega

variable (R : Type u) [CommRing R]

/-- Two summands of the direct sum agree when their vertices agree and the maps into them agree up
to that identification (`HEq`).
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §3.2, unnumbered
(diagram (3)).

Catalogue: qt-con-khovanov-differential. -/
theorem lof_eq_lof_of_heq [Fintype X] {res : (X → Bool) → Set (ℝ × ℝ)} {i : ℤ} {M : Type u}
    [AddCommGroup M] [Module R M] (K₁ K₂ : Vertex X 0 i)
    (g₁ : M →ₗ[R] CubeModule R res K₁.1) (g₂ : M →ₗ[R] CubeModule R res K₂.1)
    (hK : K₁.1 = K₂.1) (hg : HEq g₁ g₂) (v : M) :
    DirectSum.lof R _ (fun K => CubeModule R res K.1) K₁ (g₁ v) =
      DirectSum.lof R _ (fun K => CubeModule R res K.1) K₂ (g₂ v) := by
  obtain ⟨K₁, h₁⟩ := K₁
  obtain ⟨K₂, h₂⟩ := K₂
  dsimp only at hK g₁ g₂ hg ⊢
  subst hK
  cases eq_of_heq hg
  rfl

/-- Two linear maps into the summands at two equal vertices are `HEq` once their images in the
direct sum agree.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §3.2, unnumbered
(diagram (3)).

Catalogue: qt-con-khovanov-differential. -/
theorem heq_of_lof_eq [Fintype X] {res : (X → Bool) → Set (ℝ × ℝ)} {i : ℤ} {M : Type u}
    [AddCommGroup M] [Module R M] (K₁ K₂ : Vertex X 0 i)
    (g₁ : M →ₗ[R] CubeModule R res K₁.1) (g₂ : M →ₗ[R] CubeModule R res K₂.1)
    (hK : K₁.1 = K₂.1)
    (h : ∀ v, DirectSum.lof R _ (fun K => CubeModule R res K.1) K₁ (g₁ v) =
      DirectSum.lof R _ (fun K => CubeModule R res K.1) K₂ (g₂ v)) :
    HEq g₁ g₂ := by
  obtain ⟨K₁, h₁⟩ := K₁
  obtain ⟨K₂, h₂⟩ := K₂
  dsimp only at hK g₁ g₂ h ⊢
  subst hK
  refine heq_of_eq (LinearMap.ext fun v => ?_)
  have := h v
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at this
  exact DirectSum.of_injective (β := fun K : Vertex X 0 i => CubeModule R res K.1) _ this

/-- The projection of the direct sum onto the summand at `K'` keeps an element of the summand at
`K` when `K = K'` and kills it otherwise.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §3.2, unnumbered
(diagram (3)).

Catalogue: qt-con-khovanov-differential. -/
theorem lof_component_lof [Fintype X] {res : (X → Bool) → Set (ℝ × ℝ)} {i : ℤ}
    [DecidableEq (Vertex X 0 i)] (K K' : Vertex X 0 i) (w : CubeModule R res K.1) :
    DirectSum.lof R _ (fun K => CubeModule R res K.1) K'
      (DirectSum.component R _ (fun K => CubeModule R res K.1) K'
        (DirectSum.lof R _ (fun K => CubeModule R res K.1) K w)) =
      if K = K' then DirectSum.lof R _ (fun K => CubeModule R res K.1) K w else 0 := by
  split_ifs with h
  · subst h
    rw [DirectSum.component.lof_self]
  · rw [DirectSum.component.of, dif_neg h, map_zero]

end Khovanov.CubeComplexSquareZero
