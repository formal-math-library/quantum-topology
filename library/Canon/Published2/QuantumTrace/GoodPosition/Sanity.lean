import Canon.Lemmas.Links2.QuantumTrace.GoodPosition
import Canon.Lemmas.Links2.QuantumTrace.Triangle
import Canon.Lemmas.QuantumTrace.CornerGenerators
import Canon.Lemmas.Skein.TangleAlgebra
import Canon.Published2.QuantumTrace.GoodPosition

/-!
# Tests of the trace of tangles in good position

* A tangle has at most one trace. It is the value of the quantum trace of Bonahon and Wong.
* The trace of an arc around a corner is the prescribed value, and the trace of a tangle above
  another one is the second factor of the trace of the union.
* The order of the factors matters, and an arc that returns to its side is not in good position.
-/

namespace Published2.QuantumTraceGoodPositionTests

universe u v t

open _root_.Published2.QuantumTrace Skein MulOpposite QuantumTraceExamples Surface
  Surface.IdealTriangulation
open scoped Manifold ContDiff

variable {R : Type*} [CommRing R] {w : Rˣ}

/-- **The quantum trace** of Bonahon and Wong gives a tangle in good position its trace. -/
theorem eq_of_isCornerTrace
    {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
      [Fintype F] (lam : Surface.IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
    (hTr : HasElementaryValues w Tr) {D : Type u} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) D} {F : Type v} {E : Type t} [Fintype F]
    {τ : Surface.IdealTriangulation D F E} (hτ : IsIdealTriangle o τ) {f : F}
    {K : StatedSurfaceTangle (𝓡∂ 2) D} {a : ChekhovFock R w τ.side}
    (h : IsCornerTrace w hτ f K a) :
    Tr D o F E τ hτ.2.2 (op (CoarseStatedSkein.mk o R _ K)) = a := by
  have := (Nat.card_eq_one_iff_unique.1 hτ.1).1
  let T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock R w τ.side :=
    (ChekhovFock.balanced w τ.side).val.comp (Tr D o F E τ hτ.2.2)
  let φ : (StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ)ᵐᵒᵖ →* ChekhovFock R w τ.side :=
    { toFun x := T (op (Submodule.Quotient.mk (Finsupp.single x.unop 1)))
      map_one' := map_one T
      map_mul' := by
        rintro ⟨⟨K⟩⟩ ⟨⟨L⟩⟩
        exact (congrArg (fun x => T (op x)) (TangleSkein.mk_mul_mk o _ _ R _ L K).symm).trans
          (map_mul T (op (CoarseStatedSkein.mk o R _ K)) (op (CoarseStatedSkein.mk o R _ L))) }
  exact apply_eq_of_isCornerTrace (φ := φ) (hTr D o F E τ hτ.2.2 f fun k l e =>
    congrArg Prod.snd (hτ.2.1 (a₁ := (f, k)) (a₂ := (f, l)) e)).1 h

section Triangle

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} [Fintype F]
  {τ : Surface.IdealTriangulation D F E} {hτ : IsIdealTriangle o τ} {f : F}
  {K K' : StatedSurfaceTangle (𝓡∂ 2) D} {a b : ChekhovFock R w τ.side}

/-- The trace of a tangle without points is `1`. -/
theorem eq_one_of_isCornerTrace (h : IsCornerTrace w hτ f K a) (hK : K.1.1 = ∅) : a = 1 := by
  cases h with
  | empty => rfl
  | union _ hk _ _ _ hT =>
    rw [hT] at hK
    exact absurd (hK.subset (.inr hk.left_mem)) (Set.notMem_empty _)

/-- **Uniqueness**: a tangle has at most one trace. -/
theorem unique_of_isCornerTrace (h : IsCornerTrace w hτ f K a) (h' : IsCornerTrace w hτ f K b) :
    a = b := by
  induction h generalizing b with
  | empty => exact (eq_one_of_isCornerTrace h' rfl).symm
  | union hK hk hp₁ hp₂ hlt hT ih =>
    cases h' with
    | empty =>
      exact absurd ((congrArg Prod.fst hT).superset (.inr hk.left_mem)) (Set.notMem_empty _)
    | union hK' hk' hq₁ hq₂ hlt' hT' =>
      obtain ⟨rfl, rfl⟩ := eq_and_eq_of_union_eq (.inl rfl) hlt hlt'
        (isConnected_of_isVerticalArc hk) (isConnected_of_isVerticalArc hk') (hT.symm.trans hT')
      rw [ih hK']
      have hside : Function.Injective (τ.side f) := fun k l e =>
        congrArg Prod.snd (hτ.2.1 (a₁ := (f, k)) (a₂ := (f, l)) e)
      rcases hk.eq_or_eq_swap hk' with ⟨e₁, e₂, rfl, rfl⟩ | ⟨e₁, e₂, rfl, rfl⟩ <;>
        rw [e₁] at hq₁ <;> rw [e₂] at hq₂
      · rw [index_eq_of_mem_edgeSet hside hp₂ hq₂]
      · have h₁ := index_eq_of_mem_edgeSet hside hp₁ hq₂
        have h₂ := index_eq_of_mem_edgeSet hside hp₂ hq₁
        rw [h₂] at h₁
        exact absurd h₁ ((by decide : ∀ k : Fin 3, k + 1 + 1 ≠ k) _)

/-- **Value**: the trace of an arc around a corner. -/
theorem isCornerTrace_arc {p₁ p₂ : D × ℝ} {ε₁ ε₂ : ℤˣ} {k : Fin 3}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (hp₁ : p₁.1 ∈ τ.edgeSet (τ.side f (k + 1)))
    (hp₂ : p₂.1 ∈ τ.edgeSet (τ.side f k)) :
    IsCornerTrace w hτ f K (IsQuantumTrace.cornerValue w τ.side f k ε₁ ε₂) := by
  rw [← one_mul (IsQuantumTrace.cornerValue w τ.side f k ε₁ ε₂)]
  exact .union .empty hK hp₁ hp₂ (fun _ hx => hx.elim)
    (Prod.ext (Set.empty_union _).symm (funext fun _ => (Set.empty_union _).symm))

/-- The trace does not depend on the heights themselves, but on their order. -/
theorem isCornerTrace_of_eq_image (h : IsCornerTrace w hτ f K a) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t, 0 < deriv g t)
    (hK' : K'.1 = (Prod.map id g '' K.1.1, fun l => Prod.map id g '' K.1.2 l)) :
    IsCornerTrace w hτ f K' a := by
  induction h generalizing K' with
  | empty =>
    obtain rfl : K' = StatedTangle.empty _ _ _ := Subtype.ext (hK'.trans
      (Prod.ext (Set.image_empty _) (funext fun _ => Set.image_empty _)))
    exact .empty
  | @union K k T a p₁ p₂ ε₁ ε₂ i _ hk hp₁ hp₂ hlt hT ih =>
    obtain ⟨K₀, h₀⟩ := exists_eq_image K hg hd
    obtain ⟨k₀, h₁⟩ := exists_eq_image k hg hd
    refine .union (ih h₀) (isVerticalArc_of_eq_image hk hg hd h₁) hp₁ hp₂ ?_ ?_
    · rw [h₀, h₁]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact strictMono_of_deriv_pos hd (hlt x hx y hy)
    · rw [hK', hT, h₀, h₁]
      exact Prod.ext (Set.image_union _ _ _) (funext fun _ => Set.image_union _ _ _)

/-- **Property**: if a tangle in good position lies above another one, then its trace is the second
factor. -/
theorem isCornerTrace_stack (h : IsCornerTrace w hτ f K a) (h' : IsCornerTrace w hτ f K' b) :
    IsCornerTrace w hτ f (StatedTangle.stack K' K) (a * b) := by
  induction h' with
  | empty =>
    rw [mul_one]
    exact isCornerTrace_of_eq_image h Height.contDiff_down Height.deriv_down_pos
      (Prod.ext (by simp [StatedTangle.stack, StatedTangle.empty])
        (funext fun l => by simp [StatedTangle.stack, StatedTangle.empty]))
  | @union K' k T b p₁ p₂ ε₁ ε₂ i _ hk hp₁ hp₂ hlt hT ih =>
    obtain ⟨k₀, h₁⟩ := exists_eq_image k Height.contDiff_up Height.deriv_up_pos
    rw [← mul_assoc]
    refine .union ih (isVerticalArc_of_eq_image hk Height.contDiff_up Height.deriv_up_pos h₁) hp₁
      hp₂ ?_ ?_
    · rw [h₁]
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) _ ⟨y, hy, rfl⟩
      · exact strictMono_of_deriv_pos Height.deriv_up_pos (hlt x hx y hy)
      · exact (Height.down_neg x.2).trans (Height.up_pos y.2)
    · rw [h₁]
      refine Prod.ext ?_ (funext fun l => ?_)
      · change Prod.map id Height.up '' T.1.1 ∪ _ = _
        rw [hT, Set.image_union]
        exact Set.union_right_comm _ _ _
      · change Prod.map id Height.up '' T.1.2 l ∪ _ = _
        rw [hT, Set.image_union]
        exact Set.union_right_comm _ _ _

/-- **Non-example**: an arc with both ends on one side is not in good position. -/
theorem not_isCornerTrace_returnArc {p₁ p₂ : D × ℝ} {ε₁ ε₂ : ℤˣ} {k : Fin 3}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (hp₁ : p₁.1 ∈ τ.edgeSet (τ.side f k))
    (hp₂ : p₂.1 ∈ τ.edgeSet (τ.side f k)) : ¬ IsCornerTrace w hτ f K a := by
  have hside : Function.Injective (τ.side f) := fun k l e =>
    congrArg Prod.snd (hτ.2.1 (a₁ := (f, k)) (a₂ := (f, l)) e)
  intro h
  cases h with
  | empty => exact hK.left_mem
  | @union _ k' _ _ q₁ q₂ δ₁ δ₂ i _ hk hq₁ hq₂ _ hT =>
    have key {q : D × ℝ} {δ : ℤˣ} {j : Fin 3} (hq : q ∈ k'.1.2 δ)
        (hj : q.1 ∈ τ.edgeSet (τ.side f j)) : j = k := by
      have h₁ : q ∈ K.1.2 δ := by
        rw [hT]
        exact .inr hq
      obtain ⟨-, ⟨e, -⟩ | ⟨e, -⟩⟩ := (hK.mem_ends_iff δ q).1 h₁
      · exact index_eq_of_mem_edgeSet hside (e ▸ hj) hp₁
      · exact index_eq_of_mem_edgeSet hside (e ▸ hj) hp₂
    have h₁ := key hk.left_mem_ends hq₁
    rw [← key hk.right_mem_ends hq₂] at h₁
    exact absurd h₁ ((by decide : ∀ k : Fin 3, k + 1 ≠ k) i)

end Triangle

/-- The triangle, triangulated by itself. -/
theorem isIdealTriangle_triangle :
    IsIdealTriangle (IdealRealization.orientation (side := triangleSide)) triangle :=
  ⟨Nat.card_unique, fun _ _ h => Prod.ext rfl h, triangle_isSmooth⟩

/-- **The order matters**: two arcs around one corner have the product of their traces as trace,
with the trace of the lower arc first. The other product is different. -/
theorem exists_isCornerTrace_mul :
    ∃ (K K' : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (a b : ChekhovFock ℚ (Units.mk0 2 two_ne_zero) triangle.side),
      IsCornerTrace _ isIdealTriangle_triangle () K a ∧
      IsCornerTrace _ isIdealTriangle_triangle () K' b ∧
      IsCornerTrace _ isIdealTriangle_triangle () (StatedTangle.stack K' K) (a * b) ∧
      ¬ IsCornerTrace _ isIdealTriangle_triangle () (StatedTangle.stack K' K) (b * a) := by
  obtain ⟨K, p₁, p₂, hK, hp₁, hp₂⟩ := exists_cornerArc 0 1 1
  obtain ⟨K', q₁, q₂, hK', hq₁, hq₂⟩ := exists_cornerArc 0 1 (-1)
  have h := isCornerTrace_arc (w := Units.mk0 (2 : ℚ) two_ne_zero)
    (hτ := isIdealTriangle_triangle) (f := ()) hK hp₁ hp₂
  have h' := isCornerTrace_arc (w := Units.mk0 (2 : ℚ) two_ne_zero)
    (hτ := isIdealTriangle_triangle) (f := ()) hK' hq₁ hq₂
  refine ⟨K, K', _, _, h, h', isCornerTrace_stack h h', fun h₁ => ?_⟩
  have h₂ := unique_of_isCornerTrace h₁ (isCornerTrace_stack h h')
  have hside : Function.Injective (triangle.side ()) := fun _ _ h => h
  rw [IsQuantumTrace.cornerValue, IsQuantumTrace.cornerValue, if_neg (by decide),
    if_neg (by decide), ChekhovFock.monomial_corner_mul_monomial_corner _ _ _ hside,
    ChekhovFock.monomial_corner_mul_monomial_corner _ _ _ hside, add_comm (((1 : ℤˣ) : ℤ)),
    add_comm ((((-1 : ℤˣ)) : ℤ))] at h₂
  have h₃ := smul_left_injective ℚ (ChekhovFock.monomial_ne_zero _ _ _) h₂
  norm_num at h₃

end Published2.QuantumTraceGoodPositionTests
