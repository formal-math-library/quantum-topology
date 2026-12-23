import Canon.Skein.Diagram.Taut

namespace CurveDiagram

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}

namespace WeakSegment

/-- On a loop component, shifting the parameter by an integer does not move the point of `S`.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (weak segment).
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem curve_inr_add_intCast (D : CurveDiagram I S P) (j : Fin D.nL) (n : ℤ) (x : ℝ) :
    D.curve (.inr j) (x + n) = D.curve (.inr j) x := by
  have h := (D.periodic j).int_mul n x
  rw [mul_one] at h
  exact h

/-- A parameter lies in a translated interval exactly when its translate back lies in the
interval.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (weak segment).
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem add_mem_uIcc_add_iff (x s t c : ℝ) : x + c ∈ uIcc (s + c) (t + c) ↔ x ∈ uIcc s t := by
  simp only [mem_uIcc, add_le_add_iff_right]

/-- On a loop, the component of `σ` at a translated parameter is the component at the parameter.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (weak segment).
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem curve_add_intCast_of_loop (σ σ' : D.WeakSegment) {j : Fin D.nL} (hj : σ.comp = .inr j)
    (hc : σ'.comp = σ.comp) (n : ℤ) (x : ℝ) : D.curve σ'.comp (x + n) = D.curve σ.comp x := by
  rw [hc, hj]
  exact curve_inr_add_intCast D j n x

/-- An integer translate of a weak segment is a segment exactly when the weak segment is.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (weak segment).
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem isSegment_iff_of_translate (σ σ' : D.WeakSegment) (n : ℤ) (hc : σ'.comp = σ.comp)
    (hs : σ'.src = σ.src + n) (ht : σ'.tgt = σ.tgt + n) : σ'.IsSegment ↔ σ.IsSegment := by
  unfold IsSegment
  rw [hc, hs, ht, add_sub_add_right_eq_sub]

/-- Translating the first of two weak segments on a loop by an integer does not change whether
they are disjoint.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (weak segment).
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem isDisjoint_left_iff_of_translate (σ σ' τ : D.WeakSegment) {j : Fin D.nL}
    (hj : σ.comp = .inr j) (n : ℤ) (hc : σ'.comp = σ.comp) (hs : σ'.src = σ.src + n)
    (ht : σ'.tgt = σ.tgt + n) : σ'.IsDisjoint τ ↔ σ.IsDisjoint τ := by
  unfold IsDisjoint
  rw [hc, hs, ht]
  refine or_congr_right ⟨fun h s hs' t ht' m _ ↦ ?_, fun h s hs' t ht' m _ ↦ ?_⟩
  · have := h (s + n) ((add_mem_uIcc_add_iff s _ _ _).2 hs') t ht' (m + n)
      (fun hl ↦ by rw [hj] at hl; exact absurd hl Bool.false_ne_true)
    intro hst
    apply this
    rw [hst]
    push_cast
    ring
  · have hs'' : s - n ∈ uIcc σ.src σ.tgt := by
      rw [← add_mem_uIcc_add_iff (s - n) _ _ (n : ℝ), sub_add_cancel]
      exact hs'
    have := h (s - n) hs'' t ht' (m - n)
      (fun hl ↦ by rw [hj] at hl; exact absurd hl Bool.false_ne_true)
    intro hst
    apply this
    rw [hst]
    push_cast
    ring

/-- Translating the second of two weak segments on a loop by an integer does not change whether
they are disjoint.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (weak segment).
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem isDisjoint_right_iff_of_translate (σ τ τ' : D.WeakSegment) {j : Fin D.nL}
    (hj : τ.comp = .inr j) (n : ℤ) (hc : τ'.comp = τ.comp) (hs : τ'.src = τ.src + n)
    (ht : τ'.tgt = τ.tgt + n) : σ.IsDisjoint τ' ↔ σ.IsDisjoint τ := by
  unfold IsDisjoint
  rw [hc, hs, ht]
  by_cases hcomp : σ.comp = τ.comp
  · have hl : σ.comp.isLeft = false := by rw [hcomp, hj]; rfl
    refine or_congr_right ⟨fun h s hs' t ht' m _ ↦ ?_, fun h s hs' t ht' m _ ↦ ?_⟩
    · have := h s hs' (t + n) ((add_mem_uIcc_add_iff t _ _ _).2 ht') (m - n)
        (fun h' ↦ absurd h' (by rw [hl]; exact Bool.false_ne_true))
      intro hst
      apply this
      rw [hst]
      push_cast
      ring
    · have ht'' : t - n ∈ uIcc τ.src τ.tgt := by
        rw [← add_mem_uIcc_add_iff (t - n) _ _ (n : ℝ), sub_add_cancel]
        exact ht'
      have := h s hs' (t - n) ht'' (m + n)
        (fun h' ↦ absurd h' (by rw [hl]; exact Bool.false_ne_true))
      intro hst
      apply this
      rw [hst]
      push_cast
      ring
  · exact ⟨fun _ ↦ Or.inl hcomp, fun _ ↦ Or.inl hcomp⟩

/-- Shifting the parameter by `n` does not move the point of `S`, where `n = 0` on an arc.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (weak segment).
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem curve_add_of_translate (σ σ' : D.WeakSegment) (n : ℤ) (hn : σ.comp.isLeft → n = 0)
    (hc : σ'.comp = σ.comp) (x : ℝ) : D.curve σ'.comp (x + n) = D.curve σ.comp x := by
  rcases hcl : σ.comp with i | j
  · have h0 : n = 0 := hn (by rw [hcl]; rfl)
    rw [hc, hcl, h0, Int.cast_zero, add_zero]
  · rw [hc, hcl]
    exact curve_inr_add_intCast D j n x

/-- Translating the first of two weak segments by `n`, where `n = 0` on an arc, does not change
whether they are disjoint.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (weak segment).
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem isDisjoint_left_iff_of_translate' (σ σ' τ : D.WeakSegment) (n : ℤ)
    (hn : σ.comp.isLeft → n = 0) (hc : σ'.comp = σ.comp) (hs : σ'.src = σ.src + n)
    (ht : σ'.tgt = σ.tgt + n) : σ'.IsDisjoint τ ↔ σ.IsDisjoint τ := by
  rcases hcl : σ.comp with i | j
  · have h0 : n = 0 := hn (by rw [hcl]; rfl)
    unfold IsDisjoint
    rw [hc, hs, ht, h0, Int.cast_zero, add_zero, add_zero]
  · exact isDisjoint_left_iff_of_translate σ σ' τ hcl n hc hs ht

/-- Translating the second of two weak segments by `n`, where `n = 0` on an arc, does not change
whether they are disjoint.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (weak segment).
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem isDisjoint_right_iff_of_translate' (σ τ τ' : D.WeakSegment) (n : ℤ)
    (hn : τ.comp.isLeft → n = 0) (hc : τ'.comp = τ.comp) (hs : τ'.src = τ.src + n)
    (ht : τ'.tgt = τ.tgt + n) : σ.IsDisjoint τ' ↔ σ.IsDisjoint τ := by
  rcases hcl : τ.comp with i | j
  · have h0 : n = 0 := hn (by rw [hcl]; rfl)
    unfold IsDisjoint
    rw [hc, hs, ht, h0, Int.cast_zero, add_zero, add_zero]
  · exact isDisjoint_right_iff_of_translate σ τ τ' hcl n hc hs ht

end WeakSegment

namespace WeakChain

/-- A concatenation of paths depends only on the points and on the paths as maps.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7, Eq. 3.
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem pathConcat_apply_congr {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p p' : Fin (n + 1) → X) (F : (i : Fin n) → Path (p i.castSucc) (p i.succ))
    (F' : (i : Fin n) → Path (p' i.castSucc) (p' i.succ)) (hp : p' = p)
    (hF : ∀ i t, F' i t = F i t) (t : unitInterval) : Path.concat p' F' t = Path.concat p F t := by
  subst hp
  have h : F' = F := funext fun i ↦ Path.ext (funext (hF i))
  subst h
  rfl

/-- Two based loops are equal when their basepoints are and they agree as maps.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7, Eq. 3.
Catalogue: qt-def-weak-segment-of-a-diagram. -/
theorem sigmaPath_ext {X : Type*} [TopologicalSpace X] (γ δ : Σ x : X, Path x x)
    (h₁ : γ.1 = δ.1) (h₂ : ∀ t, γ.2 t = δ.2 t) : γ = δ := by
  obtain ⟨x, γ⟩ := γ
  obtain ⟨y, δ⟩ := δ
  change x = y at h₁
  subst h₁
  have h : γ = δ := Path.ext (funext h₂)
  subst h
  rfl

variable {k : ℕ}

end WeakChain

end CurveDiagram
