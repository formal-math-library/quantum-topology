import Canon.Topology.ThreeManifold.Lagrangian.Surface.Widening.Agreement

universe u

/-- Wall's index is the signature of Walker's form on the quotient, under the source's own
hypotheses. Let `V` be a finite-dimensional real space, `ω` an alternating bilinear form on `V`,
and `A`, `B`, `C` subspaces, each isotropic for `ω`. Let `ψ` be a bilinear form on
`U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))` with `ψ([a], [a′]) = ω(a, b′)` whenever `b′ ∈ B` and
`a′ + b′ ∈ C` (that is, `a′ + b′ + c′ = 0` with `c′ ∈ C`). Then `ω.wallIndex A B C` equals
`sigPos ψ - sigNeg ψ`. Such a `ψ` exists by `LinearMap.BilinForm.exists_tripleForm`. The
alternating hypothesis is carried because the source asks it; the equality holds without it.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem LinearMap.BilinForm.wallIndex_eq_sigPos_sub_sigNeg_of_isAlt {V : Type u}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V}
    (_hω : ω.IsAlt) {A B C : Submodule ℝ V} (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0)
    (ψ : LinearMap.BilinForm ℝ
        (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype))
    (hψ : ∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' : V), b' ∈ B → (a' : V) + b' ∈ C →
        ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω a b') :
    ω.wallIndex A B C = (sigPos (LinearMap.BilinMap.toQuadraticMap ψ) : ℤ) -
      sigNeg (LinearMap.BilinMap.toQuadraticMap ψ) :=
  (LinearMap.BilinForm.wallIndex_eq_signature_tripleForm hA hB hC).2 ψ hψ

/-- The hypotheses of Wall's index as a signature on the quotient are met, and the value is not
zero. On `ℝ²` with the standard symplectic form `ω(x, y) = x₀ y₁ - x₁ y₀` (alternating), the
lines `A = ⟨e₀⟩`, `B = ⟨e₁⟩`, `C = ⟨e₀ + e₁⟩` are each isotropic, Walker's form `ψ` on
`U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))` exists, and for every such `ψ` both
`sigPos ψ - sigNeg ψ` and `ω.wallIndex A B C` equal `1`.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered (p. 127).
Catalogue: qt-def-wall-s-triple-index. -/
theorem LinearMap.BilinForm.wallIndex_tripleForm_stdSymplectic_lines :
    let ω : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
      (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1) -
        (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0)
    let A : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ Pi.single 0 1
    let B : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ Pi.single 1 1
    let C : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ (Pi.single 0 1 + Pi.single 1 1)
    ω.IsAlt ∧ (∀ x ∈ A, ∀ y ∈ A, ω x y = 0) ∧ (∀ x ∈ B, ∀ y ∈ B, ω x y = 0) ∧
      (∀ x ∈ C, ∀ y ∈ C, ω x y = 0) ∧
      (∃ ψ : LinearMap.BilinForm ℝ
          (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype),
        ∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' : Fin 2 → ℝ), b' ∈ B → (a' : Fin 2 → ℝ) + b' ∈ C →
          ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω a b') ∧
      ω.wallIndex A B C = 1 ∧
      ∀ ψ : LinearMap.BilinForm ℝ
          (↥(A ⊓ (B ⊔ C)) ⧸ (A ⊓ B ⊔ A ⊓ C).comap (A ⊓ (B ⊔ C)).subtype),
        (∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' : Fin 2 → ℝ), b' ∈ B → (a' : Fin 2 → ℝ) + b' ∈ C →
          ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω a b') →
        (sigPos (LinearMap.BilinMap.toQuadraticMap ψ) : ℤ) -
          sigNeg (LinearMap.BilinMap.toQuadraticMap ψ) = 1 := by
  intro ω A B C
  have hω : ∀ x y : Fin 2 → ℝ, ω x y = x 0 * y 1 - x 1 * y 0 := fun _ _ => rfl
  have halt : ω.IsAlt := fun x => by
    show ω x x = 0
    rw [hω]; ring
  have iso : ∀ v : Fin 2 → ℝ, ∀ x ∈ ℝ ∙ v, ∀ y ∈ ℝ ∙ v, ω x y = 0 := by
    intro v x hx y hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [hω]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hval : ω.wallIndex A B C = 1 := by
    have sigPos_zero : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M),
        (∀ x, Q x ≤ 0) → sigPos Q = 0 := by
      intro M _ _ Q hQ
      classical
      unfold sigPos
      refine Nat.eq_zero_of_le_zero (Finset.max'_le _ _ _ fun r hr => ?_)
      obtain ⟨-, W, rfl, hpos⟩ := Finset.mem_filter.1 hr
      have : Subsingleton W := ⟨fun a b => by
        by_contra hab
        have h := hpos (a - b) (sub_ne_zero.2 hab)
        exact not_lt.2 (hQ ((a - b : W) : M)) h⟩
      exact Module.finrank_zero_of_subsingleton.le
    unfold LinearMap.BilinForm.wallIndex
    dsimp only
    rw [sigNeg]
    set P : Submodule ℝ (A × B) := C.comap (A.subtype.coprod B.subtype)
    set Q := LinearMap.BilinMap.toQuadraticMap (ω.compl₁₂
      (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
      (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype))
    have hA : Pi.single 0 1 ∈ A := Submodule.mem_span_singleton_self _
    have hB : Pi.single 1 1 ∈ B := Submodule.mem_span_singleton_self _
    let p₀ : P := ⟨(⟨_, hA⟩, ⟨_, hB⟩), Submodule.mem_span_singleton_self _⟩
    have key : ∀ p : P, ∃ s : ℝ, p = s • p₀ := by
      rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
      obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1
        (show s • Pi.single 0 1 + t • Pi.single 1 1 ∈ C from hab)
      have h0 := congrFun hw 0
      have h1 := congrFun hw 1
      simp at h0 h1
      refine ⟨s, ?_⟩
      ext i <;> fin_cases i <;> simp [p₀, ← h0, h1]
    have hQ : ∀ s : ℝ, Q (s • p₀) = s * s := fun s => by
      simp [Q, p₀, hω, LinearMap.BilinMap.toQuadraticMap_apply]
    have hp₀ : p₀ ≠ 0 := fun h => by
      have := congrArg (fun p : P => ((p : A × B).1 : Fin 2 → ℝ) 0) h
      simp [p₀] at this
    have : Module.Free ℝ P := Module.Free.of_divisionRing ℝ P
    have hrank : Module.finrank ℝ P = 1 :=
      finrank_eq_one_iff'.2 ⟨p₀, hp₀, fun w => let ⟨s, hs⟩ := key w; ⟨s, hs.symm⟩⟩
    have hpos : sigPos (R := ℝ) (M := P) Q = 1 := by
      have h1 := sigPos_le_finrank (R := ℝ) (M := P) Q
      refine le_antisymm (h1.trans hrank.le) ?_
      have : (Q.restrict (⊤ : Submodule ℝ P)).PosDef := by
        intro x hx
        obtain ⟨p, hp⟩ := x
        obtain ⟨s, rfl⟩ := key p
        have hs : s ≠ 0 := by rintro rfl; exact hx (by simp)
        show 0 < Q (s • p₀)
        rw [hQ]; exact mul_self_pos.2 hs
      simpa [finrank_top, hrank] using le_sigPos_of_posDef (R := ℝ) (M := P) Q this
    rw [hpos, sigPos_zero _ fun p => ?_]
    · rfl
    obtain ⟨s, rfl⟩ := key p
    show -(Q (s • p₀)) ≤ 0
    rw [hQ]; linarith [mul_self_nonneg s]
  refine ⟨halt, iso _, iso _, iso _,
    LinearMap.BilinForm.exists_tripleForm (iso _) (iso _) (iso _), hval, fun ψ hψ => ?_⟩
  rw [← LinearMap.BilinForm.wallIndex_eq_sigPos_sub_sigNeg_of_isAlt halt (iso _) (iso _) (iso _)
    ψ hψ]
  exact hval
