import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Renumber

/-!
# Tangles admissible at levels, and their steps

A stated tangle is admissible at a vector of levels of given bands when its strands are admissible
at each of the lines. An admissible step is a step of isotopy, all whose members are admissible at
the same levels.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*}

/-- The strands are admissible at the level `r e` of the band `b e` for every `e`. -/
def IsAdmissible (b : ι → LevelBand F) (r : ι → ℝ) {n m : ℕ} (γ : Strands F n m) : Prop :=
  ∀ e, IsAdmissibleAt (b e) (r e) γ

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Strands that agree at all times are renumberings of each other, with nothing renumbered. -/
lemma IsRenumbering.of_eqOn {n m : ℕ} {γ δ : Strands F n m}
    (h : ∀ c, ∀ s ∈ times c, δ c s = γ c s) :
    IsRenumbering (Equiv.refl _) (Equiv.refl _) (fun _ => false) γ δ := fun c s hs => by
  rcases c with i | i <;> simpa [turnTime] using h _ s hs

namespace StatedTangle

/-- A stated tangle from strands, with its signs. -/
def ofStrands {n m : ℕ} (γ : Strands F n m) (hT : IsTangle γ) (σ : Fin m × Bool → ℤˣ) :
    StatedTangle F :=
  ⟨⟨n, m, fun i => γ (.inl i), fun i => γ (.inr i), hT⟩, σ⟩

/-- The strands of a tangle made of strands are these. -/
lemma strands_ofStrands {n m : ℕ} (γ : Strands F n m) (hT : IsTangle γ) (σ : Fin m × Bool → ℤˣ) :
    (ofStrands γ hT σ).strands = γ := by
  funext c
  cases c <;> rfl

/-- A step of isotopy of stated tangles as one family of strands: all members are tangles admissible
at the levels `r`, and the signs travel with the ends. -/
def IsAdmissibleStep (b : ι → LevelBand F) (r : ι → ℝ) (α β : StatedTangle F) : Prop :=
  ∃ (a : Fin α.numLoops ≃ Fin β.numLoops) (a' : Fin α.numArcs ≃ Fin β.numArcs)
    (t : Fin α.numLoops ⊕ Fin α.numArcs → Bool)
    (G : Fin α.numLoops ⊕ Fin α.numArcs → ℝ × ℝ → FramedPoint F),
    (∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (G c) (univ ×ˢ times c)) ∧
    (∀ x, IsTangle fun c u => G c (x, u)) ∧
    (∀ x, IsAdmissible b r fun c u => G c (x, u)) ∧
    (∀ c, ∀ s ∈ times c, G c (0, s) = α.strands c s) ∧
    IsRenumbering a a' t (fun c u => G c (1, u)) β.strands ∧
    ∀ i e, β.state (a' i, xor (t (.inr i)) e) = α.state (i, e)

/-- A renumbering of an admissible tangle is an admissible step. -/
theorem isAdmissibleStep_of_isRenumbering {b : ι → LevelBand F} {r : ι → ℝ} {α β : StatedTangle F}
    {a : Fin α.numLoops ≃ Fin β.numLoops} {a' : Fin α.numArcs ≃ Fin β.numArcs}
    {t : Fin α.numLoops ⊕ Fin α.numArcs → Bool} (h : IsRenumbering a a' t α.strands β.strands)
    (hσ : ∀ i e, β.state (a' i, xor (t (.inr i)) e) = α.state (i, e))
    (hα : IsAdmissible b r α.strands) : IsAdmissibleStep b r α β :=
  ⟨a, a', t, fun c q => α.strands c q.2, α.isTangle_strands.contMDiffOn_family,
    fun _ => α.isTangle_strands, fun _ => hα, fun _ _ _ => rfl, h, hσ⟩

/-- Tangles made of strands that agree at all times differ by an admissible step. -/
theorem isAdmissibleStep_ofStrands {b : ι → LevelBand F} {r : ι → ℝ} {n m : ℕ} {γ δ : Strands F n m}
    (hT : IsTangle γ) (hT' : IsTangle δ) {σ : Fin m × Bool → ℤˣ}
    (h : ∀ c, ∀ s ∈ times c, δ c s = γ c s) (hγ : IsAdmissible b r γ) :
    IsAdmissibleStep b r (ofStrands γ hT σ) (ofStrands δ hT' σ) :=
  isAdmissibleStep_of_isRenumbering (a := Equiv.refl (Fin n)) (a' := Equiv.refl (Fin m))
    (t := fun _ => false)
    (by rw [strands_ofStrands γ hT σ, strands_ofStrands δ hT' σ]; exact IsRenumbering.of_eqOn h)
    (fun i e => congrArg (fun b => σ (i, b)) (Bool.false_xor e))
    (by rw [strands_ofStrands γ hT σ]; exact hγ)

/-- An admissible step is a step of isotopy. -/
theorem IsAdmissibleStep.isotopyStep {b : ι → LevelBand F} {r : ι → ℝ} {α β : StatedTangle F}
    (h : IsAdmissibleStep b r α β) : IsotopyStep α β := by
  obtain ⟨a, a', t, G, hG, hT, -, h₀, h₁, hs⟩ := h
  refine ⟨a', fun i => t (.inr i), ⟨a, fun i => t (.inl i), fun i => G (.inl i),
    fun i => G (.inr i), fun i => ?_, fun i => hG (.inr i), fun x => hT x,
    fun i s => h₀ (.inl i) s trivial, fun i s hs => h₀ (.inr i) s hs, fun i s => ?_,
    fun i s hs => ?_⟩, hs⟩
  · exact contMDiffOn_univ.1 ((hG (.inl i)).mono (by simp [times]))
  · have := h₁ (.inl i) s trivial
    simpa [turnTime, turnSum, Tangle.strands] using this.symm
  · have := h₁ (.inr i) s hs
    simpa [turnTime, turnSum, Tangle.strands] using this.symm

/-- A step of isotopy as one family of strands. -/
theorem IsotopyStep.exists_family {α β : StatedTangle F} (h : IsotopyStep α β) :
    ∃ (a : Fin α.numLoops ≃ Fin β.numLoops) (a' : Fin α.numArcs ≃ Fin β.numArcs)
      (t : Fin α.numLoops ⊕ Fin α.numArcs → Bool)
      (G : Fin α.numLoops ⊕ Fin α.numArcs → ℝ × ℝ → FramedPoint F),
      (∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (G c) (univ ×ˢ times c)) ∧
      (∀ x, IsTangle fun c u => G c (x, u)) ∧
      (∀ c, ∀ s ∈ times c, G c (0, s) = α.strands c s) ∧
      IsRenumbering a a' t (fun c u => G c (1, u)) β.strands ∧
      ∀ i e, β.state (a' i, xor (t (.inr i)) e) = α.state (i, e) := by
  obtain ⟨a', t, ⟨a, t', Φ, Ψ, hΦ, hΨ, hT, h₀, h₀', h₁, h₁'⟩, hs⟩ := h
  refine ⟨a, a', Sum.elim t' t, Sum.elim Φ Ψ, ?_, fun x => hT x, ?_, ?_, hs⟩
  · rintro (i | i)
    exacts [(hΦ i).contMDiffOn, hΨ i]
  · rintro (i | i) s hs
    exacts [h₀ i s, h₀' i s hs]
  · rintro (i | i) s hs
    · simpa [turnTime, turnSum, Tangle.strands] using (h₁ i s).symm
    · exact (h₁' i s hs).symm

end StatedTangle

end Canon.Skein
