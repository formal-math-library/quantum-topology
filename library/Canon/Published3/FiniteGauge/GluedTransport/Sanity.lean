import Canon.Lemmas.Bordism.GluingTransport
import Canon.Lemmas.FiniteGauge.PullbackPoints
import Canon.Published3.FiniteGauge.GluedTransport

/-!
# Tests for glued path transports

* In a gluing of two bordisms, two path transports are glued to exactly one path transport if they
  agree on the seam, and to none otherwise.
* A path that runs through both pieces has the product of the two group elements.
* The transport of a principal bundle is glued from those of its restrictions to the pieces.
* The trivial transport of the line is not glued to another one.
-/

namespace Published3.GluedTransportSanity

open FiniteGauge

universe u v

section Spaces

variable {W₁ W₂ X : Type u} [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace X]
  {G : Type v} [Group G] {j₁ : C(W₁, X)} {j₂ : C(W₂, X)}

/-- A glued path transport has the given restrictions to the pieces. -/
theorem isGluedTransport_iff_comap {ρ₁ : PathTransport W₁ G} {ρ₂ : PathTransport W₂ G}
    {ρ : PathTransport X G} :
    IsGluedTransport j₁ j₂ ρ₁ ρ₂ ρ ↔ ρ.comap j₁ = ρ₁ ∧ ρ.comap j₂ = ρ₂ :=
  ⟨fun h => ⟨PathTransport.ext' fun γ => h.1 _ _ γ, PathTransport.ext' fun γ => h.2 _ _ γ⟩, by
    rintro ⟨rfl, rfl⟩
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

/-- A path that runs through both pieces has the product of the two group elements. -/
theorem toFun_trans {ρ₁ : PathTransport W₁ G} {ρ₂ : PathTransport W₂ G} {ρ : PathTransport X G}
    (h : IsGluedTransport j₁ j₂ ρ₁ ρ₂ ρ) {x y : W₁} {y' z : W₂} (γ : Path x y) (γ' : Path y' z)
    (hy : j₁ y = j₂ y') :
    ρ.toFun ((γ.map j₁.continuous).trans ((γ'.map j₂.continuous).cast hy rfl)) =
      ρ₁.toFun γ * ρ₂.toFun γ' := by
  rw [ρ.map_trans, h.1]
  have key : ∀ (a : X) (ha : a = j₂ y'),
      ρ.toFun ((γ'.map j₂.continuous).cast ha rfl) = ρ₂.toFun γ' := by
    rintro a rfl
    exact h.2 _ _ γ'
  rw [key]

/-- **The path transport of a principal bundle is glued** from those of its restrictions. -/
theorem isGluedTransport_pullback (P : PrincipalBundleB G X) (S : ∀ x, P.proj ⁻¹' {x}) :
    IsGluedTransport j₁ j₂ ((P.pullback j₁).toPathTransport (P.pullbackPoints j₁ S))
      ((P.pullback j₂).toPathTransport (P.pullbackPoints j₂ S)) (P.toPathTransport S) :=
  isGluedTransport_iff_comap.2 ⟨(PrincipalBundleB.toPathTransport_pullbackPoints P j₁ S).symm,
    (PrincipalBundleB.toPathTransport_pullbackPoints P j₂ S).symm⟩

/-- The trivial path transport of the line is not glued with that of another function. -/
theorem not_isGluedTransport (ρ : PathTransport ℝ (Multiplicative ℝ)) :
    ¬ IsGluedTransport (.id ℝ) (.id ℝ) ⟨fun _ => 1, fun _ _ => (mul_one 1).symm, fun _ => rfl⟩
      ⟨fun {x y} _ => .ofAdd (y - x), fun _ _ => by rw [← ofAdd_add]; simp, fun _ => rfl⟩ ρ := by
  intro h
  obtain ⟨γ⟩ := (PathConnectedSpace.joined (0 : ℝ) 1)
  have h1 := (h.1 0 1 γ).symm.trans (h.2 0 1 γ)
  exact absurd (congrArg Multiplicative.toAdd h1) (by simp)

end Spaces

section Bordisms

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m} {W₁ : BordismB M N}
  {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {G : Type v} [Group G]

/-- **In a gluing of two bordisms, two path transports are glued to exactly one path transport**
if they agree on the seam, and otherwise to none. -/
theorem existsUnique_isGluedTransport (h : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    (ρ₁ : PathTransport W₁.carrier G) (ρ₂ : PathTransport W₂.carrier G) :
    (ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd → ∃! ρ, IsGluedTransport h.left h.right ρ₁ ρ₂ ρ) ∧
      (ρ₁.comap W₁.outEnd ≠ ρ₂.comap W₂.inEnd →
        ∀ ρ, ¬ IsGluedTransport h.left h.right ρ₁ ρ₂ ρ) := by
  simp only [isGluedTransport_iff_comap]
  refine ⟨h.existsUnique_pathTransport ρ₁ ρ₂, fun hne ρ hρ => hne ?_⟩
  have hs : h.left.comp W₁.outEnd = h.right.comp W₂.inEnd := ContinuousMap.ext h.seam
  rw [← hρ.1, ← hρ.2, ← PathTransport.comap_comp, hs, PathTransport.comap_comp]

end Bordisms

end Published3.GluedTransportSanity
