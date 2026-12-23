/-
Tests for handlebodies.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.GroupTheory.CommutingCoprod
import Canon.Lemmas.Manifold3.HandlebodyCrossing
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Surface.DiscType
import Canon.Published2.Handlebody.Basic

/-!
# Tests for `Published2.Handlebody.IsHandlebody`

The closed ball, the solid torus and the pieces of a Heegaard splitting are handlebodies; the
boundary surface and the fundamental group tell the genus; a point, three-space, a thickened torus
and the three-sphere are not handlebodies.
-/

namespace Published2.Handlebody.BasicTests

open Set Metric Manifold3

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g g' : ℕ}

/-- The closed unit ball of three-space is a handlebody of genus zero. -/
theorem isHandlebody_closedBall :
    IsHandlebody 0 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e, -⟩ := exists_homeomorph_handlebody_zero
  exact ⟨e.symm⟩

/-- The solid torus, a disc times a circle, is a handlebody of genus one. -/
theorem isHandlebody_solidTorus : IsHandlebody 1 (closedBall (0 : ℂ) 1 × Circle) := by
  obtain ⟨e, -⟩ := exists_homeomorph_handlebody_one
  exact ⟨e.symm⟩

/-- The smooth model of a handlebody of genus `g`, a compact domain of `ℝ³` with smooth boundary, is
a handlebody of genus `g`. -/
theorem isHandlebody_smoothHandlebody (g : ℕ) : IsHandlebody g (smoothHandlebody g) := by
  obtain ⟨e, -⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  exact ⟨e⟩

/-- The two pieces of a Heegaard splitting of genus `g` are handlebodies of genus `g`. -/
theorem isHandlebody_of_isHeegaardSplitting [T2Space X] {H₁ H₂ : Set X}
    (h : IsHeegaardSplitting g H₁ H₂) : IsHandlebody g H₁ ∧ IsHandlebody g H₂ := by
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, -⟩ := h.exists_homeomorph_snd
  exact ⟨⟨e₁⟩, ⟨e₂⟩⟩

/-- A space homeomorphic to a handlebody is a handlebody of the same genus. -/
theorem isHandlebody_congr (e : X ≃ₜ Y) : IsHandlebody g X ↔ IsHandlebody g Y :=
  ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The boundary of a handlebody of genus `g` is a closed surface of genus `g`. -/
theorem isOfType_boundary (h : IsHandlebody g X) :
    Surface.IsOfType (TopManifold.boundary 3 X) g 0 0 := by
  obtain ⟨e⟩ := h
  have key := mem_boundary_iff_of_homeomorph_handlebody e
  refine (isOfType_frontier_handlebody g).of_homeomorph
    { toFun := fun y => ⟨e.symm ⟨y, (isClosed_handlebody g).frontier_subset y.2⟩,
        (key _).2 (by simp)⟩
      invFun := fun x => ⟨e x, (key x).1 x.2⟩
      left_inv := fun y => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The fundamental group of a handlebody of genus `g` is free on `g` generators. -/
theorem nonempty_fundamentalGroup_mulEquiv (h : IsHandlebody g X) (x : X) :
    Nonempty (FundamentalGroup X x ≃* FreeGroup (Fin g)) := by
  obtain ⟨e⟩ := h
  obtain ⟨ψ, -⟩ := exists_isHandleCrossing g
  have : PathConnectedSpace (handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
  exact ⟨((FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _)).trans ψ⟩

/-- A space is a handlebody of at most one genus. -/
theorem genus_unique (h : IsHandlebody g X) (h' : IsHandlebody g' X) : g = g' := by
  obtain ⟨x⟩ : Nonempty X := h.map fun e => e.symm ⟨_, base_mem_handlebody g⟩
  obtain ⟨a⟩ := nonempty_fundamentalGroup_mulEquiv h x
  obtain ⟨b⟩ := nonempty_fundamentalGroup_mulEquiv h' x
  simpa using Fintype.card_congr (Equiv.ofFreeGroupEquiv (a.symm.trans b))

/-- Three-space is not a handlebody, since it is not compact. -/
theorem not_isHandlebody_space (g : ℕ) : ¬ IsHandlebody g (EuclideanSpace ℝ (Fin 3)) := by
  rintro ⟨e⟩
  have h1 : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  have h2 : CompactSpace (EuclideanSpace ℝ (Fin 3)) := e.symm.compactSpace
  exact not_compactSpace_iff.2 inferInstance h2

/-- A point is contractible but no handlebody. -/
theorem not_isHandlebody_point (g : ℕ) : ¬ IsHandlebody g Unit := by
  rintro ⟨e⟩
  have h : (⟨_, base_mem_handlebody g⟩ : handlebody g) =
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (1 : ℝ)), (base_mem_handlebody g).1, by simp⟩ :=
    e.symm.injective rfl
  simpa using congrArg (fun q : handlebody g => (q : ℂ × ℝ).2) h

/-- A thickened torus is no handlebody: its fundamental group is not free. -/
theorem not_isHandlebody_thickenedTorus (g : ℕ) :
    ¬ IsHandlebody g ((Circle × Circle) × unitInterval) := by
  intro h
  obtain ⟨f⟩ := nonempty_fundamentalGroup_mulEquiv h ((1, 1), 0)
  let e : FreeGroup (Fin g) ≃* (Multiplicative ℤ × Multiplicative ℤ) ×
      FundamentalGroup unitInterval 0 :=
    f.symm.trans ((FundamentalGroup.prodMulEquiv (1, 1) 0).trans
      ((FundamentalGroup.torusEquiv 1 1).prodCongr (MulEquiv.refl _)))
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : Subsingleton (FundamentalGroup unitInterval 0) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient _ _))
  have hcomm : ∀ a b : FreeGroup (Fin g), a * b = b * a := fun a b =>
    e.injective (by
      rw [map_mul, map_mul]
      exact Prod.ext (mul_comm _ _) (Subsingleton.elim _ _))
  have h1 : IsCyclic (FreeGroup (Fin g)) := IsFreeGroup.isCyclic_of_comm hcomm
  exact not_isCyclic_prod_of_infinite_nontrivial (Multiplicative ℤ) (Multiplicative ℤ)
    (isCyclic_of_surjective ((MonoidHom.fst _ _).comp e.toMonoidHom)
      (Prod.fst_surjective.comp e.surjective))

/-- The three-sphere is no handlebody: it has no boundary. -/
theorem not_isHandlebody_sphere (g : ℕ) :
    ¬ IsHandlebody g (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rintro ⟨e⟩
  obtain ⟨y, hy⟩ := frontier_handlebody_nonempty g
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  refine TopManifold.notMem_boundary_of_mem_source (chartAt (EuclideanSpace ℝ (Fin 3))
    (e.symm ⟨y, (isClosed_handlebody g).frontier_subset hy⟩)) (mem_chart_source _ _)
    ((mem_boundary_iff_of_homeomorph_handlebody e _).2 ?_)
  simpa using hy

end Published2.Handlebody.BasicTests
