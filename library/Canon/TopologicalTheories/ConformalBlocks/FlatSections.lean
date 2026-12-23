/-
The covariantly constant sections of the vacua twisted by the power of the ghost vacua that the
Lagrangian subgroup fixes.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections.GhostVacua
import Canon.TopologicalTheories.ConformalBlocks.Frame
import Canon.TopologicalTheories.ConformalBlocks.Vacua

/-!
# Covariantly constant sections of the vacua

The connection of Tsuchiya, Ueno and Yamada on the vacua of central charge `c` becomes flat when
tensored with the power `c / 2` of the abelian vacua, those of the ghosts of central charge `-2`.
A Lagrangian subgroup `L` gives the abelian vacua a preferred frame `e`, the ghost vacuum which is
the wedge of the holomorphic forms with unit periods on `L`.  A family `Φ` of vacua stands for
`Φ ⊗ e ^ (c / 2)`, and its covariantly constant sections over the pointed curves of a marked surface
are the spaces of the modular functor of conformal field theory.

## Main definitions

* `FarTopology.ConformalBlocks.IsHorizontal`: covariant constancy along a path.
* `FarTopology.ConformalBlocks.flatSections`: the covariantly constant sections.
* `FarTopology.ConformalBlocks.IsPushforward`: the form which a diffeomorphism carries to another.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT LieAlgebra QuantumGroup FurtherNotions

namespace FarTopology.ConformalBlocks

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface}

/-- A family of forms, one on the state space of each pointed curve on the marked surface. -/
abbrev FormFamily (l : S.points → Weight N K) : Type :=
  ∀ m, PointedCurve S m → Module.Dual ℂ (StateSpace hN l m)

/-- **Covariant constancy along a path** of pointed curves, for the connection of Tsuchiya, Ueno
and Yamada on the vacua tensored with the power `c / 2` of the ghost vacua.  The family `Φ` stands
for `Φ ⊗ e ^ (c / 2)`, where `e` is the preferred frame of the ghost vacua for the Lagrangian
subgroup `L`.  A motion with expansions `ℓ` has the covariant derivatives `Φ' + Φ ∘ T[ℓ]`, with
Sugawara's operator `T[ℓ]`, and `e' + e ∘ T[ℓ] = θ e`, with that of the ghosts; the product is
constant when the first is `-(c / 2) θ Φ`.

See more: andersen-ueno-rt-from-cft p.3
See more: Andersen and Ueno, Geometric construction of modular functors from conformal field theory,
arXiv:math/0306235, Definition 11.4 (after Tsuchiya, Ueno and Yamada, 1989)
Convention: meant for smooth paths, vacuum-valued families and Lagrangian `L`, by default the surface's: there motions and preferred frames exist and all give one law, so none is chosen; where no motion exists it asks nothing; other paths are not meant; forms are differentiated at fixed tensors. -/
def IsHorizontal {m : ℕ} (c : ℝ → PointedCurve S m) (l : S.points → Weight N K)
    (Φ : ℝ → Module.Dual ℂ (StateSpace hN l m))
    (L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1) :=
      S.lagrangian) : Prop :=
  ∀ t V (ℓ : PointIndex S m → LaurentSeries ℂ), PointedCurve.IsMotion c t V ℓ →
    ∀ (e : ℝ → Module.Dual ℂ (Ghost.Fock (PointIndex S m))) (θ : ℂ),
      (∀ᶠ τ in 𝓝 t, Ghost.IsPreferredFrame (c τ) L (e τ)) → Ghost.IsConnectionForm e t ℓ θ →
        ∀ u, HasDerivAt (fun τ => Φ τ u)
          (Φ t (motionOperator hN l ℓ u) - centralCharge N K / 2 * θ * Φ t u) t

/-- **The covariantly constant sections** of the vacua of a labelled marked surface tensored with
the power `c / 2` of the abelian vacua, trivialised by the frame which the Lagrangian subgroup `L`
fixes: the families which give to each pointed curve a vacuum of it, are compatible with
propagation of vacua, and along every smooth path are covariantly constant for the product
connection.  For the subgroup of the surface they are the space which the modular functor of
conformal field theory assigns to it.

The value `Φ` at a curve stands for `Φ ⊗ e ^ (c / 2)`, where `e` is the preferred frame of the ghost
vacua, the wedge of the holomorphic forms with unit periods on `L`.  So passing from `L` to `L'`
multiplies `Φ` by `exp (c / 2 Λ)`, `Λ` the exponent of the change of frame, as a morphism does by
`frameFactor`.

See more: andersen-ueno-rt-from-cft p.3
See more: andersen-ueno-rt-from-cft p.22
Convention: a section over Teichmüller space is met as a family over the pointed curves which represent its points; the abelian factor is read in the frame of `L`, by default the surface's, and enters only through its connection form, as `(c / 12) ∑ Res (S_L ℓ)`; `L` is meant Lagrangian. -/
def flatSections (l : S.points → Weight N K)
    (L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1) :=
      S.lagrangian) : Submodule ℂ (FormFamily hN l) where
  carrier := {Φ | (∀ m c, Φ m c ∈ vacua hN c l) ∧
    (∀ (m m' : ℕ) (j : Fin m ↪ Fin m') (c : PointedCurve S m) (c' : PointedCurve S m'),
      IsExtension j c c' → IsPropagation hN j l (Φ m c) (Φ m' c')) ∧
    ∀ (m : ℕ) (c : ℝ → PointedCurve S m), PointedCurve.IsSmoothPath c →
      IsHorizontal hN c l (fun t => Φ m (c t)) L}
  zero_mem' := by
    refine ⟨fun m c => Submodule.zero_mem _, fun m m' j c c' _ u u' _ _ _ => rfl,
      fun m c _ t V ℓ _ e θ _ _ u => ?_⟩
    simpa using hasDerivAt_const t (0 : ℂ)
  add_mem' := by
    rintro Φ Ψ ⟨h₁, h₂, h₃⟩ ⟨k₁, k₂, k₃⟩
    refine ⟨fun m c => Submodule.add_mem _ (h₁ m c) (k₁ m c),
      fun m m' j c c' h u u' a b d => ?_, fun m c hc t V ℓ hV e θ he hθ u => ?_⟩
    · exact congrArg₂ (· + ·) (h₂ m m' j c c' h u u' a b d) (k₂ m m' j c c' h u u' a b d)
    · refine ((h₃ m c hc t V ℓ hV e θ he hθ u).add (k₃ m c hc t V ℓ hV e θ he hθ u)).congr_deriv ?_
      simp only [Pi.add_apply, LinearMap.add_apply]
      ring
  smul_mem' := by
    rintro a Φ ⟨h₁, h₂, h₃⟩
    refine ⟨fun m c => Submodule.smul_mem _ a (h₁ m c),
      fun m m' j c c' h u u' p q r => congrArg (a * ·) (h₂ m m' j c c' h u u' p q r),
      fun m c hc t V ℓ hV e θ he hθ u => ?_⟩
    refine ((h₃ m c hc t V ℓ hV e θ he hθ u).const_mul a).congr_deriv ?_
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- Modules of equal weights are equal. -/
def moduleCast {w w' : Weight N K} (h : w = w') : slModule hN w ≃ₗ[ℂ] slModule hN w' :=
  h ▸ LinearEquiv.refl ℂ _

/-- The form `Φ'` is the **push-forward** of `Φ` under a diffeomorphism `φ` of marked surfaces
which carries the weights `l` to the weights `l'`: at the image of a tensor, its factor at a
marked point moved to the image point, `Φ'` has the value of `Φ` at the tensor. -/
def IsPushforward {S' : MarkedSurface} {m : ℕ}
    (φ : MarkedSurface.Morphism.MarkedDiffeo S S') (l : S.points → Weight N K)
    (l' : S'.points → Weight N K)
    (hl : ∀ p : S.points, l' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)
    (Φ : Module.Dual ℂ (StateSpace hN l m)) (Φ' : Module.Dual ℂ (StateSpace hN l' m)) : Prop :=
  ∀ (u : ∀ i : PointIndex S m, slModule hN (pointWeight hN l i))
    (u' : ∀ i : PointIndex S' m, slModule hN (pointWeight hN l' i)),
    (∀ p, moduleCast hN (hl p) (u' (Sum.inl ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩)) =
      u (Sum.inl p)) → (∀ k, u' (Sum.inr k) = u (Sum.inr k)) →
        Φ' (PiTensorProduct.tprod ℂ u') = Φ (PiTensorProduct.tprod ℂ u)

end FarTopology.ConformalBlocks

end
