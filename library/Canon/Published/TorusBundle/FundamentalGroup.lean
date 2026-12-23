import Canon.Lemmas.TorusBundle.Homeomorphic
import Canon.Published.TorusBundle.Group

/-!
# The fundamental group of a torus bundle over the circle

Let `M_A` be the torus bundle over the circle with monodromy `A ∈ SL(2, ℤ)`, the quotient of
`T² × ℝ` in which `(x, s + 1)` is identified with `(A x, s)`.  Its universal covering is
`ℝ² × ℝ`, and the deck transformations are the maps `(x, s) ↦ (A ^ n x - v, s - n)` with
`v ∈ ℤ²` and `n ∈ ℤ`.  They form the semidirect product `ℤ² ⋊ ℤ` in which `n` acts on the
lattice by `A ^ n`.  So this semidirect product is isomorphic to the fundamental group of `M_A`.

## Main definitions

* `Published.TorusBundle.DeckGroup A`: the semidirect product `ℤ² ⋊ ℤ`, the mapping torus of the
  automorphism `v ↦ A v` of the lattice.
* `Published.TorusBundle.universalCover A`: the covering map `ℝ² × ℝ → M_A`.
* `Published.TorusBundle.deckAction A`: the action of `ℤ² ⋊ ℤ` on `ℝ² × ℝ`.
* `Published.TorusBundle.fundamentalGroupEquiv A e`: the isomorphism from the fundamental group
  of `M_A` onto `ℤ² ⋊ ℤ`.
-/

open Matrix Topology
open scoped MatrixGroups

noncomputable section

namespace Published.TorusBundle

/-- The group of deck transformations of the universal covering: the semidirect product `ℤ² ⋊ ℤ` in
which the integer `n` acts on the lattice `ℤ²` of column vectors by the matrix `A ^ n`. -/
abbrev DeckGroup (A : SL(2, ℤ)) : Type := GroupTheory.MappingTorus (latticeAction A)

namespace DeckGroup

variable {A : SL(2, ℤ)}

/-- The element `(v, n)` of `ℤ² ⋊ ℤ`. -/
def mk (v : Fin 2 → ℤ) (n : ℤ) : DeckGroup A := GroupTheory.MappingTorus.mk (.ofAdd v) n

/-- The lattice vector `v` of an element `(v, n)`. -/
def vec (g : DeckGroup A) : Fin 2 → ℤ := g.fibre.toAdd

/-- Elements with the same parts are equal. -/
theorem ext {g h : DeckGroup A} (hv : g.vec = h.vec) (hd : g.deg = h.deg) : g = h :=
  GroupTheory.MappingTorus.ext hv hd

/-- The lattice vector of a product. -/
theorem vec_mul (g h : DeckGroup A) :
    (g * h).vec = g.vec + ((A ^ g.deg : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ h.vec := by
  rw [vec, GroupTheory.MappingTorus.fibre_mul, ← map_zpow]
  rfl

end DeckGroup

variable (A : SL(2, ℤ))

/-- The covering map from `ℝ² × ℝ` onto the torus bundle with monodromy `A`: the projection of
`ℝ²` onto the torus `ℝ² / ℤ²`, followed by the quotient map from `T² × ℝ`. -/
def universalCover (e : (Fin 2 → ℝ) × ℝ) : Manifold3.TorusBundle A :=
  MappingTorusB.mk _ (TorusBundle.torusProj e.1, e.2)

/-- The action of the group `ℤ² ⋊ ℤ` of a torus bundle on `ℝ² × ℝ` by deck transformations: the
element `(v, n)` carries `(x, s)` to `(A ^ n x - v, s - n)`. -/
instance deckAction : MulAction (DeckGroup A) ((Fin 2 → ℝ) × ℝ) where
  smul g e := (((TorusBundle.realMatrix (A ^ g.deg) : SL(2, ℝ)) :
    Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e.1 - fun i => (g.vec i : ℝ), e.2 - g.deg)
  one_smul e := by
    change ((TorusBundle.realMatrix (A ^ (0 : ℤ))).1 *ᵥ e.1 - fun _ => ((0 : ℤ) : ℝ),
      e.2 - (0 : ℤ)) = e
    refine Prod.ext (funext fun i => ?_) ?_ <;> simp
  mul_smul g h e := by
    change (_ *ᵥ e.1 - _, e.2 - _) = (_ *ᵥ (_ *ᵥ e.1 - _) - _, e.2 - _ - _)
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [mulVec_sub, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul, ← zpow_add,
        GroupTheory.MappingTorus.deg_mul, sub_sub]
      congr 1
      funext i
      rw [DeckGroup.vec_mul, SpecialLinearGroup.map_apply_coe]
      simp [mulVec, dotProduct, add_comm]
    · simp only [GroupTheory.MappingTorus.deg_mul, Int.cast_add]
      ring

variable {A} in
/-- Formula for the action by deck transformations. -/
theorem DeckGroup.smul_def (g : DeckGroup A) (e : (Fin 2 → ℝ) × ℝ) :
    g • e = (((TorusBundle.realMatrix (A ^ g.deg) : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e.1 - fun i => (g.vec i : ℝ), e.2 - g.deg) := rfl

/-- The semidirect product `ℤ² ⋊ ℤ` in the form of `TorusBundle.Deck`, for the inverse matrix. -/
def deckEquiv : DeckGroup A ≃* TorusBundle.Deck A⁻¹ where
  toFun g := ⟨-g.vec, -g.deg⟩
  invFun g := .mk (-g.vec) (-g.deg)
  left_inv g :=
    DeckGroup.ext (by simp [DeckGroup.mk, DeckGroup.vec]) (by simp [DeckGroup.mk])
  right_inv g := by ext <;> simp [DeckGroup.mk, DeckGroup.vec]
  map_mul' g h := by
    refine TorusBundle.Deck.ext ?_ ?_
    · rw [TorusBundle.Deck.vec_mul, DeckGroup.vec_mul]
      simp [mulVec_neg, add_comm]
    · rw [TorusBundle.Deck.deg_mul, GroupTheory.MappingTorus.deg_mul]
      simp [add_comm]

variable {A} in
/-- The two forms of the group act on `ℝ² × ℝ` by the same maps. -/
theorem deckEquiv_smul (g : DeckGroup A) (e : (Fin 2 → ℝ) × ℝ) : deckEquiv A g • e = g • e := by
  rw [TorusBundle.Deck.smul_def, DeckGroup.smul_def]
  refine Prod.ext (funext fun i => ?_) ?_ <;> simp [deckEquiv, sub_eq_add_neg]

/-- The torus bundle is the quotient of `ℝ² × ℝ` by the free and properly discontinuous action of
the group `ℤ² ⋊ ℤ`. -/
theorem isQuotientCoveringMap_universalCover :
    IsQuotientCoveringMap (universalCover A) (DeckGroup A) := by
  have h := TorusBundle.isQuotientCoveringMap_deck TorusBundle.isOpenQuotientMap_torusProj
    TorusBundle.torusProj_eq_iff (TorusBundle.torusAutomorphism_torusProj A⁻¹)
    (MappingTorusB.isPresentation_mk _)
  exact
    { toIsQuotientMap := h.toIsQuotientMap
      toContinuousConstSMul := ⟨fun g => by
        simp only [← deckEquiv_smul]
        exact h.toContinuousConstSMul.continuous_const_smul _⟩
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => by
        refine h.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩
        · rintro ⟨g, hg⟩
          exact ⟨(deckEquiv A).symm g, by simpa [← deckEquiv_smul] using hg⟩
        · rintro ⟨g, hg⟩
          exact ⟨deckEquiv A g, by simpa [deckEquiv_smul] using hg⟩
      disjoint := fun e => by
        obtain ⟨U, hU, hd⟩ := h.disjoint e
        refine ⟨U, hU, fun g hg => ?_⟩
        simp only [← deckEquiv_smul] at hg
        exact (map_eq_one_iff _ (deckEquiv A).injective).1 (hd _ hg) }

/-- The **isomorphism from the fundamental group of the torus bundle** with monodromy `A` onto the
semidirect product `ℤ² ⋊ ℤ`, obtained from the universal covering `ℝ² × ℝ`.  The base point is the
image of a point `e = (x₀, s₀)` of the covering.  A loop whose lift from `e` ends at `(x₁, s₁)` is
sent to `(v, n)`, where `n = s₁ - s₀` and `v = A ^ n x₁ - x₀`: this is the element whose deck
transformation carries the end of the lift back to `e`.  So a loop in the fibre is sent to its
class in the lattice `ℤ²`, and a loop once around the circle to an element of degree one.

See more: funar-torus-bundles-not p.4
See more: afw-3-manifold-groups p.73
Convention: in a product `γ * δ` of the fundamental group `δ` is run through first, as in Mathlib. `A` acts on column vectors, so `t a t⁻¹` and `t b t⁻¹` are the columns of `A` in the standard basis `a`, `b`; the presentation on p.4 has the rows: the group of the transposed matrix, isomorphic to this one. -/
def fundamentalGroupEquiv (e : (Fin 2 → ℝ) × ℝ) :
    FundamentalGroup (Manifold3.TorusBundle A) (universalCover A e) ≃* DeckGroup A :=
  ((isQuotientCoveringMap_universalCover A).fundamentalGroupEquiv ⟨e, rfl⟩).trans
    (MulEquiv.inv' _).symm

end Published.TorusBundle
