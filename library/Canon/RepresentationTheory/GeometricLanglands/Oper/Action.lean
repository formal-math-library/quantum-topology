import Canon.RepresentationTheory.GeometricLanglands.Oper
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup
import Mathlib.Algebra.Lie.Weights.Cartan

noncomputable section

open scoped LaurentSeries PowerSeries

universe u v

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)
  [LieRing.IsNilpotent H] (b : LieSubalgebra K L)

/-- The positive roots relative to `𝔟 ⊇ 𝔥`: the nonzero `χ : 𝔥 → K` with nonzero root space
contained in `𝔟`.
See more: beilinson-drinfeld-hitchin, §3.1.1, unnumbered.
Catalogue: rt-con-grading-semisimple-lie-algebra-root-height-relative-borel. -/
def positiveRoots : Set (H → K) :=
  {χ | χ ≠ 0 ∧ rootSpace H χ ≠ ⊥ ∧ (rootSpace H χ : Submodule K L) ≤ b.toSubmodule}

/-- The simple roots relative to `𝔟`: the positive roots that are not a sum of two positive roots.
See more: beilinson-drinfeld-hitchin, §3.1.1, unnumbered.
Catalogue: rt-con-grading-semisimple-lie-algebra-root-height-relative-borel. -/
def simpleRoots : Set (H → K) :=
  {χ | χ ∈ positiveRoots H b ∧ ∀ φ ∈ positiveRoots H b, ∀ ψ ∈ positiveRoots H b, φ + ψ ≠ χ}

/-- The height grading `gr_k 𝔤`: the sum of the root spaces `𝔤_χ` with `χ` a sum of `k` simple
roots (`k > 0`), minus such a sum (`k < 0`), and `𝔤_0 = 𝔥` (`k = 0`).
See more: beilinson-drinfeld-hitchin, §3.1.1, unnumbered.
Catalogue: rt-con-grading-semisimple-lie-algebra-root-height-relative-borel. -/
def heightGrading (n : ℤ) : Submodule K L :=
  ⨆ f : Fin n.natAbs → simpleRoots H b,
    (rootSpace H (n.sign • ∑ i, (f i : H → K)) : Submodule K L)

/-- The canonical decreasing filtration `𝔤_k = ⨆_{j ≥ k} gr_j 𝔤` (`𝔤_0 = 𝔟`, `𝔤_1 = 𝔫`).
See more: beilinson-drinfeld-hitchin, §3.1.1, unnumbered.
Catalogue: rt-con-grading-semisimple-lie-algebra-root-height-relative-borel. -/
def heightFiltration (n : ℤ) : Submodule K L :=
  ⨆ (m : ℤ) (_ : n ≤ m), heightGrading H b m

end LieAlgebra

namespace LaurentSeries

variable (R : Type u) [CommRing R]

/-- `Aut O(R)`, as automorphisms of `R((t))`: the `R`-algebra automorphisms `φ` such that `φ` and
`φ⁻¹` preserve `R[[t]]` and are `t`-adically continuous (`∀ n, ∃ m, φ(t^m R[[t]]) ⊆ t^n R[[t]]`).
See more: beilinson-drinfeld-hitchin, §2.8.4, unnumbered.
Catalogue: rt-con-precise-action-aut-o-g-m. -/
def coordAut : Subgroup (R⸨X⸩ ≃ₐ[R] R⸨X⸩) :=
  let P : (R⸨X⸩ ≃ₐ[R] R⸨X⸩) → Prop := fun φ =>
    (∀ f : R⸨X⸩, (∀ i < 0, f.coeff i = 0) → ∀ i < 0, (φ f).coeff i = 0) ∧
    ∀ n : ℤ, ∃ m : ℤ, ∀ f : R⸨X⸩, (∀ i < m, f.coeff i = 0) → ∀ i < n, (φ f).coeff i = 0
  have hmul : ∀ φ ψ, P φ → P ψ → P (φ * ψ) := fun _ _ ⟨h0, h⟩ ⟨g0, g⟩ =>
    ⟨fun f hf => h0 _ (g0 f hf), fun n => (h n).elim fun m hm =>
      (g m).elim fun l hl => ⟨l, fun f hf => hm _ (hl f hf)⟩⟩
  have h1 : P 1 := ⟨fun _ hf => hf, fun n => ⟨n, fun _ hf => hf⟩⟩
  { carrier := {φ | P φ ∧ P φ⁻¹}
    one_mem' := ⟨h1, by rw [inv_one]; exact h1⟩
    mul_mem' := fun ⟨a, a'⟩ ⟨b, b'⟩ => ⟨hmul _ _ a b, by rw [mul_inv_rev]; exact hmul _ _ b' a'⟩
    inv_mem' := fun ⟨a, a'⟩ => ⟨a', by rwa [inv_inv]⟩ }

end LaurentSeries

namespace AlgebraicGeometry

open HopfAlgebra

variable (k : Type u) [CommRing k] (B : Type u) [CommRing B] [Algebra k B] (H : Type u)
  [CommRing H] [HopfAlgebra k H] (R : Type u) [CommRing R] [Algebra k R]

/-- The action of `Aut O(R)` on `G(K) = G(R((t)))` through its action on `R((t))`.
See more: beilinson-drinfeld-hitchin, §2.8.4, unnumbered.
Catalogue: rt-con-precise-action-aut-o-g-m. -/
def loopAut : LaurentSeries.coordAut R →* MulAut (LoopGroup k H R) :=
  let e : (R⸨X⸩ ≃ₐ[R] R⸨X⸩) → R⸨X⸩ →ₐ[k] R⸨X⸩ := fun φ =>
    { (φ : R⸨X⸩ →+* R⸨X⸩) with
      commutes' := fun c => by
        have t : algebraMap k R⸨X⸩ c = algebraMap R R⸨X⸩ (algebraMap k R c) := by
          rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply',
            PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
          simp only [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, Algebra.algebraMap_self,
            RingHomCompTriple.comp_apply]
        change φ (algebraMap k _ c) = _; rw [t]; exact φ.commutes _ }
  { toFun := fun φ =>
      { toFun := pointsMap k H (e φ)
        invFun := pointsMap k H (e (φ⁻¹ : LaurentSeries.coordAut R))
        left_inv := fun g => Units.ext <| WithConv.ofConv_injective <| AlgHom.ext fun h =>
          (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩).symm_apply_apply _
        right_inv := fun g => Units.ext <| WithConv.ofConv_injective <| AlgHom.ext fun h =>
          (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩).apply_symm_apply _
        map_mul' := map_mul _ }
    map_one' := MulEquiv.ext fun g => Units.ext <| WithConv.ofConv_injective <|
      AlgHom.ext fun h => rfl
    map_mul' := fun φ ψ => MulEquiv.ext fun g => Units.ext <| WithConv.ofConv_injective <|
      AlgHom.ext fun h => rfl }

/-- `X^(R)` on an affine chart `Spec B ⊆ X`: the `R`-points `α : Spec R[[t]] → X ⊗ R` of the
formal coordinate systems, as `k`-algebra maps `α^* : B → R[[t]]` whose differential vanishes at
no point of `Spec R` (the `t`-coefficients of `α^* b`, `b ∈ B`, generate the unit ideal).
See more: beilinson-drinfeld-hitchin, §2.8.4, unnumbered.
Catalogue: rt-con-precise-action-aut-o-g-m. -/
def formalCoordinates : Set (B →ₐ[k] R⟦X⟧) :=
  {α | Ideal.span (Set.range fun b => PowerSeries.coeff 1 (α b)) = ⊤}

/-- A set over `X^(R)` with an action of `Aut O(R) ⋉ G(R((t)))`, in which `G(K)` preserves the
formal coordinate `α` of a point and `φ ∈ Aut O(R)` sends `α` to `α ∘ φ`, i.e. `α^*` to `φ ∘ α^*`.
This is the structure that the source puts on the set `M^(R)` of triples `(α, F, γ)`, a set which is
defined in `Oper/Action/LevelBundle` (`ComplementaryLemmas.levelBundles`); no other property of it is asked
for here. In particular `G(K)` need not act freely, and on `M^(R)` it does not: a loop that extends
to an automorphism of `F` away from the point fixes the isomorphism class of `(α, F, γ)`.
See more: beilinson-drinfeld-hitchin, §2.8.4, unnumbered.
Catalogue: rt-con-precise-action-aut-o-g-m. -/
structure CoordinateLoopAction where
  /-- The set. -/
  M : Type v
  [mulAction : MulAction (LoopGroup k H R ⋊[loopAut k H R] LaurentSeries.coordAut R) M]
  /-- The formal coordinate `α` of a point. -/
  coord : M → formalCoordinates k B R
  coord_inl : ∀ g m, coord ((SemidirectProduct.inl g : LoopGroup k H R ⋊[loopAut k H R] _) • m) =
    coord m
  coord_inr : ∀ φ m b, HahnSeries.ofPowerSeries ℤ R
      ((coord ((SemidirectProduct.inr φ : LoopGroup k H R ⋊[loopAut k H R] _) • m)).1 b) =
    (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (HahnSeries.ofPowerSeries ℤ R ((coord m).1 b))

attribute [instance] CoordinateLoopAction.mulAction

end AlgebraicGeometry
