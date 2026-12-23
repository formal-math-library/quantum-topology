import Canon.Topology.ThreeManifold.Lagrangian.Surface
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace Submodule

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- Walker's quotient `U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))` attached to three subspaces
`A, B, C` of `W` (the `A`-representative; the `B`- and `C`-representatives are canonically
isomorphic to it via `a + b + c = 0`).
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered, prose.
Catalogue: qt-def-the-quotient-space-u-attached-to-a-triple-of-subspaces. -/
abbrev TripleQuotient (A B C : Submodule R W) : Type _ :=
  ↥(A ⊓ (B ⊔ C)) ⧸ ((A ⊓ B) ⊔ (A ⊓ C)).comap (A ⊓ (B ⊔ C)).subtype

/-- The solutions of the triple relation `a + b + c = 0`, `a ∈ A`, `b ∈ B`, `c ∈ C`, recorded
as the pairs `(a, b) ∈ A × B` with `a + b ∈ C` (so `c = -(a + b)`).
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered, prose.
Catalogue: qt-def-the-bilinear-form-on-u-attached-to-a-triple-of-isotropic-sub. -/
abbrev tripleRelation (A B C : Submodule R W) : Submodule R (A × B) :=
  C.comap (A.subtype.coprod B.subtype)

/-- The class `[a] ∈ U` of a solution `a + b + c = 0`.
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered, prose.
Catalogue: qt-def-the-bilinear-form-on-u-attached-to-a-triple-of-isotropic-sub. -/
def tripleRelationToQuotient (A B C : Submodule R W) :
    tripleRelation A B C →ₗ[R] TripleQuotient A B C :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict (A ⊓ (B ⊔ C))
    (A.subtype ∘ₗ LinearMap.fst R A B ∘ₗ (tripleRelation A B C).subtype) fun p =>
      Submodule.mem_inf.2 ⟨((p : A × B).1 : A).2, Submodule.mem_sup.2
        ⟨-((p : A × B).2 : W), B.neg_mem ((p : A × B).2 : B).2, _, p.2, by
          show -((p : A × B).2 : W) + (((p : A × B).1 : W) + (p : A × B).2) = _
          abel⟩⟩

end Submodule

namespace LinearMap.BilinForm

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- Walker's form `ψ` on `U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))` for subspaces `A, B, C`
isotropic for `ω`: `ψ([a], [a']) = ω(a, b')` for solutions `a + b + c = 0 = a' + b' + c'`. It is
the form `ω(a, b')` on the solution space, descended along the surjection `(a, b) ↦ [a]`, whose
kernel lies in both radicals by isotropy alone (antisymmetry of `ω` is not needed to define `ψ`).
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered, prose.
Catalogue: qt-def-the-bilinear-form-on-u-attached-to-a-triple-of-isotropic-sub. -/
def tripleForm (ω : LinearMap.BilinForm R W) {A B C : Submodule R W}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    LinearMap.BilinForm R (A.TripleQuotient B C) :=
  let P := A.tripleRelation B C
  let π := A.tripleRelationToQuotient B C
  let β : LinearMap.BilinForm R P := ω.compl₁₂ (A.subtype ∘ₗ LinearMap.fst R A B ∘ₗ P.subtype)
    (B.subtype ∘ₗ LinearMap.snd R A B ∘ₗ P.subtype)
  have hπ : Function.Surjective π := _root_.id fun u => by
    induction u using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 x.2).2
      refine ⟨⟨(⟨x, (Submodule.mem_inf.1 x.2).1⟩, ⟨-b, B.neg_mem hb⟩), ?_⟩, rfl⟩
      show (x : W) + -b ∈ C
      rwa [← hbc, add_neg_cancel_comm]
  have hK : ∀ p ∈ LinearMap.ker π, ∃ x ∈ A ⊓ B, ∃ y ∈ A ⊓ C, x + y = ((p : A × B).1 : W) :=
    fun p hp => Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero
      (((A ⊓ B) ⊔ (A ⊓ C)).comap (A ⊓ (B ⊔ C)).subtype)).1 (LinearMap.mem_ker.1 hp))
  let e := π.quotKerEquivOfSurjective hπ
  (β.liftQ₂ (LinearMap.ker π) (LinearMap.ker π)
    (fun p hp => by
      obtain ⟨x, hx, y, hy, hxy⟩ := hK p hp
      refine LinearMap.mem_ker.2 (LinearMap.ext fun q => ?_)
      rw [LinearMap.zero_apply]
      change ω ((p : A × B).1 : W) ((q : A × B).2 : W) = 0
      have h₁ := hB x (Submodule.mem_inf.1 hx).2 _ ((q : A × B).2 : B).2
      have h₂ := hC y (Submodule.mem_inf.1 hy).2 _ q.2
      have h₃ := hA y (Submodule.mem_inf.1 hy).1 _ ((q : A × B).1 : A).2
      rw [← hxy, map_add, LinearMap.add_apply]
      change ω y (((q : A × B).1 : W) + (q : A × B).2) = 0 at h₂
      rw [map_add] at h₂
      linear_combination h₁ + h₂ - h₃)
    (fun q hq => by
      obtain ⟨x, hx, y, hy, hxy⟩ := hK q hq
      refine LinearMap.mem_ker.2 (LinearMap.ext fun p => ?_)
      rw [LinearMap.zero_apply]
      change ω ((p : A × B).1 : W) ((q : A × B).2 : W) = 0
      have hp : ((p : A × B).1 : W) + (p : A × B).2 ∈ C := p.2
      have hq' : x + y + ((q : A × B).2 : W) ∈ C := hxy ▸ q.2
      have e₁ := hC _ hp _ hq'
      have e₆ := hC _ hp y (Submodule.mem_inf.1 hy).2
      have e₂ := hA _ ((p : A × B).1 : A).2 x (Submodule.mem_inf.1 hx).1
      have e₃ := hA _ ((p : A × B).1 : A).2 y (Submodule.mem_inf.1 hy).1
      have e₄ := hB _ ((p : A × B).2 : B).2 x (Submodule.mem_inf.1 hx).2
      have e₅ := hB _ ((p : A × B).2 : B).2 _ ((q : A × B).2 : B).2
      simp only [map_add, LinearMap.add_apply] at e₁ e₆
      linear_combination e₁ - e₆ - e₂ - e₄ - e₅ + 0 * e₃)).compl₁₂
    e.symm.toLinearMap e.symm.toLinearMap

end LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The *Maslov cocycle* `c(f, g) = σ((f g) L, f L, L)` of a lagrangian `L` in `(V, ω)`, for linear
endomorphisms `f`, `g` of `V`, with `σ` Wall's triple index `LinearMap.BilinForm.wallIndex` and
`f g = f ∘ g`. In the source `L` lies in `H₁(Y; ℝ)` and `f`, `g` are mapping classes of `Y`; there it
is `ExtendedSurface.shaleWeilCocycle`, by the proved lemma
`ExtendedSurface.shaleWeilCocycle_eq_maslovCocycle` (`f`, `g` acting by `homologyMap`). As the formula
only uses images, `L` may here be any subspace, and `f`, `g` need not be invertible.

The source names it after Meyer. It is not the signature `τ(f, g)` of Meyer's paper, in this library
`Matrix.meyerSignature`, which is built from `f` and `g` alone, without a lagrangian. For symplectic
`f` and `g` the sum `c(f, g) + τ(f, g)` is `m(f) + m(g) - m(f g)` for a function `m` that depends on
`L` (`MeyerCocycleSanity.maslovCocycle_add_meyerSignature`), so `c` and `τ` stand for opposite classes,
and at two equal shears they differ for every `L`
(`MeyerCocycleSanity.maslovCocycle_lt_meyerSignature`).
See more: Walker, On Witten's 3-manifold invariants (1991), §18, unnumbered, prose (preceding (18.6)).
Catalogue: qt-def-meyer-s-signature-cocycle. -/
def AdditionalLemmas.maslovCocycle (ω : LinearMap.BilinForm ℝ V) (L : Submodule ℝ V)
    (f g : Module.End ℝ V) : ℤ :=
  ω.wallIndex (L.map (f * g)) (L.map f) L

/-- The former name of `AdditionalLemmas.maslovCocycle`, deprecated, since this is not the cocycle of
Meyer's paper. -/
def LinearMap.BilinForm.meyerCocycle (ω : LinearMap.BilinForm ℝ V) (L : Submodule ℝ V)
    (f g : Module.End ℝ V) : ℤ :=
  ω.wallIndex (L.map (f * g)) (L.map f) L

attribute [deprecated AdditionalLemmas.maslovCocycle] LinearMap.BilinForm.meyerCocycle
