import Canon.RepresentationTheory.Algebraic.RepresentationRing
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Lattice
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.Group.Defs

universe u v w

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace LaurentSeries

/-- An `R`-family of lattices in `k((t))^n`: a finitely generated projective `R[[t]]`-submodule
`Λ ⊆ R((t))^n` with `Λ ⊗_{R[[t]]} R((t)) = R((t))^n`, i.e. whose `R((t))`-span is `R((t))^n`.
Finitely generated and spanning is Mathlib's `Submodule.IsLattice`; projectivity is added.
See more: zhu-intro-affine-grassmannians, Definition 1.1.1.
Catalogue: rt-def-family-lattices. -/
structure LatticeFamily (R : Type u) [CommRing R] (n : ℕ) where
  /-- The lattice `Λ`. -/
  carrier : Submodule (PowerSeries R) (Fin n → LaurentSeries R)
  /-- `Λ` is finitely generated over `R[[t]]` and `Λ ⊗_{R[[t]]} R((t)) = R((t))^n`. -/
  isLattice : Submodule.IsLattice (LaurentSeries R) carrier
  /-- `Λ` is projective over `R[[t]]`. -/
  projective : Module.Projective (PowerSeries R) carrier

end LaurentSeries

namespace HopfAlgebra

/-- The point `λ(s) ∈ Ĝ(R)` of a cocharacter `λ : 𝔾_m → Ĝ = Spec H` (a bialgebra map
`H → k[T, T⁻¹]`) at `s ∈ Rˣ = 𝔾_m(R)`: the composite `H → k[T, T⁻¹] → R`, `T ↦ s`.
See more: zhu-intro-affine-grassmannians, (5.5.10).
Catalogue: rt-con-group-t-gm. -/
def Points.ofCocharacter {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (lam : H →ₐc[k] LaurentPolynomial k) {R : Type w} [CommRing R] [Algebra k R] (s : Rˣ) :
    Points k H R :=
  Points.ofAlgHom k H
    (({ LaurentPolynomial.eval₂ (algebraMap k R) s with
        commutes' := fun r => LaurentPolynomial.eval₂_C (algebraMap k R) s r } :
      LaurentPolynomial k →ₐ[k] R).comp (lam : H →ₐ[k] LaurentPolynomial k))

end HopfAlgebra

/-- The action of `𝔾_m` on `Ĝ = Spec H` by inner automorphisms through `ρ_ad : 𝔾_m → Ĝ_ad`, on
the points functor: for every `k`-algebra `R` a homomorphism `Rˣ → Aut(Ĝ(R))`, natural in `R`
(commuting with `Ĝ(R) → Ĝ(R')` for every `k`-algebra map `R → R'`), with `ρ_ad(s²)` acting as
conjugation by `2ρ(s)`, for `twoRho = 2ρ : 𝔾_m → Ĝ` (`2ρ` the sum of the positive coroots of `G`,
a cocharacter of `Ĝ`). Naturality makes the action unique.
See more: zhu-intro-affine-grassmannians, (5.5.10).
Catalogue: rt-con-group-t-gm. -/
structure RhoAdAction (k : Type u) [CommRing k] (H : Type v) [CommRing H] [HopfAlgebra k H]
    (twoRho : H →ₐc[k] LaurentPolynomial k) where
  /-- `t ↦ Ad(ρ_ad(t))` on `Ĝ(R)`. -/
  toAut : ∀ (R : Type (max u v)) [CommRing R] [Algebra k R],
    Rˣ →* MulAut (HopfAlgebra.Points k H R)
  /-- `Ad(ρ_ad(s²)) = Ad(2ρ(s))`. -/
  sq_eq_conj : ∀ (R : Type (max u v)) [CommRing R] [Algebra k R] (s : Rˣ),
    toAut R (s ^ 2) = MulAut.conj (HopfAlgebra.Points.ofCocharacter twoRho s)
  /-- Naturality in `R`: `φ(Ad(ρ_ad(t)) g) = Ad(ρ_ad(φ t)) (φ g)` for `φ : R → R'`. -/
  natural : ∀ {R R' : Type (max u v)} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (φ : R →ₐ[k] R') (t : Rˣ) (g : HopfAlgebra.Points k H R),
    HopfAlgebra.pointsMap k H φ (toAut R t g) =
      toAut R' (Units.map (φ : R →* R') t) (HopfAlgebra.pointsMap k H φ g)

/-- `Ĝ^T(R) = Ĝ(R) ⋊ Rˣ`, `Rˣ` acting through `ρ_ad`; for `Ĝ = SL_2` this is `GL_2(R)`.
See more: zhu-intro-affine-grassmannians, (5.5.10).
Catalogue: rt-con-group-t-gm. -/
abbrev RhoAdAction.Extension {k : Type u} [CommRing k] {H : Type v} [CommRing H]
    [HopfAlgebra k H] {twoRho : H →ₐc[k] LaurentPolynomial k} (a : RhoAdAction k H twoRho)
    (R : Type (max u v)) [CommRing R] [Algebra k R] : Type (max u v) :=
  HopfAlgebra.Points k H R ⋊[a.toAut R] Rˣ

namespace Module

variable (K : Type u) [CommRing K] (V : Type v) [AddCommGroup V] [Module K V]

/-- The ring `R(V) = Sym(V^*)` of polynomial functions on `V`; `R(^L𝔤)` for `V = ^L𝔤`.
See more: fgkv-geometric-whittaker, §6.5, prose, p.29.
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
abbrev PolynomialFunctions : Type _ := SymmetricAlgebra K (Module.Dual K V)

/-- The degree-`d` part of `R(V)`: the span of products of `d` linear functions.
See more: fgkv-geometric-whittaker, §6.5, prose, p.29.
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
def PolynomialFunctions.degree (d : ℕ) : Submodule K (PolynomialFunctions K V) :=
  LinearMap.range (SymmetricAlgebra.ι K (Module.Dual K V)) ^ d

end Module

namespace Representation

variable {K : Type u} [CommRing K] {Γ : Type*} [Group Γ] {V : Type v} [AddCommGroup V]
  [Module K V] (ρ : Representation K Γ V)

/-- The action `(g·p)(x) = p(g⁻¹x)` of `Γ` on polynomial functions on `V`, on linear functions
`ℓ ↦ ℓ ∘ ρ(g⁻¹)`.
See more: fgkv-geometric-whittaker, §6.5, prose, p.29.
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
def polynomialFunctionAction (g : Γ) :
    Module.PolynomialFunctions K V →ₐ[K] Module.PolynomialFunctions K V :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι K (Module.Dual K V) ∘ₗ (ρ g⁻¹).dualMap)

/-- The subring `J(V) = R(V)^Γ` of invariant polynomial functions; `J(^L𝔤)` for `ρ` the adjoint
representation of `^LG` on `^L𝔤`.
See more: fgkv-geometric-whittaker, §6.5, prose, p.29.
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
def polynomialFunctionInvariants : Subalgebra K (Module.PolynomialFunctions K V) :=
  ⨅ g : Γ, AlgHom.equalizer (ρ.polynomialFunctionAction g) (AlgHom.id K _)

end Representation

namespace HopfAlgebra

variable (Ω : Type u) [CommRing Ω] (A : Type v) [CommRing A] [HopfAlgebra Ω A]

/-- The class functions `Ω[Ĝ]^Ĝ` on `Ĝ = Spec A`: `f(gh) = f(hg)`, i.e. `Δf = τ(Δf)`; for `Ĝ`
reductive over `Ω = Q̄_ℓ` this is `R(Ĝ) ⊗ Q̄_ℓ`, spanned by the characters `χ_V`.
See more: zhu-intro-affine-grassmannians, §5.6, unnumbered (p. 84).
Catalogue: rt-con-geometric-construction-s-isomorphism-h-g-q-r-q. -/
def classFunctions : Subalgebra Ω A :=
  AlgHom.equalizer (Bialgebra.comulAlgHom Ω A)
    ((Algebra.TensorProduct.comm Ω A A).toAlgHom.comp (Bialgebra.comulAlgHom Ω A))

end HopfAlgebra

namespace FDRep

variable {k : Type u} [Field k] {Γ : Type u} [Group Γ]

/-- `[V] ↦ χ_V` on isomorphism classes of finite-dimensional representations, multiplicative for
`⊗`.
See more: zhu-intro-affine-grassmannians, §5.6, unnumbered (p. 84).
Catalogue: rt-con-geometric-construction-s-isomorphism-h-g-q-r-q. -/
def skeletonCharacter : Skeleton (FDRep k Γ) →* (Γ → k) where
  toFun X := (fromSkeleton (FDRep k Γ)).obj X |>.character
  map_one' := by
    rw [Skeleton.one_eq, char_iso (fromSkeletonToSkeletonIso _)]
    funext g
    change LinearMap.trace k k LinearMap.id = 1
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  map_mul' X Y := by
    rw [Skeleton.mul_eq, char_iso (fromSkeletonToSkeletonIso _), char_tensor]
    rfl

/-- `Ch : K(Rep(Γ)) → (Γ → k)`, `[V] ↦ χ_V`, the character of a class of the Grothendieck ring.
See more: zhu-intro-affine-grassmannians, §5.6, unnumbered (p. 84).
Catalogue: rt-con-geometric-construction-s-isomorphism-h-g-q-r-q. -/
def ExactGrothendieckRing.character : ExactGrothendieckRing k Γ →+* (Γ → k) :=
  Ideal.Quotient.lift _ (FreeAbelianGroup.liftMonoid skeletonCharacter) fun x hx => by
    refine RingHom.mem_ker.mp ((Ideal.span_le.mpr fun y hy => ?_) hx)
    obtain ⟨S, hS, rfl⟩ := hy
    refine RingHom.mem_ker.mpr ?_
    have htr : ∀ {V₁ V₂ V₃ : Type u} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂]
        [Module k V₂] [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₁]
        [FiniteDimensional k V₂] [FiniteDimensional k V₃] (f : V₁ →ₗ[k] V₂) (p : V₂ →ₗ[k] V₃),
        Function.Injective f → Function.Surjective p → LinearMap.range f = LinearMap.ker p →
        ∀ (φ₁ : V₁ →ₗ[k] V₁) (φ₂ : V₂ →ₗ[k] V₂) (φ₃ : V₃ →ₗ[k] V₃),
        (∀ x, φ₂ (f x) = f (φ₁ x)) → (∀ x, p (φ₂ x) = φ₃ (p x)) →
        LinearMap.trace k V₂ φ₂ = LinearMap.trace k V₁ φ₁ + LinearMap.trace k V₃ φ₃ := by
      intro V₁ V₂ V₃ _ _ _ _ _ _ _ _ _ f p hf hp hfp φ₁ φ₂ φ₃ h₁ h₃
      obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
      set P := LinearMap.range f
      let pP := P.projectionOnto Q hQ
      let pQ := Q.projectionOnto P hQ.symm
      have hx : ∀ x, (pP x : V₂) + (pQ x : V₂) = x :=
        Submodule.projection_add_projection_eq_self hQ
      have hc : ∀ (R : Submodule k V₂) (q : V₂ →ₗ[k] R),
          LinearMap.trace k V₂ (φ₂ ∘ₗ R.subtype ∘ₗ q) =
            LinearMap.trace k R (q ∘ₗ φ₂ ∘ₗ R.subtype) := fun R q => by
        rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
      have hid : (P.subtype ∘ₗ pP) + (Q.subtype ∘ₗ pQ) = LinearMap.id := LinearMap.ext hx
      have h0 : LinearMap.trace k V₂ φ₂ = LinearMap.trace k _ (pP ∘ₗ φ₂ ∘ₗ P.subtype) +
          LinearMap.trace k _ (pQ ∘ₗ φ₂ ∘ₗ Q.subtype) := by
        conv_lhs => rw [← LinearMap.comp_id φ₂, ← hid]
        rw [LinearMap.comp_add, map_add, hc, hc]
      let e₁ := LinearEquiv.ofInjective f hf
      have e₁_apply : ∀ x, (e₁ x : V₂) = f x := fun x => rfl
      have h2 : pP ∘ₗ φ₂ ∘ₗ P.subtype = e₁.conj φ₁ := by
        refine LinearMap.ext fun y => ?_
        obtain ⟨x, rfl⟩ := e₁.surjective y
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, Submodule.coe_subtype, e₁_apply, h₁]
        exact Submodule.projectionOnto_apply_left hQ ⟨f (φ₁ x), LinearMap.mem_range_self f _⟩
      have hinj : Function.Injective (p ∘ₗ Q.subtype) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ← hfp,
          ← Submodule.disjoint_iff_comap_eq_bot]
        exact hQ.symm.disjoint
      have hPp : ∀ x, p (pP x : V₂) = 0 := fun x => by
        rw [← LinearMap.mem_ker, ← hfp]
        exact (pP x).2
      have hsurj : Function.Surjective (p ∘ₗ Q.subtype) := fun z => by
        obtain ⟨x, rfl⟩ := hp z
        refine ⟨pQ x, ?_⟩
        change p (pQ x : V₂) = p x
        conv_rhs => rw [← hx x]
        rw [map_add, hPp, zero_add]
      let e₃ := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
      have h3 : e₃.conj (pQ ∘ₗ φ₂ ∘ₗ Q.subtype) = φ₃ := by
        refine LinearMap.ext fun z => ?_
        obtain ⟨y, rfl⟩ := e₃.surjective z
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply]
        change p (pQ (φ₂ y) : V₂) = φ₃ (p y)
        rw [← h₃]
        conv_rhs => rw [← hx (φ₂ y)]
        rw [map_add, hPp, zero_add]
      rw [h0, h2, LinearMap.trace_conj', ← h3, LinearMap.trace_conj']
    have hchar : S.X₂.character = S.X₁.character + S.X₃.character := by
      let F : FDRep k Γ ⥤ ModuleCat k :=
        Action.forget (FGModuleCat k) Γ ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
      have : Limits.PreservesFiniteLimits F := Limits.comp_preservesFiniteLimits _ _
      have : Limits.PreservesFiniteColimits F := Limits.comp_preservesFiniteColimits _ _
      have hS' := hS.map_of_exact F
      have : FiniteDimensional k (S.map F).X₁ := inferInstanceAs (FiniteDimensional k S.X₁)
      have : FiniteDimensional k (S.map F).X₂ := inferInstanceAs (FiniteDimensional k S.X₂)
      have : FiniteDimensional k (S.map F).X₃ := inferInstanceAs (FiniteDimensional k S.X₃)
      funext g
      exact htr (S.map F).f.hom (S.map F).g.hom
        hS'.moduleCat_injective_f hS'.moduleCat_surjective_g hS'.exact.moduleCat_range_eq_ker
        (S.X₁.ρ g) (S.X₂.ρ g) (S.X₃.ρ g)
        (fun x => (LinearMap.congr_fun (congrArg (fun φ => φ.hom.hom) (S.f.comm g)) x).symm)
        (fun x => LinearMap.congr_fun (congrArg (fun φ => φ.hom.hom) (S.g.comm g)) x)
    have hof : ∀ X : FDRep k Γ, FreeAbelianGroup.liftMonoid skeletonCharacter
        (FreeAbelianGroup.of (toSkeleton X)) = X.character := fun X =>
      (FreeAbelianGroup.lift_apply_of _ _).trans (char_iso (fromSkeletonToSkeletonIso X))
    rw [map_sub, map_sub, hof, hof, hof, hchar]
    abel

end FDRep
