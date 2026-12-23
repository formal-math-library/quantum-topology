import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient.Kostant
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.CentralCharacter
import Canon.RepresentationTheory.GeometricLanglands.Oper.Algebroid
import Canon.RepresentationTheory.GeometricLanglands.Oper.RegularSingularity
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.CategoryTheory.Center.Preadditive
import Mathlib.Topology.Order

noncomputable section

open LieAlgebra LieAlgebra.SpecialLinear TensorProduct
open scoped PowerSeries

namespace LieAlgebra

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- A (distinguished) Borel–Cartan pair `^L𝔥 ⊂ ^L𝔟` of `^L𝔤`: `^L𝔟` a Borel subalgebra (maximal
solvable) and `^L𝔥 ⊂ ^L𝔟` a Cartan subalgebra.
See more: beilinson-drinfeld-hitchin, §10.1.1, unnumbered.
Catalogue: rt-con-distinguished-borel-cartan-lg-identification-i-i-lg. -/
structure BorelCartanPair where
  /-- The Borel subalgebra `^L𝔟`. -/
  borel : LieSubalgebra K L
  /-- The Cartan subalgebra `^L𝔥`. -/
  cartan : LieSubalgebra K L
  cartan_le : cartan ≤ borel
  isCartanSubalgebra : cartan.IsCartanSubalgebra
  isSolvable : IsSolvable borel
  maximal : ∀ b : LieSubalgebra K L, borel ≤ b → IsSolvable b → b = borel

namespace BorelCartanPair

variable {K L} (P : BorelCartanPair K L)

/-- `^L𝔫 := [^L𝔟, ^L𝔟]`, the derived ideal of the Borel.
See more: beilinson-drinfeld-hitchin, §10.1.1, unnumbered.
Catalogue: rt-con-distinguished-borel-cartan-lg-identification-i-i-lg. -/
def nilradical : LieIdeal K P.borel := ⁅(⊤ : LieIdeal K P.borel), ⊤⁆

/-- `^L𝔥 → ^L𝔟/^L𝔫`, the fibre at a point of `^L𝔥 ⊂ A ⊗ ^L𝔥 = a_{^L𝔟}/a_{^L𝔫}`.
See more: beilinson-drinfeld-hitchin, §10.1.1, unnumbered.
Catalogue: rt-con-distinguished-borel-cartan-lg-identification-i-i-lg. -/
def cartanToQuotient : P.cartan →ₗ⁅K⁆ P.borel ⧸ P.nilradical :=
  { (LieSubmodule.Quotient.mk' P.nilradical : P.borel →ₗ[K] P.borel ⧸ P.nilradical) ∘ₗ
      (LieSubalgebra.inclusion P.cartan_le : P.cartan →ₗ[K] P.borel) with
    map_lie' := fun {x y} => by
      change (LieSubmodule.Quotient.mk (LieSubalgebra.inclusion P.cartan_le ⁅x, y⁆) :
        P.borel ⧸ P.nilradical) = _
      rw [LieHom.map_lie]
      rfl }

end BorelCartanPair

variable {L}

/-- `a` is the distinguished element `a_t = t^∨ + n_t` of `t^∨`: `n_t = a - t^∨` is a principal
nilpotent of the centraliser `Z_𝔤(t^∨)`.
See more: ginzburg-perverse-loop-group, §5.3, prose (p. 53).
Catalogue: rt-con-orbit-o-map-dp-distinguished-element-t-nt. -/
def IsDistinguishedElement (tv a : L) : Prop :=
  ∃ h : a - tv ∈ centralizer K {tv}, IsPrincipalNilpotent K (⟨a - tv, h⟩ : centralizer K {tv})

variable {K} {A ι : Type*} [CommRing A] [Algebra K A] [Fintype ι]

/-- `M_n ∈ A ⊗ 𝔤`, `n ≥ -1`: `M₋₁ = i(f) + Σ u_j e_j`, `M₀ = -ρ̌ = -½ i(h)`, `M₁ = -i(e)`,
`M_n = 0` for `n > 1`; `i : 𝔰𝔩₂ → 𝔤` principal, `e_j ∈ V^can`, `u_j ∈ A = A_𝔤(O)`. The body does
not use `[CharZero K]`: it is the source's standing field (`ℂ`), under which `ρ̌ = ½ i(h)` is the
half-sum of positive coroots and `i` principal has its meaning.
See more: beilinson-drinfeld-hitchin, §3.5.6, unnumbered.
Catalogue: rt-con-der-o-action-f0-g-via-lhor-n-mn-values-mn. -/
def kostantGaugeTerm [CharZero K] (i : PrincipalSl2Triple K L) (e : ι → L) (u : ι → A) (n : ℤ)
    (_hn : -1 ≤ n) : A ⊗[K] L :=
  if n = -1 then (1 : A) ⊗ₜ i.toLieHom (single 1 0 one_ne_zero 1) + ∑ j, u j ⊗ₜ e j
  else if n = 0 then -((1 : A) ⊗ₜ ((2 : K)⁻¹ • i.toLieHom (singleSubSingle 0 1 1)))
  else if n = 1 then -((1 : A) ⊗ₜ i.toLieHom (single 0 1 zero_ne_one 1))
  else 0

end LieAlgebra

namespace LieSubalgebra

variable {K L G : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [Group G]

/-- `𝔟^w = Ad_w(𝔟) = {y | Ad_ẇ⁻¹ y ∈ 𝔟}` for `w = ẇT ∈ W = N(T)/T`, independent of the lift as `T`
preserves `𝔟`; `𝔫^w` likewise, `𝔫^- = 𝔫^{w₀}`, `𝔟^- = 𝔟^{w₀}`.
See more: frenkel-gaitsgory-local-geometric-langlands, §12.3, unnumbered.
Catalogue: rt-not-w-conjugated-nilpotent-borel-subalgebras-n-w-b-w. -/
def weylConjugate (Ad : Representation K G L) (hAd : ∀ g (x y : L), Ad g ⁅x, y⁆ = ⁅Ad g x, Ad g y⁆)
    (T : Subgroup G) (b : LieSubalgebra K L) (hT : ∀ t ∈ T, ∀ x, Ad t x ∈ b ↔ x ∈ b)
    (w : Subgroup.normalizer (T : Set G) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G))) :
    LieSubalgebra K L :=
  Quotient.liftOn' w (fun n => b.comap ⟨Ad (n : G)⁻¹, fun {x y} => hAd _ x y⟩) fun n m h => by
    have ht : (n : G)⁻¹ * m ∈ T := by
      simpa using Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 h)
    have hm : (m : G)⁻¹ = ((n : G)⁻¹ * m)⁻¹ * (n : G)⁻¹ := by group
    ext y
    change Ad (n : G)⁻¹ y ∈ b ↔ Ad (m : G)⁻¹ y ∈ b
    rw [hm, map_mul, Module.End.mul_apply, hT _ (T.inv_mem ht)]

end LieSubalgebra

namespace Module.Basis

variable {K M ι : Type*} [CommRing K] [AddCommGroup M] [Module K M] [Fintype ι]

/-- `dP(x) = Σ_i (∂_i P)(x) b_i ∈ M` for a polynomial `P` on `M*` in the coordinates `X_i = b_i`,
at `x ∈ M*`. For `M = 𝔤^∨`, `P^∨` invariant, `x` in the regular orbit `O ⊃ O(t)`:
`a_t(P^∨) := dP^∨(x)`, in `a_t = coadjointKernel` (the isotropy of `x`).
See more: ginzburg-perverse-loop-group, §5.3, prose (p. 53).
Catalogue: rt-con-orbit-o-map-dp-distinguished-element-t-nt. -/
def dualGradient (b : Basis ι K M) (P : MvPolynomial ι K) (x : Module.Dual K M) : M :=
  ∑ i, MvPolynomial.eval (fun j => x (b j)) (MvPolynomial.pderiv i P) • b i

end Module.Basis

namespace Derivation

variable {k P : Type*} [CommRing k] [CommRing P] [Algebra k P]

/-- The canonical topology on `A ⊂ Der_k P` (`A = a_G = atiyahAlgebroid F`, `P` the functions on
`F⁰_G`): the weakest translation-invariant one with every stabiliser `{D | D p = 0}` open, i.e. the
weakest making each `D ↦ D p` continuous to discrete `P`.
See more: beilinson-drinfeld-hitchin, §3.5.15, unnumbered.
Catalogue: rt-def-canonical-topology-lie-algebroid-ag. -/
@[instance_reducible]
def canonicalTopology (A : LieSubalgebra k (Derivation k P P)) : TopologicalSpace A :=
  ⨅ p : P, TopologicalSpace.induced (fun D : A => (D : Derivation k P P) p) ⊥

end Derivation

namespace AlgebraicGeometry.PoleOrderOpers

variable {k Z : Type*} [CommRing k] [CommRing Z]

/-- The ideal of `Op^{RS,χ} = Res⁻¹(χ) ⊂ Op^RS` in the commutative `Z` (`Z_𝔤`, the centre, through
`ρ : Z → Fun(Op^RS)`); `Z^{RS,χ} = Z ⧸ I`. For `χ = ϖ(µ)`, `µ` anti-dominant integral, this is
`Z^{-µ-ρ,nilp}`. With `ζ : Z → Z(ĝ_crit-mod)`, `ĝ_crit-mod^{RS,χ}` is
`CategoryTheory.CatCenter.IsOverClosed ζ I`.
See more: frenkel-gaitsgory-local-geometric-langlands, §7.6, prose.
Catalogue: rt-def-central-character-subscheme-op-rs-subcategories-crit-mod-rs-. -/
def residueFiberIdeal (ρ : Z →+* (PoleOrderOpers k 1 → k)) (χ : k) : Ideal Z where
  carrier := {z | ∀ x ∈ residueFiber χ, ρ z x = 0}
  add_mem' ha hb x hx := by rw [map_add, Pi.add_apply, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := by rw [map_zero, Pi.zero_apply]
  smul_mem' c z hz x hx := by rw [smul_eq_mul, map_mul, Pi.mul_apply, hz x hx, mul_zero]

end AlgebraicGeometry.PoleOrderOpers
