import Canon.GroupTheory.Coxeter.Parabolic
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig
import Canon.RepresentationTheory.FiniteReductive.HarishChandraSeries
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Real.Sqrt
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.Fintype.Lattice
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.BilinearForm.Properties

noncomputable section

universe u

open CategoryTheory MonoidalCategory Polynomial SemidirectProduct Module

namespace FiniteGroupOfLieType

section Series
variable (K : Type u) [Field K] {G : Type u} [Group G] [Fintype G] (U L : Subgroup G)

/-- The Harish-Chandra series `E(G,(L,ψ))`: the irreducible constituents of `R_L^G(ψ)`, taken
over an algebraically closed field `K` of characteristic zero (so `Irr` is the absolutely
irreducible characters, as over `ℂ`).
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5, unnumbered, p. 17.
Catalogue: rt-def-harish-chandra-series. -/
def harishChandraSeries [CharZero K] [IsAlgClosed K] (ψ : L → K) : Set (G → K) :=
  irreducibleConstituents (harishChandraInduction K U L ψ)
/-- The principal series: `⋃_{θ ∈ Irr(T)} E(G,(T,θ))`, `T = N ∩ B`, `U` the radical of `B`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5, unnumbered, p. 17.
Catalogue: rt-def-principal-series. -/
def principalSeries [CharZero K] [IsAlgClosed K] (T : Subgroup G) : Set (G → K) :=
  ⋃ θ ∈ {θ : T → K |
      ∃ V : FDRep K T, Representation.IsIrreducible V.ρ ∧ V.character = θ},
    harishChandraSeries K U T θ
/-- `Irrcusp(G)`: irreducible `ψ` with `*R^G_{L_I}(ψ) = 0` for all proper `U_I ⋊ L_I`,
`I ⊊ S`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, p. 16, prose.
Catalogue: rt-not-irrcusp-irrcusp-w-levi-l. -/
def cuspidalCharacters [CharZero K] [IsAlgClosed K] {S : Type*} [Fintype S]
    (UI LI : Finset S → Subgroup G) : Set (G → K) :=
  {ψ | (∃ V : FDRep K G, Representation.IsIrreducible V.ρ ∧ V.character = ψ) ∧
    ∀ I ≠ Finset.univ, harishChandraRestriction K (UI I) (LI I) ψ = 0}
/-- `Irr(N | A)`: irreducible `χ` whose restriction along `ι : L →* N` has a constituent in
`A`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, p. 16, prose.
Catalogue: rt-not-irrcusp-irrcusp-w-levi-l. -/
def charactersAbove [CharZero K] [IsAlgClosed K] {N L' : Type u} [Group N] [Finite N]
    [Group L'] [Finite L'] (ι : L' →* N) (A : Set (L' → K)) : Set (N → K) :=
  {χ | (∃ V : FDRep K N, Representation.IsIrreducible V.ρ ∧ V.character = χ) ∧
    ∃ ψ ∈ A, ψ ∈ irreducibleConstituents (χ ∘ ι)}

end Series

end FiniteGroupOfLieType

namespace Subgroup
variable (K : Type*) {N : Type*} [Group N] (L : Subgroup N) [L.Normal]

/-- `N_ψ`: the stabiliser of `ψ : L → K`, `L ⊴ N`, under `(n·ψ)(l) = ψ(n⁻¹ l n)`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, p. 16, prose.
Catalogue: rt-not-irrcusp-irrcusp-w-levi-l. -/
def conjCharStabilizer (ψ : L → K) : Subgroup N where
  carrier := {n | ∀ l, ψ (MulAut.conjNormal n l) = ψ l}
  mul_mem' {a b} ha hb l := by
    simp only [Set.mem_ofPred_eq, map_mul, MulAut.mul_apply] at *
    rw [ha, hb]
  one_mem' l := by simp only [map_one, MulAut.one_apply]
  inv_mem' {n} hn l := by
    have h := hn (MulAut.conjNormal n⁻¹ l)
    rwa [show MulAut.conjNormal n (MulAut.conjNormal n⁻¹ l) = l from Subtype.ext
      (by simp only [map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply]), eq_comm] at h
/-- `W(ψ) = N_ψ / L` (the quotient by `L ∩ N_ψ`, which is `L` for a class function `ψ`).
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, p. 16, prose.
Catalogue: rt-not-irrcusp-irrcusp-w-levi-l. -/
abbrev stabilizerQuotient (ψ : L → K) : Type _ :=
  L.conjCharStabilizer K ψ ⧸ L.subgroupOf (L.conjCharStabilizer K ψ)

end Subgroup

namespace Subgroup
variable {G : Type*} [Group G] (L N : Subgroup G)

/-- `N(L) = (N_G(L) ∩ N) L`, `N` the torus normaliser of the `BN`-pair.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.A, unnumbered, p. 18.
Catalogue: rt-def-relative-weyl-group-2. -/
def relativeNormalizer : Subgroup G := normalizer (L : Set G) ⊓ N ⊔ L

/-- `L ⊴ N(L)`, so that `W_G(L) = N(L)/L` is a group.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.A, unnumbered, p. 18.
Catalogue: rt-def-relative-weyl-group-2. -/
instance : (L.subgroupOf (L.relativeNormalizer N)).Normal :=
  (normal_subgroupOf_iff_le_normalizer le_sup_right).2 (sup_le inf_le_left le_normalizer)

/-- `W_G(L) = N(L)/L`; the fixed preimage `ẇ` of `w` is `Quotient.out w`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.A, unnumbered, p. 18.
Catalogue: rt-def-relative-weyl-group-2. -/
abbrev leviRelativeWeylGroup : Type _ :=
  L.relativeNormalizer N ⧸ L.subgroupOf (L.relativeNormalizer N)
/-- `W(λ) = N(L)_λ / L` for `λ : L → K`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.A, unnumbered, p. 18.
Catalogue: rt-def-relative-weyl-group-2. -/
abbrev relativeWeylStabilizer (K : Type*) (ψ : L → K) : Type _ :=
  (L.subgroupOf (L.relativeNormalizer N)).stabilizerQuotient K fun l ↦ ψ ⟨l.1.1, l.2⟩

end Subgroup

namespace CoxeterSystem
variable {B W Φ : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [MulAction W Φ]
  (δ : B → Φ) (J : Set B)

/-- `Φ_L = W_L · Δ_L`, the roots of the Levi with simple system `Δ_L = δ '' J`, `W_L` the
standard parabolic subgroup `cs.parabolicSubgroup J`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.A, unnumbered, p. 18.
Catalogue: rt-def-relative-weyl-group-2. -/
def leviRoots : Set Φ :=
  {β | ∃ w ∈ cs.parabolicSubgroup J, ∃ j ∈ J, β = w • δ j}
/-- `Ω̂ = {α ∈ Φ ∖ Φ_L | w(Δ_L ∪ {α}) ⊆ Δ for some w ∈ W}`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.B, unnumbered, p. 18.
Catalogue: rt-def-howlett-lehrer-root-sets. -/
def howlettLehrerOmegaHat : Set Φ :=
  {α | α ∉ cs.leviRoots δ J ∧
    ∃ w : W, (∀ j ∈ J, w • δ j ∈ Set.range δ) ∧ w • α ∈ Set.range δ}

variable [Finite W]

/-- `v(α) = w₀^L w₀^α`, `w₀^α = w⁻¹ w₀^{J'} w` for `w` with
`δ(J') = w(Δ_L ∪ {α}) ⊆ Δ`; `w₀^J` is the library's `cs.parabolicLongestElement J`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.B, unnumbered, p. 18.
Catalogue: rt-def-howlett-lehrer-root-sets. -/
def howlettLehrerV (α : Φ) (w : W) : W :=
  cs.parabolicLongestElement J inferInstance *
    (w⁻¹ * cs.parabolicLongestElement {k | δ k = w • α ∨ ∃ j ∈ J, δ k = w • δ j}
      inferInstance * w)
/-- `Ω = {α ∈ Ω̂ | v(α)² = 1}`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.B, unnumbered, p. 18.
Catalogue: rt-def-howlett-lehrer-root-sets. -/
def howlettLehrerOmega : Set Φ :=
  {α | α ∈ cs.howlettLehrerOmegaHat δ J ∧
    ∃ w : W, (∀ j ∈ J, w • δ j ∈ Set.range δ) ∧
      w • α ∈ Set.range δ ∧ cs.howlettLehrerV δ J α w ^ 2 = 1}

end CoxeterSystem

namespace FiniteGroupOfLieType

/-- The ratio of the largest to the smallest degree `χ(1) ∈ ℕ` of the characters in `E`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.B, unnumbered, p. 18.
Catalogue: rt-def-howlett-lehrer-parameter. -/
def characterDegreeRatio (K : Type*) [Field K] {Γ : Type*} [One Γ] (E : Set (Γ → K)) : ℚ :=
  ((sSup {d : ℕ | ∃ χ ∈ E, χ 1 = d} : ℕ) : ℚ) /
    ((sInf {d : ℕ | ∃ χ ∈ E, χ 1 = d} : ℕ) : ℚ)
/-- `p_{α,λ}`: the degree ratio of `E(L_α,(L,λ))`, in the ambient group `L_α ⊇ L, U ∩ L_α`
(supplied by the caller), over an algebraically closed `K` of characteristic zero. An empty
series (`λ` not a character) gives `0/0 = 0`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.B, unnumbered, p. 18.
Catalogue: rt-def-howlett-lehrer-parameter. -/
def howlettLehrerDegreeRatio (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {G : Type u}
    [Group G] [Fintype G] (U L : Subgroup G) (ψ : L → K) : ℚ :=
  characterDegreeRatio K (harishChandraSeries K U L ψ)

end FiniteGroupOfLieType

namespace CoxeterSystem
variable {B R C E : Type*} [Group R] [Group C] {M : CoxeterMatrix B} (cs : CoxeterSystem M R)
  (φ : C →* MulAut R) [AddCommGroup E] [Module ℂ E]

/-- The basis of the endomorphism algebra of a Harish-Chandra induced cuspidal representation whose
elements multiply as in a Hecke algebra: `T_w = T_{w₁}T_{w₂}` for `w₁ ∈ C(λ)` and `w₂ ∈ R(λ)`, where
`T_{w₁} = √(ind(w₁)) B_{w₁}` and `T_{w₂}` is the product over a reduced word of the
`T_{s_α} = ε_{α,λ} √(ind(s_α) p_{α,λ}) B_{s_α}`, with the sign `ε` taken on `F = F(ρ)`. With this factor
the `T_{w₁}` multiply like the elements of `C(λ)`.
Original citation: Malle, Späth, Characters of odd degree; Carter, Finite Groups of Lie Type.
See more: MS, Characters of odd degree, §5.B, unnumbered, p. 19, before Proposition 5.4,
arXiv:1506.07690.
Catalogue: rt-con-hecke-algebra-t-basis-harish-chandra-endomorphism-algebra. -/
def heckeTBasis (F : Submodule ℂ E) (Bw : R ⋊[φ] C → Module.End ℂ E)
    (ind : R ⋊[φ] C → ℕ) (p : R → ℝ) (w : R ⋊[φ] C) : Module.End ℂ E :=
  ((Real.sqrt (ind (inr w.right)) : ℂ) • Bw (inr w.right)) *
    ((Classical.choose (cs.exists_isReduced (φ w.right⁻¹ w.left))).map fun i ↦
      (((Module.End.quadraticRelationSign F (Bw (inl (cs.simple i))) : ℤ) : ℂ) *
        (Real.sqrt (ind (inl (cs.simple i)) * p (cs.simple i)) : ℂ)) •
          Bw (inl (cs.simple i))).prod
/-- `p_{w,λ} = ∏ p_t` over the reflections `t` with `ℓ(w₂t) < ℓ(w₂)` (`w₂(α_t) < 0`).
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.C, unnumbered, p. 20.
Catalogue: rt-con-dual-basis-t-w-invariant-pw. -/
def inversionParameter (p : R → ℝ) (w : R ⋊[φ] C) : ℝ :=
  ∏ᶠ t ∈ {t | cs.IsReflection t ∧ cs.length (φ w.right⁻¹ w.left * t) <
    cs.length (φ w.right⁻¹ w.left)}, p t

end CoxeterSystem

namespace Module.Basis
variable {ι k A : Type*} [Field k] [Ring A] [Algebra k A] [One ι] (b : Basis ι k A)

/-- The symmetrising trace `τ`, `τ(T_w) = 1` for `w = 1` and `0` otherwise.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.C, unnumbered, p. 20.
Catalogue: rt-def-symmetrising-trace. -/
def symmetrisingTrace : A →ₗ[k] k := b.coord 1
/-- The bilinear form `(a, a') ↦ τ(a a')`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.C, unnumbered, p. 20.
Catalogue: rt-con-dual-basis-t-w-invariant-pw. -/
def traceBilin : LinearMap.BilinForm k A := (LinearMap.mul k A).compr₂ b.symmetrisingTrace

variable [DecidableEq ι] [Fintype ι] (hb : b.traceBilin.Nondegenerate)

/-- The basis `T^∨_w` dual to `T_w` for `(a, a') ↦ τ(a a')`: `τ(T^∨_w T_v) = δ_{v,w}`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.C, unnumbered, p. 20.
Catalogue: rt-con-dual-basis-t-w-invariant-pw. -/
def dualHeckeBasis : Basis ι k A := b.traceBilin.dualBasis hb b
/-- The Schur element `c_η = (Σ_w η(T_w) η(T^∨_w)) / η(1)` of a character `η`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.C, unnumbered, p. 20.
Catalogue: rt-con-central-primitive-idempotent-schur-element-symmetric-algebra. -/
def schurElement (η : A →ₗ[k] k) : k := (∑ w, η (b w) * η (b.dualHeckeBasis hb w)) / η 1
/-- `e_η = c_η⁻¹ Σ_w η(T_w) T^∨_w`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §5.C, unnumbered, p. 20.
Catalogue: rt-con-central-primitive-idempotent-schur-element-symmetric-algebra. -/
def centralPrimitiveIdempotent (η : A →ₗ[k] k) : A :=
  (b.schurElement hb η)⁻¹ • ∑ w, η (b w) • b.dualHeckeBasis hb w

end Module.Basis

namespace CategoryTheory.MonoidalCategory
variable {C : Type*} [Category C] [MonoidalCategory C] {S : Type*} (X : S → C) {Y : C}

/-- `T̃_ω = T̃_{s₁} ⋆ ⋯ ⋆ T̃_{s_l}` for an expression `ω`, `T̃_∅ = 𝟙`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups*, §4.2.4.
Catalogue: rt-not-composite-counit-morphism-w-expression-w. -/
def expressionTensor : List S → C
  | [] => 𝟙_ C
  | s :: ω => X s ⊗ expressionTensor ω
/-- `ε̂_ω = ε̂_{s₁} ⋆ ⋯ ⋆ ε̂_{s_l} : T̃_ω → Y^{⋆l}`, `Y = T̃_∅⟨1⟩`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups*, §4.2.4.
Catalogue: rt-not-composite-counit-morphism-w-expression-w. -/
def expressionCounit {X} (ε : ∀ s, X s ⟶ Y) :
    ∀ ω : List S, expressionTensor X ω ⟶ expressionTensor (fun _ ↦ Y) ω
  | [] => 𝟙 _
  | s :: ω => ε s ⊗ₘ expressionCounit ε ω

end CategoryTheory.MonoidalCategory

namespace Polynomial

/-- The `X'`-part `p / X^{ord_X p}` of `p`.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §8.A, unnumbered (paragraph after (8.1)), p. 28.
Catalogue: rt-con-degree-polynomial-character-finite-reductive-group. -/
def xPrimePart {R : Type*} [CommRing R] (p : R[X]) : R[X] := p /ₘ X ^ p.natTrailingDegree
/-- `f_χ = (|G|/|G_s|)_{X'} f_{Ψ(χ)}`, `Ψ` the Jordan decomposition, `f` on unipotent
characters.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §8.A, unnumbered (paragraph after (8.1)), p. 28.
Catalogue: rt-con-degree-polynomial-character-finite-reductive-group. -/
def jordanDegreePolynomial {E Uch : Type*} (orderG orderCs : ℚ[X]) (Ψ : E → Uch)
    (f : Uch → ℚ[X]) (χ : E) : ℚ[X] :=
  (orderG / orderCs).xPrimePart * f (Ψ χ)
/-- `f'_χ = (|G|/|L|)_{X'} D_χ f_λ`, `D_χ = c⁻¹` the inverse Schur element.
Original citation: Malle, Späth, Characters of odd degree.
See more: MS, *Characters of odd degree*, §8.A, unnumbered (paragraph before Lemma 8.2), p. 29.
Catalogue: rt-con-degree-function-f-character-above-cuspidal-pair. -/
def harishChandraDegreeFunction (orderG orderL fψ : ℚ[X]) (c : RatFunc ℚ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (orderG / orderL).xPrimePart * c⁻¹ * algebraMap ℚ[X] _ fψ

end Polynomial
