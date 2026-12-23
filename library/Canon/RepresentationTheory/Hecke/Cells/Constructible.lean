import Canon.RepresentationTheory.Hecke.Parameters
import Canon.RepresentationTheory.Hecke.Cells
import Canon.RepresentationTheory.Hecke.Constructible
import Canon.RepresentationTheory.FiniteReductive.Symbol
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section

open CategoryTheory LaurentPolynomial TensorProduct

namespace Subgroup

variable {G : Type*} [Group G] (L : Subgroup G)

/-- `Z_L ⊆ N_L`: the elements of `N_L` that lie in `L` and act trivially on `L` by conjugation,
i.e. the centre of `L`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.1, unnumbered, p. 124.
Catalogue: rt-con-group-m-n-l-z-l-decomposition-w. -/
def centerInNormalizer : Subgroup (normalizer (L : Set G)) :=
  L.subgroupOf (normalizer (L : Set G)) ⊓ L.normalizerMonoidHom.ker

/-- `Z_L` is normal in `N_L`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.1, unnumbered, p. 124.
Catalogue: rt-con-group-m-n-l-z-l-decomposition-w. -/
instance : L.centerInNormalizer.Normal :=
  inferInstanceAs (L.subgroupOf (normalizer (L : Set G)) ⊓ L.normalizerMonoidHom.ker).Normal

/-- The group `M = N_L/Z_L`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.1, unnumbered, p. 124.
Catalogue: rt-con-group-m-n-l-z-l-decomposition-w. -/
abbrev NormalizerModCenter : Type _ := normalizer (L : Set G) ⧸ L.centerInNormalizer

/-- The natural map `M = N_L/Z_L → N_L/L` (the target is `W` in the source).
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.1, unnumbered, p. 124.
Catalogue: rt-con-group-m-n-l-z-l-decomposition-w. -/
def normalizerModCenterToQuotient :
    L.NormalizerModCenter →* normalizer (L : Set G) ⧸ L.subgroupOf (normalizer (L : Set G)) :=
  QuotientGroup.lift _ (QuotientGroup.mk' _) (by rw [QuotientGroup.ker_mk']; exact inf_le_left)

/-- The piece `M_w`, the inverse image of `w ∈ N_L/L` in `M`; `M_1 = L/Z_L = L_ad`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.1, unnumbered, p. 124.
Catalogue: rt-con-group-m-n-l-z-l-decomposition-w. -/
def normalizerModCenterPiece (w : normalizer (L : Set G) ⧸ L.subgroupOf (normalizer (L : Set G))) :
    Set L.NormalizerModCenter :=
  L.normalizerModCenterToQuotient ⁻¹' {w}

/-- Conjugation `M → Aut(L)`, `n Z_L ↦ (l ↦ n l n⁻¹)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.1, unnumbered, p. 124.
Catalogue: rt-con-group-m-n-l-z-l-decomposition-w. -/
def normalizerModCenterConj : L.NormalizerModCenter →* MulAut L :=
  QuotientGroup.lift _ L.normalizerMonoidHom inf_le_right

end Subgroup

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `τ_k = w₀^{J∪k} w₀^J`, for `J, k ⊆ S` with `W_J`, `W_{J∪k}` finite.
See more: Lusztig, *Hecke algebras with unequal parameters*, §25.1, unnumbered, p. 122.
Catalogue: rt-con-involutions-k-attached-k-k. -/
def relativeLongestElement (J k : Set B) (hJk : Finite (cs.parabolicSubgroup (J ∪ k)))
    (hJ : Finite (cs.parabolicSubgroup J)) : W :=
  cs.parabolicLongestElement (J ∪ k) hJk * cs.parabolicLongestElement J hJ

end CoxeterSystem

namespace LusztigSymbol

/-- Symbols have decidable equality (both rows are equal), so sets of symbols form a `Finset`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.15, p. 111.
Catalogue: rt-con-parabolic-induction-symbols-s-k-x-w-l-w-n. -/
instance : DecidableEq LusztigSymbol := fun Λ Λ' ↦
  decidable_of_iff (Λ.top = Λ'.top ∧ Λ.bottom = Λ'.bottom) LusztigSymbol.ext_iff.symm

/-- The choices `(X, Y)` of `k` largest entries of a symbol `Λ`: `X ⊆ Λ.top`,
`Y ⊆ Λ.bottom`, `|X| + |Y| = k`, and no entry outside `X, Y` exceeds one inside.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.15, p. 111.
Catalogue: rt-con-parabolic-induction-symbols-s-k-x-w-l-w-n. -/
def largestEntriesChoices (k : ℕ) (Λ : LusztigSymbol) : Finset (Finset ℕ × Finset ℕ) :=
  (Λ.top.powerset ×ˢ Λ.bottom.powerset).filter fun XY ↦ XY.1.card + XY.2.card = k ∧
    ∀ x ∈ XY.1 ∪ XY.2, ∀ z ∈ (Λ.top \ XY.1) ∪ (Λ.bottom \ XY.2), z ≤ x

/-- The symbols of `SyN_{a,b;n}` attached to `sgn_k ⊠ [Λ']` (`Λ' ∈ SyN_{a,b;l}`, `n = k + l`): raise
the `k` largest entries of `Λ'` by `a`; two symbols `Λ^I, Λ^II` if those entries are not unique.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.15, p. 111.
Catalogue: rt-con-parabolic-induction-symbols-s-k-x-w-l-w-n. -/
def inducedFromParabolic (a k : ℕ) (Λ : LusztigSymbol) : Finset LusztigSymbol :=
  (Λ.largestEntriesChoices k).image fun XY ↦
    ⟨Λ.top \ XY.1 ∪ XY.1.image (· + a), Λ.bottom \ XY.2 ∪ XY.2.image (· + a)⟩

end LusztigSymbol

namespace CoxeterSystem

variable {B W H G : Type} [Group W] [Group G] [Ring H] [Algebra ℤ[T;T⁻¹] H] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (t c : Module.Basis W ℤ[T;T⁻¹] H) (e : W ≃* G)

/-- The element `h†` of `H` at `v = 1`, in `ℂ[W]`, for the standard basis `t = (T_w)`: since
`T_w† = sgn(w) T_{w⁻¹}⁻¹`, it is `Σ_w sgn(w) p_w(1) w` for `h = Σ_w p_w T_w`. Here `W` is identified
with `G` by `e`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.9, p. 82; §20.1, p. 93.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x. -/
def daggerAtOne (h : H) : MonoidAlgebra ℂ G :=
  (t.repr h).sum fun w p ↦
    MonoidAlgebra.single (e w) ((-1) ^ cs.length w * eval₂ (Int.castRingHom ℂ) 1 p)

/-- Lusztig's isomorphism `φ_C : ℂ[W] ≅ J_C`, for the standard basis `t = (T_w)` and the
Kazhdan–Lusztig basis `c = (c_w)` of `H`: it respects products, and it takes `c†_x` to the sum of
the `h_{x,d,z} n_d t_z` over the `d ∈ D` and the `z ∈ W` with `a(z) = a(d)`, all at `v = 1`. It is
the only such map, and it exists if `W` is finite and P1–P15 hold.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.9, p. 82; §20.1, p. 93.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x. -/
structure AsymptoticIso extends MonoidAlgebra ℂ G ≃ₗ[ℂ] c.AsymptoticRing ℂ where
  map_mul' (a b : MonoidAlgebra ℂ G) : toFun (a * b) = toFun a * toFun b
  map_daggerAtOne (x : W) : toFun (cs.daggerAtOne t e (c x)) =
    ∑ᶠ (d ∈ c.distinguishedInvolutions (t.coord 1)) (z ∈ {z | c.lusztigA z = c.lusztigA d}),
      (eval₂ (Int.castRingHom ℂ) 1 (c.structureConst x d z) *
        c.lusztigDeltaCoeff (t.coord 1) d : ℂ) • c.asymptoticBasis ℂ z

/-- `W` as its own parabolic subgroup, the one of all simple reflections.
See more: Lusztig, *Hecke algebras with unequal parameters*, §23.2, p. 117.
Catalogue: rt-con-surjection-omega-w-connected-components-g-w-two-sided-cells. -/
def equivParabolicUniv : W ≃* cs.parabolicSubgroup Set.univ :=
  Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr
    (by rw [parabolicSubgroup, Set.image_univ, cs.subgroup_closure_range_simple]))

end CoxeterSystem

namespace FDRep

variable {B W H G : Type} [Group W] [Ring H] [Algebra ℤ[T;T⁻¹] H] [Group G]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {t c : Module.Basis W ℤ[T;T⁻¹] H} {e : W ≃* G}
  (φ : cs.AsymptoticIso t c e)

/-- `E♠`: the `J_C`-module on the space of `E` where `j ∈ J_C` acts as `φ_C⁻¹(j) ∈ C[W]` acts on
`E`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.2, p. 93.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x. -/
def asymptoticAction (E : FDRep ℂ G) : c.AsymptoticRing ℂ →ₗ[ℂ] Module.End ℂ E :=
  (Representation.asAlgebraHom E.ρ).toLinearMap ∘ₗ φ.toLinearEquiv.symm.toLinearMap

/-- `E_v = C(v) ⊗_C E♠` with its `J_{C(v)}`-module structure: `t_w` acts as `1 ⊗ (t_w on E♠)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.2, p. 93.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x. -/
def asymptoticActionRatFunc (E : FDRep ℂ G) :
    c.AsymptoticRing (RatFunc ℂ) →ₗ[RatFunc ℂ] Module.End (RatFunc ℂ) (RatFunc ℂ ⊗[ℂ] E) :=
  (c.asymptoticBasis (RatFunc ℂ)).constr (RatFunc ℂ) fun w ↦
    (E.asymptoticAction φ (c.asymptoticBasis ℂ w)).baseChange (RatFunc ℂ)

/-- `E ∼LR x`: some `t_y` with `y` in the two-sided cell of `x` acts nonzero on `E♠`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.2, p. 93.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x. -/
def IsCellRelated (E : FDRep ℂ G) (x : W) : Prop :=
  ∃ y ∈ cs.klTwoSidedCell c x, E.asymptoticAction φ (c.asymptoticBasis ℂ y) ≠ 0

/-- `E ∼LR E'`: `E ∼LR x` and `E' ∼LR x` for some `x ∈ W`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.2, p. 93.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x. -/
def IsCellRelatedPair (E E' : FDRep ℂ G) : Prop :=
  ∃ x, E.IsCellRelated φ x ∧ E'.IsCellRelated φ x

/-- The set of `x ∈ W` with `E ∼LR x` (for simple `E`, under P1–P15, the two-sided cell of `E`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §23.2, p. 117.
Catalogue: rt-con-surjection-omega-w-connected-components-g-w-two-sided-cells. -/
def twoSidedCellOf (E : FDRep ℂ G) : Set W :=
  {x | E.IsCellRelated φ x}

/-- The graph on `Irr G` joining `E ≠ E'` when both occur in some `x ∈ C`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §23.1, p. 116.
Catalogue: rt-con-graph-g-w-simple-w-modules-joined-co-occurrence-constructibl. -/
def cooccurrenceGraph (C : Set (GrothendieckSpace G)) : SimpleGraph (Irr G) where
  Adj E E' := E ≠ E' ∧ ∃ x ∈ C, x E ≠ 0 ∧ x E' ≠ 0
  symm := ⟨fun _ _ ⟨h, x, hx, h₁, h₂⟩ ↦ ⟨Ne.symm h, x, hx, h₂, h₁⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end FDRep

namespace CoxeterSystem

variable {B W H : Type} [Group W] [Ring H] [Algebra ℤ[T;T⁻¹] H] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (a : (I : Set B) → FDRep.Irr (cs.parabolicSubgroup I) → ℕ)

/-- The graph `G_W`: simple `W`-modules, `E ≠ E'` joined when both occur in some `E'' ∈ Con(W)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §23.1, p. 116.
Catalogue: rt-con-graph-g-w-simple-w-modules-joined-co-occurrence-constructibl. -/
def constructibleGraph : SimpleGraph (FDRep.Irr (cs.parabolicSubgroup Set.univ)) :=
  FDRep.cooccurrenceGraph (cs.constructibleSet a)

/-- `ω_W : G̃_W → c_W`: a component `Γ` goes to the `x` with `E ∼LR x` for some `E ∈ Γ`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §23.2, p. 117.
Catalogue: rt-con-surjection-omega-w-connected-components-g-w-two-sided-cells. -/
def cellOfComponent {t c : Module.Basis W ℤ[T;T⁻¹] H}
    (φ : cs.AsymptoticIso t c cs.equivParabolicUniv)
    (Γ : (cs.constructibleGraph a).ConnectedComponent) : Set W :=
  {x | ∃ E, (cs.constructibleGraph a).connectedComponentMk E = Γ ∧ E.rep.IsCellRelated φ x}

end CoxeterSystem
