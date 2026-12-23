import Canon.RepresentationTheory.Homological.GroupCohomology.Restriction
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

universe u

open CategoryTheory

namespace Rep

variable (k G : Type u) [CommRing k] [Group G]

/-- A complete resolution of `G` (over `k`): a complex `⋯ → L₁ → L₀ → L₋₁ → L₋₂ → ⋯` of projective
`G`-modules, infinite in both directions and exact in every degree, whose differential
`d₀ : L₀ → L₋₁` factors as `L₀ ↠ k ↪ L₋₁` through the trivial module `k` (a surjective augmentation
`ε` followed by an injective `η`). Then `L_{≥0} → k` is a projective resolution of `k` and
`Ĥʳ(G,M) = Hʳ(Hom_G(L_•, M))` for all `r ∈ ℤ`.
Milne describes one explicit such complex in a single sentence, together with this
identity for the Tate groups.
Differences from that description, each a convention of this library. (a) Milne gives only that
sentence: the clauses of this structure (every `L_r` projective, exactness in every degree, `ε`
surjective, `η` injective, `d₀ = η ∘ ε`) are not stated there, and the identity is not
a clause of the structure. The sentence above that states the identity for a term of this
structure states what is expected; that the cohomology of `Hom_G(L_•, M)` is Mathlib's
`tateCohomology M r` is not a declaration of this library. (b) Milne speaks of one explicit
complex; this is the type of all complexes with those clauses. (c) The name "complete
resolution" is not part of that description. (d) WIDER carrier: Milne has `G`-modules (`k = ℤ`);
here `k` is any commutative ring and `G` any group.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Löh, Group Cohomology & Bounded Cohomology.
Catalogue: nt-con-complete-resolution. -/
structure CompleteResolution where
  /-- The complex `L_•`, homologically indexed by `ℤ` (`d : L_{r+1} → L_r`). -/
  L : ChainComplex (Rep.{u} k G) ℤ
  /-- Every `L_r` is a projective `G`-module. -/
  projective : ∀ r, Projective (L.X r)
  /-- `L_•` is exact in every degree. -/
  exactAt : ∀ r, L.ExactAt r
  /-- The augmentation `ε : L₀ → k`. -/
  ε : L.X 0 ⟶ trivial k G k
  /-- The coaugmentation `η : k → L₋₁`. -/
  η : trivial k G k ⟶ L.X (-1)
  /-- `ε` is surjective. -/
  epi_ε : Epi ε
  /-- `η` is injective. -/
  mono_η : Mono η
  /-- `d₀ = η ∘ ε`. -/
  d_zero : L.d 0 (-1) = ε ≫ η

variable {k G}

/-- The complex `Hom_G(L_•, M)` of `k`-modules: `Hom_G(L_r, M)` in degree `r`, with differential
`f ↦ f ∘ d_{r+1}` from degree `r` to degree `r + 1`. For a complete resolution `L`, its cohomology
in degree `r` is the Tate group `Ĥʳ(G,M)`: this is the identity Milne states for one
explicit complex; for a term of `CompleteResolution` it is expected and is not a
declaration of this library, as said there.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Löh, Group Cohomology & Bounded Cohomology.
Catalogue: nt-con-complete-resolution. -/
noncomputable abbrev homComplex (L : ChainComplex (Rep.{u} k G) ℤ) (M : Rep.{u} k G) :
    HomologicalComplex (ModuleCat k) (ComplexShape.down ℤ).symm :=
  (((linearYoneda k (Rep.{u} k G)).obj M).mapHomologicalComplex _).obj L.op

variable (L : ChainComplex (Rep.{u} k G) ℤ) (M : Rep.{u} k G) (H : Subgroup G)

/-- Restriction on the complex `Hom_G(L_•, M)`: a `G`-map `f : L_r → M` is regarded as an `H`-map
`Res L_r → Res M`. For the differences from the construction by dimension shifting, see
`CompleteResolution.tateRes`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.7.12; Sharifi, Algebraic Number
Theory, Proposition A.8.20; Sharifi, Group and Galois Cohomology.
Catalogue: nt-con-restriction-and-corestriction-maps. -/
noncomputable def homComplexRes : homComplex L M ⟶
    homComplex (((resFunctor H.subtype).mapHomologicalComplex _).obj L) (res H.subtype M) where
  f r := ModuleCat.ofHom ((resFunctor H.subtype).mapLinearMap k)
  comm' i j _ := by
    ext f
    exact ((resFunctor H.subtype).map_comp (L.d j i) f).symm

/-- Corestriction on the complex `Hom_H(L_•, M)` for `H` of finite index: an `H`-map
`f : L_r → M` goes to the `G`-map `x ↦ Σ_{g ∈ G/H} g·f(g⁻¹x)`, i.e. the `G`-map
`L_r → Ind_H^G(M)` adjoint to `f` followed by `φ ↦ Σ_s s·φ(s⁻¹)` (`Rep.coindNorm`). For the
differences from the construction by dimension shifting, see `CompleteResolution.tateRes`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.7.12; Sharifi, Algebraic Number
Theory, Proposition A.8.20; Sharifi, Group and Galois Cohomology.
Catalogue: nt-con-restriction-and-corestriction-maps. -/
noncomputable def homComplexCores [H.FiniteIndex] :
    homComplex (((resFunctor H.subtype).mapHomologicalComplex _).obj L) (res H.subtype M) ⟶
      homComplex L M where
  f r := ModuleCat.ofHom (Linear.rightComp k (L.X r) (M.coindNorm H) ∘ₗ
    (resCoindHomEquiv.{u} H.subtype (L.X r) (res H.subtype M)).toLinearMap)
  comm' i j _ := by
    ext f
    change L.d j i ≫ (resCoindHomEquiv.{u} H.subtype _ _ f ≫ M.coindNorm H) =
      resCoindHomEquiv.{u} H.subtype _ _ ((resFunctor H.subtype).map (L.d j i) ≫ f) ≫
        M.coindNorm H
    rw [← Category.assoc]
    congr 1
    exact ((resCoindAdjunction.{u} k H.subtype).homEquiv_naturality_left (L.d j i) f).symm

/-- Conjugation by `g ∈ G` on `H`-maps, for `H` normal: an `H`-map `f : Res A → Res B` goes to
`x ↦ g·f(g⁻¹·x)`, again an `H`-map because `g⁻¹Hg = H`. For
the differences from the construction by dimension shifting, see `CompleteResolution.tateRes`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.7.12; Sharifi, Algebraic Number
Theory, Proposition A.8.20; Sharifi, Group and Galois Cohomology.
Catalogue: nt-con-restriction-and-corestriction-maps. -/
noncomputable def resHomConj [H.Normal] (g : G) (A B : Rep.{u} k G) :
    (res H.subtype A ⟶ res H.subtype B) →ₗ[k] (res H.subtype A ⟶ res H.subtype B) where
  toFun f := ConcreteCategory.ofHom (C := Rep k H)
    ⟨B.ρ g ∘ₗ f.hom.toLinearMap ∘ₗ A.ρ g⁻¹, fun h => by
      ext x
      have hh : g⁻¹ * (h : G) * g⁻¹⁻¹ ∈ H := Subgroup.Normal.conj_mem ‹_› _ h.2 g⁻¹
      have hf := hom_comm_apply f ⟨_, hh⟩ (A.ρ g⁻¹ x)
      have hA : A.ρ g⁻¹ (A.ρ h x) = A.ρ (g⁻¹ * h * g⁻¹⁻¹) (A.ρ g⁻¹ x) := by
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
          inv_mul_cancel_right]
      have hB : B.ρ g (B.ρ (g⁻¹ * h * g⁻¹⁻¹) (f.hom (A.ρ g⁻¹ x))) =
          B.ρ h (B.ρ g (f.hom (A.ρ g⁻¹ x))) := by
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, inv_inv,
          ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      change B.ρ g (f.hom (A.ρ g⁻¹ (A.ρ h x))) = B.ρ h (B.ρ g (f.hom (A.ρ g⁻¹ x)))
      rw [hA]
      exact (congrArg (B.ρ g) hf).trans hB⟩
  map_add' f f' := by
    apply Rep.hom_ext
    ext x
    exact map_add (B.ρ g) _ _
  map_smul' c f := by
    apply Rep.hom_ext
    ext x
    exact map_smul (B.ρ g) c _

/-- Conjugation by `g ∈ G` on the complex `Hom_H(Res L_•, Res M)`, for `H` normal: the chain map
`f ↦ g·f(g⁻¹·)` in every degree (`Rep.resHomConj`); it commutes with the differential because
each `d` of `L` is a `G`-map. For the differences from the
construction by dimension shifting, see `CompleteResolution.tateRes`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.7.12; Sharifi, Algebraic Number
Theory, Proposition A.8.20; Sharifi, Group and Galois Cohomology.
Catalogue: nt-con-restriction-and-corestriction-maps. -/
noncomputable def homComplexConj [H.Normal] (g : G) :
    homComplex (((resFunctor H.subtype).mapHomologicalComplex _).obj L) (res H.subtype M) ⟶
      homComplex (((resFunctor H.subtype).mapHomologicalComplex _).obj L) (res H.subtype M) where
  f r := ModuleCat.ofHom (resHomConj H g (L.X r) M)
  comm' i j _ := by
    ext f
    apply Rep.hom_ext
    ext x
    exact congrArg (fun y => M.ρ g (Hom.hom f y)) (hom_comm_apply (L.d j i) g⁻¹ x).symm

namespace CompleteResolution

variable (P : CompleteResolution k G)

/-- The restriction `Res : Ĥʳ(G,M) → Ĥʳ(H,M)`, for every `r ∈ ℤ`, computed on a complete resolution
`L` of `G` (whose restriction is a complete resolution of `H`): the map induced on cohomology by
`Hom_G(L_•, M) ⊆ Hom_H(L_•, M)`.
Milne extends restriction, corestriction and the conjugation action to the Tate groups.
Differences from that construction, each a convention of this library; they hold alike for
`Rep.homComplexRes`, `Rep.homComplexCores`, `Rep.resHomConj`, `Rep.homComplexConj`, `tateRes`,
`tateCores` and `tateConj`. (a) ANOTHER construction: Milne obtains the maps by extending
those for ordinary cohomology through dimension shifting, as homomorphisms between the Tate
groups; that uses no complete resolution and none of the chain-level formulas used here (`f`
regarded as an `H`-map; `x ↦ Σ_{g ∈ G/H} g·f(g⁻¹x)`; `f ↦ g·f(g⁻¹·)`). The maps here go between
the homology groups of the complexes `Hom(L_•, M)`, not between Mathlib's `tateCohomology`;
that they agree with Milne's maps is not a declaration of this library. (b) WIDER carrier:
Milne works in a narrower setting; here `G` is any group, with `[H.FiniteIndex]` for `Cor`
and `[H.Normal]` for the conjugation. (c) `tateConj` is one map for each `g ∈ G`; Milne
speaks of an action, and that the maps here form an action that factors through `G/H` is not a
declaration of this library.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.7.12; Sharifi, Algebraic Number
Theory, Proposition A.8.20; Sharifi, Group and Galois Cohomology.
Catalogue: nt-con-restriction-and-corestriction-maps. -/
noncomputable def tateRes (r : ℤ) : (homComplex P.L M).homology r ⟶
    (homComplex (((resFunctor H.subtype).mapHomologicalComplex _).obj P.L)
      (res H.subtype M)).homology r :=
  HomologicalComplex.homologyMap (homComplexRes P.L M H) r

/-- The corestriction `Cor : Ĥʳ(H,M) → Ĥʳ(G,M)`, for every `r ∈ ℤ` and `H` of finite index,
computed on a complete resolution `L` of `G`: the map induced on cohomology by the transfer
`Hom_H(L_•, M) → Hom_G(L_•, M)`, `f ↦ Σ_{g ∈ G/H} g f g⁻¹`. A standard treatment describes corestriction
on the Tate groups but gives no such formula: see the differences from that treatment at `tateRes`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.7.12; Sharifi, Algebraic Number
Theory, Proposition A.8.20; Sharifi, Group and Galois Cohomology.
Catalogue: nt-con-restriction-and-corestriction-maps. -/
noncomputable def tateCores [H.FiniteIndex] (r : ℤ) :
    (homComplex (((resFunctor H.subtype).mapHomologicalComplex _).obj P.L)
      (res H.subtype M)).homology r ⟶ (homComplex P.L M).homology r :=
  HomologicalComplex.homologyMap (homComplexCores P.L M H) r

/-- The natural action of `g ∈ G` on `Ĥʳ(H,M)`, for `H` normal and every `r ∈ ℤ`, computed on a
complete resolution `L` of `G`: the map induced on cohomology by conjugation `f ↦ g·f(g⁻¹·)` on
`Hom_H(L_•, M)` (`Rep.homComplexConj`). Elements of `H` act trivially, so this is an action
of `G/H`. A standard treatment describes this action in words and gives no formula; see the differences
from that treatment listed at `tateRes` (item (c): the previous sentence states what is expected,
not a declaration of this library).
Original citation: Milne, Class Field Theory, Chapter II.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.7.12; Sharifi, Algebraic Number
Theory, Proposition A.8.20; Sharifi, Group and Galois Cohomology.
Catalogue: nt-con-restriction-and-corestriction-maps. -/
noncomputable def tateConj [H.Normal] (g : G) (r : ℤ) :
    (homComplex (((resFunctor H.subtype).mapHomologicalComplex _).obj P.L)
      (res H.subtype M)).homology r ⟶
    (homComplex (((resFunctor H.subtype).mapHomologicalComplex _).obj P.L)
      (res H.subtype M)).homology r :=
  HomologicalComplex.homologyMap (homComplexConj P.L M H g) r

end CompleteResolution

/-- The Herbrand quotient `h(M) = |Ĥ⁰(G,M)| / |Ĥ¹(G,M)|` of a `G`-module `M`, `G` finite cyclic,
as usually defined. The denominator is the Tate group in degree `1`, as usual,
not `Ĥ⁻¹`; the two have the same order for a finite cyclic group by the periodicity of the Tate
groups, which is not used here.
It is meaningful when both Tate groups are finite; otherwise (junk value) it is `0`, since an
infinite group has `Nat.card = 0`. A genuine Herbrand quotient is a positive rational.
Wider than the usual definition, a convention of this library: the usual definition gives `h(M)` only under a
finiteness condition; here the function is total, the condition is not asked, and the value `0`
where a Tate group is infinite is not a value of the usual definition.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sharifi, Group and Galois Cohomology, Definition 1.10.4.
Catalogue: nt-def-herbrand-quotient-2. -/
noncomputable def herbrandQuotient {C : Type} [Group C] [Fintype C] [IsCyclic C] (M : Rep ℤ C) :
    ℚ :=
  (Nat.card (tateCohomology M 0) : ℚ) / Nat.card (tateCohomology M 1)

end Rep
