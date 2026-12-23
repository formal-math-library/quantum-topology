import Canon.Topology.Sheaves.Constructible
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Topology.LocallyClosed

/-!
# µ-stratifications

A µ-stratification of the complex points of a scheme is chosen to describe the sheaves with singular
support in a given conical Lagrangian: on the strata they are locally constant. This rests on one
property, that extending a locally constant sheaf from a stratum by the derived direct image and
restricting it to another stratum gives locally constant cohomology sheaves.

## Main definitions

* `TopCat.MuStratification k X IsStratum conormal N`: a stratification of `X` with this property,
  adapted to `N`.
-/

universe u

namespace TopCat

/-- A **µ-stratification** of `X = Y(ℂ)` adapted to `N ⊆ T = T*Y(ℂ)`, by the properties for which the
source chooses it: a finite partition of `X` into nonempty locally closed strata which are admissible
(`IsStratum`; in the source the sets `Y_i(ℂ)` of locally closed smooth subvarieties `Y_i ⊆ Y`) and
satisfy the frontier condition, such that `N` lies in the union of the conormals `conormal (Y_i)`, and
such that for all strata `Y₁` and `Y₂` with `Y₂` in the closure of `Y₁`, every locally constant sheaf
`F` of vector spaces over `k` on `Y₁` and every `n`, the sheaf `j₂^* Rⁿ j₁_* F` on `Y₂` is locally
constant, where `j₁` and `j₂` are the inclusions of the strata.

See more: agkrrv-restricted-variation p.328
Convention: the last clause stands in place of the condition of Kashiwara and Schapira on the conormals of two strata, from which the source derives it; for strata `Y₂` outside the closure of `Y₁` the sheaves vanish. -/
structure MuStratification (k : Type u) [Field k] (X : TopCat.{u}) (IsStratum : Set X → Prop)
    {T : Type u} (conormal : Set X → Set T) (N : Set T) where
  /-- The index set of the strata. -/
  ι : Type u
  finite : Finite ι
  /-- The strata. -/
  stratum : ι → Set X
  nonempty : ∀ i, (stratum i).Nonempty
  isLocallyClosed : ∀ i, IsLocallyClosed (stratum i)
  isStratum : ∀ i, IsStratum (stratum i)
  pairwiseDisjoint : Pairwise fun i j => Disjoint (stratum i) (stratum j)
  iUnion_eq : ⋃ i, stratum i = Set.univ
  frontier : ∀ i j, (closure (stratum i) ∩ stratum j).Nonempty → stratum j ⊆ closure (stratum i)
  subset_conormal : N ⊆ ⋃ i, conormal (stratum i)
  isLocallyConstant : ∀ i₁ i₂, stratum i₂ ⊆ closure (stratum i₁) →
    ∀ F : (TopCat.of (stratum i₁)).Sheaf (ModuleCat.{u} k), F.IsLocallyConstant → ∀ n : ℕ,
      ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{u} k)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).rightDerived n).obj F) :
          (TopCat.of (stratum i₂)).Sheaf (ModuleCat.{u} k)).IsLocallyConstant

end TopCat
