import Canon.RepresentationTheory.FiniteReductive.Symbol.Stable
import Canon.RepresentationTheory.Hecke.Constructible
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset

noncomputable section

open Equiv

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- `Z^r`: the subsets `Y ⊆ Z` of cardinality `(M - r)/2`, `M = |Z|`, i.e. with `2|Y| + r = M`
(empty unless `r ≤ M` and `r ≡ M mod 2`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.19, p. 112.
Catalogue: rt-def-r-admissible-involution-totally-ordered-finite-set. -/
def corankSubsets (Z : Finset α) (r : ℕ) : Finset (Finset α) :=
  Z.powerset.filter fun Y ↦ 2 * Y.card + r = Z.card

/-- `ι` is an `r`-admissible involution of `Z`: either `|Z| = r` and `ι` is the identity, or there
are `z < z'` consecutive in `Z` with `ι z = z'`, `ι z' = z`, such that the involution
`ι * swap z z'` induced on `Z - {z, z'}` is `r`-admissible. Points outside `Z` are fixed.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.19, p. 112.
Catalogue: rt-def-r-admissible-involution-totally-ordered-finite-set. -/
inductive IsAdmissibleInvolution (r : ℕ) : Finset α → Perm α → Prop
  /-- `M = r`: the identity, which has exactly `r` fixed points on `Z`. -/
  | base {Z : Finset α} (hZ : Z.card = r) : IsAdmissibleInvolution r Z 1
  /-- `M > r`: remove a pair of consecutive elements exchanged by `ι`. -/
  | step {Z : Finset α} {ι : Perm α} {z z' : α} (hz : z ∈ Z) (hz' : z' ∈ Z) (hlt : z < z')
      (hcons : ∀ y ∈ Z, ¬(z < y ∧ y < z')) (hιz : ι z = z') (hιz' : ι z' = z)
      (h : IsAdmissibleInvolution r ((Z.erase z).erase z') (ι * swap z z')) :
      IsAdmissibleInvolution r Z ι

/-- `Inv_r(Z)`: the set of `r`-admissible involutions of `Z`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.19, p. 112.
Catalogue: rt-def-r-admissible-involution-totally-ordered-finite-set. -/
def admissibleInvolutions (Z : Finset α) (r : ℕ) : Set (Perm α) :=
  {ι | Z.IsAdmissibleInvolution r ι}

/-- Membership in `Inv_r(Z)` is `r`-admissibility.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.19, p. 112.
Catalogue: rt-def-r-admissible-involution-totally-ordered-finite-set. -/
@[simp]
theorem mem_admissibleInvolutions {Z : Finset α} {r : ℕ} {ι : Perm α} :
    ι ∈ Z.admissibleInvolutions r ↔ Z.IsAdmissibleInvolution r ι :=
  Iff.rfl

/-- `S_ι`: the subsets `Y ⊆ Z` containing no fixed point of `ι` and exactly one element of each
non-trivial orbit `{x, ι x}`. For `ι ∈ Inv_r(Z)` it is a subset of `Z^r` with `2^{(M-r)/2}`
elements.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.19, p. 112.
Catalogue: rt-con-subset-s-iota-z-r-attached-r-admissible-involution. -/
def involutionSections (Z : Finset α) (ι : Perm α) : Finset (Finset α) :=
  Z.powerset.filter fun Y ↦ ∀ x ∈ Z, (ι x = x → x ∉ Y) ∧ (ι x ≠ x → (x ∈ Y ↔ ι x ∉ Y))

/-- The graph with vertex set `Z^r` in which distinct `Y`, `Y'` are joined if and only if
`Y, Y' ∈ S_ι` for some `ι ∈ Inv_r(Z)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.21, p. 112.
Catalogue: rt-con-graph-z-r-joining-subsets-sharing-admissible-involution. -/
def admissibleInvolutionGraph (Z : Finset α) (r : ℕ) : SimpleGraph (Z.corankSubsets r) where
  Adj Y Y' := Y ≠ Y' ∧ ∃ ι ∈ Z.admissibleInvolutions r,
    (Y : Finset α) ∈ Z.involutionSections ι ∧ (Y' : Finset α) ∈ Z.involutionSections ι
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hι, hY, hY'⟩ ↦ ⟨hι, hY', hY⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end Finset

namespace LusztigSymbol

variable {W : Type} [Group W]

/-- `c(Z̃, ι) = ⊕_{Y ∈ S_ι} [Λ_Y] ∈ K(W)` for `b' = 0`, where `Z` is the set of singles of `Z̃`,
`Λ_Y = ofSingles Z̃ Y` and `simpleOf Λ = [Λ]` is the simple `W`-module attached to a symbol.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.23, p. 113.
Catalogue: rt-con-representation-c-attached-admissible-involution. -/
def constructibleOfInvolution (simpleOf : LusztigSymbol → FDRep.Irr W) (Z : Multiset ℕ)
    (ι : Perm ℕ) : FDRep.GrothendieckSpace W :=
  ∑ Y ∈ (singles Z).involutionSections ι, Finsupp.single (simpleOf (ofSingles Z Y)) 1

variable {W' : Type} [Group W']

/-- `c(Z̃, ι) ∈ K(W')` on a subgroup `φ : W' →* W` (the source: the kernel `W'` of `χ_n`, `b = 0`,
`ι ∈ Inv_0(Z)`): the solution of `c ⊕ c = ⊕_{Y ∈ S_ι} [Λ_Y]|_{W'}`, i.e. half the sum.
Only the case `Z ≠ ∅` (`Z` the singles of `Z̃`) is realised. For `Z = ∅` the source's output is
the pair `[ᴵΛ]`, `[ᴵᴵΛ]` (`Λ = Λ^tr`), not realised here; the definition then returns
`(1/2)[Λ]|_{W'} = (1/2)([ᴵΛ] + [ᴵᴵΛ])`, which is not that output.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.26, p. 115.
Catalogue: rt-con-representation-c-kernel-subgroup-setting. -/
def constructibleOfInvolutionKernel (φ : W' →* W) (simpleOf : LusztigSymbol → FDRep.Irr W)
    (Z : Multiset ℕ) (ι : Perm ℕ) : FDRep.GrothendieckSpace W' :=
  (1 / 2 : ℂ) • ∑ Y ∈ (singles Z).involutionSections ι,
    FDRep.classOf ((Action.res _ φ).obj (simpleOf (ofSingles Z Y)).rep)

end LusztigSymbol
