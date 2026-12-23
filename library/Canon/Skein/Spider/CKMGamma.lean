/-
The functor from the spider of `SL_n` webs to representations of `U_q(sl_n)`.
-/
import Canon.QuantumGroup.ExteriorPower
import Canon.Skein.Spider.CKMWeb
import Canon.Skein.Spider.TensorWord
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Functors that interpret `SL_n` webs by quantum exterior powers

A strand `k⁺` stands for the `k`-th quantum exterior power and `k⁻` for its dual, a merge for the
wedge, a split for the comultiplication, a tag for the pairing of complementary degrees, and the
cups and caps for the pairings and copairings of the pivotal structure of `U_q(sl_n)`.

## Main definitions

* `Skein.CKM.Spider.mergeHom`, `splitHom`, `splitTop`, `tagHom`: the generating morphisms.
* `Skein.CKM.repSLn n q`: the representations isomorphic to tensor products of exterior powers
  and their duals.
* `Skein.CKM.GammaFunctor n q`: the linear monoidal functors with these values.
-/

open CategoryTheory MonoidalCategory PresentedBicategory TensorProduct QuantumGroup

namespace Skein.CKM

open PlanarWebSignature

section Generators

variable {n : ℕ} {K : Type} [CommRing K] (v : Kˣ)

/-- One layer is a web between its two boundary words. -/
theorem layer_mem {x y : List (signature n).Colour} (l : List (signature n).Colour)
    (p : (signature n).Piece) (r : List (signature n).Colour) (hx : l ++ p.dom ++ r = x)
    (hy : l ++ p.cod ++ r = y) : layer K l p r ∈ webSpan K x y :=
  ι_mem_cells ⟨rfl, rfl, hx.symm, hy⟩

/-- The object `k⁺`. -/
abbrev Spider.up (k : Label n) : Spider n v :=
  PlanarWebCategory.ofColour _ (upward k)

/-- The object `k⁻`. -/
abbrev Spider.down (k : Label n) : Spider n v :=
  PlanarWebCategory.ofColour _ (downward k)

variable (K) in
/-- The tag with the distinguished side on the right is a web from `k⁺` to `(n - k)⁻`. -/
theorem tagWebRight_mem (k : Label n) :
    tagWebRight K k ∈ webSpan K [upward k] [downward k.compl] :=
  mul_mem_cells (layer_mem _ _ _ rfl rfl)
    (layer_mem _ _ _ (by simp [Piece.dom, Piece.cod, signature, VertexKind.baseLegs,
      VertexKind.arity, Label.compl_compl]; rfl) rfl)

variable (K) in
/-- The picture of `Spider.mergeHom` is a web between its two boundary words. -/
theorem mergeHom_mem (k l : Label n) (h : k.1 + l.1 < n) :
    mergeWeb K k.1 l.1 ∈ webSpan K [upward k, upward l] [upward (k.add l h)] := by
  rw [mergeWeb, if_neg (by omega), dif_pos ⟨k.2.1, l.2.1⟩, dif_pos h]
  exact mul_mem_cells (mul_mem_cells (layer_mem _ _ _ rfl rfl)
    (layer_mem _ _ _ (by simp [Piece.dom, Piece.cod, signature, VertexKind.baseLegs]; rfl) rfl))
    (layer_mem _ _ _ rfl rfl)

/-- The merge `k⁺ ⊗ l⁺ ⟶ (k + l)⁺`. -/
def Spider.mergeHom (k l : Label n) (h : k.1 + l.1 < n) :
    Spider.up v k ⊗ Spider.up v l ⟶ Spider.up v (k.add l h) :=
  PlanarWebCategory.homMk (mergeWeb K k.1 l.1) (mergeHom_mem K k l h)

variable (K) in
/-- The picture of `Spider.splitHom` is a web between its two boundary words. -/
theorem splitHom_mem (k l : Label n) (h : k.1 + l.1 < n) :
    splitWeb K k.1 l.1 ∈ webSpan K [upward (k.add l h)] [upward k, upward l] := by
  rw [splitWeb, if_neg (by omega), dif_pos ⟨k.2.1, l.2.1⟩, dif_pos h]
  exact mul_mem_cells (layer_mem _ _ _ rfl rfl) (layer_mem _ _ _ rfl rfl)

/-- The split `(k + l)⁺ ⟶ k⁺ ⊗ l⁺`. -/
def Spider.splitHom (k l : Label n) (h : k.1 + l.1 < n) :
    Spider.up v (k.add l h) ⟶ Spider.up v k ⊗ Spider.up v l :=
  PlanarWebCategory.homMk (splitWeb K k.1 l.1) (splitHom_mem K k l h)

variable (K) in
/-- The picture of `Spider.splitTop` is a web between its two boundary words. -/
theorem splitTop_mem (k : Label n) :
    splitWeb K k.1 k.compl.1 ∈ webSpan K [] [upward k, upward k.compl] := by
  have hk := k.2
  have hc : k.compl.1 = n - k.1 := rfl
  rw [splitWeb, if_neg (by omega), dif_pos ⟨k.2.1, k.compl.2.1⟩, dif_neg (by omega),
    dif_pos ⟨k.2.2, k.compl.2.2⟩]
  refine mul_mem_cells (layer_mem _ _ _ rfl rfl) ?_
  refine whisk_left_mem_cells [upward k] (mul_mem_cells (layer_mem _ _ _ rfl rfl)
    (layer_mem _ _ _ ?_ rfl))
  simp [Piece.dom, Piece.cod, signature, VertexKind.baseLegs, VertexKind.arity,
    Label.compl_compl]
  rfl

/-- The split of `n` into `k` and `n - k`: a cup followed by a tag. -/
def Spider.splitTop (k : Label n) :
    𝟙_ (Spider n v) ⟶ Spider.up v k ⊗ Spider.up v k.compl :=
  PlanarWebCategory.homMk (splitWeb K k.1 k.compl.1) (splitTop_mem K k)

/-- The tag `k⁺ ⟶ (n - k)⁻` with its distinguished side on the left. -/
def Spider.tagHom (k : Label n) : Spider.up v k ⟶ Spider.down v k.compl :=
  PlanarWebCategory.homMk (tagWeb K k)
    (mul_mem_cells (layer_mem _ _ _ rfl rfl) (layer_mem _ _ _ rfl rfl))

/-- The cup `𝟙 ⟶ k⁺ ⊗ k⁻`. -/
def Spider.cupUp (k : Label n) : 𝟙_ (Spider n v) ⟶ Spider.up v k ⊗ Spider.down v k :=
  PlanarWebCategory.cup _ (upward k)

/-- The cup `𝟙 ⟶ k⁻ ⊗ k⁺`. -/
def Spider.cupDown (k : Label n) : 𝟙_ (Spider n v) ⟶ Spider.down v k ⊗ Spider.up v k :=
  PlanarWebCategory.cup _ (downward k)

/-- The cap `k⁺ ⊗ k⁻ ⟶ 𝟙`. -/
def Spider.capUp (k : Label n) : Spider.up v k ⊗ Spider.down v k ⟶ 𝟙_ (Spider n v) :=
  PlanarWebCategory.cap _ (upward k)

/-- The cap `k⁻ ⊗ k⁺ ⟶ 𝟙`. -/
def Spider.capDown (k : Label n) : Spider.down v k ⊗ Spider.up v k ⟶ 𝟙_ (Spider n v) :=
  PlanarWebCategory.cap _ (downward k)

end Generators

noncomputable section

variable {K : Type} [Field K] (n : ℕ) (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The representation of a strand: `Λ^k` for `k⁺` and its dual for `k⁻`. -/
def strandRep (c : (signature n).Colour) :
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n))) :=
  if c.2 = 1 then exteriorPower n q c.1.1 else Hopf.FDRep.dual (exteriorPower n q c.1.1)

/-- The category `Rep(SL_n)`: the representations of `U_q(sl_n)` isomorphic to a tensor product
of quantum exterior powers `Λ^k`, `1 ≤ k ≤ n - 1`, and of their duals, with all homomorphisms.

See more: ckm-webs-quantum-skew p.10
Convention: tensor products of duals too, which are tensor products of exterior powers up to isomorphism; closed under isomorphism. -/
def repSLn : ObjectProperty
    (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))) :=
  isTensorWord (strandRep n q)

/-- The functor `Γ_n` from the spider of `SL_n` webs to the representations of `U_q(sl_n)`, given
by the values that define it: a linear monoidal functor with identifications of `k⁺` with `Λ^k`
and of `k⁻` with its dual under which merge, split and tag become wedge, comultiplication and
pairing of complementary degrees, and the four cups and caps those of the pivotal structure of
`K_{2ρ}`.  A split of `n` is read through the basis vector of top degree.  One is constructed as
`Skein.CKM.modelGamma`, for every parameter that is not a root of unity.

See more: ckm-webs-quantum-skew p.12
Convention: `Γ_n` is the type of functors with the source's values on objects (up to chosen isomorphisms) and generators, so no realization enters; descent to the spider is the existence of a term, not a field; the right tag, the merge into `n` and the turned vertices take the values these force. -/
structure GammaFunctor where
  /-- The functor. -/
  functor : Spider n q ⥤
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))
  /-- Its monoidal structure. -/
  [monoidal : functor.Monoidal]
  /-- It is additive. -/
  [additive : functor.Additive]
  /-- It is linear. -/
  [linear : functor.Linear K]
  /-- `k⁺` is the exterior power. -/
  upIso (k : Label n) : functor.obj (Spider.up q k) ≅ exteriorPower n q k.1
  /-- `k⁻` is its dual. -/
  downIso (k : Label n) : functor.obj (Spider.down q k) ≅ Hopf.FDRep.dual (exteriorPower n q k.1)
  /-- A merge is the wedge. -/
  map_merge (k l : Label n) (h : k.1 + l.1 < n) :
    (((upIso k).inv ⊗ₘ (upIso l).inv) ≫ Functor.LaxMonoidal.μ functor _ _ ≫
      functor.map (Spider.mergeHom q k l h) ≫ (upIso (k.add l h)).hom).1 =
    exteriorPower.wedge q k.1 l.1
  /-- A split is the comultiplication. -/
  map_split (k l : Label n) (h : k.1 + l.1 < n) :
    ((upIso (k.add l h)).inv ≫ functor.map (Spider.splitHom q k l h) ≫
      Functor.OplaxMonoidal.δ functor _ _ ≫ ((upIso k).hom ⊗ₘ (upIso l).hom)).1 =
    exteriorPower.comultiply q k.1 l.1
  /-- A split of `n` is the comultiplication of the top basis vector. -/
  map_splitTop (k : Label n) :
    (Functor.LaxMonoidal.ε functor ≫ functor.map (Spider.splitTop q k) ≫
      Functor.OplaxMonoidal.δ functor _ _ ≫ ((upIso k).hom ⊗ₘ (upIso k.compl).hom)).1 (1 : K) =
    exteriorPower.comultiply q k.1 k.compl.1 (Finsupp.single ⟨Finset.univ, by
      rw [Finset.card_univ, Fintype.card_fin]; exact (Nat.add_sub_cancel' k.2.2.le).symm⟩ 1)
  /-- A tag is the pairing of complementary degrees. -/
  map_tag (k : Label n) :
    ((upIso k).inv ≫ functor.map (Spider.tagHom q k) ≫ (downIso k.compl).hom).1 =
    exteriorPower.complementPairing q k.1 k.compl.1
  /-- The cup with `k⁺` on the left is the copairing. -/
  map_cupUp (k : Label n) :
    Functor.LaxMonoidal.ε functor ≫ functor.map (Spider.cupUp q k) ≫
      Functor.OplaxMonoidal.δ functor _ _ ≫ ((upIso k).hom ⊗ₘ (downIso k).hom) =
    η_ (exteriorPower n q k.1) (exteriorPower n q k.1)ᘁ
  /-- The cap with `k⁻` on the left is the evaluation. -/
  map_capDown (k : Label n) :
    ((downIso k).inv ⊗ₘ (upIso k).inv) ≫ Functor.LaxMonoidal.μ functor _ _ ≫
      functor.map (Spider.capDown q k) ≫ Functor.OplaxMonoidal.η functor =
    ε_ (exteriorPower n q k.1) (exteriorPower n q k.1)ᘁ
  /-- The cup with `k⁻` on the left uses the inverse pivotal element. -/
  map_cupDown (k : Label n) :
    (Functor.LaxMonoidal.ε functor ≫ functor.map (Spider.cupDown q k) ≫
      Functor.OplaxMonoidal.δ functor _ _ ≫ ((downIso k).hom ⊗ₘ (upIso k).hom)).1 =
    exteriorPower.pivotCopairing q k.1
  /-- The cap with `k⁺` on the left uses the pivotal element. -/
  map_capUp (k : Label n) :
    (((upIso k).inv ⊗ₘ (downIso k).inv) ≫ Functor.LaxMonoidal.μ functor _ _ ≫
      functor.map (Spider.capUp q k) ≫ Functor.OplaxMonoidal.η functor).1 =
    exteriorPower.pivotPairing q k.1

/-- The monoidal structure of a functor of CKM type. -/
instance (Γ : GammaFunctor n q) : Γ.functor.Monoidal :=
  Γ.monoidal

/-- A functor of CKM type is additive. -/
instance (Γ : GammaFunctor n q) : Γ.functor.Additive :=
  Γ.additive

/-- A functor of CKM type is linear. -/
instance (Γ : GammaFunctor n q) : Γ.functor.Linear K :=
  Γ.linear

end

end Skein.CKM
