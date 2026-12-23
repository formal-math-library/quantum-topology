import Canon.RepresentationTheory.Deligne.Symmetric
import Mathlib.CategoryTheory.Simple
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup

universe w u

/-- Matrices acting on column vectors `kⁿ` (restricted below to `GL_n`, `O_n`).
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-gln. -/
noncomputable def Matrix.vecRep (k : Type u) [Field k] (n : ℕ) :
    Representation k (Matrix (Fin n) (Fin n) k) (Fin n → k) :=
  Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom

namespace CategoryTheory

namespace PartitionDiagram
variable {n m : ℕ}

/-- `p` is a Brauer diagram (a perfect matching): every block has exactly two points.
See more: EGNO, Tensor categories, §9.12.3, unnumbered.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
def IsBrauer (p : PartitionDiagram n m) : Prop :=
  ∀ x, ∃ y, y ≠ x ∧ p x y ∧ ∀ z, p x z → z = x ∨ z = y

/-- Points of `[r₁, s₁] → [r₂, s₂]` (`V^{r₁} V*^{s₁}` below, `V^{r₂} V*^{s₂}`
above): `true` at strand tails (input `V`, output `V*`), `false` at heads.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
def walledSide (r₁ r₂ : ℕ) : Fin n ⊕ Fin m → Bool :=
  Sum.elim (fun i => decide ((i : ℕ) < r₁)) fun j => decide (r₂ ≤ (j : ℕ))

/-- A walled Brauer diagram: a Brauer diagram each strand of which joins a tail to a head.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
def IsWalled (r₁ r₂ : ℕ) (p : PartitionDiagram n m) : Prop :=
  p.IsBrauer ∧ ∀ x y, p x y → x ≠ y → walledSide r₁ r₂ x ≠ walledSide r₁ r₂ y

/-- `1_V ⊗ p : [r₁ + 1, s₁] → [r₂ + 1, s₂]`: a `V` strand on the left.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
@[instance_reducible]
def walledWhiskerLeft {r₁ s₁ r₂ s₂ : ℕ}
    (p : PartitionDiagram (r₁ + s₁) (r₂ + s₂)) :
    PartitionDiagram (r₁ + 1 + s₁) (r₂ + 1 + s₂) :=
  p.whiskerLeft.comap
    (Sum.map (Fin.cast (Nat.add_right_comm _ _ _)) (Fin.cast (Nat.add_right_comm _ _ _)))

/-- The points of `[a₁ + a₂, b₁ + b₂]` (`V^{a₁} V^{a₂} V*^{b₁} V*^{b₂}`) in the
order of `[a₁, b₁] ⊗ [a₂, b₂]` (`V^{a₁} V*^{b₁} V^{a₂} V*^{b₂}`): the block
`V^{a₂}` moved past `V*^{b₁}`.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
def walledShuffle (a₁ a₂ b₁ b₂ : ℕ) :
    Fin (a₁ + a₂ + (b₁ + b₂)) ≃ Fin (a₁ + b₁ + (a₂ + b₂)) :=
  finSumFinEquiv.symm.trans <| (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans <|
    (Equiv.sumSumSumComm _ _ _ _).trans <|
      (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

/-- `p ⊗ q : [a₁ + a₂, b₁ + b₂] → [c₁ + c₂, d₁ + d₂]`: the juxtaposition
`p.tensor q` with the points of both rows reordered by `walledShuffle` (union of tangles).
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
@[instance_reducible]
def walledTensor {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (p : PartitionDiagram (a₁ + b₁) (c₁ + d₁))
    (q : PartitionDiagram (a₂ + b₂) (c₂ + d₂)) :
    PartitionDiagram (a₁ + a₂ + (b₁ + b₂)) (c₁ + c₂ + (d₁ + d₂)) :=
  (p.tensor q).comap
    (Sum.map (walledShuffle a₁ a₂ b₁ b₂) (walledShuffle c₁ c₂ d₁ d₂))

/-- The symmetry `[r₁, s₁] ⊗ [r₂, s₂] → [r₂, s₂] ⊗ [r₁, s₁]`: the block swap
`braid`, read through `walledShuffle` on both rows (it swaps the `V`-blocks and the `V*`-blocks).
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
@[instance_reducible]
def walledBraid (r₁ s₁ r₂ s₂ : ℕ) :
    PartitionDiagram (r₁ + r₂ + (s₁ + s₂)) (r₂ + r₁ + (s₂ + s₁)) :=
  (braid (r₁ + s₁) (r₂ + s₂)).comap
    (Sum.map (walledShuffle r₁ r₂ s₁ s₂) (walledShuffle r₂ r₁ s₂ s₁))

/-- The permutation diagram of `σ`: input `i` joined to output `σ i`.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-simple-objects-x-of-rep-glt. -/
@[instance_reducible]
def ofPerm (σ : Equiv.Perm (Fin n)) : PartitionDiagram n n := Setoid.ker (Sum.elim σ id)
end PartitionDiagram

/-- Objects of the `k`-linear category with `Hom(X, Y)` free on the diagrams `p` with
`P X Y p` (`size X` points on `X`), composing as in `Rep(S_t)`: `t` per closed loop.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
structure DiagramCategory (k : Type u) [CommRing k] (t : k) {ι : Type} (size : ι → ℕ)
    (P : ∀ X Y : ι, PartitionDiagram (size X) (size Y) → Prop) where
  /-- The label `[r]` or `[r, s]`. -/
  as : ι

namespace DiagramCategory
variable {k : Type u} [CommRing k] {t : k} {ι : Type} {size : ι → ℕ}
  {P : ∀ X Y : ι, PartitionDiagram (size X) (size Y) → Prop}

/-- Admissible diagrams as a basis; stacking, with a factor `t` per removed closed loop.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
noncomputable instance : CategoryStruct.{u} (DiagramCategory k t size P) where
  Hom X Y := {p // P X.as Y.as p} →₀ k
  id X := (Finsupp.single (PartitionDiagram.identity (size X.as)) 1).subtypeDomain _
  comp f g := (PartitionDiagram.linComp (fun p q => t ^ p.loops q)
    (Finsupp.mapDomain Subtype.val f) (Finsupp.mapDomain Subtype.val g)).subtypeDomain _

/-- The hom groups: `k`-linear combinations of admissible diagrams.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
noncomputable instance (X Y : DiagramCategory k t size P) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup ({p // P X.as Y.as p} →₀ k))

/-- The hom modules: `k`-linear combinations of admissible diagrams.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
noncomputable instance (X Y : DiagramCategory k t size P) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k ({p // P X.as Y.as p} →₀ k))

/-- The morphism of a diagram `p` (zero when `p` is not admissible).
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
noncomputable def ofDiagram {X Y : DiagramCategory k t size P}
    (p : PartitionDiagram (size X.as) (size Y.as)) : X ⟶ Y :=
  (Finsupp.single p 1).subtypeDomain _

/-- `Σ aₚ φ(p)` for `f = Σ aₚ p`: a diagram operation (a whiskering) applied to morphisms.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
noncomputable def relabel {X Y X' Y' : DiagramCategory k t size P}
    (φ : PartitionDiagram (size X.as) (size Y.as) → PartitionDiagram (size X'.as) (size Y'.as))
    (f : X ⟶ Y) : X' ⟶ Y' :=
  (Finsupp.mapDomain φ (Finsupp.mapDomain Subtype.val f)).subtypeDomain _
end DiagramCategory

/-- Pre-Karoubian `Rep(O_t)`: objects `[r]`, morphisms spanned by Brauer diagrams (perfect
matchings of `r₁ + r₂` points), composed by concatenation, `t` per removed loop.
See more: EGNO, Tensor categories, §9.12.3, unnumbered.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
abbrev BrauerCategory (k : Type u) [CommRing k] (t : k) : Type :=
  DiagramCategory k t (fun n : ℕ => n) fun _ _ p => p.IsBrauer

/-- The Brauer algebra `B_m(t) = End([m])` in `Rep(O_t)` (product `f ≫ g`).
See more: EGNO, Tensor categories, §9.12.3, unnumbered.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
abbrev BrauerAlgebra (k : Type u) [CommRing k] (t : k) (m : ℕ) : Type u :=
  (⟨m⟩ : BrauerCategory k t) ⟶ ⟨m⟩

namespace BrauerCategory
variable {k : Type u} [CommRing k] {t : k}

/-- `f ⊗ g : [r₁ + r₂] → [r₁' + r₂']`: juxtaposition of diagrams (union of tangles),
extended bilinearly.
See more: EGNO, Tensor categories, §9.12.3, unnumbered.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
noncomputable def tensorHom {X₁ Y₁ X₂ Y₂ : BrauerCategory k t} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    (⟨X₁.as + X₂.as⟩ : BrauerCategory k t) ⟶ ⟨Y₁.as + Y₂.as⟩ :=
  ((Finsupp.mapDomain Subtype.val f).sum fun p a => (Finsupp.mapDomain Subtype.val g).sum
    fun q b => Finsupp.single (p.tensor q) (a * b)).subtypeDomain _

/-- The symmetry `[r₁] ⊗ [r₂] → [r₂] ⊗ [r₁]`: the block swap `PartitionDiagram.braid`.
See more: EGNO, Tensor categories, §9.12.3, unnumbered.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
noncomputable def braiding (X Y : BrauerCategory k t) :
    (⟨X.as + Y.as⟩ : BrauerCategory k t) ⟶ ⟨Y.as + X.as⟩ :=
  DiagramCategory.ofDiagram (PartitionDiagram.braid X.as Y.as)
end BrauerCategory

/-- Pre-Karoubian `Rep(GL_t)`: objects `[r, s]` (for `V^{⊗r} ⊗ V*^{⊗s}`), morphisms spanned by
walled Brauer diagrams, composed by concatenation, `t` per removed loop; unit `[0, 0]`.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
abbrev WalledBrauerCategory (k : Type u) [CommRing k] (t : k) : Type :=
  DiagramCategory k t (fun X : ℕ × ℕ => X.1 + X.2) fun X Y p => p.IsWalled X.1 Y.1

namespace WalledBrauerCategory
variable {k : Type u} [CommRing k] {t : k}

/-- `f ⊗ g : [r₁ + r₂, s₁ + s₂] → [r₁' + r₂', s₁' + s₂']`: `walledTensor`,
extended bilinearly.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
noncomputable def tensorHom {X₁ Y₁ X₂ Y₂ : WalledBrauerCategory k t} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    (⟨(X₁.as.1 + X₂.as.1, X₁.as.2 + X₂.as.2)⟩ : WalledBrauerCategory k t) ⟶
      ⟨(Y₁.as.1 + Y₂.as.1, Y₁.as.2 + Y₂.as.2)⟩ :=
  ((Finsupp.mapDomain Subtype.val f).sum fun p a => (Finsupp.mapDomain Subtype.val g).sum
    fun q b => Finsupp.single (p.walledTensor q) (a * b)).subtypeDomain _

/-- The symmetry `[r₁, s₁] ⊗ [r₂, s₂] → [r₂, s₂] ⊗ [r₁, s₁]`: the walled block
swap.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
noncomputable def braiding (X Y : WalledBrauerCategory k t) :
    (⟨(X.as.1 + Y.as.1, X.as.2 + Y.as.2)⟩ : WalledBrauerCategory k t) ⟶
      ⟨(Y.as.1 + X.as.1, Y.as.2 + X.as.2)⟩ :=
  DiagramCategory.ofDiagram (PartitionDiagram.walledBraid X.as.1 X.as.2 Y.as.1 Y.as.2)
end WalledBrauerCategory

/-- The walled Brauer algebra `B_{r,s}(t) = End([r, s])` in `Rep(GL_t)` (product `f ≫ g`).
See more: EGNO, Tensor categories, Remark 9.12.8.
Catalogue: qt-def-walled-brauer-algebra. -/
abbrev WalledBrauerAlgebra (k : Type u) [CommRing k] (t : k) (r s : ℕ) : Type u :=
  (⟨(r, s)⟩ : WalledBrauerCategory k t) ⟶ ⟨(r, s)⟩

open MonoidalCategory Limits

/-- Deligne's `Rep(GL_t)`, `t ∈ k`: a `k`-linear rigid symmetric monoidal Karoubian category
with an object `V` such that, for `[r, s] = V^{⊗r} ⊗ V*^{⊗s}`, `hom` identifies morphisms of
`WalledBrauerCategory k t` with those between the `[r, s]`, compatibly with composition,
with `V ⊗ -` and `- ⊗ V*`, with `β_{V,V}` (the crossing, also of the first two `V` strands of
`[r + 2, s]`) and `β_{V*,V*}` (of the last two `V*` strands of `[r, s + 2]`), and with
`coev_V`, `ev_V ∘ β` (cup, cap); so `hom` is monoidal. Every object is a retract of a
biproduct of objects `[r, s]`.
See more: EGNO, Tensor categories, §9.12.2, unnumbered, and Definition 9.12.9.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
structure DeligneCategory.GeneralLinear (k : Type w) [Field k] (t : k) where
  /-- The underlying category. -/
  D : Type u
  [category : Category.{u} D]
  [preadditive : Preadditive D]
  [linear : Linear k D]
  [monoidal : MonoidalCategory D]
  [monoidalPreadditive : MonoidalPreadditive D]
  [monoidalLinear : MonoidalLinear k D]
  [symmetric : SymmetricCategory D]
  [rigid : RigidCategory D]
  [hasFiniteBiproducts : HasFiniteBiproducts D]
  isIdempotentComplete : IsIdempotentComplete D
  /-- The tautological object `[1, 0]`. -/
  V : D
  hom (X Y : WalledBrauerCategory k t) : (X ⟶ Y) ≃ₗ[k]
    (tensorPow V X.as.1 ⊗ tensorPow Vᘁ X.as.2 ⟶ tensorPow V Y.as.1 ⊗ tensorPow Vᘁ Y.as.2)
  hom_id (X : WalledBrauerCategory k t) : hom X X (𝟙 X) = 𝟙 _
  hom_comp {X Y Z : WalledBrauerCategory k t} (f : X ⟶ Y) (g : Y ⟶ Z) :
    hom X Y f ≫ hom Y Z g = hom X Z (f ≫ g)
  whiskerLeft_hom {X Y : WalledBrauerCategory k t} (f : X ⟶ Y) :
    (α_ V _ _).hom ≫ V ◁ hom X Y f ≫ (α_ V _ _).inv = hom ⟨(X.as.1 + 1, X.as.2)⟩
      ⟨(Y.as.1 + 1, Y.as.2)⟩ (DiagramCategory.relabel PartitionDiagram.walledWhiskerLeft f)
  whiskerRight_hom {X Y : WalledBrauerCategory k t} (f : X ⟶ Y) :
    tensorPow V X.as.1 ◁ (tensorPowSuccIso Vᘁ X.as.2).inv ≫
      (α_ (tensorPow V X.as.1) (tensorPow Vᘁ X.as.2) Vᘁ).inv ≫ hom X Y f ▷ Vᘁ ≫
      (α_ _ _ _).hom ≫ tensorPow V Y.as.1 ◁ (tensorPowSuccIso Vᘁ Y.as.2).hom =
    hom ⟨(X.as.1, X.as.2 + 1)⟩ ⟨(Y.as.1, Y.as.2 + 1)⟩ (DiagramCategory.relabel
      (PartitionDiagram.whiskerRight (n := X.as.1 + X.as.2) (m := Y.as.1 + Y.as.2)) f)
  braiding_hom : hom ⟨(2, 0)⟩ ⟨(2, 0)⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap) =
    (ρ_ _).hom ≫ V ◁ (ρ_ V).hom ≫ (β_ V V).hom ≫ V ◁ (ρ_ V).inv ≫ (ρ_ _).inv
  braiding_whiskerRight_hom (r s : ℕ) : hom ⟨(r + 2, s)⟩ ⟨(r + 2, s)⟩
      (DiagramCategory.ofDiagram
        (PartitionDiagram.ofPerm
          (Equiv.swap ⟨0, by dsimp only; omega⟩ ⟨1, by dsimp only; omega⟩))) =
    ((α_ V V (tensorPow V r)).inv ≫ (β_ V V).hom ▷ tensorPow V r ≫ (α_ V V _).hom) ▷
      tensorPow Vᘁ s
  whiskerLeft_braidingDual_hom (r s : ℕ) : hom ⟨(r, s + 2)⟩ ⟨(r, s + 2)⟩
      (DiagramCategory.ofDiagram (PartitionDiagram.ofPerm
        (Equiv.swap ⟨r + s, by dsimp only; omega⟩ ⟨r + s + 1, by dsimp only; omega⟩))) =
    tensorPow V r ◁ ((tensorPowSuccIso Vᘁ (s + 1)).inv ≫
      (tensorPowSuccIso Vᘁ s).inv ▷ Vᘁ ≫
      (α_ _ Vᘁ Vᘁ).hom ≫ _ ◁ (β_ Vᘁ Vᘁ).hom ≫ (α_ _ Vᘁ Vᘁ).inv ≫
      (tensorPowSuccIso Vᘁ s).hom ▷ Vᘁ ≫ (tensorPowSuccIso Vᘁ (s + 1)).hom)
  coevaluation_hom : (λ_ (𝟙_ D)).hom ≫ η_ V Vᘁ ≫ ((ρ_ V).inv ⊗ₘ (ρ_ Vᘁ).inv) =
    hom ⟨(0, 0)⟩ ⟨(1, 1)⟩ (DiagramCategory.ofDiagram ⊤)
  evaluation_hom :
    ((ρ_ V).hom ⊗ₘ (ρ_ Vᘁ).hom) ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ ≫
      (λ_ (𝟙_ D)).inv =
      hom ⟨(1, 1)⟩ ⟨(0, 0)⟩ (DiagramCategory.ofDiagram ⊤)
  retract (Y : D) : ∃ (r : ℕ) (e : Fin r → ℕ × ℕ)
    (i : Y ⟶ ⨁ fun j => tensorPow V (e j).1 ⊗ tensorPow Vᘁ (e j).2)
    (π : (⨁ fun j => tensorPow V (e j).1 ⊗ tensorPow Vᘁ (e j).2) ⟶ Y), i ≫ π = 𝟙 Y

attribute [instance] DeligneCategory.GeneralLinear.category
  DeligneCategory.GeneralLinear.preadditive DeligneCategory.GeneralLinear.linear
  DeligneCategory.GeneralLinear.monoidal DeligneCategory.GeneralLinear.monoidalPreadditive
  DeligneCategory.GeneralLinear.monoidalLinear DeligneCategory.GeneralLinear.symmetric
  DeligneCategory.GeneralLinear.rigid DeligneCategory.GeneralLinear.hasFiniteBiproducts

/-- Deligne's `Rep(O_δ)`-type category with braiding sign `ε`: as `DeligneCategory.GeneralLinear`
with a self-dual `V`, `Hom(V^{⊗m}, V^{⊗n})` identified with `BrauerCategory k δ`, `coev`,
`ev` the cup and cap, and `β_{V,V} = ε · crossing`.
See more: EGNO, Tensor categories, Definition 9.12.12.
Catalogue: qt-def-deligne-categories-rep-ot-rep-sp2t. -/
structure DeligneCategory.OfBrauer (k : Type w) [Field k] (δ ε : k) where
  /-- The underlying category. -/
  D : Type u
  [category : Category.{u} D]
  [preadditive : Preadditive D]
  [linear : Linear k D]
  [monoidal : MonoidalCategory D]
  [monoidalPreadditive : MonoidalPreadditive D]
  [monoidalLinear : MonoidalLinear k D]
  [symmetric : SymmetricCategory D]
  [rigid : RigidCategory D]
  [hasFiniteBiproducts : HasFiniteBiproducts D]
  isIdempotentComplete : IsIdempotentComplete D
  /-- The tautological object `[1]`. -/
  V : D
  [selfDual : ExactPairing V V]
  hom (X Y : BrauerCategory k δ) : (X ⟶ Y) ≃ₗ[k] (tensorPow V X.as ⟶ tensorPow V Y.as)
  hom_id (X : BrauerCategory k δ) : hom X X (𝟙 X) = 𝟙 _
  hom_comp {X Y Z : BrauerCategory k δ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    hom X Y f ≫ hom Y Z g = hom X Z (f ≫ g)
  whiskerLeft_hom {X Y : BrauerCategory k δ} (f : X ⟶ Y) : V ◁ hom X Y f =
    hom ⟨X.as + 1⟩ ⟨Y.as + 1⟩ (DiagramCategory.relabel PartitionDiagram.whiskerLeft f)
  whiskerRight_hom {X Y : BrauerCategory k δ} (f : X ⟶ Y) :
    (tensorPowSuccIso V X.as).inv ≫ hom X Y f ▷ V ≫ (tensorPowSuccIso V Y.as).hom =
      hom ⟨X.as + 1⟩ ⟨Y.as + 1⟩ (DiagramCategory.relabel PartitionDiagram.whiskerRight f)
  braiding_hom : V ◁ (ρ_ V).hom ≫ (β_ V V).hom ≫ V ◁ (ρ_ V).inv =
    ε • hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap)
  coevaluation_hom : η_ V V ≫ V ◁ (ρ_ V).inv =
    hom ⟨0⟩ ⟨2⟩ (DiagramCategory.ofDiagram ⊤)
  evaluation_hom : V ◁ (ρ_ V).hom ≫ ε_ V V =
    hom ⟨2⟩ ⟨0⟩ (DiagramCategory.ofDiagram ⊤)
  retract (Y : D) : ∃ (r : ℕ) (e : Fin r → ℕ) (i : Y ⟶ ⨁ fun j => tensorPow V (e j))
    (π : (⨁ fun j => tensorPow V (e j)) ⟶ Y), i ≫ π = 𝟙 Y

attribute [instance] DeligneCategory.OfBrauer.category DeligneCategory.OfBrauer.preadditive
  DeligneCategory.OfBrauer.linear DeligneCategory.OfBrauer.monoidal
  DeligneCategory.OfBrauer.monoidalPreadditive DeligneCategory.OfBrauer.monoidalLinear
  DeligneCategory.OfBrauer.symmetric DeligneCategory.OfBrauer.rigid
  DeligneCategory.OfBrauer.hasFiniteBiproducts DeligneCategory.OfBrauer.selfDual

/-- Deligne's `Rep(O_t)`: loops `t`, braiding the crossing (so `dim V = t`).
See more: EGNO, Tensor categories, Definition 9.12.12.
Catalogue: qt-def-deligne-categories-rep-ot-rep-sp2t. -/
abbrev DeligneCategory.Orthogonal (k : Type w) [Field k] (t : k) :=
  DeligneCategory.OfBrauer.{w, u} k t 1

/-- Deligne's `Rep(Sp_{2t})`: `V = k^{2n}` with its skew form has loop `-2n` and braiding
`-crossing` (Rep(O_{-2t}) with the parity-twisted braiding), so `dim V = 2t`.
See more: EGNO, Tensor categories, Definition 9.12.12.
Catalogue: qt-def-deligne-categories-rep-ot-rep-sp2t. -/
abbrev DeligneCategory.Symplectic (k : Type w) [Field k] (t : k) :=
  DeligneCategory.OfBrauer.{w, u} k (-(2 * t)) (-1)

/-- The Young symmetriser `c_ν = Σ_{p ∈ R_ν, q ∈ C_ν} sgn(q) p q ∈ k[S_{|ν|}]` (cells
numbered by `Fintype.equivFin`; `R_ν`, `C_ν` keep rows, columns); `c_ν V^{⊗|ν|}` is `S^ν V`.
See more: EGNO, Tensor categories, §9.12.2, unnumbered (after Theorem 9.12.10).
Catalogue: qt-def-simple-objects-x-of-rep-glt. -/
noncomputable def youngSymmetrizer (k : Type u) [CommRing k] (ν : YoungDiagram) :
    Equiv.Perm (Fin (Fintype.card ν.cells)) →₀ k :=
  let c : Fin (Fintype.card ν.cells) → ℕ × ℕ := fun i =>
    ((Fintype.equivFin ν.cells).symm i).1
  ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm _ => ∀ i, (c (p i)).1 = (c i).1),
    ∑ q ∈ Finset.univ.filter (fun q : Equiv.Perm _ => ∀ i, (c (q i)).2 = (c i).2),
      Finsupp.single (p * q) ((Equiv.Perm.sign q : ℤ) : k)

namespace DeligneCategory.GeneralLinear
variable {k : Type w} [Field k] {t : k} (R : DeligneCategory.GeneralLinear.{w, u} k t)

/-- `X` is a summand of `S^ν V ⊗ S^μ V*`: `i ≫ (c_ν ⊗ c_μ) ≫ π = 1_X` via
`[|ν|, |μ|]`.
See more: EGNO, Tensor categories, §9.12.2, unnumbered (after Theorem 9.12.10).
Catalogue: qt-def-simple-objects-x-of-rep-glt. -/
def IsSchurSummand (X : R.D) (ν μ : YoungDiagram) : Prop :=
  ∃ (i : X ⟶ tensorPow R.V (Fintype.card ν.cells) ⊗
      tensorPow (R.V)ᘁ (Fintype.card μ.cells))
    (π : tensorPow R.V (Fintype.card ν.cells) ⊗
      tensorPow (R.V)ᘁ (Fintype.card μ.cells) ⟶ X),
    i ≫ R.hom ⟨(_, _)⟩ ⟨(Fintype.card ν.cells, Fintype.card μ.cells)⟩
      ((youngSymmetrizer k ν).sum fun σ a => (youngSymmetrizer k μ).sum fun τ b =>
        (a * b) • (DiagramCategory.ofDiagram (PartitionDiagram.ofPerm
          (finSumFinEquiv.permCongr (Equiv.sumCongr σ τ))) :
            (⟨(_, _)⟩ : WalledBrauerCategory k t) ⟶
              ⟨(Fintype.card ν.cells, Fintype.card μ.cells)⟩)) ≫ π = 𝟙 X

/-- `X ≅ X_{ν,μ}` (`t ∉ ℤ`): simple, a summand of `S^ν V ⊗ S^μ V*`, of none with
`|ν'| < |ν|`.
See more: EGNO, Tensor categories, §9.12.2, unnumbered (after Theorem 9.12.10).
Catalogue: qt-def-simple-objects-x-of-rep-glt. -/
def IsSimpleLabel (X : R.D) (ν μ : YoungDiagram) : Prop :=
  Simple X ∧ R.IsSchurSummand X ν μ ∧
    ∀ ν' μ' : YoungDiagram, ν'.cells.card < ν.cells.card → ¬ R.IsSchurSummand X ν' μ'
end DeligneCategory.GeneralLinear

namespace DeligneCategory.OfBrauer
variable {k : Type w} [Field k] {δ ε : k} (R : DeligneCategory.OfBrauer.{w, u} k δ ε)

/-- `X` is a summand of `S^ν V`: `i ≫ c_ν ≫ π = 1_X` through `[|ν|]`. A permutation of the
factors of `V^{⊗|ν|}` acts through the symmetry of the category. As `β_{V,V} = ε · crossing`, an
even permutation acts by its diagram and an odd one by `ε` times its diagram: with the sign `-1`
in `Rep(Sp_{2t})`, without a sign in `Rep(O_t)`.
See more: EGNO, Tensor categories, §9.12.3, unnumbered (after Theorem 9.12.13).
Catalogue: qt-def-simple-objects-x-of-rep-ot. -/
def IsSchurSummand (X : R.D) (ν : YoungDiagram) : Prop :=
  ∃ (i : X ⟶ tensorPow R.V (Fintype.card ν.cells))
    (π : tensorPow R.V (Fintype.card ν.cells) ⟶ X),
    i ≫ R.hom ⟨Fintype.card ν.cells⟩ ⟨Fintype.card ν.cells⟩
      ((youngSymmetrizer k ν).sum fun σ a => (if Equiv.Perm.sign σ = 1 then a else ε * a) •
        (DiagramCategory.ofDiagram (PartitionDiagram.ofPerm σ) :
          (⟨Fintype.card ν.cells⟩ : BrauerCategory k δ) ⟶ ⟨Fintype.card ν.cells⟩)) ≫
      π = 𝟙 X

/-- `X ≅ X_ν` (`t ∉ ℤ`): simple, a summand of `S^ν V`, of no `S^{ν'} V` with
`|ν'| < |ν|`.
See more: EGNO, Tensor categories, §9.12.3, unnumbered (after Theorem 9.12.13).
Catalogue: qt-def-simple-objects-x-of-rep-ot. -/
def IsSimpleLabel (X : R.D) (ν : YoungDiagram) : Prop :=
  Simple X ∧ R.IsSchurSummand X ν ∧
    ∀ ν' : YoungDiagram, ν'.cells.card < ν.cells.card → ¬ R.IsSchurSummand X ν'
end DeligneCategory.OfBrauer

variable (k : Type u) [Field k] (n : ℕ)

/-- `[r, s] = V^{⊗r} ⊗ V*^{⊗s}` in `Rep(GL_n)`, `V = kⁿ`.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-gln. -/
noncomputable abbrev glMixedTensor (X : ℕ × ℕ) :
    Rep.{u} k (Matrix.GeneralLinearGroup (Fin n) k) :=
  let V := Rep.of ((Matrix.vecRep k n).comp (Units.coeHom _))
  tensorPow V X.1 ⊗ tensorPow (Rep.of V.ρ.dual) X.2

/-- `Rep(GL_n)` as the idempotent completion of the additive completion of its full subcategory on
the objects `[r, s]`.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-gln. -/
abbrev RepGeneralLinearGroup :=
  Idempotents.Karoubi (Mat_ (InducedCategory (Rep.{u} k (Matrix.GeneralLinearGroup (Fin n) k))
    (glMixedTensor k n)))

section
attribute [local instance] starRingOfComm

/-- `V = kⁿ` as a representation of `O_n(k) = {A | A Aᵀ = 1}`.
See more: EGNO, Tensor categories, §9.12.3, unnumbered.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-on. -/
noncomputable abbrev orthogonalVecRep : Rep.{u} k (Matrix.orthogonalGroup (Fin n) k) :=
  Rep.of ((Matrix.vecRep k n).comp (unitary _).subtype)

/-- `Rep(O_n)` as the idempotent completion of the additive completion of its full subcategory on
the objects `[r] = V^{⊗r}`.
See more: EGNO, Tensor categories, §9.12.3, unnumbered.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-on. -/
abbrev RepOrthogonalGroup :=
  Idempotents.Karoubi (Mat_ (InducedCategory (Rep.{u} k (Matrix.orthogonalGroup (Fin n) k))
    (tensorPow (orthogonalVecRep k n))))
end

end CategoryTheory
