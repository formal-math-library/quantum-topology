import Canon.RepresentationTheory.GeometricLanglands.LocSys.Betti
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.Maps.Proper.Basic

universe w v u

noncomputable section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {ι : Type w}

/-- Objects with a `std`-filtration of length `n`: zero objects for `n = 0`; for `n + 1`, the `M`
sitting in a distinguished triangle `F → M → std w → F⟦1⟧` with `F` filtered of length `n`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §3.4, unnumbered.
Catalogue: rt-def-free-monodromic-tilting-objects-categories-t-t-ho-ho. -/
def filtrationOfLength (std : ι → D) : ℕ → ObjectProperty D
  | 0 => IsZero
  | n + 1 => (filtrationOfLength std n).extensionProduct (ofObj std)

/-- `M` carries a `std`-filtration: a finite filtration whose subquotients are objects `std w`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §3.4, unnumbered.
Catalogue: rt-def-free-monodromic-tilting-objects-categories-t-t-ho-ho. -/
def filteredBy (std : ι → D) : ObjectProperty D :=
  fun M => ∃ n, filtrationOfLength std n M

/-- (Free-monodromic) tilting objects `T ⊆ P` (`T̂ ⊆ P̂`): objects of `P` carrying both a standard
filtration (by the `std w`) and a costandard filtration (by the `costd w`).
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §3.4, unnumbered.
Catalogue: rt-def-free-monodromic-tilting-objects-categories-t-t-ho-ho. -/
def tilting (P : ObjectProperty D) (std costd : ι → D) : ObjectProperty D :=
  fun M => P M ∧ filteredBy std M ∧ filteredBy costd M

end CategoryTheory.ObjectProperty

/-- The strictly bounded complexes in the homotopy category `K(A)`: `Kᵇ(A)` is its full subcategory.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §3.4, unnumbered.
Catalogue: rt-def-free-monodromic-tilting-objects-categories-t-t-ho-ho. -/
def HomotopyCategory.strictlyBounded (A : Type u) [Category.{v} A] [Preadditive A] :
    ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
  fun K => ∃ a b : ℤ, CochainComplex.IsStrictlyGE K.as a ∧ CochainComplex.IsStrictlyLE K.as b

/-- `Ho(T)` (`Ho(T̂)`): the homotopy category of bounded complexes of (free-monodromic) tilting
objects.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §3.4, unnumbered.
Catalogue: rt-def-free-monodromic-tilting-objects-categories-t-t-ho-ho. -/
abbrev CategoryTheory.ObjectProperty.TiltingHomotopyCategory {D : Type u} [Category.{v} D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {ι : Type w} (P : ObjectProperty D) (std costd : ι → D) :=
  (HomotopyCategory.strictlyBounded (tilting P std costd).FullSubcategory).FullSubcategory

namespace AlgebraicGeometry

variable (Γ : Type u) [Group Γ]

/-- The commuting pairs `(a, b)` in `Γ` (monodromies along the first and second loop of `T²`),
stable under conjugation: the objects of `Loc_Ǧ(T²)(R) = Hom(ℤ², Γ) // Γ`, `Γ = Ǧ(R)`.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose.
Catalogue: rt-con-e2-algebra-structure-character-stack-2-torus. -/
def commutingPairs : SubMulAction (ConjAct Γ) (Γ × Γ) where
  carrier := {p | Commute p.1 p.2}
  smul_mem' g _ hp := hp.map (MulDistribMulAction.toMonoidHom Γ g)

/-- The triples `(a₁, a₂, b)` with `b` commuting with `a₁` and `a₂` (`a₁`, `a₂` free): the objects
of `Loc_Ǧ(P × S¹)(R)`, `π₁(P × S¹) = F₂ × ℤ` (`P` the pair of pants), under conjugation.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose.
Catalogue: rt-con-e2-algebra-structure-character-stack-2-torus. -/
def pantsTriples : SubMulAction (ConjAct Γ) (Γ × Γ × Γ) where
  carrier := {t | Commute t.1 t.2.2 ∧ Commute t.2.1 t.2.2}
  smul_mem' g _ ht := ⟨ht.1.map (MulDistribMulAction.toMonoidHom Γ g),
    ht.2.map (MulDistribMulAction.toMonoidHom Γ g)⟩

namespace TorusCharacterStack

/-- Restriction to the incoming boundary `T² ⊔ T²` of `P × S¹`: `(a₁, a₂, b) ↦ ((a₁, b), (a₂, b))`.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose.
Catalogue: rt-con-e2-algebra-structure-character-stack-2-torus. -/
def pantsIn : ActionCategory (ConjAct Γ) (pantsTriples Γ) ⥤
    ActionCategory (ConjAct Γ) (commutingPairs Γ) × ActionCategory (ConjAct Γ) (commutingPairs Γ) :=
  (ActionCategory.map (MonoidHom.id _)
    (fun t => ⟨(t.1.1, t.1.2.2), (t.2 : Commute t.1.1 t.1.2.2 ∧ Commute t.1.2.1 t.1.2.2).1⟩)
    (fun _ _ => rfl)).prod'
  (ActionCategory.map (MonoidHom.id _)
    (fun t => ⟨(t.1.2.1, t.1.2.2), (t.2 : Commute t.1.1 t.1.2.2 ∧ Commute t.1.2.1 t.1.2.2).2⟩)
    (fun _ _ => rfl))

/-- Restriction to the outgoing boundary `T²` of `P × S¹`: `(a₁, a₂, b) ↦ (a₁ a₂, b)`; the product
is taken in the first loop, the second loop `b` is carried along.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose.
Catalogue: rt-con-e2-algebra-structure-character-stack-2-torus. -/
def pantsOut : ActionCategory (ConjAct Γ) (pantsTriples Γ) ⥤
    ActionCategory (ConjAct Γ) (commutingPairs Γ) :=
  ActionCategory.map (MonoidHom.id _)
    (fun t => ⟨(t.1.1 * t.1.2.1, t.1.2.2),
      (t.2 : Commute t.1.1 t.1.2.2 ∧ Commute t.1.2.1 t.1.2.2).1.mul_left
        (t.2 : Commute t.1.1 t.1.2.2 ∧ Commute t.1.2.1 t.1.2.2).2⟩)
    (fun g t => Subtype.ext (Prod.ext (smul_mul' g t.1.1 t.1.2.1).symm rfl))

/-- The unit: restriction `Loc_Ǧ(D² × S¹) = Γ // Γ → Loc_Ǧ(T²)` to the boundary, `b ↦ (1, b)`.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose.
Catalogue: rt-con-e2-algebra-structure-character-stack-2-torus. -/
def unitOut : ActionCategory (ConjAct Γ) Γ ⥤ ActionCategory (ConjAct Γ) (commutingPairs Γ) :=
  ActionCategory.map (MonoidHom.id _) (fun b => ⟨(1, b), Commute.one_left b⟩)
    (fun g _ => Subtype.ext (Prod.ext (smul_one g).symm rfl))

end TorusCharacterStack

/-- The multiplication of the `E₂`-algebra `Loc_Ǧ(T²)` (first loop), on `Γ`-points: the span
`Loc(T²) × Loc(T²) ← Loc(P × S¹) → Loc(T²)` of groupoids.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose.
Catalogue: rt-con-e2-algebra-structure-character-stack-2-torus. -/
def torusPantsCorrespondence : WalkingSpan ⥤ Cat.{u, u} :=
  span (TorusCharacterStack.pantsIn Γ).toCatHom (TorusCharacterStack.pantsOut Γ).toCatHom

/-- The unit of the `E₂`-algebra `Loc_Ǧ(T²)`, on `Γ`-points: the span `pt ← Loc(D² × S¹) → Loc(T²)`.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose.
Catalogue: rt-con-e2-algebra-structure-character-stack-2-torus. -/
def torusUnitCorrespondence : WalkingSpan ⥤ Cat.{u, u} :=
  span (Functor.star (ActionCategory (ConjAct Γ) Γ)).toCatHom
    (TorusCharacterStack.unitOut Γ).toCatHom

variable [TopologicalSpace Γ]

/-- A set `Z` of commuting pairs is proper over `Loc_Ǧ(S¹)` via the second loop: `(a, b) ↦ b` is a
proper map `Z → Γ`.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose.
Catalogue: rt-def-coherent-verlinde-category. -/
def IsProperOverSecondLoop (Z : Set (commutingPairs Γ)) : Prop :=
  IsProperMap fun z : Z => (z.1.1 : Γ × Γ).2

end AlgebraicGeometry
