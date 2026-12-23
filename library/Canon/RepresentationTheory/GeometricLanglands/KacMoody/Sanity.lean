import Canon.Lemmas.ComplementaryLemmas.TwoCopies
import Canon.RepresentationTheory.GeometricLanglands.KacMoody

noncomputable section

namespace ComplementaryLemmas.FactorizationGeometrySanity

open CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.Prestack

universe w u

variable {X B : Scheme.{u}} {p : X ⟶ B} (G : FactorizationGeometry p)

/-- The points of `Z⊆` are the pairs `(z, x')` with `π z ⊆ x'`.  Catches a `Z⊆` chosen freely. -/
theorem exists_sub_iff (S : (AffineOver B)ᵒᵖ) (z : G.base.obj S) (x' : (ran p).obj S) :
    (∃ q : G.sub.obj S, q.1 = (z, x')) ↔ (G.toRan.app S z).1 ⊆ x'.1 := by
  constructor
  · rintro ⟨q, hq⟩
    have h := q.2
    rw [hq] at h
    exact h
  · exact fun h ↦ ⟨⟨(z, x'), h⟩, rfl⟩

/-- The disjoint locus consists of all pairs `(x, (z, x'))` with `x` disjoint from `x'`.  Catches
an empty disjoint locus, and one chosen freely. -/
theorem exists_disj_iff (S : (AffineOver B)ᵒᵖ) (x : (ran p).obj S) (w : G.sub.obj S) :
    (∃ d : G.disj.obj S, G.pr₁.app S d = x ∧ G.pr₂.app S d = w) ↔
      (x, G.prBig.app S w) ∈ (ranDisj p).obj S := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    exact d.2
  · exact fun h ↦ ⟨⟨(x, w), h⟩, rfl, rfl⟩

/-- The union map keeps `z` and joins `x` to `x'`.  Catches a union map that forgets `x`. -/
theorem prBig_union (S : (AffineOver B)ᵒᵖ) (d : G.disj.obj S) :
    (G.prBig.app S (G.union.app S d)).1 =
      (G.pr₁.app S d).1 ∪ (G.prBig.app S (G.pr₂.app S d)).1 :=
  rfl

/-- A point `x` of the Ran space over an affine scheme `S`, as a map `S → Ran`. -/
def ofPoint (S : AffineOver B) (x : (ran p).obj (op S)) : FactorizationGeometry p where
  base := yoneda.obj S
  toRan := yonedaEquiv.symm x

/-- For `Z = S` mapping to the Ran space by `x`, the points of `Z⊆` over `g : T → S` are the
finite sets that contain `g^* x`. -/
theorem exists_ofPoint_sub_iff {S T : AffineOver B} (x : (ran p).obj (op S)) (g : T ⟶ S)
    (x' : (ran p).obj (op T)) : (∃ q : (ofPoint S x).sub.obj (op T), q.1 = (g, x')) ↔
      ((ran p).map g.op x).1 ⊆ x'.1 :=
  exists_sub_iff (ofPoint S x) (op T) g x'

section Example

open TwoCopies

/-- The curve is two copies of `Spec ℤ`, and `Z = Spec ℤ` maps to the Ran space by the first. -/
abbrev marked : FactorizationGeometry curve := ofPoint base (single first)

/-- The point `x' = {first copy}` of `Z⊆`. -/
abbrev markedPoint : marked.sub.obj (op base) := marked.diag.app _ (𝟙 base)

/-- The big set of `markedPoint` is the first copy. -/
theorem prBig_markedPoint : marked.prBig.app _ markedPoint = single first :=
  (ran curve).map_id_apply (X := op base) _

/-- The second copy of `Spec ℤ` is disjoint from the first and may be joined to it; the union
consists of both.  Catches an empty disjoint locus and a union map that forgets the new points. -/
theorem exists_union : ∃ d : marked.disj.obj (op base), marked.pr₁.app _ d = single second ∧
    (marked.prBig.app _ (marked.union.app _ d)).1 = {second, first} := by
  obtain ⟨d, h₁, h₂⟩ := (exists_disj_iff marked _ (single second) markedPoint).2
    (prBig_markedPoint ▸ mem_ranDisj)
  refine ⟨d, h₁, (prBig_union marked _ d).trans ?_⟩
  rw [h₁, h₂, prBig_markedPoint]
  rfl

/-- The first copy is not disjoint from itself, and cannot be joined to itself. -/
theorem not_exists_disj_self : ¬ ∃ d : marked.disj.obj (op base),
    marked.pr₁.app _ d = single first ∧ marked.pr₂.app _ d = markedPoint := by
  rw [exists_disj_iff, prBig_markedPoint]
  exact not_mem_ranDisj first

/-- `Z` need not be a subspace of the Ran space.  An example: `Z` consists of the pairs `(x, y)` of
finite sets and maps to the Ran space by `(x, y) ↦ x`. -/
theorem exists_not_mono_toRan :
    ∃ (X B : Scheme.{0}) (p : X ⟶ B) (G : FactorizationGeometry p), ¬ Mono G.toRan := by
  refine ⟨_, _, curve, ⟨ran curve ⊗ ran curve, CartesianMonoidalCategory.fst _ _⟩, fun h ↦ ?_⟩
  have h' := (mono_iff_injective _).1 (NatTrans.mono_iff_mono_app _ |>.1 h (op base))
  have e : (single first, single first) = (single first, single second) := h' rfl
  exact first_ne_second (Set.singleton_injective (congrArg (fun q ↦ q.2.1) e))

end Example

/-- The diagonal `Z → Z⊆` is a map along which module categories restrict. -/
def diagHom : G.Hom G where
  hom := G.diag
  w := rfl

/-- Restriction along the diagonal changes nothing on `Z⊆`. -/
theorem diagHom_sub : (diagHom G).sub = 𝟙 G.sub := rfl

end ComplementaryLemmas.FactorizationGeometrySanity

end
