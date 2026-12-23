import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.Localization.FractionRing

universe u u₁ u₂ u₃ w

open Module TensorProduct CategoryTheory MonoidalCategory
open CoxeterSystem (braidWord)

noncomputable section

namespace CoxeterMatrix

variable {B : Type u} (M : CoxeterMatrix B)

/-- A braid move `a (s t s ⋯) b ↦ a (t s t ⋯) b` (alternating words of length `m_st < ∞`, `s ≠ t`).
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-rex-move. -/
structure BraidMove where
  pre : List B
  s : B
  t : B
  post : List B
  ne : s ≠ t
  finite : M s t ≠ 0

variable {M}

/-- The source `a (s t ⋯) b` of a braid move (the braid word ends in `t`).
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-rex-move. -/
def BraidMove.src (m : M.BraidMove) : List B := m.pre ++ braidWord M m.s m.t ++ m.post

/-- The target `a (t s ⋯) b` of a braid move (the braid word ends in `s`).
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-rex-move. -/
def BraidMove.tgt (m : M.BraidMove) : List B := m.pre ++ braidWord M m.t m.s ++ m.post

end CoxeterMatrix

namespace CoxeterSystem

variable {B : Type u} {M : CoxeterMatrix B} {W : Type*} [Group W]

/-- A vertex of the rex graph `Γ_w`: a reduced expression for `w`.
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-rex-move. -/
structure RexGraph (cs : CoxeterSystem M W) (w : W) where
  word : List B
  reduced : cs.IsReduced word
  prod : cs.wordProd word = w

/-- `Γ_w` as a quiver: an edge `x → y`, labelled `{s, t}`, is a braid move from `x` to `y`.
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-rex-move. -/
instance (cs : CoxeterSystem M W) (w : W) : Quiver (cs.RexGraph w) :=
  ⟨fun x y ↦ {m : M.BraidMove // m.src = x.word ∧ m.tgt = y.word}⟩

/-- The boring loop of an edge `e : x → y` of `Γ_w`: follow `e`, then `e` in reverse.
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-boring-loop. -/
def RexGraph.boringLoop {cs : CoxeterSystem M W} {w : W} {x y : cs.RexGraph w} (e : x ⟶ y) :
    Quiver.Path x x :=
  let m : M.BraidMove := Subtype.val e
  (Quiver.Path.nil.cons e).cons (⟨⟨m.pre, m.t, m.s, m.post, m.ne.symm,
    by rw [M.symmetric]; exact m.finite⟩, (Subtype.property e).2, (Subtype.property e).1⟩ : y ⟶ x)

end CoxeterSystem

namespace CoxeterMatrix.StandardGraphs

variable {B : Type u} {M : CoxeterMatrix B} {C : Type*} [Category C] [MonoidalCategory C]
  (obj : B → C)

/-- The object `B_x = B_{x₁} ⊗ (⋯ ⊗ (B_{xₙ} ⊗ 𝟙))` of a word `x`, for colours `obj : B → C`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.3.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def wordOf (x : List B) : C := (x.map obj).foldr (· ⊗ ·) (𝟙_ C)

/-- Concatenation `B_{xy} ≅ B_x ⊗ B_y` (associators and unitors), for colours `obj`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.3.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def wordAppendOf : ∀ x y : List B, wordOf obj (x ++ y) ≅ wordOf obj x ⊗ wordOf obj y
  | [], _ => (λ_ _).symm
  | s :: x, y => whiskerLeftIso (obj s) (wordAppendOf x y) ≪≫ (α_ _ _ _).symm

/-- `g : B_y → B_z` in context, `id_x ⊗ g ⊗ id_w : B_{xyw} → B_{xzw}`, for colours `obj`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.3.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def ctxOf (x w : List B) {y z : List B} (g : wordOf obj y ⟶ wordOf obj z) :
    wordOf obj (x ++ y ++ w) ⟶ wordOf obj (x ++ z ++ w) :=
  (wordAppendOf obj (x ++ y) w).hom ≫ ((wordAppendOf obj x y).hom ≫ wordOf obj x ◁ g ≫
    (wordAppendOf obj x z).inv) ▷ wordOf obj w ≫ (wordAppendOf obj (x ++ z) w).inv

/-- The rex move of a path in `Γ_w`, for colours `obj` and `2m_st`-valent vertices `vertex`: the
composite of the vertices (in context) of its edges.
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def rexMoveOf (vertex : ∀ s t : B, s ≠ t → M s t ≠ 0 →
      (wordOf obj (braidWord M s t) ≅ wordOf obj (braidWord M t s)))
    {W : Type*} [Group W] {cs : CoxeterSystem M W} {w : W} {x : cs.RexGraph w} :
    ∀ {y : cs.RexGraph w}, Quiver.Path x y → (wordOf obj x.word ⟶ wordOf obj y.word)
  | _, .nil => 𝟙 _
  | _, .cons p e =>
    let m : M.BraidMove := Subtype.val e
    rexMoveOf vertex p ≫ eqToHom (congrArg (wordOf obj) (Subtype.property e).1.symm) ≫
      ctxOf obj m.pre m.post (y := braidWord M m.s m.t) (z := braidWord M m.t m.s)
        (vertex m.s m.t m.ne m.finite).hom ≫
      eqToHom (congrArg (wordOf obj) (Subtype.property e).2)

/-- The cap `B_s B_s → 𝟙` as a map of words `[s, s] → []`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.3.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def capOf (cap : ∀ s : B, obj s ⊗ obj s ≅ 𝟙_ C) (s : B) : wordOf obj [s, s] ⟶ wordOf obj [] :=
  obj s ◁ (ρ_ _).hom ≫ (cap s).hom

/-- The cup `𝟙 → B_s B_s` as a map of words `[] → [s, s]`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.3.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def cupOf (cap : ∀ s : B, obj s ⊗ obj s ≅ 𝟙_ C) (s : B) : wordOf obj [] ⟶ wordOf obj [s, s] :=
  (cap s).inv ≫ obj s ◁ (ρ_ _).inv

/-- The rotation of `g : B_{a b} → B_{c d}` by one strand (`a`, `d` single colours): the strand
`a` bent up on the left by a cup, the strand `d` bent down on the right by a cap, giving
`B_{b d} → B_{a c}`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.3.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def rotateOf (cap : ∀ s : B, obj s ⊗ obj s ≅ 𝟙_ C) (a d : B) (b c : List B)
    (g : wordOf obj (a :: b) ⟶ wordOf obj (c ++ [d])) : wordOf obj (b ++ [d]) ⟶ wordOf obj (a :: c) :=
  ctxOf obj [] (b ++ [d]) (cupOf obj cap a) ≫
    eqToHom (congrArg (wordOf obj) (by simp)) ≫ ctxOf obj [a] [d] g ≫
    eqToHom (congrArg (wordOf obj) (by simp)) ≫ ctxOf obj (a :: c) [] (capOf obj cap d) ≫
    eqToHom (congrArg (wordOf obj) (by simp))

/-- Standard graphs without polynomials: composites of identities, reindexings of equal words,
and caps, cups and `2m_st`-valent vertices placed in context.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.2, without boxes as in Definition 4.4.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
inductive IsStandardGraph (cap : ∀ s : B, obj s ⊗ obj s ≅ 𝟙_ C)
    (vertex : ∀ s t : B, s ≠ t → M s t ≠ 0 →
      (wordOf obj (braidWord M s t) ≅ wordOf obj (braidWord M t s))) :
    ∀ {x y : List B}, (wordOf obj x ⟶ wordOf obj y) → Prop
  | reindex {x y : List B} (h : x = y) :
      IsStandardGraph cap vertex (eqToHom (congrArg (wordOf obj) h))
  | comp {x y z : List B} {f : wordOf obj x ⟶ wordOf obj y} {g : wordOf obj y ⟶ wordOf obj z} :
      IsStandardGraph cap vertex f → IsStandardGraph cap vertex g →
        IsStandardGraph cap vertex (f ≫ g)
  | capCtx (x w : List B) (s : B) : IsStandardGraph cap vertex (ctxOf obj x w (capOf obj cap s))
  | cupCtx (x w : List B) (s : B) : IsStandardGraph cap vertex (ctxOf obj x w (cupOf obj cap s))
  | vertexCtx (x w : List B) (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
      IsStandardGraph cap vertex (ctxOf obj x w (vertex s t hst hm).hom)

end CoxeterMatrix.StandardGraphs

namespace CoxeterMatrix

open StandardGraphs

variable {B : Type u} (M : CoxeterMatrix B)

/-- Auxiliary: a model of the generators and relations of `D_0^std` over any commutative ring `k`
(not required to be generated by them; `D^std` is one): a `k`-linear monoidal category, objects
words in the `B_s`, `k → End(𝟙)` injective; the cap `B_s B_s ≅ 𝟙` (inverse: the cup; zig-zag,
(4.2)–(4.3)); for `s ≠ t`, `m_st < ∞`, the `2m_st`-valent vertex `B_{sts⋯} ≅ B_{tst⋯}`, inverse
upside down (4.4); the vertex is cyclic; (4.5)–(4.9), in the all-paths form of p. 36 (equivalent
to them, given (4.4) and the interchange law, by [Ron09, Ch. 2, §5], cited, not proved here): for
`s, t, u` whose parabolic subgroup is finite, two paths with the same ends in `Γ_w`,
`w ∈ W_{s,t,u}`, give the same rex move.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.4 (auxiliary; the printed notion is
`StandardGraphCategoryZero`).
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
structure StandardDiagrammaticCategoryZero (k : Type u₁) [CommRing k] where
  /-- The underlying category. -/
  C : Type w
  [category : Category.{w} C]
  [monoidal : MonoidalCategory C]
  [preadditive : Preadditive C]
  [linear : Linear k C]
  [monoidalPreadditive : MonoidalPreadditive C]
  [monoidalLinear : MonoidalLinear k C]
  /-- The object `B_s`. -/
  obj : B → C
  /-- The cap; its inverse is the cup. -/
  cap (s : B) : obj s ⊗ obj s ≅ 𝟙_ C
  /-- The `2m_st`-valent vertex. -/
  vertex (s t : B) : s ≠ t → M s t ≠ 0 → (((braidWord M s t).map obj).foldr (· ⊗ ·) (𝟙_ C) ≅
    ((braidWord M t s).map obj).foldr (· ⊗ ·) (𝟙_ C))
  zigzag (s : B) : (λ_ _).inv ≫ (cap s).inv ▷ obj s ≫ (α_ _ _ _).hom ≫ obj s ◁ (cap s).hom ≫
    (ρ_ _).hom = 𝟙 (obj s)
  vertex_symm (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) (hm' : M t s ≠ 0) :
    (vertex t s hst.symm hm').hom = (vertex s t hst hm).inv
  obj_iso (X : C) : ∃ x : List B, Nonempty (X ≅ (x.map obj).foldr (· ⊗ ·) (𝟙_ C))
  smul_id_injective : Function.Injective fun c : k ↦ c • 𝟙 (𝟙_ C)
  /-- (4.5)–(4.9): for `s, t, u` with `W_{s,t,u}` finite and `w ∈ W_{s,t,u}`, any two paths
  `x → y` in `Γ_w` give the same rex move. -/
  zamolodchikov (s t u : B)
    (hfin : Finite (Subgroup.closure {M.simple s, M.simple t, M.simple u} : Subgroup M.Group))
    {w : M.Group} (hw : w ∈ Subgroup.closure {M.simple s, M.simple t, M.simple u})
    {x y : M.toCoxeterSystem.RexGraph w} (p q : Quiver.Path x y) :
    rexMoveOf obj vertex p = rexMoveOf obj vertex q
  /-- Cyclicity: the `2m_st`-valent vertex rotated by one strand is the `2m_ts`-valent vertex. -/
  vertex_cyclic (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) (hm' : M t s ≠ 0) (a d : B)
    (b c : List B) (hb : braidWord M s t = a :: b) (hc : braidWord M t s = c ++ [d])
    (hb' : b ++ [d] = braidWord M t s) (hc' : braidWord M s t = a :: c) :
    rotateOf obj cap a d b c (eqToHom (congrArg (wordOf obj) hb.symm) ≫ (vertex s t hst hm).hom ≫
      eqToHom (congrArg (wordOf obj) hc)) = eqToHom (congrArg (wordOf obj) hb') ≫
        (vertex t s hst.symm hm').hom ≫ eqToHom (congrArg (wordOf obj) hc')

attribute [instance] StandardDiagrammaticCategoryZero.category
  StandardDiagrammaticCategoryZero.monoidal StandardDiagrammaticCategoryZero.preadditive
  StandardDiagrammaticCategoryZero.linear StandardDiagrammaticCategoryZero.monoidalPreadditive
  StandardDiagrammaticCategoryZero.monoidalLinear

/-- `D_0^std` over any commutative ring `k`: the generators and relations of
`StandardDiagrammaticCategoryZero`, and every map `B_x → B_y` a `k`-linear combination of standard
graphs without polynomials (caps, cups, `2m_st`-valent vertices in context, composed). Not carried:
that it is the category presented by these generators and relations (initiality).
See more: Elias–Williamson, *Soergel calculus*, Definition 4.4, resting on Definitions 4.2–4.3,
pp. 31–33.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
structure StandardGraphCategoryZero (k : Type u₁) [CommRing k] extends
    M.StandardDiagrammaticCategoryZero k where
  /-- Every map `B_x → B_y` is a `k`-linear combination of standard graphs. -/
  span_standardGraph (x y : List B) :
    Submodule.span k {f : wordOf obj x ⟶ wordOf obj y | IsStandardGraph obj cap vertex f} = ⊤

namespace StandardDiagrammaticCategoryZero

variable {M} {k : Type u₁} [CommRing k] (D : M.StandardDiagrammaticCategoryZero k)

/-- The object `B_x = B_{x₁} ⊗ (⋯ ⊗ (B_{xₙ} ⊗ 𝟙))` of a word `x`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.4.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def word (x : List B) : D.C := (x.map D.obj).foldr (· ⊗ ·) (𝟙_ D.C)

/-- Concatenation `B_{xy} ≅ B_x ⊗ B_y` (associators and unitors).
See more: Elias–Williamson, *Soergel calculus*, Definition 4.4.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def wordAppend : ∀ x y : List B, D.word (x ++ y) ≅ D.word x ⊗ D.word y
  | [], _ => (λ_ _).symm
  | s :: x, y => whiskerLeftIso (D.obj s) (wordAppend x y) ≪≫ (α_ _ _ _).symm

/-- `g : B_y → B_z` in context, `id_x ⊗ g ⊗ id_w : B_{xyw} → B_{xzw}`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.4.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def ctx (x w : List B) {y z : List B} (g : D.word y ⟶ D.word z) :
    D.word (x ++ y ++ w) ⟶ D.word (x ++ z ++ w) :=
  (D.wordAppend (x ++ y) w).hom ≫ ((D.wordAppend x y).hom ≫ D.word x ◁ g ≫
    (D.wordAppend x z).inv) ▷ D.word w ≫ (D.wordAppend (x ++ z) w).inv

/-- The rex move of a path in `Γ_w`: the composite of the `2m_st`-valent vertices (in context)
of its edges.
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-rex-move. -/
def rexMove {W : Type*} [Group W] {cs : CoxeterSystem M W} {w : W} {x : cs.RexGraph w} :
    ∀ {y : cs.RexGraph w}, Quiver.Path x y → (D.word x.word ⟶ D.word y.word)
  | _, .nil => 𝟙 _
  | _, .cons p e =>
    let m : M.BraidMove := Subtype.val e
    rexMove p ≫ eqToHom (congrArg D.word (Subtype.property e).1.symm) ≫
      D.ctx m.pre m.post (y := braidWord M m.s m.t) (z := braidWord M m.t m.s)
        (D.vertex m.s m.t m.ne m.finite).hom ≫ eqToHom (congrArg D.word (Subtype.property e).2)

end StandardDiagrammaticCategoryZero

namespace Realization

variable {M} {k : Type u₁} {h : Type u₂} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝓠" => FractionRing (SymmetricAlgebra k (Dual k h))

/-- Auxiliary: `D^std` without generation (the printed notion is `StandardGraphCategory`):
the auxiliary `StandardDiagrammaticCategoryZero` ((4.5)–(4.9), cyclicity included) with
injective boxes `R → End(𝟙)` (adding and multiplying as in `R`), sliding through an `s`-line
as `s(f)` (4.1): `f` left of the line is `s(f)` right of it.
A class of models, not the presented `D^std`: generation (every map a `k`-linear combination of
standard graphs with boxes), initiality, grading, direct sums of shifts not carried.
`box_injective` is not a printed relation: in the source it is a consequence (from `F^std`:
`StandardFunctor.coeff_box`).
See more: Elias–Williamson, *Soergel calculus*, Definition 4.3 (auxiliary; the printed notion is
`StandardGraphCategory`).
Catalogue: rt-def-diagrammatic-category-d-std-standard-bimodules. -/
structure StandardDiagrammaticCategory extends M.StandardDiagrammaticCategoryZero k where
  /-- The box labelled `f ∈ R`. -/
  box : 𝓡 →ₐ[k] End (𝟙_ C)
  box_injective : Function.Injective box
  slide (s : B) (f : 𝓡) : (λ_ _).inv ≫ (box f : 𝟙_ C ⟶ 𝟙_ C) ▷ obj s ≫ (λ_ _).hom =
    (ρ_ _).inv ≫ obj s ◁ (box (P.polyAction cs (cs.simple s) f) : 𝟙_ C ⟶ 𝟙_ C) ≫ (ρ_ _).hom

variable {P cs}

/-- The polynomial `Φ(g)(1) ∈ R` of `g : B_y → B_z`, for `Φ` with `Φ(B_x) ≅ R_{x̲}`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.6.
Catalogue: rt-con-functor-f-std-d-std-stdbim. -/
def StandardDiagrammaticCategory.coeff (D : P.StandardDiagrammaticCategory cs)
    (Φ : D.C ⥤ ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡))
    (e : ∀ x, Φ.obj (D.word x) ≅ ModuleCat.of _ (P.StandardBimodule cs (cs.wordProd x)))
    {y z : List B} (g : D.word y ⟶ D.word z) : 𝓡 :=
  ((e y).inv ≫ Φ.map g ≫ (e z).hom).hom (1 : 𝓡)

/-- `F^std : D^std → StdBim`: `B_x ↦ R_{x₁} ⊗_R ⋯ ⊗_R R_{xₙ} ≅ R_{x̲}` (1-tensor ↦ 1); a box `f`
acts by `f`; caps, cups, vertices send 1 to 1; monoidal: `id_x ⊗ g ⊗ id_w ↦ x̲(Φ(g)(1))`.
A type of such functors, not a unique `F^std`: `D^std` carries no initiality to fix one. `R_x` is
`StandardBimodule`, `(a ⊗ b) · m = a x(b) m`: the right action twisted by `x`, as `R_w` is defined
in the source's §3.4 (p. 25), where also `R_w ⊗ R_v ≅ R_{wv}`. An object goes to the collapsed
`R_{x̲}` through `objIso`, not to the printed tensor product; monoidality is carried only by
`coeff_ctx`; the cup has no field (it is the inverse of the cap). Not carried: `F_0^std`, the
grading, and `StdBim` as the target (the target is `ModuleCat (R ⊗ R)`).
See more: Elias–Williamson, *Soergel calculus*, Definition 4.6.
Catalogue: rt-con-functor-f-std-d-std-stdbim. -/
structure StandardFunctor (D : P.StandardDiagrammaticCategory cs) where
  /-- The underlying functor to `R`-bimodules. -/
  functor : D.C ⥤ ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)
  [additive : functor.Additive]
  /-- `F(B_x) ≅ R_{x̲}`. -/
  objIso (x : List B) :
    functor.obj (D.word x) ≅ ModuleCat.of _ (P.StandardBimodule cs (cs.wordProd x))
  coeff_box (f : 𝓡) : D.coeff functor objIso (y := []) (z := []) (D.box f) = f
  coeff_cap (s : B) :
    D.coeff functor objIso (y := [s, s]) (z := []) (D.obj s ◁ (ρ_ _).hom ≫ (D.cap s).hom) = 1
  coeff_vertex (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) : D.coeff functor objIso
    (y := braidWord M s t) (z := braidWord M t s) (D.vertex s t hst hm).hom = 1
  coeff_ctx (x w y z : List B) (g : D.word y ⟶ D.word z) : D.coeff functor objIso (D.ctx x w g) =
    P.polyAction cs (cs.wordProd x) (D.coeff functor objIso g)

variable (P cs)

/-- Auxiliary: a model of `D` with `Q`-boxes; localization not carried here. `D` with boxes
labelled by `Q = Frac(R)` in the leftmost region, multiplying as in `Q`; no source `D` is tied
and no functor `L : D → D_Q` is required. The printed clause that `D_Q` is obtained from `D` by
localization is carried by `LocalizedDiagrammaticCategory.IsLocalizationAtQ`, a property of
such an `L`.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.14 (auxiliary; the printed notion is
`LocalizedDiagrammaticCategory` with `IsLocalizationAtQ`).
Catalogue: rt-con-d-q-localized-functor-f-q. -/
structure LocalizedDiagrammaticCategory extends P.DiagrammaticHeckeModel cs where
  /-- The box labelled `q ∈ Q`. -/
  boxQ : 𝓠 →ₐ[k] End (𝟙_ C)
  boxQ_algebraMap (f : 𝓡) : boxQ (algebraMap 𝓡 𝓠 f) = gens.box f

variable {P cs}

/-- `F_Q : D_Q → BSBim_Q` extending `F : D → BSBim` under base change: for the localization
`L : D → D_Q`, `F_Q ∘ L ≅ (Q ⊗ Q) ⊗_{R ⊗ R} F(-)`; a `Q`-box acts by left multiplication.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.14.
Catalogue: rt-con-d-q-localized-functor-f-q. -/
structure LocalizedFunctor {D : P.DiagrammaticHeckeModel cs}
    (DQ : P.LocalizedDiagrammaticCategory cs) (F : D.C ⥤ ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)) where
  /-- The localization functor `L : D → D_Q`. -/
  localization : GeneratorFunctor D.gens DQ.gens id (AlgHom.id k 𝓡)
  /-- The underlying functor to `Q`-bimodules. -/
  functor : DQ.C ⥤ ModuleCat.{max u₁ u₂} (𝓠 ⊗[k] 𝓠)
  [additive : functor.Additive]
  /-- `F_Q ∘ L ≅` the base change of `F`. -/
  baseChange : localization.functor ⋙ functor ≅ F ⋙ ModuleCat.extendScalars
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k 𝓡 𝓠) (IsScalarTower.toAlgHom k 𝓡 𝓠))
  map_boxQ (q : 𝓠) : functor.map (DQ.boxQ q : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C) = (q ⊗ₜ[k] (1 : 𝓠)) • 𝟙 _

variable (P cs)

/-- `X_w` for `Φ` (`Φ = F_Q ∘ L`, `A = Q` in the source): the `φ` with `Φ(φ)` zero on the `Q_w`-part
`{n | n · g = w(g) · n ∀ g ∈ R}` (the sum of the `Q_w` summands) of `Φ(source)`.
See more: Elias–Williamson, *Soergel calculus*, Claim 6.16, definition embedded in statement.
Catalogue: rt-def-x-w-maps-vanishing-q-w-summand-after-localization. -/
def vanishingIdeal {A : Type*} [CommRing A] [Algebra k A] [Algebra 𝓡 A] {C : Type*} [Category C]
    (Φ : C ⥤ ModuleCat.{u₃} (A ⊗[k] A)) (w : W) (X Y : C) : Set (X ⟶ Y) :=
  {φ | ∀ n : Φ.obj X, (∀ g : 𝓡, ((1 : A) ⊗ₜ[k] algebraMap 𝓡 A g) • n =
    (algebraMap 𝓡 A (P.polyAction cs w g) ⊗ₜ[k] (1 : A)) • n) → (Φ.map φ).hom n = 0}

namespace LocalizedDiagrammaticCategory

variable {P cs} (DQ : P.LocalizedDiagrammaticCategory cs)

/-- The Bott–Samelson object `B_x` of `D_Q`.
See more: Elias–Williamson, *Soergel calculus*, §5.5, p. 53, unnumbered.
Catalogue: rt-con-localization-matrix-soergel-graph. -/
def word (x : List B) : DQ.C := (x.map DQ.gens.obj).foldr (· ⊗ ·) (𝟙_ DQ.C)

/-- The idempotents of `B_s ≅ Q ⊕ Q_s`: `false ↦ α_s⁻¹ (dot ∘ dot)` (onto `Q`),
`true ↦ id - α_s⁻¹ (dot ∘ dot)` (onto `Q_s`); for a word and `e ∈ {0,1}^d`, their tensor product,
the idempotent onto `Q_{x^e}`.
See more: Elias–Williamson, *Soergel calculus*, §5.5, p. 53, unnumbered.
Catalogue: rt-con-localization-matrix-soergel-graph. -/
def idem (s : B) (b : Bool) : DQ.gens.obj s ⟶ DQ.gens.obj s :=
  let e := DQ.gens.endDot s ≫ (DQ.boxQ (Ring.inverse (algebraMap 𝓡 𝓠
    (SymmetricAlgebra.ι k _ (P.root s)))) : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C) ≫ DQ.gens.startDot s
  bif b then 𝟙 _ - e else e

@[inherit_doc idem]
def idemWord : ∀ x : List B, (Fin x.length → Bool) → (DQ.word x ⟶ DQ.word x)
  | [], _ => 𝟙 _
  | s :: x, e => DQ.idem s (e ⟨0, Nat.succ_pos _⟩) ⊗ₘ idemWord x (fun i ↦ e i.succ)

/-- The localization matrix of `φ : B_x → B_{x'}`: the `2^d × 2^{d'}` matrix whose `(e, e')` entry
is `φ` with the idempotents of `e` below and `e'` above, a map `Q_{x^e} → Q_{x'^{e'}}` of
`Kar(D_Q)`.
See more: Elias–Williamson, *Soergel calculus*, §5.5, p. 53, unnumbered.
Catalogue: rt-con-localization-matrix-soergel-graph. -/
def localizationMatrix {x x' : List B} (φ : DQ.word x ⟶ DQ.word x') :
    Matrix (Fin x.length → Bool) (Fin x'.length → Bool) (DQ.word x ⟶ DQ.word x') :=
  Matrix.of fun e e' ↦ DQ.idemWord x e ≫ φ ≫ DQ.idemWord x' e'

end LocalizedDiagrammaticCategory

end Realization

end CoxeterMatrix

end
