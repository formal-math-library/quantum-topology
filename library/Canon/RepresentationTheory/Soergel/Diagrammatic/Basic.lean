import Canon.RepresentationTheory.Coxeter.Realization
import Canon.RepresentationTheory.Soergel.Bimodule
import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear

universe u v w

open Module CategoryTheory MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal
open CoxeterSystem (braidWord)

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h]

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- The generators of the Elias–Williamson presentation inside a `k`-linear monoidal category,
graded or not: the objects `B_s`, the polynomial boxes `R → End(𝟙)` (an algebra map from the
symmetric algebra `R` of `𝔥^*`), the dots `𝟙 → B_s`, `B_s → 𝟙`, the trivalent vertices
`B_s B_s → B_s`, `B_s → B_s B_s` and, for `s ≠ t` with `m_st < ∞`, the `2m_st`-valent vertex
from the alternating word of length `m_st` ending in `t` to the one ending in `s`. Both orders
`(s, t)`, `(t, s)` are generators (the unbalanced generating set).
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for tilting objects*, §2.1,
unnumbered (prose).
Catalogue: rt-con-elias-williamson-diagrammatic-hecke-category. -/
structure SoergelGenerators (_P : M.Realization k h) (C : Type*) [Category C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] where
  /-- The object `B_s`. -/
  obj : B → C
  /-- The box labelled `f ∈ R` in an otherwise empty region. -/
  box : 𝓡 →ₐ[k] End (𝟙_ C)
  /-- The start dot. -/
  startDot (s : B) : 𝟙_ C ⟶ obj s
  /-- The end dot. -/
  endDot (s : B) : obj s ⟶ 𝟙_ C
  /-- The merging trivalent vertex. -/
  merge (s : B) : obj s ⊗ obj s ⟶ obj s
  /-- The splitting trivalent vertex. -/
  split (s : B) : obj s ⟶ obj s ⊗ obj s
  /-- The `2m_st`-valent vertex `B_{…ts t} → B_{…st s}`. -/
  vertex (s t : B) : s ≠ t → M s t ≠ 0 →
    (((braidWord M s t).map obj).foldr (· ⊗ ·) (𝟙_ C) ⟶
      ((braidWord M t s).map obj).foldr (· ⊗ ·) (𝟙_ C))

namespace SoergelGenerators

variable {P : M.Realization k h} {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] (G : P.SoergelGenerators C)

/-- The object `B_{s₁} ⊗ (⋯ ⊗ (B_{sₙ} ⊗ 𝟙))` of a colour sequence. -/
abbrev wordObj (x : List B) : C := (x.map G.obj).foldr (· ⊗ ·) (𝟙_ C)

/-- `B_{xy} ≅ B_x ⊗ B_y`. -/
def wordAppendIso : ∀ x y : List B, G.wordObj (x ++ y) ≅ G.wordObj x ⊗ G.wordObj y
  | [], _ => (λ_ _).symm
  | s :: x, y => whiskerLeftIso (G.obj s) (wordAppendIso x y) ≪≫ (α_ _ _ _).symm

/-- The morphism named by a generator of the graphical calculus. -/
def evalGenerator : ∀ g : P.Generator, G.wordObj g.bottom ⟶ G.wordObj g.top
  | .startDot s => G.startDot s ≫ (ρ_ _).inv
  | .endDot s => (ρ_ _).hom ≫ G.endDot s
  | .merge s => G.obj s ◁ (ρ_ _).hom ≫ G.merge s ≫ (ρ_ _).inv
  | .split s => (ρ_ _).hom ≫ G.split s ≫ G.obj s ◁ (ρ_ _).inv
  | .vertex s t hst hm => G.vertex s t hst hm
  | .box _ f => (G.box f : 𝟙_ C ⟶ 𝟙_ C)

/-- The morphism named by one layer: a generator with identities of the strands at its sides. -/
def evalLayer (a : P.Layer) : G.wordObj a.bottom ⟶ G.wordObj a.top :=
  (G.wordAppendIso a.left _).hom ≫ G.wordObj a.left ◁ ((G.wordAppendIso _ a.right).hom ≫
    G.evalGenerator a.gen ▷ G.wordObj a.right ≫ (G.wordAppendIso _ a.right).inv) ≫
      (G.wordAppendIso a.left _).inv

open Classical in
/-- The morphism named by a word of layers read from the bottom, as a map from `B_x` to `B_y`;
it is zero when the layers do not fit between `x` and `y`. -/
noncomputable def evalWord : List P.Layer → ∀ x y : List B, G.wordObj x ⟶ G.wordObj y
  | [], x, y => if h : x = y then eqToHom (congrArg G.wordObj h) else 0
  | a :: ls, x, y =>
    if h : x = a.bottom then eqToHom (congrArg G.wordObj h) ≫ G.evalLayer a ≫ evalWord ls a.top y
    else 0

end SoergelGenerators

/-- A model of the ungraded Elias–Williamson calculus of a realization `P` over `k`: a `k`-linear
monoidal category with the generators, every object a Bott–Samelson object `B_w`, injective boxes
and all the relations of the calculus (Frobenius object, needle, barbell, polynomial forcing, and
the two- and three-colour relations in their localization form, which are stated for `k` a domain,
the setting of the calculus). It is not required to be initial and has no grading: the category
presented by the generators and relations is `diagrammaticHeckeCategory`.
See more: Elias–Williamson, *Soergel calculus*, pp. 38–42. -/
structure DiagrammaticHeckeModel (P : M.Realization k h) {W : Type*} [Group W]
    (cs : CoxeterSystem M W) where
  /-- The underlying category. -/
  C : Type w
  [category : Category.{w} C]
  [monoidal : MonoidalCategory C]
  [preadditive : Preadditive C]
  [linear : Linear k C]
  [monoidalPreadditive : MonoidalPreadditive C]
  [monoidalLinear : MonoidalLinear k C]
  /-- The generators. -/
  gens : P.SoergelGenerators C
  root_surjective (s : B) : Function.Surjective (P.root s)
  obj_iso (X : C) : ∃ x : List B, Nonempty (X ≅ (x.map gens.obj).foldr (· ⊗ ·) (𝟙_ C))
  box_injective : Function.Injective gens.box
  unit (s : B) : (λ_ _).inv ≫ gens.startDot s ▷ gens.obj s ≫ gens.merge s = 𝟙 _
  unit' (s : B) : (ρ_ _).inv ≫ gens.obj s ◁ gens.startDot s ≫ gens.merge s = 𝟙 _
  counit (s : B) : gens.split s ≫ gens.endDot s ▷ gens.obj s ≫ (λ_ _).hom = 𝟙 _
  counit' (s : B) : gens.split s ≫ gens.obj s ◁ gens.endDot s ≫ (ρ_ _).hom = 𝟙 _
  assoc (s : B) : gens.merge s ▷ gens.obj s ≫ gens.merge s =
    (α_ _ _ _).hom ≫ gens.obj s ◁ gens.merge s ≫ gens.merge s
  coassoc (s : B) : gens.split s ≫ gens.split s ▷ gens.obj s =
    gens.split s ≫ gens.obj s ◁ gens.split s ≫ (α_ _ _ _).inv
  frobenius (s : B) : gens.merge s ≫ gens.split s =
    gens.split s ▷ gens.obj s ≫ (α_ _ _ _).hom ≫ gens.obj s ◁ gens.merge s
  needle (s : B) : gens.split s ≫ gens.merge s = 0
  barbell (s : B) :
    gens.startDot s ≫ gens.endDot s = gens.box (SymmetricAlgebra.ι k _ (P.root s))
  forcing (s : B) (f g : 𝓡) :
    SymmetricAlgebra.ι k _ (P.root s) * g = f - P.polyAction cs (cs.simple s) f →
      (λ_ _).inv ≫ (gens.box f : 𝟙_ C ⟶ 𝟙_ C) ▷ gens.obj s ≫ (λ_ _).hom =
        (ρ_ _).inv ≫
            gens.obj s ◁ (gens.box (P.polyAction cs (cs.simple s) f) : 𝟙_ C ⟶ 𝟙_ C) ≫
          (ρ_ _).hom + gens.endDot s ≫ (gens.box g : 𝟙_ C ⟶ 𝟙_ C) ≫ gens.startDot s
  /-- The two- and three-colour relations: a combination of graphs in the colours of a finitary
  set of two or three colours whose localization matrix vanishes is zero. -/
  multiColour [IsDomain k] (J : Finset B) (hJ : J.card = 2 ∨ J.card = 3)
      (hfin : Finite (Subgroup.closure (cs.simple '' (J : Set B)) : Subgroup W))
      {x y : List B} (hx : ∀ s ∈ x, s ∈ J) (hy : ∀ s ∈ y, s ∈ J) {n : ℤ} {m : ℕ} (c : Fin m → k)
      (ls : Fin m → List P.Layer) (hls : ∀ i, IsGraph (ls i) x y n ∧ UsesColours J (ls i))
      (hzero : ∀ e f : List Bool, e.length = x.length → f.length = y.length →
        matrixEntry cs e f (∑ i, c i • Realization.word (ls i)) = 0) :
      ∑ i, c i • gens.evalWord (ls i) x y = 0

section DiagrammaticHeckeModelInstances

variable {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}
  (D : P.DiagrammaticHeckeModel cs)

instance DiagrammaticHeckeModel.instCategory : Category D.C := D.category

instance DiagrammaticHeckeModel.instMonoidal : MonoidalCategory D.C := D.monoidal

instance DiagrammaticHeckeModel.instPreadditive : Preadditive D.C := D.preadditive

instance DiagrammaticHeckeModel.instLinear : Linear k D.C := D.linear

instance DiagrammaticHeckeModel.instMonoidalPreadditive : MonoidalPreadditive D.C :=
  D.monoidalPreadditive

instance DiagrammaticHeckeModel.instMonoidalLinear : MonoidalLinear k D.C := D.monoidalLinear

end DiagrammaticHeckeModelInstances

variable {B₂ : Type*} {M₂ : CoxeterMatrix B₂} {h₂ : Type*} [AddCommGroup h₂] [Module k h₂]
  [Module.Free k h₂] [Module.Finite k h₂]

/-- For a monoidal functor `F` with `F(B_s) ≅ B_{e(s)}`, the isomorphism `F(B_x) ≅ B_{e(x)}` of
Bott–Samelson objects (`B_x = B_{x₁} ⊗ (⋯ ⊗ (B_{xₙ} ⊗ 𝟙))`, `e(x)` the word mapped letterwise),
built from `F(𝟙) ≅ 𝟙` and `F(X ⊗ Y) ≅ F(X) ⊗ F(Y)`; through it a Soergel graph and its image under
`F` have the same boundary.
See more: Elias–Williamson, *Soergel calculus*, Remark 5.6.
Catalogue: rt-con-diagrammatic-inclusion-functor-d-s1-d-s2. -/
def SoergelGenerators.mapWordIso {P : M.Realization k h} {P₂ : M₂.Realization k h₂}
    {C₁ C₂ : Type*} [Category C₁] [MonoidalCategory C₁] [Preadditive C₁] [Linear k C₁]
    [Category C₂] [MonoidalCategory C₂] [Preadditive C₂] [Linear k C₂]
    (G₁ : P.SoergelGenerators C₁) (G₂ : P₂.SoergelGenerators C₂) {e : B → B₂} (F : C₁ ⥤ C₂)
    [F.Monoidal] (objIso : ∀ s, F.obj (G₁.obj s) ≅ G₂.obj (e s)) :
    ∀ x : List B, F.obj ((x.map G₁.obj).foldr (· ⊗ ·) (𝟙_ C₁)) ≅
      ((x.map e).map G₂.obj).foldr (· ⊗ ·) (𝟙_ C₂)
  | [] => (Functor.Monoidal.εIso F).symm
  | s :: x => (Functor.Monoidal.μIso F _ _).symm ≪≫ (objIso s ⊗ᵢ G₁.mapWordIso G₂ F objIso x)

/-- A `k`-linear monoidal functor sending generators to generators along `e : S₁ → S₂` and
`φ : R₁ → R₂`: `B_s ↦ B_{e(s)}` (through a chosen isomorphism), dots, trivalent vertices, boxes
`f ↦ φ(f)` and, whenever `e(s) ≠ e(t)` and `m_{e(s)e(t)} = m_st`, the `2m_st`-valent vertex of
`(s, t)` to that of `(e(s), e(t))` (through `F(B_x) ≅ B_{e(x)}` on its boundary words).
See more: Elias–Williamson, *Soergel calculus*, Remark 5.6.
Catalogue: rt-con-diagrammatic-inclusion-functor-d-s1-d-s2. -/
structure GeneratorFunctor {P : M.Realization k h} {P₂ : M₂.Realization k h₂} {C₁ C₂ : Type*}
    [Category C₁] [MonoidalCategory C₁] [Preadditive C₁] [Linear k C₁] [Category C₂]
    [MonoidalCategory C₂] [Preadditive C₂] [Linear k C₂] (G₁ : P.SoergelGenerators C₁)
    (G₂ : P₂.SoergelGenerators C₂) (e : B → B₂)
    (φ : 𝓡 →ₐ[k] SymmetricAlgebra k (Dual k h₂)) where
  /-- The underlying functor. -/
  functor : C₁ ⥤ C₂
  [monoidal : functor.Monoidal]
  [additive : functor.Additive]
  [linear : functor.Linear k]
  /-- The identification `F(B_s) ≅ B_{e(s)}`. -/
  objIso (s : B) : functor.obj (G₁.obj s) ≅ G₂.obj (e s)
  map_box (f : 𝓡) :
    ε functor ≫ functor.map (G₁.box f : 𝟙_ C₁ ⟶ 𝟙_ C₁) ≫ η functor = G₂.box (φ f)
  map_startDot (s : B) :
    ε functor ≫ functor.map (G₁.startDot s) ≫ (objIso s).hom = G₂.startDot (e s)
  map_endDot (s : B) :
    functor.map (G₁.endDot s) ≫ η functor = (objIso s).hom ≫ G₂.endDot (e s)
  map_merge (s : B) : μ functor _ _ ≫ functor.map (G₁.merge s) ≫ (objIso s).hom =
    ((objIso s).hom ⊗ₘ (objIso s).hom) ≫ G₂.merge (e s)
  map_split (s : B) : functor.map (G₁.split s) ≫ δ functor _ _ ≫
    ((objIso s).hom ⊗ₘ (objIso s).hom) = (objIso s).hom ≫ G₂.split (e s)
  map_vertex (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) (hst₂ : e s ≠ e t)
      (hM : M₂ (e s) (e t) = M s t) :
    (G₁.mapWordIso G₂ functor objIso _).inv ≫ functor.map (G₁.vertex s t hst hm) ≫
        (G₁.mapWordIso G₂ functor objIso _).hom =
      eqToHom (by
          have hw : ∀ n a b, (CoxeterSystem.alternatingWord a b n).map e =
              CoxeterSystem.alternatingWord (e a) (e b) n := fun n ↦ by
            induction n with
            | zero => intro a b; rfl
            | succ n ih =>
              intro a b
              simp only [CoxeterSystem.alternatingWord_succ, List.map_concat, ih]
          simp only [braidWord, hw, hM]) ≫
        G₂.vertex (e s) (e t) hst₂ (by rwa [hM]) ≫
          eqToHom (by
            have hM' : M₂ (e t) (e s) = M t s := by rw [M₂.symmetric, hM, M.symmetric]
            have hw : ∀ n a b, (CoxeterSystem.alternatingWord a b n).map e =
                CoxeterSystem.alternatingWord (e a) (e b) n := fun n ↦ by
              induction n with
              | zero => intro a b; rfl
              | succ n ih =>
                intro a b
                simp only [CoxeterSystem.alternatingWord_succ, List.map_concat, ih]
            simp only [braidWord, hw, hM'])

attribute [instance] GeneratorFunctor.monoidal GeneratorFunctor.additive GeneratorFunctor.linear

/-- The inclusion functor `ι : D_{S₁} → D_{S₂}` for `S₁ ⊆ S₂` (`e`, with `m_{e(s)e(t)} = m_st`)
and compatible realizations (`ψ : 𝔥₁^* → 𝔥₂^*` with `ψ(α_s) = α_{e(s)}` and
`⟨α_{e(s)}^∨, ψ x⟩ = ⟨α_s^∨, x⟩`, so that `ψ` intertwines the reflections `s` and `e(s)`): a
Soergel graph for `S₁` is read as one for `S₂`, boxes reinterpreted through `R₁ → R₂` induced by
`ψ`. This is the type of functors with that effect on generators.
See more: Elias–Williamson, *Soergel calculus*, Remark 5.6.
Catalogue: rt-con-diagrammatic-inclusion-functor-d-s1-d-s2. -/
abbrev DiagrammaticHeckeModel.Inclusion {P : M.Realization k h} {P₂ : M₂.Realization k h₂}
    {W W₂ : Type*} [Group W] [Group W₂] {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂}
    (D₁ : P.DiagrammaticHeckeModel cs) (D₂ : P₂.DiagrammaticHeckeModel cs₂)
    (e : B ↪ B₂) (ψ : Dual k h →ₗ[k] Dual k h₂) (_hM : ∀ s t, M₂ (e s) (e t) = M s t)
    (_hψ : ∀ s, ψ (P.root s) = P₂.root (e s))
    (_hψ' : ∀ s x, ψ x (P₂.coroot (e s)) = x (P.coroot s)) : Type _ :=
  GeneratorFunctor D₁.gens D₂.gens e (SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ ψ))

/-- Elias–Khovanov's category `DC_1` for `S_{n+1}`. Its objects are the sequences of the colours
`1, …, n` (`Fin n`); its morphisms, for `k` a domain, are the linear combinations of graphs modulo
the relations, for the type `A_n` Coxeter matrix (4-valent crossings for distant colours, 6-valent
vertices for adjacent ones) over `𝔥 = k^{n+1}`, `α_i^∨ = e_i - e_{i+1}`, `α_i = x_i - x_{i+1}`. So
`R = k[x_1, …, x_{n+1}]`, and the boxes `x_i` have degree 2.
See more: Elias–Khovanov, Diagrammatics for Soergel categories, Definition 3.8.
Catalogue: rt-def-category-dc-1. -/
abbrev EliasKhovanovCategory {n : ℕ} (P : (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k))
    (_hP : ∀ i, P.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
      P.root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
        LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ)
    {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) : Type _ :=
  ComplementaryLemmas.GraphCategory P cs

end CoxeterMatrix.Realization
