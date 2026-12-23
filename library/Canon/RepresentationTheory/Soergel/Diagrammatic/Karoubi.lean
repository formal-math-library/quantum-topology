import Canon.RepresentationTheory.Soergel.Diagrammatic.Standard
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat

universe u

open Module CategoryTheory MonoidalCategory CategoryTheory.Idempotents

noncomputable section

namespace CategoryTheory

/-- A grading of the Hom spaces of a `k`-linear category: `Hom(X, Y) = ⨁_d Hom^d(X, Y)` with
identities of degree `0` and degrees adding under composition.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 14, prose (unnumbered).
Catalogue: rt-def-category-dc2. -/
structure LinearHomGrading (k : Type*) [CommRing k] (C : Type*) [Category C] [Preadditive C]
    [Linear k C] where
  /-- The degree-`d` maps `Hom^d(X, Y)`. -/
  deg (X Y : C) : ℤ → Submodule k (X ⟶ Y)
  id_mem (X : C) : 𝟙 X ∈ deg X X 0
  comp_mem {X Y Z : C} {d e : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} :
    f ∈ deg X Y d → g ∈ deg Y Z e → f ≫ g ∈ deg X Z (d + e)
  isInternal (X Y : C) : DirectSum.IsInternal (deg X Y)

namespace LinearHomGrading

variable {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- The formal grading shifts `X(m)` of the objects of `C`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 14, prose (unnumbered).
Catalogue: rt-def-category-dc2. -/
structure Shifted (_G : LinearHomGrading k C) where
  /-- The object `X`. -/
  obj : C
  /-- The shift `m`. -/
  shift : ℤ

variable (G : LinearHomGrading k C)

/-- The degree-`0` maps `X(m) → Y(n)`: the maps `X → Y` of degree `n - m`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 14, prose (unnumbered).
Catalogue: rt-def-category-dc2. -/
instance : Category G.Shifted where
  Hom X Y := G.deg X.obj Y.obj (Y.shift - X.shift)
  id X := ⟨𝟙 X.obj, by simpa using G.id_mem X.obj⟩
  comp {X Y Z} f g := ⟨f.1 ≫ g.1, by
    rw [show Z.shift - X.shift = (Y.shift - X.shift) + (Z.shift - Y.shift) by abel]
    exact G.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Sums of degree-`0` maps.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 14, prose (unnumbered).
Catalogue: rt-def-category-dc2. -/
instance : Preadditive G.Shifted where
  homGroup X Y := inferInstanceAs (AddCommGroup (G.deg X.obj Y.obj (Y.shift - X.shift)))
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

end LinearHomGrading

end CategoryTheory

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W}

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝓠" => FractionRing (SymmetricAlgebra k (Dual k h))

/-- The grading of `D` (of `DC₁`): a Hom grading, additive under `⊗`, structural maps of degree
`0`, boxes of linear forms of degree `2`, dots `1`, trivalent vertices `-1`, `2m`-valent vertices `0`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 14, prose (unnumbered).
Catalogue: rt-def-category-dc2. -/
structure DiagrammaticHeckeModel.Grading (D : P.DiagrammaticHeckeModel cs) extends
    LinearHomGrading k D.C where
  tensor_mem {X Y X' Y' : D.C} {d e : ℤ} {f : X ⟶ Y} {g : X' ⟶ Y'} :
    f ∈ deg X Y d → g ∈ deg X' Y' e → f ⊗ₘ g ∈ deg _ _ (d + e)
  associator_mem (X Y Z : D.C) : (α_ X Y Z).hom ∈ deg _ _ 0 ∧ (α_ X Y Z).inv ∈ deg _ _ 0
  unitors_mem (X : D.C) : (λ_ X).hom ∈ deg _ _ 0 ∧ (λ_ X).inv ∈ deg _ _ 0 ∧
    (ρ_ X).hom ∈ deg _ _ 0 ∧ (ρ_ X).inv ∈ deg _ _ 0
  box_mem (x : Dual k h) : (D.gens.box (SymmetricAlgebra.ι k _ x) : 𝟙_ D.C ⟶ _) ∈ deg _ _ 2
  startDot_mem (s : B) : D.gens.startDot s ∈ deg _ _ 1
  endDot_mem (s : B) : D.gens.endDot s ∈ deg _ _ 1
  merge_mem (s : B) : D.gens.merge s ∈ deg _ _ (-1)
  split_mem (s : B) : D.gens.split s ∈ deg _ _ (-1)
  vertex_mem (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) : D.gens.vertex s t hst hm ∈ deg _ _ 0

/-- `DC₂`: the category of formal direct sums of grading shifts of objects of `DC₁` (or `D`),
built as the matrix category over the shifted objects, the morphisms being the matrices of
degree-`0` maps.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 14, prose (unnumbered).
Catalogue: rt-def-category-dc2. -/
abbrev DiagrammaticHeckeModel.ShiftedSumCat {D : P.DiagrammaticHeckeModel cs}
    (G : D.Grading) : Type _ :=
  Mat_ G.Shifted

/-- `DC = Kar(DC₂)`, the Karoubi envelope (idempotent completion) of `DC₂`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 14, prose (unnumbered).
Catalogue: rt-def-karoubi-envelope-idempotent-completion. -/
abbrev DiagrammaticHeckeModel.KaroubiEnvelope {D : P.DiagrammaticHeckeModel cs}
    (G : D.Grading) : Type _ :=
  Karoubi (DiagrammaticHeckeModel.ShiftedSumCat G)

namespace LocalizedDiagrammaticCategory

variable (DQ : P.LocalizedDiagrammaticCategory cs)

/-- The subexpression of `x` kept by `e ∈ {0,1}^d`: the letters `x_k` with `e_k = 1`, in order.
See more: Elias–Williamson, *Soergel calculus*, §5.5, p. 53, unnumbered.
Catalogue: rt-con-subsequence-standard-object-qe. -/
def subword : ∀ x : List B, (Fin x.length → Bool) → List B
  | [], _ => []
  | s :: x, e => bif e ⟨0, Nat.succ_pos _⟩ then s :: subword x (fun i ↦ e i.succ)
      else subword x (fun i ↦ e i.succ)

/-- The reflection sequence `Q_y = Q_{y₁} ⊗ (⋯ ⊗ (Q_{yₙ} ⊗ 𝟙))` of `Kar(D_Q)`, where
`Q_s = (B_s, id - α_s⁻¹ · dot ∘ dot)` is the standard summand of `B_s ≅ Q ⊕ Q_s`.
See more: Elias–Williamson, *Soergel calculus*, §5.5, p. 53, unnumbered.
Catalogue: rt-con-subsequence-standard-object-qe. -/
def reflectionObject : List B → Karoubi DQ.C
  | [] => ⟨𝟙_ DQ.C, 𝟙 _, Category.id_comp _⟩
  | s :: y => ⟨DQ.gens.obj s ⊗ (reflectionObject y).X, DQ.idem s true ⊗ₘ (reflectionObject y).p, by
      have hu : (DQ.boxQ (Ring.inverse (algebraMap 𝓡 𝓠 (SymmetricAlgebra.ι k _ (P.root s)))) :
          𝟙_ DQ.C ⟶ 𝟙_ DQ.C) ≫ DQ.gens.startDot s ≫ DQ.gens.endDot s ≫
            DQ.boxQ (Ring.inverse (algebraMap 𝓡 𝓠 (SymmetricAlgebra.ι k _ (P.root s)))) =
          DQ.boxQ (Ring.inverse (algebraMap 𝓡 𝓠 (SymmetricAlgebra.ι k _ (P.root s)))) := by
        rw [← Category.assoc (DQ.gens.startDot s), DQ.barbell, ← DQ.boxQ_algebraMap,
          ← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul]
        congr 1
        by_cases ha : IsUnit (algebraMap 𝓡 𝓠 (SymmetricAlgebra.ι k _ (P.root s)))
        · rw [Ring.inverse_mul_cancel _ ha, one_mul]
        · rw [Ring.inverse_non_unit _ ha, zero_mul, zero_mul]
      have hi : DQ.idem s true ≫ DQ.idem s true = DQ.idem s true := by
        simp only [idem, cond_true, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
          Category.comp_id, Category.assoc, reassoc_of% hu]
        abel
      rw [tensorHom_comp_tensorHom, hi, (reflectionObject y).idem]⟩

/-- The subsequence standard object `Q_e` of `B_x` in `Kar(D_Q)`: the tensor product over the
positions `k` of `Q_{x_k}` if `e_k = 1` and of `𝟙` if `e_k = 0`, i.e. the reflection sequence of
the subexpression kept by `e`.
See more: Elias–Williamson, *Soergel calculus*, §5.5, p. 53, unnumbered.
Catalogue: rt-con-subsequence-standard-object-qe. -/
def subsequenceObject (x : List B) (e : Fin x.length → Bool) : Karoubi DQ.C :=
  DQ.reflectionObject (subword x e)

end LocalizedDiagrammaticCategory

end CoxeterMatrix.Realization

namespace ComplementaryLemmas.Standardization

open CoxeterMatrix.Realization.LocalizedDiagrammaticCategory

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W} (DQ : P.LocalizedDiagrammaticCategory cs)

/-- The reflection sequence `Q_y` is a summand of the normal sequence `B_y`. -/
theorem reflectionObject_X (y : List B) : (DQ.reflectionObject y).X = DQ.word y := by
  induction y with
  | nil => rfl
  | cons s y ih => exact congrArg (DQ.gens.obj s ⊗ ·) ih

/-- A map `B_y → B_z` with bivalent vertices on all its strands, at the bottom and at the top: the
map `Q_y → B_y → B_z → Q_z` of reflection sequences.
See more: Elias–Williamson, *Soergel calculus*, (5.25), (5.27), pp. 48–50.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
def dashed {y z : List B} (φ : DQ.word y ⟶ DQ.word z) :
    DQ.reflectionObject y ⟶ DQ.reflectionObject z where
  f := (DQ.reflectionObject y).p ≫ eqToHom (reflectionObject_X DQ y) ≫ φ ≫
    eqToHom (reflectionObject_X DQ z).symm ≫ (DQ.reflectionObject z).p
  comm := by simp only [Category.assoc, Karoubi.idem, Karoubi.idem_assoc]

/-- The map from `B_{x^e}` to `B_x` with a start dot in the place of each letter that `e` omits.
See more: Elias–Williamson, *Soergel calculus*, §5.5, p. 53, unnumbered.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
def dotted : ∀ (x : List B) (e : Fin x.length → Bool), DQ.word (subword x e) ⟶ DQ.word x
  | [], _ => 𝟙 _
  | s :: x, e =>
    let y := subword x fun i ↦ e i.succ
    let step : ∀ b : Bool, DQ.word (bif b then s :: y else y) ⟶ DQ.word (s :: x)
      | true => DQ.gens.obj s ◁ dotted x fun i ↦ e i.succ
      | false => (λ_ _).inv ≫ (DQ.gens.startDot s ⊗ₘ dotted x fun i ↦ e i.succ)
    step (e ⟨0, Nat.succ_pos _⟩)

/-- The inclusion of the summand `Q_e` of `B_x`: a bivalent vertex on each letter that `e` keeps,
a start dot on each other letter.
See more: Elias–Williamson, *Soergel calculus*, §5.5, p. 53, unnumbered.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
def inclusion (x : List B) (e : Fin x.length → Bool) :
    DQ.reflectionObject (subword x e) ⟶ (toKaroubi _).obj (DQ.word x) where
  f := (DQ.reflectionObject (subword x e)).p ≫ eqToHom (reflectionObject_X DQ _) ≫ dotted DQ x e
  comm := (congrArg _ (Category.comp_id _)).trans (Karoubi.idem_assoc _ _)

/-- The cap of colour `s` divided by `α_s`: with bivalent vertices on its strands it is the dashed
cap.
See more: Elias–Williamson, *Soergel calculus*, (5.25), p. 48.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
def cap (s : B) : DQ.word [s, s] ⟶ DQ.word [] :=
  DQ.gens.obj s ◁ (ρ_ _).hom ≫ DQ.gens.merge s ≫ DQ.gens.endDot s ≫
    DQ.boxQ (Ring.inverse (algebraMap (SymmetricAlgebra k (Dual k h)) _
      (SymmetricAlgebra.ι k _ (P.root s))))

/-- The inclusion of the summand `x^e` of the formal direct sum `⨁_e x^e` of reflection sequences.
See more: Elias–Williamson, *Soergel calculus*, p. 54, inside the proof of Proposition 5.25.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
def summand (Dstd : P.StandardDiagrammaticCategory cs) (x : List B) (e : Fin x.length → Bool) :
    (Mat_.embedding _).obj (Dstd.word (subword x e)) ⟶
      ⟨Fin x.length → Bool, fun e ↦ Dstd.word (subword x e)⟩ :=
  fun _ e' ↦ if h : e = e' then eqToHom (congrArg (fun e ↦ Dstd.word (subword x e)) h) else 0

variable {DQ} in
/-- The functor `F`, with isomorphisms `i : F(Q_y) ≅ y`, sends the dashed map of `φ : B_y → B_z`
to the map `ψ : y → z` of `D^std`.
See more: Elias–Williamson, *Soergel calculus*, p. 54, inside the proof of Proposition 5.25.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
def Sends {Dstd : P.StandardDiagrammaticCategory cs} (F : Karoubi DQ.C ⥤ Mat_ Dstd.C)
    (i : ∀ y, F.obj (DQ.reflectionObject y) ≅ (Mat_.embedding _).obj (Dstd.word y)) {y z : List B}
    (φ : DQ.word y ⟶ DQ.word z) (ψ : Dstd.word y ⟶ Dstd.word z) : Prop :=
  F.map (dashed DQ φ) ≫ (i z).hom = (i y).hom ≫ (Mat_.embedding _).map ψ

end ComplementaryLemmas.Standardization

namespace CoxeterMatrix.Realization

namespace LocalizedDiagrammaticCategory

open StandardGraphs ComplementaryLemmas.Standardization

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W} (DQ : P.LocalizedDiagrammaticCategory cs)

/-- The functor `G : Kar(D_Q) → D_Q^std` (into formal direct sums, `Mat_`), quasi-inverse to the
standardization functor; `D_Q^std` is the `D^std` `Dstd` with `Q`-boxes `boxQ`. `G` is additive,
full and faithful. It sends a reflection sequence to itself, and standard graphs to themselves:
boxes, dashed caps and dashed `2m_st`-valent vertices beside dashed strands (hence also the cups,
which are inverse to the caps). It sends a normal sequence `B_x` to `⨁_e` of the reflection
sequences `x^e` of its subexpressions, and the maps into `B_x` made of bivalent vertices and start
dots to the inclusions of the summands. This fixes the matrices of all other maps of `Kar(D_Q)`.
See more: Elias–Williamson, *Soergel calculus*, p. 54, inside the proof of Proposition 5.25.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
structure StandardizationInverse (Dstd : P.StandardDiagrammaticCategory cs) where
  /-- The `Q`-boxes of `D_Q^std`. -/
  boxQ : FractionRing (SymmetricAlgebra k (Dual k h)) →ₐ[k] End (𝟙_ Dstd.C)
  boxQ_algebraMap (f : SymmetricAlgebra k (Dual k h)) : boxQ (algebraMap _ _ f) = Dstd.box f
  /-- The underlying functor. -/
  functor : Karoubi DQ.C ⥤ Mat_ Dstd.C
  [additive : functor.Additive]
  [full : functor.Full]
  [faithful : functor.Faithful]
  /-- `G(B_x) ≅ ⨁_{e ∈ {0,1}^d} x^e`. -/
  objWord (x : List B) : functor.obj ((toKaroubi _).obj (DQ.word x)) ≅
    ⟨Fin x.length → Bool, fun e ↦ Dstd.word (subword x e)⟩
  /-- `G(Q_y) ≅ y`. -/
  objReflection (y : List B) :
    functor.obj (DQ.reflectionObject y) ≅ (Mat_.embedding _).obj (Dstd.word y)
  map_inclusion (x : List B) (e : Fin x.length → Bool) :
    functor.map (inclusion DQ x e) ≫ (objWord x).hom =
      (objReflection (subword x e)).hom ≫ summand Dstd x e
  map_boxQ (a b : List B) (q : FractionRing (SymmetricAlgebra k (Dual k h))) :
    Sends functor objReflection (ctxOf DQ.gens.obj a b (y := []) (z := []) (DQ.boxQ q))
      (ctxOf Dstd.obj a b (y := []) (z := []) (boxQ q))
  map_cap (a b : List B) (s : B) : Sends functor objReflection
    (ctxOf DQ.gens.obj a b (y := [s, s]) (z := []) (cap DQ s))
    (ctxOf Dstd.obj a b (capOf Dstd.obj Dstd.cap s))
  map_vertex (a b : List B) (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) : Sends functor objReflection
    (ctxOf DQ.gens.obj a b (y := CoxeterSystem.braidWord M s t) (z := CoxeterSystem.braidWord M t s)
      (DQ.gens.vertex s t hst hm))
    (ctxOf Dstd.obj a b (y := CoxeterSystem.braidWord M s t) (z := CoxeterSystem.braidWord M t s)
      (Dstd.vertex s t hst hm).hom)

attribute [instance] StandardizationInverse.additive

end LocalizedDiagrammaticCategory

end CoxeterMatrix.Realization

end
