/-
The values on a whiskered surface and the whiskering of the equation, class by class.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Converse
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.SimpleFamily
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.WhiskeredValues
import Canon.TuraevViro.ExtendedTheory.Proofs.Bridge.Transport

/-!
# Whiskering of state-sum values

Fix a surface `h` from `m` circles to `n`, for every surface `f` out of the empty manifold a
triangulation `T f` and a triangulation `U f` of `f ≫ h` glued from it, and rules that make
states of `U f` from states of `T f` and morphisms into the values of `h`.  If the triangulated
cobordisms from the `T f` extend to the glued surfaces compatibly with the rules, then values on
the `T f` at a simple family of colours give natural values on all chord-free triangulations of
the surfaces `f ≫ h` with the circles of the `U f`, and a class with values `t` has, after
whiskering by `h`, the values `Z(h) t`.

## Main definitions

* `ShortProofs.TuraevViroExtended.InsertionSystem`: the rules.

## Main results

* `ShortProofs.TuraevViroExtended.exists_bijective_cylinder`: a chord-free triangulation maps
  bijectively onto the image of the operator of an agreeing one.
* `ShortProofs.TuraevViroExtended.exists_whiskered_values`: the values and their whiskering.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open scoped CategoryTheory.Prod TensorProduct DirectSum

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Submodules

universe v₁ v₂ u₁ u₂

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  {E' : Type u₂} [Category.{v₂} E'] [Preadditive E'] [Linear k E'] {F : E ⥤ E'} [F.Additive]
  {J : Type t} {G : J → E} {W X X' : E'} {a : E} {M M' : Type*} [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] {p : Submodule k M} {q : Submodule k M'}

omit [Linear k E] in
/-- A map between spaces with subspaces intertwines two maps into these as soon as it does on
the composites through a generating family. -/
theorem apply_eq_of_map_comp (hG : GeneratesSummands G) (iX : X ≅ F.obj a)
    (Ψ : (W ⟶ X) →ₗ[k] p) (Θ : (W ⟶ X') →ₗ[k] q) (K : M →ₗ[k] M') (t : X ⟶ X')
    (h : ∀ i (H : W ⟶ F.obj (G i)) (x : G i ⟶ a),
      K (Ψ (H ≫ F.map x ≫ iX.inv)).1 = (Θ ((H ≫ F.map x ≫ iX.inv) ≫ t)).1)
    (y : W ⟶ X) : K (Ψ y).1 = (Θ (y ≫ t)).1 :=
  LinearMap.congr_fun (map_comp_hom_ext hG iX (L := (K ∘ₗ p.subtype) ∘ₗ Ψ)
    (L' := q.subtype ∘ₗ Θ ∘ₗ Linear.rightComp k W t) h) y

/-- Pairings with the spaces of a simple family are dinatural. -/
theorem dinatural_of_simple [F.Linear k] (hG : Pieces.IsSimpleFamily k G)
    {P : Type*} [AddCommGroup P] [Module k P] {T : J → Type*} [∀ i, AddCommGroup (T i)]
    [∀ i, Module k (T i)] (Φ : ∀ i, (G i ⟶ a) ≃ₗ[k] T i)
    (B : ∀ i, (W ⟶ F.obj (G i)) →ₗ[k] T i →ₗ[k] P) {i i' : J} (φ : G i ⟶ G i')
    (H : W ⟶ F.obj (G i)) (x : G i' ⟶ a) :
    B i H (Φ i (φ ≫ x)) = B i' (H ≫ F.map φ) (Φ i' x) := by
  by_cases h : i = i'
  · subst h
    obtain ⟨c, rfl⟩ := hG.exists_eq_smul φ
    simp
  · simp [hG.eq_zero h φ]

end Submodules

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {m n : ℕ}
  {g g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
  {W₀ W₁ : TwoBordism g g}
  {S : SurfaceTriangulation false g (markedPoint n)}
  {S' : SurfaceTriangulation false g (markedPoint n)}

/-- Two cylinders from one chord-free triangulation to another triangulation have one state sum
on the image of its operator. -/
theorem map_eq_map_cylinder (hD₀ : D.1 ≠ 0)
    (hexists : ∀ (X : TwoBordism g g) {T T' : SurfaceTriangulation false g (markedPoint n)},
      T.AgreeOnCircles T' → T.HaveNoCommonChord T' → Nonempty (CobordismTriangulation X T T'))
    (hproj : ∀ {X : TwoBordism g g} {T T' : SurfaceTriangulation false g (markedPoint n)}
      (K : CobordismTriangulation X T T') (Y : Fin n → Center C),
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hcomp : ∀ {X X' X'' : TwoBordism g g}, TwoBordism.Class.mk X = 𝟙 g →
      TwoBordism.Class.mk X' = 𝟙 g → TwoBordism.Class.mk X'' = 𝟙 g →
      ∀ {T T' T'' : SurfaceTriangulation false g (markedPoint n)}
        (K : CobordismTriangulation X T T') (K' : CobordismTriangulation X' T' T'')
        (K'' : CobordismTriangulation X'' T T'') (Y : Fin n → Center C),
        K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
    (hid : ∀ {X : TwoBordism g g}, TwoBordism.Class.mk X = 𝟙 g →
      ∀ {T : SurfaceTriangulation false g (markedPoint n)} (K : CobordismTriangulation X T T)
        (Y : Fin n → Center C),
        T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hS : S.IsChordFree) (hW₀ : TwoBordism.Class.mk W₀ = 𝟙 g)
    (hW₁ : TwoBordism.Class.mk W₁ = 𝟙 g) (K : CobordismTriangulation W₀ S S')
    (K' : CobordismTriangulation W₁ S S') (Y : Fin n → Center C)
    {a : S.closure.space k Y}
    (ha : a ∈ LinearMap.range (S.closure.projector k Y ⟨r.1, r.2.1⟩)) :
    K'.relative.map k Y r D a = K.relative.map k Y r D a := by
  have hdim := categoryDim_ne_zero k D.2 hD₀
  obtain ⟨E⟩ := hexists W₀ (SurfaceTriangulation.AgreeOnCircles.refl S) hS.haveNoCommonChord
  let P := S'.closure.projector k Y ⟨r.1, r.2.1⟩
  let P₀ := S.closure.projector k Y ⟨r.1, r.2.1⟩
  have hfix : K'.relative.map k Y r D a = P (K'.relative.map k Y r D a) :=
    ((mem_range_projector_iff k _ _ hdim Y _).1 (mem_range_map r D (hproj K' Y) ha)).symm
  refine hfix.trans ?_
  refine (congrArg P (LinearMap.congr_fun (hcomp hW₀ hW₀ hW₁ E K K' Y) a)).trans ?_
  refine (LinearMap.congr_fun (hproj K Y) _).trans ?_
  refine congrArg (K.relative.map k Y r D) ?_
  exact (LinearMap.congr_fun (hid hW₀ E Y) a).trans ((mem_range_projector_iff k _ _ hdim Y _).1 ha)

/-- Every class of cobordisms between surfaces out of the empty manifold has a representative. -/
theorem exists_mk_eq (η : g ⟶ g') : ∃ X : TwoBordism g g', TwoBordism.Class.mk X = η :=
  Quot.exists_rep η

/-- An isomorphism class has a triangulation from a chord-free triangulation to every agreeing
one, which carries the image of the operator bijectively onto that of the other. -/
theorem exists_bijective_cylinder (hD₀ : D.1 ≠ 0)
    (hexists : ∀ {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (X : TwoBordism f f') {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)},
      T.AgreeOnCircles T' → T.HaveNoCommonChord T' → Nonempty (CobordismTriangulation X T T'))
    (hfree : ∀ {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n))
      (f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      ∃ T' : SurfaceTriangulation false f' (markedPoint n),
        T'.IsChordFree ∧ T.AgreeOnCircles T')
    (hcomp : ∀ {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {η : f ⟶ f'} {η' : f' ⟶ f''}
      {X : TwoBordism f f'} {X' : TwoBordism f' f''} {X'' : TwoBordism f f''},
      TwoBordism.Class.mk X = η → TwoBordism.Class.mk X' = η' →
      TwoBordism.Class.mk X'' = η ≫ η' →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)}
        {T' : SurfaceTriangulation false f' (markedPoint n)}
        {T'' : SurfaceTriangulation false f'' (markedPoint n)}
        (K : CobordismTriangulation X T T') (K' : CobordismTriangulation X' T' T'')
        (K'' : CobordismTriangulation X'' T T'') (Y : Fin n → Center C),
        K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
    (hproj : ∀ {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {X : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)}
      (K : CobordismTriangulation X T T') (Y : Fin n → Center C),
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hid : ∀ {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {X : TwoBordism f f}, TwoBordism.Class.mk X = 𝟙 f →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)} (K : CobordismTriangulation X T T)
        (Y : Fin n → Center C),
        T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hrank : ∀ {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {T₁ T : SurfaceTriangulation false f (markedPoint n)},
      T₁.IsChordFree → T₁.AgreeOnCircles T → ∀ Y : Fin n → Center C, Nonempty
        (LinearMap.range (T₁.closure.projector k Y ⟨r.1, r.2.1⟩) ≃ₗ[k]
          LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)))
    (hfin : ∀ {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {T : SurfaceTriangulation false f (markedPoint n)} (Y : Fin n → Center C), T.IsChordFree →
      FiniteDimensional k (LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)))
    (i : g ≅ g') (hS : S.IsChordFree) {R' : SurfaceTriangulation false g' (markedPoint n)}
    (ha : S.AgreeOnCircles R') :
    ∃ (X₀ : TwoBordism g g') (L : CobordismTriangulation X₀ S R'),
      TwoBordism.Class.mk X₀ = i.hom ∧
        ∀ Y : Fin n → Center C, Function.Bijective (rangeMap r D L Y (hproj L Y)) := by
  obtain ⟨X₀, hX₀⟩ := exists_mk_eq i.hom
  obtain ⟨L⟩ := hexists X₀ ha hS.haveNoCommonChord
  obtain ⟨T₁, hT₁, hT₁a⟩ := hfree R' g'
  refine ⟨X₀, L, hX₀, fun Y => ?_⟩
  refine rangeMap_bijective r D (i := i) hX₀ hexists hproj
    (fun {_ _} j {X} hX {R R'} K Y hR => ?_) hS ha hT₁ hT₁a Y (hrank hT₁ hT₁a.symm Y).some
    (hfin Y hS) L
  obtain ⟨X', hX'⟩ := exists_mk_eq j.inv
  obtain ⟨X₂, hX₂⟩ := exists_mk_eq (𝟙 _)
  obtain ⟨K'⟩ := hexists X' K.agreeOnCircles.symm hR.haveNoCommonChord_right
  obtain ⟨K₀⟩ := hexists X₂ (SurfaceTriangulation.AgreeOnCircles.refl R) hR.haveNoCommonChord
  exact rangeMap_injective r D hD₀ K K' K₀ Y (hproj K Y) (hproj K' Y)
    (hcomp hX hX' (hX₂.trans j.hom_inv_id.symm) K K' K₀ Y) (hid hX₂ K₀ Y)

/-- A vector is the value of a cobordism when a bijective cylinder at the target carries it to the
state sum of the composite. -/
theorem value_eq_of_cylinder (hD₀ : D.1 ≠ 0)
    {g'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {X : TwoBordism g g'} {X₀ : TwoBordism g' g''} {X₁ : TwoBordism g g''}
    {R : SurfaceTriangulation false g' (markedPoint n)}
    {R' : SurfaceTriangulation false g'' (markedPoint n)}
    (K : CobordismTriangulation X S R) (L : CobordismTriangulation X₀ R R')
    (K₁ : CobordismTriangulation X₁ S R') (Y : Fin n → Center C)
    (hK : R.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      K.relative.map k Y r D ∘ₗ S.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hL : R'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ L.relative.map k Y r D =
      L.relative.map k Y r D ∘ₗ R.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hinj : Function.Injective (rangeMap r D L Y hL))
    (hcomp : K₁.relative.map k Y r D = L.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
    (x : LinearMap.range (S.closure.projector k Y ⟨r.1, r.2.1⟩))
    (x' : LinearMap.range (R.closure.projector k Y ⟨r.1, r.2.1⟩))
    (hx : L.relative.map k Y r D x'.1 = K₁.relative.map k Y r D x.1) :
    K.value k Y r D x.1 = x'.1 := by
  rw [value_eq_rangeMap r D hD₀ K Y hK x]
  refine congrArg Subtype.val (hinj (Subtype.ext ?_))
  exact (LinearMap.congr_fun hcomp x.1).symm.trans hx.symm

/-- A bijective cylinder that carries a vector to the image under a morphism of colours of what it
carries another to, starts from the image of that other vector. -/
theorem eq_colourMap_of_rangeMap {X₀ : TwoBordism g g'}
    {S' : SurfaceTriangulation false g' (markedPoint n)} (L : CobordismTriangulation X₀ S S')
    {Y Y' : Fin n → Center C} (φ : ∀ j, Y j ⟶ Y' j)
    (hL : S'.closure.projector k Y' ⟨r.1, r.2.1⟩ ∘ₗ L.relative.map k Y' r D =
      L.relative.map k Y' r D ∘ₗ S.closure.projector k Y' ⟨r.1, r.2.1⟩)
    (hinj : Function.Injective (rangeMap r D L Y' hL))
    (x : LinearMap.range (S.closure.projector k Y ⟨r.1, r.2.1⟩))
    (x' : LinearMap.range (S.closure.projector k Y' ⟨r.1, r.2.1⟩))
    (hx : L.relative.map k Y' r D x'.1 =
      S'.closure.colourMap k φ (L.relative.map k Y r D x.1)) :
    x'.1 = S.closure.colourMap k φ x.1 := by
  have hmem := colourMap_mem_range_projector k S.closure ⟨r.1, r.2.1⟩ φ x.2
  refine congrArg Subtype.val (hinj (a₂ := ⟨_, hmem⟩) (Subtype.ext ?_))
  exact hx.trans (LinearMap.congr_fun (map_comp_colourMap k L.relative φ r D) x.1).symm

variable {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  (h : TuraevViro.circles m ⟶ TuraevViro.circles n)
  (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier)

/-- Triangulations `surface o` of the surfaces `F o ≫ h` with rules that make their states from
states of `T o` and morphisms into the values of `h`: natural in the outer colours, bijective on
the sums over the family `simples`, and followed by the state sums of the whiskered triangulated
classes. -/
structure InsertionSystem {σ : Type*}
    (F : σ → ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles m))
    (T : ∀ o, SurfaceTriangulation false (F o) (markedPoint m))
    {I : Type t} [DecidableEq I] (simples : I → Fin m → DrinfeldCenter C) where
  /-- The glued triangulation. -/
  surface : ∀ o, SurfaceTriangulation false (F o ≫ h) (markedPoint n)
  /-- The rule. -/
  insertion : ∀ o (Y : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C),
    ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
        (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ))) →ₗ[k]
      LinearMap.range ((T o).closure.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩) →ₗ[k]
        LinearMap.range ((surface o).closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)
  /-- The rule is natural in the outer colours. -/
  natural : ∀ o (Y Y' : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C)
    (g : ∀ j, Y j ⟶ Y' j) (H : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
      (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ)))
    (a : LinearMap.range ((T o).closure.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩)),
    (insertion o Y' i ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ H) a).1 =
      (surface o).closure.colourMap k (fun j => g j) (insertion o Y i H a).1
  /-- The sums over the family are the images of the operators. -/
  bijective : ∀ o (Y : Fin n → DrinfeldCenter C), Function.Bijective (DirectSum.toModule k I _
    fun l => TensorProduct.lift (insertion o Y (simples l)))
  /-- The state sums of whiskered triangulated classes follow the rules. -/
  square : ∀ {o o' : σ}
    {η : F o ⟶ F o'} {X : TwoBordism (F o) (F o')}, TwoBordism.Class.mk X = η →
    ∀ (K : CobordismTriangulation X (T o) (T o'))
      (U₀ : SurfaceTriangulation false (F o ≫ h) (markedPoint n)),
      U₀.IsChordFree → U₀.AgreeOnCircles (surface o) →
      ∃ (X₀ : TwoBordism (F o ≫ h) (F o ≫ h)) (L : CobordismTriangulation X₀ U₀ (surface o))
        (X₁ : TwoBordism (F o ≫ h) (F o' ≫ h)) (K₁ : CobordismTriangulation X₁ U₀ (surface o')),
        TwoBordism.Class.mk X₀ = 𝟙 (F o ≫ h) ∧ TwoBordism.Class.mk X₁ = η ▷ h ∧
        ∀ (Y : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C) H a b x,
          K.relative.map k (fun j => (i j : Center C)) r D a.1 = b.1 →
          L.relative.map k (fun j => (Y j : Center C)) r D x = (insertion o Y i H a).1 →
          K₁.relative.map k (fun j => (Y j : Center C)) r D x = (insertion o' Y i H b).1

/-- The rules of an insertion system turn values at the simple family into natural values on the
glued surfaces. -/
theorem exists_insertion_values {σ : Type*}
    (F : σ → ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles m))
    (T : ∀ o, SurfaceTriangulation false (F o) (markedPoint m))
    {I : Type t} [DecidableEq I] (simples : I → Fin m → DrinfeldCenter C)
    (hsimples : Pieces.IsSimpleFamily k fun l =>
      (circleProduct Z m).obj fun j => e.functor.obj ((simples l j)ᘁ))
    (A : InsertionSystem r D Z h e F T simples)
    (Φ : ∀ o (l : I),
      ((circleProduct Z m).obj (fun j => e.functor.obj ((simples l j)ᘁ)) ⟶ surfaceObject Z (F o)) ≃ₗ[k]
        LinearMap.range
          ((T o).closure.projector k (fun j => (simples l j : Center C)) ⟨r.1, r.2.1⟩)) (o : σ) :
    ∃ Θ : ∀ Y : Fin n → DrinfeldCenter C,
        ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z (F o ≫ h)) ≃ₗ[k]
          LinearMap.range
            ((A.surface o).closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩),
      (∀ Y l H x, Θ Y (H ≫ (middleMap Z h).functor.map x ≫ (whiskerObjectIso Z h (F o)).inv) =
        A.insertion o Y (simples l) H (Φ o l x)) ∧
      ∀ (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j)
        (y : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z (F o ≫ h)),
        (Θ Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ y)).1 =
          (A.surface o).closure.colourMap k (fun j => g j) (Θ Y y).1 := by
  choose Θ hΘ using fun Y : Fin n → DrinfeldCenter C =>
    exists_linearEquiv_map_comp (F := (middleMap Z h).functor) hsimples.generates (ι := id)
      hsimples.generates (whiskerObjectIso Z h (F o)) (Φ o)
      (fun l => A.insertion o Y (simples l)) (fun _ _ => Set.univ)
      (fun _ _ _ => Submodule.subset_span (Set.mem_univ _))
      (fun l l' φ _ H x => dinatural_of_simple hsimples (Φ o)
        (fun l => A.insertion o Y (simples l)) φ H x) (A.bijective o Y)
  refine ⟨Θ, hΘ, fun Y Y' g y => ?_⟩
  refine LinearMap.congr_fun (map_comp_hom_ext (F := (middleMap Z h).functor)
    hsimples.generates (whiskerObjectIso Z h (F o))
    (L := (Submodule.subtype _ ∘ₗ (Θ Y').toLinearMap) ∘ₗ
      Linear.leftComp k _ ((circleProduct Z n).map fun j => e.functor.map ((g j)ᘁ)))
    (L' := (A.surface o).closure.colourMap k (fun j => g j) ∘ₗ
      Submodule.subtype _ ∘ₗ (Θ Y).toLinearMap) fun l H x => ?_) y
  exact ((congrArg (fun z => (Θ Y' z).1) (Category.assoc _ _ _).symm).trans
    (congrArg Subtype.val (hΘ Y' l _ x))).trans ((A.natural o Y Y' (simples l) g H _).trans
    (congrArg (fun z => (A.surface o).closure.colourMap k (fun j => g j) z.1)
      (hΘ Y l H x)).symm)

/-- **Values on the whiskered surfaces and whiskering of values.**  Let an
insertion system be given over chord-free triangulations that agree on the circles, with a
simple family of middle colours.  Then values on the chosen triangulations at these colours give
natural values on the chord-free triangulations with these circles, and a class whose values at
these colours are composition with `t` has, whiskered by `h`, the values composition with the image
of `t`. -/
theorem exists_whiskered_values (hD₀ : D.1 ≠ 0)
    (hexists : ∀ {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (X : TwoBordism f f') {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)},
      T.AgreeOnCircles T' → T.HaveNoCommonChord T' → Nonempty (CobordismTriangulation X T T'))
    (hexists' : ∀ {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles m}
      (X : TwoBordism f f') {T : SurfaceTriangulation false f (markedPoint m)}
      {T' : SurfaceTriangulation false f' (markedPoint m)},
      T.AgreeOnCircles T' → T.HaveNoCommonChord T' → Nonempty (CobordismTriangulation X T T'))
    (hfree : ∀ {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n))
      (f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      ∃ T' : SurfaceTriangulation false f' (markedPoint n),
        T'.IsChordFree ∧ T.AgreeOnCircles T')
    (hcomp : ∀ {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {η : f ⟶ f'} {η' : f' ⟶ f''}
      {X : TwoBordism f f'} {X' : TwoBordism f' f''} {X'' : TwoBordism f f''},
      TwoBordism.Class.mk X = η → TwoBordism.Class.mk X' = η' →
      TwoBordism.Class.mk X'' = η ≫ η' →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)}
        {T' : SurfaceTriangulation false f' (markedPoint n)}
        {T'' : SurfaceTriangulation false f'' (markedPoint n)}
        (K : CobordismTriangulation X T T') (K' : CobordismTriangulation X' T' T'')
        (K'' : CobordismTriangulation X'' T T'') (Y : Fin n → Center C),
        K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
    (hproj : ∀ {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {X : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)}
      (K : CobordismTriangulation X T T') (Y : Fin n → Center C),
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hproj' : ∀ {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles m}
      {X : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint m)}
      {T' : SurfaceTriangulation false f' (markedPoint m)}
      (K : CobordismTriangulation X T T') (Y : Fin m → Center C),
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hid : ∀ {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {X : TwoBordism f f}, TwoBordism.Class.mk X = 𝟙 f →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)} (K : CobordismTriangulation X T T)
        (Y : Fin n → Center C),
        T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hrank : ∀ {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {T₁ T : SurfaceTriangulation false f (markedPoint n)},
      T₁.IsChordFree → T₁.AgreeOnCircles T → ∀ Y : Fin n → Center C, Nonempty
        (LinearMap.range (T₁.closure.projector k Y ⟨r.1, r.2.1⟩) ≃ₗ[k]
          LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)))
    (hfin : ∀ {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {T : SurfaceTriangulation false f (markedPoint n)} (Y : Fin n → Center C), T.IsChordFree →
      FiniteDimensional k (LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)))
    {σ : Type*} (F : σ → ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles m))
    (T : ∀ o, SurfaceTriangulation false (F o) (markedPoint m))
    (hT : ∀ o, (T o).IsChordFree) (hTT : ∀ o o', (T o).AgreeOnCircles (T o'))
    {I : Type t} [DecidableEq I] (simples : I → Fin m → DrinfeldCenter C)
    (hsimples : Pieces.IsSimpleFamily k fun l =>
      (circleProduct Z m).obj fun j => e.functor.obj ((simples l j)ᘁ))
    (A : InsertionSystem r D Z h e F T simples)
    (Φ : ∀ o (l : I),
      ((circleProduct Z m).obj (fun j => e.functor.obj ((simples l j)ᘁ)) ⟶ surfaceObject Z (F o)) ≃ₗ[k]
        LinearMap.range
          ((T o).closure.projector k (fun j => (simples l j : Center C)) ⟨r.1, r.2.1⟩)) :
    ∃ Ψ : ∀ o (U₀ : SurfaceTriangulation false (F o ≫ h) (markedPoint n)),
        U₀.IsChordFree → U₀.AgreeOnCircles (A.surface o) → ∀ Y : Fin n → DrinfeldCenter C,
        ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
            surfaceObject Z (F o ≫ h)) ≃ₗ[k]
          LinearMap.range (U₀.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩),
      (∀ o U₀ hc ha (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j)
        (y : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z (F o ≫ h)),
        (Ψ o U₀ hc ha Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ y)).1 =
          U₀.closure.colourMap k (fun j => g j) (Ψ o U₀ hc ha Y y).1) ∧
      ∀ {o o' : σ} (η : F o ⟶ F o') (t : surfaceObject Z (F o) ⟶ surfaceObject Z (F o')),
        (∀ X : TwoBordism (F o) (F o'), TwoBordism.Class.mk X = η →
          ∀ (K : CobordismTriangulation X (T o) (T o')) (l : I) x,
            K.value k (fun j => (simples l j : Center C)) r D (Φ o l x).1 = (Φ o' l (x ≫ t)).1) →
        ∀ X' : TwoBordism (F o ≫ h) (F o' ≫ h), TwoBordism.Class.mk X' = η ▷ h →
          ∀ {U₀ : SurfaceTriangulation false (F o ≫ h) (markedPoint n)}
            {U₀' : SurfaceTriangulation false (F o' ≫ h) (markedPoint n)} hc ha hc' ha'
            (K' : CobordismTriangulation X' U₀ U₀') (Y : Fin n → DrinfeldCenter C) y,
            K'.value k (fun j => (Y j : Center C)) r D (Ψ o U₀ hc ha Y y).1 =
              (Ψ o' U₀' hc' ha' Y (y ≫ (whiskerObjectIso Z h (F o)).hom ≫
                (middleMap Z h).functor.map t ≫ (whiskerObjectIso Z h (F o')).inv)).1 := by
  have hdim := categoryDim_ne_zero k D.2 hD₀
  choose Θ hΘ hΘnat using exists_insertion_values r D Z h e F T simples hsimples A Φ
  -- a chord-free triangulation with the circles of a glued one maps bijectively onto it
  let G := Σ' (o : σ) (U₀ : SurfaceTriangulation false (F o ≫ h) (markedPoint n)),
    U₀.IsChordFree ∧ U₀.AgreeOnCircles (A.surface o)
  have hL : ∀ p : G, ∃ (X₀ : TwoBordism (F p.1 ≫ h) (F p.1 ≫ h))
      (L : CobordismTriangulation X₀ p.2.1 (A.surface p.1)),
      TwoBordism.Class.mk X₀ = 𝟙 (F p.1 ≫ h) ∧
      ∀ Y : Fin n → Center C, Function.Bijective (rangeMap r D L Y (hproj L Y)) := fun p =>
    exists_bijective_cylinder r D hD₀ hexists hfree hcomp hproj hid hrank hfin (Iso.refl _)
      p.2.2.1 p.2.2.2
  choose X₀ L hX₀ hLbij using hL
  let B (p : G) (Y : Fin n → DrinfeldCenter C) := LinearEquiv.ofBijective _
    (hLbij p fun j => (Y j : Center C))
  let Ψ (o : σ)
    (U₀ : SurfaceTriangulation false (F o ≫ h) (markedPoint n)) (hc : U₀.IsChordFree)
    (ha : U₀.AgreeOnCircles (A.surface o)) (Y : Fin n → DrinfeldCenter C) :=
    (Θ o Y).trans (B ⟨o, U₀, hc, ha⟩ Y).symm
  -- the triangulated cylinder takes the values back to the glued surface
  have hA : ∀ (p : G) Y y, (L p).relative.map k (fun j => (Y j : Center C)) r D
      (Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 Y y).1 = (Θ p.1 Y y).1 := fun p Y y =>
    congrArg Subtype.val ((B p Y).apply_symm_apply (Θ p.1 Y y))
  clear_value Ψ
  refine ⟨Ψ, fun o U₀ hc ha Y Y' g y => ?_, fun {o o'} η t hη X' hX' {U₀ U₀'} hc ha hc' ha'
    K' Y y => ?_⟩
  · exact eq_colourMap_of_rangeMap r D (L ⟨o, U₀, hc, ha⟩) (fun j => g j)
      (hproj (L ⟨o, U₀, hc, ha⟩) _) (hLbij ⟨o, U₀, hc, ha⟩ _).1 _ _
      ((hA ⟨o, U₀, hc, ha⟩ Y' _).trans ((hΘnat o Y Y' g y).trans
        (congrArg _ (hA ⟨o, U₀, hc, ha⟩ Y y).symm)))
  · obtain ⟨X, hX⟩ := exists_mk_eq η
    obtain ⟨K⟩ := hexists' X (hTT o o') (hT o).haveNoCommonChord
    obtain ⟨X₀', L', X₁, K₁, hX₀', hX₁, hK₁⟩ := A.square hX K U₀ hc ha
    let p : G := ⟨o, U₀, hc, ha⟩
    let p' : G := ⟨o', U₀', hc', ha'⟩
    let Y₀ : Fin n → Center C := fun j => (Y j : Center C)
    -- the composite with the cylinder at the target is the whiskered triangulation
    have hc₃ := hcomp hX' (hX₀ p') (hX₁.trans (Category.comp_id _).symm) K' (L p') K₁ Y₀
    let t' := (whiskerObjectIso Z h (F o)).hom ≫ (middleMap Z h).functor.map t ≫
      (whiskerObjectIso Z h (F o')).inv
    suffices hs : K₁.relative.map k Y₀ r D (Ψ o U₀ hc ha Y y).1 = (Θ o' Y (y ≫ t')).1 by
      exact value_eq_of_cylinder r D hD₀ K' (L p') K₁ Y₀ (hproj K' Y₀) (hproj (L p') Y₀)
        (hLbij p' Y₀).1 hc₃ _ _ ((hA p' Y (y ≫ t')).trans hs.symm)
    have hfix : ∀ (l : I) (x : _ ⟶ surfaceObject Z (F o)),
        K.relative.map k (fun j => (simples l j : Center C)) r D (Φ o l x).1 =
          (Φ o' l (x ≫ t)).1 :=
      fun l x => ((mem_range_projector_iff k _ _ hdim _ _).1 (by
        obtain ⟨b, hb⟩ := (Φ o l x).2
        exact ⟨_, (LinearMap.congr_fun (hproj' K _) b).trans (congrArg _ hb)⟩)).symm.trans
          (hη X hX K l x)
    refine apply_eq_of_map_comp (F := (middleMap Z h).functor)
      hsimples.generates (whiskerObjectIso Z h (F o))
      (Ψ o U₀ hc ha Y).toLinearMap (Θ o' Y).toLinearMap (K₁.relative.map k Y₀ r D) t'
      (fun i H x => ?_) y
    refine (hK₁ Y (simples i) H (Φ o i x) (Φ o' i (x ≫ t)) _ (hfix i x) ?_).trans
      (congrArg Subtype.val ((hΘ o' Y i H (x ≫ t)).symm.trans (congrArg (Θ o' Y) ?_)))
    · refine (map_eq_map_cylinder r D hD₀ (fun X => hexists X) (fun K Y => hproj K Y)
        (fun {X X' X''} hX hX' hX'' {T T' T''} K K' K'' Y =>
          hcomp hX hX' (hX''.trans (Category.comp_id _).symm) K K' K'' Y)
        (fun {X} hX {T} K Y => hid hX K Y) hc (hX₀ p) hX₀' (L p) L' Y₀
        (Ψ o U₀ hc ha Y _).2).trans ?_
      exact (hA p Y _).trans (congrArg Subtype.val (hΘ o Y i H x))
    · simp [t', Functor.map_comp]

end ShortProofs.TuraevViroExtended

end
