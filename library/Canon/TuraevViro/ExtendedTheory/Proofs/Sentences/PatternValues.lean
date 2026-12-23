/-
From one pattern of the circles to all of them.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.ClassMorphism
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.Whiskering

/-!
# Values on all patterns of the circles

Cobordisms are triangulated between triangulations with one pattern of the circles.  Given values
at a simple family of colours on chord-free triangulations with one pattern and, for every pattern,
an insertion system for the identity surface of the circles, the unit isomorphism carries them to
natural values on every chord-free triangulation, and the state sums of a class keep their
morphism.

## Main results

* `ShortProofs.TuraevViroExtended.cobordismValue_rightUnitor_naturality`: the value of the unit
  isomorphism is natural in the value of the surface.
* `ShortProofs.TuraevViroExtended.exists_patternValues`: the values on all patterns.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open scoped CategoryTheory.Prod

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}

omit [IsAlgClosed k] in
/-- The value of the unit isomorphism is natural in the value of the surface. -/
theorem cobordismValue_rightUnitor_naturality {n : ℕ}
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    (t : surfaceObject Z f ⟶ surfaceObject Z f') :
    cobordismValue Z (Bicategory.rightUnitor f).inv ≫ (whiskerObjectIso Z (𝟙 _) f).hom ≫
      (middleMap Z (𝟙 (TuraevViro.circles n))).functor.map t ≫
        (whiskerObjectIso Z (𝟙 _) f').inv = t ≫ cobordismValue Z (Bicategory.rightUnitor f').inv := by
  let I := V.imageObj Z (TuraevViro.circles n)
  let a : (middleMap Z (𝟙 (TuraevViro.circles n))).functor ⟶ 𝟭 I :=
    (Z.mapId (TuraevViro.circles n)).hom
  have hρ : ∀ g : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n,
      cobordismValue Z (Bicategory.rightUnitor g).hom =
        (whiskerObjectIso Z (𝟙 _) g).hom ≫ a.app (surfaceObject Z g) := fun g => by
    unfold cobordismValue
    rw [Pseudofunctor.map₂_right_unitor]
    exact congrArg ((whiskerObjectIso Z (𝟙 _) g).hom ≫ ·)
      (Category.comp_id (a.app (surfaceObject Z g)))
  have hW : ((whiskerObjectIso Z (𝟙 _) f).hom ≫
      (middleMap Z (𝟙 (TuraevViro.circles n))).functor.map t ≫
        (whiskerObjectIso Z (𝟙 _) f').inv) ≫ cobordismValue Z (Bicategory.rightUnitor f').hom =
      cobordismValue Z (Bicategory.rightUnitor f).hom ≫ t := by
    rw [hρ, hρ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) (a.naturality t)
  have h₁ : cobordismValue Z (Bicategory.rightUnitor f).inv ≫ cobordismValue Z (Bicategory.rightUnitor f).hom = 𝟙 _ :=
    cobordismValue_hom_inv (Bicategory.rightUnitor f).symm
  have h₂ : cobordismValue Z (Bicategory.rightUnitor f').hom ≫ cobordismValue Z (Bicategory.rightUnitor f').inv = 𝟙 _ :=
    cobordismValue_hom_inv (Bicategory.rightUnitor f')
  generalize ((whiskerObjectIso Z (𝟙 _) f).hom ≫
      (middleMap Z (𝟙 (TuraevViro.circles n))).functor.map t ≫
        (whiskerObjectIso Z (𝟙 _) f').inv) = w at hW ⊢
  exact (((congrArg (_ ≫ ·) ((Category.comp_id w).symm.trans
    ((congrArg (w ≫ ·) h₂.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) hW))))).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ t) h₁).trans (Category.id_comp t)))))

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier) {n : ℕ}

/-- **Values on all patterns of the circles.**  Let values at a simple family of colours be given
on chord-free triangulations `T o` of surfaces `F o` which agree on the circles, and, for every
chord-free triangulation of one of these surfaces, an insertion system of the identity surface of
the circles whose glued triangulations have its pattern.  Then there are natural values on all
chord-free triangulations of the surfaces `F o`, and a class with a morphism through the given
values has it through these. -/
theorem exists_patternValues (hD₀ : D.1 ≠ 0)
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
    {σ : Type*} (F : σ → ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n))
    (T : ∀ o, SurfaceTriangulation false (F o) (markedPoint n))
    (hT : ∀ o, (T o).IsChordFree) (hTT : ∀ o o', (T o).AgreeOnCircles (T o'))
    {I : Type t} [DecidableEq I] (simples : I → Fin n → DrinfeldCenter C)
    (hsimples : Pieces.IsSimpleFamily k fun l =>
      (circleProduct Z n).obj fun j => e.functor.obj ((simples l j)ᘁ))
    (hsys : ∀ (o : σ) (U : SurfaceTriangulation false (F o) (markedPoint n)), U.IsChordFree →
      ∃ A : InsertionSystem r D Z (𝟙 (TuraevViro.circles n)) e F T simples,
        ∀ o', (A.surface o').AgreeOnCircles U)
    (Φ : ∀ o (l : I),
      ((circleProduct Z n).obj (fun j => e.functor.obj ((simples l j)ᘁ)) ⟶ surfaceObject Z (F o)) ≃ₗ[k]
        LinearMap.range
          ((T o).closure.projector k (fun j => (simples l j : Center C)) ⟨r.1, r.2.1⟩)) :
    ∃ Ψ : ∀ o, ChordFreeSpaces r e (F o), (∀ o, (Ψ o).IsNatural) ∧
      ∀ (o o' : σ) (η : F o ⟶ F o') t,
        (∀ X : TwoBordism (F o) (F o'), TwoBordism.Class.mk X = η →
          ∀ (K : CobordismTriangulation X (T o) (T o')) (l : I) x,
            K.value k (fun j => (simples l j : Center C)) r D (Φ o l x).1 = (Φ o' l (x ≫ t)).1) →
          IsClassMorphism r e D (Ψ o) (Ψ o') η t := by
  classical
  -- one insertion system for each pattern
  let P := Σ' (o : σ) (U : SurfaceTriangulation false (F o) (markedPoint n)), U.IsChordFree
  let agree : Setoid P := ⟨fun p p' => p.2.1.AgreeOnCircles p'.2.1,
    ⟨fun p => .refl p.2.1, fun h => h.symm, fun h h' => h.trans h'⟩⟩
  choose A hA using hsys
  let sys (q : Quotient agree) := A q.out.1 q.out.2.1 q.out.2.2
  choose Θ hΘnat hΘ using fun q : Quotient agree => exists_whiskered_values r D Z (𝟙 _) e hD₀
    hexists hexists hfree hcomp hproj hproj hid hrank hfin F T hT hTT simples hsimples (sys q) Φ
  have hcongr : ∀ (q q' : Quotient agree) (_ : q = q') o U hc ha ha'
      (Y : Fin n → DrinfeldCenter C) y, (Θ q o U hc ha Y y).1 = (Θ q' o U hc ha' Y y).1 := by
    rintro q _ rfl o U hc ha ha' Y y
    rfl
  -- the unit isomorphism to a triangulation with the pattern
  choose U hU hUa using fun p : P => hfree p.2.1 (F p.1 ≫ 𝟙 (TuraevViro.circles n))
  have hUs : ∀ p : P, (U p).AgreeOnCircles ((sys (Quotient.mk agree p)).surface p.1) := fun p =>
    ((hUa p).symm.trans (Setoid.symm (Quotient.mk_out (s := agree) p))).trans
      (hA _ _ _ p.1).symm
  have hL : ∀ p : P, ∃ (X₀ : TwoBordism (F p.1) (F p.1 ≫ 𝟙 _))
      (L : CobordismTriangulation X₀ p.2.1 (U p)), TwoBordism.Class.mk X₀ = (Bicategory.rightUnitor (F p.1)).inv ∧
      ∀ Y : Fin n → Center C, Function.Bijective (rangeMap r D L Y (hproj L Y)) := fun p =>
    exists_bijective_cylinder r D hD₀ hexists hfree hcomp hproj hid hrank hfin
      (Bicategory.rightUnitor (F p.1)).symm p.2.2 (hUa p)
  choose X₀ L hX₀ hLbij using hL
  let B (p : P) (Y : Fin n → DrinfeldCenter C) := LinearEquiv.ofBijective _
    (hLbij p fun j => (Y j : Center C))
  let Ψ (p : P) (Y : Fin n → DrinfeldCenter C) :=
    ((cobordismValueEquiv (Z := Z) (Bicategory.rightUnitor (F p.1)).symm
      ((circleProduct Z n).obj fun j => e.functor.obj ((Y j)ᘁ))).trans
        (Θ (Quotient.mk agree p) p.1 (U p) (hU p) (hUs p) Y)).trans (B p Y).symm
  have hB : ∀ (p : P) Y x, (L p).relative.map k (fun j => (Y j : Center C)) r D (Ψ p Y x).1 =
      (Θ (Quotient.mk agree p) p.1 (U p) (hU p) (hUs p) Y
        (x ≫ cobordismValue Z (Bicategory.rightUnitor (F p.1)).inv)).1 := fun p Y x =>
    congrArg Subtype.val ((B p Y).apply_symm_apply _)
  clear_value Ψ
  refine ⟨fun o T₀ hT₀ Y => Ψ ⟨o, T₀, hT₀⟩ Y, fun o T₀ hT₀ Y Y' g x => ?_,
    fun o o' η t ht T₀ hT₀ T₀' hT₀' X hX K Y x => ?_⟩
  · refine eq_colourMap_of_rangeMap r D (L ⟨o, T₀, hT₀⟩) (fun j => g j)
      (hproj (L ⟨o, T₀, hT₀⟩) _) (hLbij ⟨o, T₀, hT₀⟩ _).1 _ _ ((hB ⟨o, T₀, hT₀⟩ Y' _).trans ?_)
    refine ((congrArg (fun z => (Θ _ o _ _ _ Y' z).1) (Category.assoc _ _ _)).trans
      (hΘnat _ o _ _ _ Y Y' g _)).trans (congrArg _ (hB ⟨o, T₀, hT₀⟩ Y x).symm)
  · let p : P := ⟨o, T₀, hT₀⟩
    let p' : P := ⟨o', T₀', hT₀'⟩
    have hq : Quotient.mk agree p' = Quotient.mk agree p := Quotient.sound K.agreeOnCircles.symm
    have hUs' : (U p').AgreeOnCircles ((sys (Quotient.mk agree p)).surface o') := hq ▸ hUs p'
    obtain ⟨X₂, hX₂⟩ := exists_mk_eq (η ▷ 𝟙 (TuraevViro.circles n))
    obtain ⟨X₁, hX₁⟩ := exists_mk_eq (η ≫ (Bicategory.rightUnitor (F o')).inv)
    have hagree : (U p).AgreeOnCircles (U p') :=
      (hUa p).symm.trans (K.agreeOnCircles.trans (hUa p'))
    obtain ⟨M⟩ := hexists X₂ hagree (hU p).haveNoCommonChord
    obtain ⟨K₁⟩ := hexists X₁ (K.agreeOnCircles.trans (hUa p')) hT₀.haveNoCommonChord
    let Y₀ : Fin n → Center C := fun j => (Y j : Center C)
    have h₁ := hcomp hX (hX₀ p') hX₁ K (L p') K₁ Y₀
    have h₂ := hcomp (hX₀ p) hX₂
      (hX₁.trans (by simp : η ≫ (Bicategory.rightUnitor (F o')).inv = (Bicategory.rightUnitor (F o)).inv ≫ η ▷ 𝟙 _)) (L p) M K₁ Y₀
    refine value_eq_of_cylinder r D hD₀ K (L p') K₁ Y₀ (hproj K Y₀) (hproj (L p') Y₀)
      (hLbij p' Y₀).1 h₁ (Ψ p Y x) (Ψ p' Y (x ≫ t)) ?_
    refine (hB p' Y (x ≫ t)).trans (Eq.trans ?_
      ((LinearMap.congr_fun h₂ _).trans (congrArg (M.relative.map k Y₀ r D) (hB p Y x))).symm)
    refine Eq.trans ?_ (value_eq_rangeMap r D hD₀ M Y₀ (hproj M Y₀) _)
    refine Eq.trans ?_ (hΘ (Quotient.mk agree p) η t ht X₂ hX₂
      (hU p) (hUs p) (hU p') hUs' M Y _).symm
    refine (hcongr _ _ hq o' _ (hU p') (hUs p') hUs' Y _).trans
      (congrArg (fun z => (Θ _ o' _ _ _ Y z).1) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·)
      (cobordismValue_rightUnitor_naturality t).symm).trans (Category.assoc _ _ _).symm)

end ShortProofs.TuraevViroExtended

end
