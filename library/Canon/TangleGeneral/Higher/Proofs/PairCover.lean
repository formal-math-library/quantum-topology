import Canon.TangleGeneral.Higher.Proofs.LaterSteps
import Canon.TangleGeneral.Local.Proofs.Cover

/-!
# Steps covered by classes with pairs

A step is covered by classes, and the part of each finite intersection of these is, up to maps
under the smaller part seen as equivalences, the smaller part with families of cancelling pairs
attached.  Then maps over chosen components extend to that part, and the births in the larger part
put every map out of it over the unit data.

## Main definitions

* `TangleGeneral.Higher.HasPairs`: a larger part is a smaller one with pairs, seen from a target.

## Main results

* `TangleGeneral.Higher.HasPairs.extendsOver`: extensions to a part with pairs.
* `TangleGeneral.Higher.mem_classesOver_of_birthFamilies`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (pairRegion)
open CobordismGeneral.Generation (cubeOld cubeLong cubeRegion cubeFaces cubeOld_le_long
  cubeLong_le)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Local (Diagram Sub classesOver pointClasses ExtendsOver)
open TangleGeneral.Values (shape shapeMap plane cubeReading cubeUnitClasses IsBirth
  IsMirroredBirth shiftedCorner regionCorner)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {Z X X' Y A E R : Diagram N}
  {T : Set (SSet.π₀ (mapSpace X Z))}

/-- An extension along a composite whose second map is seen as an equivalence is one along the
first map. -/
theorem ExtendsOver.of_precomp_comp (hZ : Canon.IsInjectivelyFibrant Z) {α : X ⟶ X'} {β : X' ⟶ Y}
    [Mono α] [Mono (α ≫ β)] (h : ExtendsOver Z T (α ≫ β))
    (hβ : Canon.IsWeakEquivalence (mapSpace.precomp β Z)) : ExtendsOver Z T α := by
  rw [extendsOver_iff hZ] at h ⊢
  have := Canon.mapSpace.kanComplex (X := X') hZ
  have := Canon.mapSpace.kanComplex (X := Y) hZ
  have hβ' : Canon.IsWeakEquivalence (restrictOver β (classesOver Z α T)) :=
    Canon.isWeakEquivalence_componentsLift hβ (fun _ ↦ Iff.rfl) (restrictOver_ι β _)
  have key : ∀ (S : Set (SSet.π₀ (mapSpace Y Z)))
      (_ : S = classesOver Z β (classesOver Z α T))
      (a : (Canon.componentsSubcomplex _ S : SSet.{0}) ⟶
        (Canon.componentsSubcomplex _ T : SSet.{0})),
      a ≫ (Canon.componentsSubcomplex _ T).ι =
          (Canon.componentsSubcomplex _ S).ι ≫ mapSpace.precomp (α ≫ β) Z →
        Canon.IsWeakEquivalence a → Canon.IsWeakEquivalence (restrictOver α T) := by
    rintro S rfl a ha hw
    have e : a = restrictOver β (classesOver Z α T) ≫ restrictOver α T := by
      refine (cancel_mono (Canon.componentsSubcomplex _ T).ι).1 (ha.trans ?_)
      simp only [Category.assoc, restrictOver_ι, restrictOver_ι_assoc,
        Canon.mapSpace.precomp_comp]
    exact (Canon.IsWeakEquivalence.comp_iff_right hβ').1 (e ▸ hw)
  exact key _ (classesOver_comp α β T) _ (restrictOver_ι _ _) h

/-- Extensions pass through equivalences under the source. -/
theorem ExtendsOver.of_zigzag (hZ : Canon.IsInjectivelyFibrant Z) {r : X ⟶ R} {a : X ⟶ A}
    {g : X ⟶ E} {e₁ : E ⟶ R} {e₂ : E ⟶ A} [Mono r] [Mono a] (h₁ : g ≫ e₁ = r) (h₂ : g ≫ e₂ = a)
    (he₁ : Canon.IsWeakEquivalence (mapSpace.precomp e₁ Z))
    (he₂ : Canon.IsWeakEquivalence (mapSpace.precomp e₂ Z)) (h : ExtendsOver Z T a) :
    ExtendsOver Z T r := by
  have : Mono g := mono_of_mono_fac h₁
  have : Mono (g ≫ e₁) := by rw [h₁]; infer_instance
  have : Mono (g ≫ e₂) := by rw [h₂]; infer_instance
  rw [← h₁]
  rw [← h₂] at h
  exact ExtendsOver.comp_precomp hZ
    (ExtendsOver.of_precomp_comp (α := g) (β := e₂) hZ h he₂) he₁

end TangleGeneral.Local

namespace TangleGeneral.Higher

/-- The members of a family pulled back along a map of parameters. -/
theorem member_app_whiskerLeft {J : Type} [SmallCategory J] {O Z : J ⥤ SSet.{0}}
    {S S' : SSet.{0}} (ρ : S' ⟶ S) (a : S' _⦋0⦌)
    (y : (mapSpace (O ⋙ tensorRight S) Z) _⦋0⦌) :
    (Local.member O Z S').app (op ⦋0⦌) (a, (mapSpace.precomp
        (Functor.whiskerLeft O ((tensoringRight SSet.{0}).map ρ)) Z).app (op ⦋0⦌) y) =
      (Local.member O Z S).app (op ⦋0⦌) (ρ.app (op ⦋0⦌) a, y) := by
  have h := mapSpace.tensorEquiv_comp (X := O) (Z := Z) ρ
    (𝟙 (mapSpace (O ⋙ tensorRight S) Z)) (𝟙 _)
  rw [Category.id_comp, Category.id_comp, Local.tensorEquiv_eq_member,
    Local.tensorEquiv_eq_member, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  let z : (S' ⊗ mapSpace (O ⋙ tensorRight S) Z : SSet.{0}) _⦋0⦌ := (a, y)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h'
  exact h'

variable {j k : ℕ} {C : Diagram (j + 2)} (hC : IsTangleTarget k C) (hk : k ≤ j + 1)
  {F : Diagram (j + 2)} {p q w : Sub F}

/-- Families of pairs attached to `p` give the extensions to `q`: over any components, maps
extend along `p ≤ q` as soon as they extend along the pairs; and the maps in `T` lie over the unit
data of these families. -/
def HasPairs (T : Set (SSet.π₀ (mapSpace p.toDiagram (Canon.InjectiveReplacement.obj C))))
    (hpq : p ≤ q) : Prop :=
  ∃ (B : SSet.{0}) (X' : Diagram (j + 2)) (inc : p.toDiagram ⟶ X')
    (u : (shape (cubeOld j)).toDiagram ⋙ tensorRight B ⟶ p.toDiagram),
    Mono inc ∧
    Local.IsPairAttached u (Functor.whiskerRight (shapeMap (cubeOld_le_long j)) (tensorRight B))
      (Functor.whiskerRight (shapeMap (cubeLong_le j)) (tensorRight B)) inc ∧
    T ⊆ classesOver _ u (pointClasses _ (cubeUnitClasses (Values.plane_replacement hC hk).1) B) ∧
    ∀ U, ExtendsOver (Canon.InjectiveReplacement.obj C) U inc →
      ExtendsOver (Canon.InjectiveReplacement.obj C) U (Sub.homOfLE hpq)

variable {T : Set (SSet.π₀ (mapSpace p.toDiagram (Canon.InjectiveReplacement.obj C)))}

/-- Maps over the unit data extend along pairs. -/
theorem HasPairs.extendsOver {hpq : p ≤ q} (h : HasPairs hC hk T hpq) :
    ExtendsOver (Canon.InjectiveReplacement.obj C) T (Sub.homOfLE hpq) := by
  obtain ⟨B, X', inc, u, hinc, hu, hT, hext⟩ := h
  exact hext T (extendsOver_of_pairs hC hk hu hT)

/-- **Parts reached by zigzags seen as equivalences** from pairs have pairs. -/
theorem HasPairs.of_zigzag {hpq : p ≤ q} {B : SSet.{0}} {X' E : Diagram (j + 2)}
    {inc : p.toDiagram ⟶ X'} [Mono inc] {g : p.toDiagram ⟶ E} {θ : E ⟶ q.toDiagram} {θ' : E ⟶ X'}
    (e : g ≫ θ = Sub.homOfLE hpq) (e' : g ≫ θ' = inc)
    (hθ : Canon.IsWeakEquivalence (mapSpace.precomp θ (Canon.InjectiveReplacement.obj C)))
    (hθ' : Canon.IsWeakEquivalence (mapSpace.precomp θ' (Canon.InjectiveReplacement.obj C)))
    {u : (shape (cubeOld j)).toDiagram ⋙ tensorRight B ⟶ p.toDiagram}
    (hu : Local.IsPairAttached u
      (Functor.whiskerRight (shapeMap (cubeOld_le_long j)) (tensorRight B))
      (Functor.whiskerRight (shapeMap (cubeLong_le j)) (tensorRight B)) inc)
    (hT : T ⊆ classesOver _ u
      (pointClasses _ (cubeUnitClasses (Values.plane_replacement hC hk).1) B)) :
    HasPairs hC hk T hpq :=
  ⟨B, X', inc, u, inferInstance, hu, hT, fun _ h ↦ Local.ExtendsOver.of_zigzag
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop) e e' hθ hθ' h⟩

section Cover

variable {S : Finset (Finset ℕ) → Sub F} (hp : ∀ D, p ≤ S D)
  (hinter : ∀ u D, D.Nonempty → ∀ {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (F.obj d).obj l), (S (D.image (u ∪ ·))).Mem z ↔ (S {u}).Mem z ∧ (S D).Mem z)
  (hunion : ∀ u D, D.Nonempty → ∃ h : Sub.union (S {u}) (S D) ≤ S (insert u D),
    Canon.IsWeakEquivalence
      (mapSpace.precomp (Sub.homOfLE h) (Canon.InjectiveReplacement.obj C)))
  (hmono : Monotone fun n ↦ S ((Finset.range (n + 1)).image fun i ↦ {i})) (hpw : p ≤ w)
  (hu : Sub.iUnion (fun n ↦ S ((Finset.range (n + 1)).image fun i ↦ {i})) ≤ w)
  (hw : Canon.IsWeakEquivalence
    (mapSpace.precomp (Sub.homOfLE hu) (Canon.InjectiveReplacement.obj C)))

include hinter hunion hmono hu hw

end Cover

/-- **The births force every map.**  When the larger part contains births at every parameter of
some families and the maps over the unit data of all of them lie in `T`, every map out of the
larger part lies over `T`. -/
theorem mem_classesOver_of_birthFamilies (hle : cubeOld j ≤ cubeRegion j) {X Y : Diagram (j + 2)}
    {inc : X ⟶ Y} {ι : Type*} {B : ι → SSet.{0}}
    (u : ∀ i, (shape (cubeOld j)).toDiagram ⋙ tensorRight (B i) ⟶ X)
    (W : ∀ i, (shape (cubeRegion j)).toDiagram ⋙ tensorRight (B i) ⟶ Y)
    (W' : ∀ i, (shape (cubeFaces j mirrorRegion)).toDiagram ⋙ tensorRight (B i) ⟶ Y)
    (hu : ∀ i, Functor.whiskerRight (shapeMap hle) (tensorRight (B i)) ≫ W i = u i ≫ inc)
    (hbirths : ∀ i, ∀ a : (B i) _⦋0⦌, ∃ (v : (shape pairRegion).toDiagram ⟶ plane j Y)
      (v' : (shape mirrorRegion).toDiagram ⟶ plane j Y),
      mapSpace.ofHom v = (cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Y).app _
          ((Local.member _ Y (B i)).app (op ⦋0⦌) (a, mapSpace.ofHom (W i))) ∧
        mapSpace.ofHom v' = (cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Y).app _
          ((Local.member _ Y (B i)).app (op ⦋0⦌) (a, mapSpace.ofHom (W' i))) ∧
        IsBirth v ∧ IsMirroredBirth v' ∧
          SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ v')) =
            SSet.π₀.mk (regionCorner (mapSpace.ofHom v)))
    {U : Set (SSet.π₀ (mapSpace X (Canon.InjectiveReplacement.obj C)))}
    (hU : ⋂ i, classesOver _ (u i)
      (pointClasses _ (cubeUnitClasses (Values.plane_replacement hC hk).1) (B i)) ⊆ U)
    (y : (mapSpace Y (Canon.InjectiveReplacement.obj C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ classesOver (Canon.InjectiveReplacement.obj C) inc U := by
  refine Set.preimage_mono hU (Set.mem_iInter.2 fun i ↦ ?_)
  exact mem_classesOver_of_births hC hk hle (hu i) (hbirths i) subset_rfl y

end TangleGeneral.Higher

end
