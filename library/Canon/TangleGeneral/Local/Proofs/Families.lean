import Canon.TangleGeneral.Local.Proofs.Extension

/-!
# Extensions over components in families

A map out of the product of a diagram with a simplicial set is a family of maps out of the
diagram.  If maps out of the diagram in chosen components extend along a map, then families with
all members in these components extend along the product of the map with the parameters.

The file generalises `CobordismLow.DimensionTwo.Proofs.Generation.Tensor` from models of symmetric
monoidal targets to any injectively fibrant diagram.

## Main definitions

* `TangleGeneral.Local.pointClasses Z T L`: the components of families with members in `T`.

## Main results

* `TangleGeneral.Local.mono_whiskerRight`: monomorphisms stay monomorphisms in families.
* `TangleGeneral.Local.ExtendsOver.whiskerRight`: extension in families.
* `TangleGeneral.Local.classesOver_whiskerRight_pointClasses`: families with members over
  chosen components are those over families with members in them.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Local

variable {J : Type} [SmallCategory J] {Z X Y : J ⥤ SSet.{0}}

/-- Monomorphisms of diagrams stay monomorphisms in families. -/
theorem mono_whiskerRight (α : X ⟶ Y) [Mono α] (L : SSet.{0}) :
    Mono (Functor.whiskerRight α (tensorRight L)) :=
  (NatTrans.mono_iff_mono_app _).2 fun d ↦ (NatTrans.mono_iff_mono_app _).2 fun n ↦
    (mono_iff_injective _).2 fun _ _ h ↦ Prod.ext
      ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
        ((NatTrans.mono_iff_mono_app _).1 ‹Mono α› d) n) (congrArg Prod.fst h :))
      (congrArg Prod.snd h :)

/-- The members of the families parametrised by a simplicial set. -/
def member (X Z : J ⥤ SSet.{0}) (L : SSet.{0}) :
    L ⊗ mapSpace (X ⋙ tensorRight L) Z ⟶ mapSpace X Z :=
  mapSpace.tensorEquiv X Z L _ (𝟙 _)

/-- The tensor correspondence is natural in the parameters of maps. -/
theorem tensorEquiv_precompose (L : SSet.{0}) {A B : SSet.{0}} (i : A ⟶ B)
    (ψ : B ⟶ mapSpace (X ⋙ tensorRight L) Z) :
    mapSpace.tensorEquiv X Z L A (i ≫ ψ) = L ◁ i ≫ mapSpace.tensorEquiv X Z L B ψ := by
  have h := mapSpace.tensorEquiv_comp (X := X) (Z := Z) (𝟙 L) i ψ
  rw [id_tensorHom, show Functor.whiskerLeft X ((tensoringRight SSet.{0}).map (𝟙 L)) = 𝟙 _ by
    ext j : 2; simp, Canon.mapSpace.precomp_id, Category.comp_id] at h
  exact h

/-- The tensor correspondence takes the members of a family of maps. -/
theorem tensorEquiv_eq_member {L A : SSet.{0}} (ψ : A ⟶ mapSpace (X ⋙ tensorRight L) Z) :
    mapSpace.tensorEquiv X Z L A ψ = L ◁ ψ ≫ member X Z L := by
  rw [member, ← tensorEquiv_precompose, Category.comp_id]

variable (Z) in
/-- The components of the families all of whose members lie in `T`. -/
def pointClasses (T : Set (SSet.π₀ (mapSpace X Z))) (L : SSet.{0}) :
    Set (SSet.π₀ (mapSpace (X ⋙ tensorRight L) Z)) :=
  ⋂ s : L _⦋0⦌, SSet.mapπ₀
    (CartesianMonoidalCategory.lift (SSet.const s) (𝟙 _) ≫ member X Z L) ⁻¹' T

/-- A family is over `T` when its members are. -/
theorem mk_mem_pointClasses {T : Set (SSet.π₀ (mapSpace X Z))} {L : SSet.{0}}
    {y : (mapSpace (X ⋙ tensorRight L) Z) _⦋0⦌} :
    SSet.π₀.mk y ∈ pointClasses Z T L ↔
      ∀ s : L _⦋0⦌, SSet.π₀.mk ((member X Z L).app (op ⦋0⦌) (s, y)) ∈ T := by
  simp only [pointClasses, Set.mem_iInter, Set.mem_preimage, SSet.mapπ₀_mk]
  refine forall_congr' fun s ↦ Iff.of_eq (congrArg (fun z ↦ SSet.π₀.mk z ∈ T) ?_)
  rw [NatTrans.comp_app_apply]
  refine congrArg _ (Prod.ext ?_ rfl)
  change L.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s = s
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl,
    op_id, Functor.map_id_apply]

variable {T : Set (SSet.π₀ (mapSpace X Z))}

/-- A family with members over `T` gives, at each parameter and vertex, a map in `T`. -/
theorem mk_tensorEquiv_mem {L B : SSet.{0}} {v : B ⟶ mapSpace (X ⋙ tensorRight L) Z}
    (hv : ∀ b, SSet.π₀.mk (v.app (op ⦋0⦌) b) ∈ pointClasses Z T L) (z : (L ⊗ B) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.tensorEquiv X Z L B v).app (op ⦋0⦌) z) ∈ T := by
  rw [tensorEquiv_eq_member]
  exact mk_mem_pointClasses.1 (hv z.2) z.1

/-- **Extension in families.** When maps in `T` extend along `α`, the families with members in
`T` extend along the product of `α` with the parameters. -/
theorem ExtendsOver.whiskerRight {α : X ⟶ Y} (h : ExtendsOver Z T α) (L : SSet.{0}) :
    ExtendsOver Z (pointClasses Z T L) (Functor.whiskerRight α (tensorRight L)) := by
  intro A B i _ u v e hv
  have : Mono (L ◁ i) := (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2
    fun x y hxy ↦ Prod.ext (congrArg Prod.fst hxy :)
      ((mono_iff_injective _).1 (inferInstanceAs (Mono (i.app n))) (congrArg Prod.snd hxy :))
  obtain ⟨w, hw, hw'⟩ := h (L ◁ i) (mapSpace.tensorEquiv Y Z L A u)
    (mapSpace.tensorEquiv X Z L B v)
    (by rw [← mapSpace.tensorEquiv_precomp, e, tensorEquiv_precompose]) (mk_tensorEquiv_mem hv)
  refine ⟨(mapSpace.tensorEquiv Y Z L B).symm w, ?_, ?_⟩
  · refine (mapSpace.tensorEquiv Y Z L A).injective ?_
    rw [tensorEquiv_precompose, Equiv.apply_symm_apply, hw]
  · refine (mapSpace.tensorEquiv X Z L B).injective ?_
    rw [mapSpace.tensorEquiv_precomp, Equiv.apply_symm_apply, hw']

/-- The families with members over chosen components are those over the families with members
in them. -/
theorem classesOver_whiskerRight_pointClasses (α : X ⟶ Y) (L : SSet.{0})
    (T : Set (SSet.π₀ (mapSpace X Z))) :
    classesOver Z (Functor.whiskerRight α (tensorRight L)) (pointClasses Z T L) =
      pointClasses Z (classesOver Z α T) L := by
  ext c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [mk_mem_classesOver, mk_mem_pointClasses, mk_mem_pointClasses]
  refine forall_congr' fun s ↦ ?_
  rw [mk_mem_classesOver]
  refine Iff.of_eq (congrArg (fun z ↦ SSet.π₀.mk z ∈ T) ?_)
  have h := mapSpace.tensorEquiv_precomp (Z := Z) α
    (K := L) (𝟙 (mapSpace (Y ⋙ tensorRight L) Z))
  rw [Category.id_comp, tensorEquiv_eq_member, tensorEquiv_eq_member,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  have hsy := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (show (L ⊗ mapSpace (Y ⋙ tensorRight L) Z) _⦋0⦌ from (s, y))
  exact Eq.trans (congrArg (fun z ↦ (member X Z L).app (op ⦋0⦌) z) rfl) hsy

end TangleGeneral.Local
