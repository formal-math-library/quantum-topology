import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Products of local monomorphisms with monomorphisms of simplicial sets

If the inclusion of a subdiagram `S` of `X` is local and `A` is a subcomplex of `L`, the
inclusion of `S × L ∪ X × A` in `X × L` is local.

The file adapts `CobordismLow.Structured.Proofs.Local.Box` from diagrams with a monoidal direction
to diagrams in `N` directions alone.

## Main definitions

* `TangleGeneral.Local.Sub.boxSub`: the subdiagram `S × L ∪ X × A`.

## Main results

* `TangleGeneral.Local.Sub.isLocal_ι_range`: the image of a local monomorphism.
* `TangleGeneral.Local.Sub.isLocal_boxSub`: locality of the pushout-product.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ}

/-- The components of a monomorphism of diagrams are injective. -/
theorem injective_app_of_mono {X Y : Diagram N} (f : X ⟶ Y) [Mono f]
    (K : (Fin N → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    Function.Injective ((f.app K).app l) :=
  (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    ((NatTrans.mono_iff_mono_app f).1 ‹_› K) l)

namespace Sub

variable {X : Diagram N} {L : SSet.{0}}

/-- A monomorphism onto its image is an isomorphism. -/
theorem isIso_lift_range {P : Diagram N} (φ : P ⟶ X) [Mono φ] :
    IsIso (lift φ (range φ) fun y ↦ ⟨y, rfl⟩) :=
  isIso_lift φ _ _ (fun {K l} ↦ injective_app_of_mono φ K l) fun _ h ↦ h

/-- A local monomorphism gives a local inclusion of its image. -/
theorem isLocal_ι_range {P : Diagram N} (φ : P ⟶ X) [Mono φ] (h : IsLocal φ) :
    IsLocal (range φ).ι :=
  have := isIso_lift_range φ
  (isLocal_of_isIso (lift φ (range φ) fun y ↦ ⟨y, rfl⟩)).of_comp_left
    ((lift_ι φ (range φ) fun y ↦ ⟨y, rfl⟩).symm ▸ h)

/-- The subdiagram `S × L ∪ X × A` of the product of a diagram and a simplicial set. -/
def boxSub (S : Sub X) (A : L.Subcomplex) : Sub (X ⋙ tensorRight L) :=
  ofMem (fun {_ l} z ↦ S.Mem z.1 ∨ z.2 ∈ A.obj l)
    (fun f _ h ↦ h.imp (S.mem_map f) (fun ha ↦ A.map f ha))
    fun a _ _ h ↦ h.imp (S.mem_app a) id

variable (S : Sub X) (A : L.Subcomplex)

/-- The product with the whole simplicial set, into the union. -/
def boxInl : S.toDiagram ⋙ tensorRight L ⟶ (S.boxSub A).toDiagram :=
  lift (Functor.whiskerRight S.ι (tensorRight L)) _ fun z ↦ Or.inl z.1.2

/-- The product with the subcomplex, into the union. -/
def boxInr : X ⋙ tensorRight A.toSSet ⟶ (S.boxSub A).toDiagram :=
  lift (Functor.whiskerLeft X ((tensoringRight SSet.{0}).map A.ι)) _ fun z ↦ Or.inr z.2.2

/-- The union is the pushout of the two products along their intersection. -/
theorem isPushout_boxSub :
    IsPushout (Functor.whiskerLeft S.toDiagram ((tensoringRight SSet.{0}).map A.ι))
      (Functor.whiskerRight S.ι (tensorRight A.toSSet)) (S.boxInl A) (S.boxInr A) := by
  refine isPushout_of_app rfl fun K l ↦ ?_
  have : Mono (((S.boxInl A).app K).app l) := (mono_iff_injective _).2 fun x y e ↦
    Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) e :)) (congrArg (fun z ↦ z.1.2) e :)
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun y y' _ _ e ↦ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun x x' e ↦ ?_, fun v y e ↦ ?_⟩
    · exact Prod.ext (Subtype.ext (congrArg Prod.fst e.2 :))
        (congrArg Prod.snd e.2 :)
    · refine ⟨(v.1, y.2), Prod.ext rfl ?_, Prod.ext ?_ rfl⟩
      · exact (congrArg (fun z ↦ z.1.2) e :).symm
      · exact (congrArg (fun z ↦ z.1.1) e :)
  · refine Set.eq_univ_of_forall fun z ↦ ?_
    rcases z.2 with h | h
    · exact Or.inl ⟨(⟨z.1.1, h⟩, z.1.2), rfl⟩
    · exact Or.inr ⟨(z.1.1, ⟨z.1.2, h⟩), rfl⟩
  · exact Prod.ext (congrArg (fun z ↦ z.1.1) e :)
      (Subtype.ext (congrArg (fun z ↦ z.1.2) e :))

/-- The union of the product of a local subdiagram with a simplicial set and of the diagram with
a subcomplex is local. -/
theorem isLocal_boxSub (h : IsLocal S.ι) : IsLocal (S.boxSub A).ι := by
  have hbox : IsLocal (Canon.mapSpace.box S.ι A.ι) := fun Z hZ ↦ by
    refine .of_rlp fun B M i hi ↦ ?_
    have : Mono i := hi
    have := Canon.mapSpace.hasLiftingProperty_precomp_box (Z := Z) S.ι A
      (SSet.Subcomplex.range i) (h.rlp_precomp hZ _ (inferInstanceAs (Mono _)))
    exact HasLiftingProperty.of_arrow_iso_left
      (Arrow.isoMk (asIso (SSet.Subcomplex.toRange i)).symm (Iso.refl M)
        (by simp) : Arrow.mk (SSet.Subcomplex.range i).ι ≅ Arrow.mk i)
      (Canon.mapSpace.precomp (Canon.mapSpace.box S.ι A.ι) Z)
  refine IsLocal.of_comp_left (isLocal_of_isIso (S.isPushout_boxSub A).isoPushout.inv) ?_
  convert hbox using 1
  refine pushout.hom_ext ?_ ?_
  · rw [IsPushout.inl_isoPushout_inv_assoc, Canon.mapSpace.box, pushout.inl_desc]
    rfl
  · rw [IsPushout.inr_isoPushout_inv_assoc, Canon.mapSpace.box, pushout.inr_desc]
    rfl

end Sub

end TangleGeneral.Local
