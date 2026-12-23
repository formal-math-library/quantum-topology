import Canon.Topology.Category.DeltaGenerated.Quillen.Cube

universe u v w

open CategoryTheory Limits

namespace DeltaGeneratedQuillen

open DeltaGenerated

section

variable {J : Type w} [Category.{v} J] {K : J ⥤ DeltaGenerated.{u}}

/-- P2, preservation: the image in `TopCat` of a colimit cocone of `DeltaGenerated` is a colimit
cocone (the inclusion is left adjoint to the coreflector). Data built directly. -/
def isColimitMapCocone {c : Cocone K} (t : IsColimit c) :
    IsColimit (deltaGeneratedToTop.{u}.mapCocone c) :=
  IsColimit.isoUniqueCoconeMorphism.inv fun _ =>
    @Equiv.unique _ _ (IsColimit.isoUniqueCoconeMorphism.hom t _)
      ((coreflectorAdjunction.functorialityAdjunction K).homEquiv _ _)

/-- P2, reflection: a cocone of `DeltaGenerated` whose image in `TopCat` is a colimit cocone is a
colimit cocone (the inclusion is fully faithful). Data built directly. -/
def isColimitOfMapCocone {c : Cocone K} (t : IsColimit (deltaGeneratedToTop.{u}.mapCocone c)) :
    IsColimit c where
  desc s := ObjectProperty.homMk (t.desc (deltaGeneratedToTop.mapCocone s))
  fac s j := ObjectProperty.hom_ext _ (t.fac (deltaGeneratedToTop.mapCocone s) j)
  uniq s m hm := ObjectProperty.hom_ext _
    (t.uniq (deltaGeneratedToTop.mapCocone s) m.hom fun j => congrArg (fun f => f.hom) (hm j))

end

/-- P2: a cocone in `DeltaGenerated` is a colimit cocone exactly when its image
in `TopCat` is one; so colimits in `DeltaGenerated` are computed in `TopCat`. -/
def P2_colimits : Prop :=
  ∀ {J : Type w} [Category.{v} J] (K : J ⥤ DeltaGenerated.{u}) (c : Cocone K),
    Nonempty (IsColimit c) ↔ Nonempty (IsColimit (deltaGeneratedToTop.{u}.mapCocone c))

/-- P2 holds. -/
theorem p2 : P2_colimits.{u, v, w} :=
  fun _ _ => ⟨fun ⟨t⟩ => ⟨isColimitMapCocone t⟩, fun ⟨t⟩ => ⟨isColimitOfMapCocone t⟩⟩

/-- The point of a colimit cocone of `DeltaGenerated` is homeomorphic to the point of any colimit
cocone of the same diagram in `TopCat` (the iso is built directly from the two colimits). -/
def colimitIsoTop {J : Type w} [Category.{v} J] {K : J ⥤ DeltaGenerated.{u}} {c : Cocone K}
    (t : IsColimit c) {d : Cocone (K ⋙ deltaGeneratedToTop.{u})} (hd : IsColimit d) :
    deltaGeneratedToTop.obj c.pt ≅ d.pt :=
  (isColimitMapCocone t).coconePointUniqueUpToIso hd

end DeltaGeneratedQuillen
