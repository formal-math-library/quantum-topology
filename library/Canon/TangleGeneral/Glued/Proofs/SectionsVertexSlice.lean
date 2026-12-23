import Canon.TangleGeneral.Glued.Proofs.SectionsProduct

/-!
# The families over the slice at a vertex

For a map `ε` over a product `S ⊗ T` the families over the slice at a vertex of `T` are the
sections over `S` of the pullback of `ε` to the slice.

## Main definitions

* `TangleGeneral.Glued.sliceIncl t`: the slice at a vertex.
* `TangleGeneral.Glued.sliceFamilies`: the sections over the slice, as families over it.

## Main results

* `TangleGeneral.Glued.isPullback_sliceFamilies`: they are the fibre over the vertex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

noncomputable section

namespace TangleGeneral.Glued

variable {S T V V' : SSet.{0}}

/-- The slice at a vertex. -/
abbrev sliceIncl (t : T _⦋0⦌) : S ⟶ S ⊗ T :=
  lift (𝟙 S) (SSet.stdSimplex.isTerminalObj₀.from S ≫ SSet.const (X := Δ[0]) t)

/-- The identity of the slice, as a point of the families over slices. -/
theorem from_idPoint_map (t : T _⦋0⦌) {A : SSet.{0}} :
    toUnit A ≫ idPoint S ≫ (ihom S).map (sliceIncl t) =
      SSet.stdSimplex.isTerminalObj₀.from A ≫ SSet.const (X := Δ[0]) t ≫ (ihom.coev S).app T := by
  rw [idPoint, ← Category.assoc, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_right, ← Category.assoc, ← MonoidalClosed.curry_id_eq_coev,
    ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry (Eq.trans ?_ (Category.comp_id _).symm)
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp only [Category.assoc, lift_snd, whiskerLeft_snd, whiskerLeft_fst_assoc]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ SSet.const (X := Δ[0]) t) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {ε : V ⟶ S ⊗ T} {ε' : V' ⟶ S} {bV : V' ⟶ V} {t : T _⦋0⦌}
  (sqS : IsPullback ε' bV (sliceIncl t) ε)

/-- **The sections over the slice, as families over it.** -/
def sliceFamilies : sectionSpace ε' ⟶ alongSnd ε :=
  pullback.lift (sectionSpaceι ε' ≫ (ihom S).map bV)
    (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) t) (by
      rw [Category.assoc, ← Functor.map_comp, ← sqS.w, Functor.map_comp, pullback.condition_assoc,
        toUnit_unique (pullback.snd _ _) (toUnit _), from_idPoint_map, Category.assoc])

/-- Their families. -/
theorem sliceFamilies_fst :
    sliceFamilies sqS ≫ pullback.fst _ _ = sectionSpaceι ε' ≫ (ihom S).map bV :=
  pullback.lift_fst _ _ _

/-- They lie over the vertex. -/
theorem sliceFamilies_proj :
    sliceFamilies sqS ≫ alongSndProj ε =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) t :=
  pullback.lift_snd _ _ _

/-- **They are the fibre over the vertex.** -/
theorem isPullback_sliceFamilies :
    IsPullback (sliceFamilies sqS) (SSet.stdSimplex.isTerminalObj₀.from _) (alongSndProj ε)
      (SSet.const (X := Δ[0]) t) := by
  have sq := ((IsPullback.of_hasPullback ((ihom S).map ε') (idPoint S)).paste_horiz
    (sqS.map (ihom S)).flip)
  let e : (Δ[0] : SSet.{0}) ≅ 𝟙_ SSet.{0} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  have sq' : IsPullback (sectionSpaceι ε' ≫ (ihom S).map bV)
      (SSet.stdSimplex.isTerminalObj₀.from _) ((ihom S).map ε)
      (SSet.const (X := Δ[0]) t ≫ (ihom.coev S).app T) := by
    refine sq.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) ?_
    have h := from_idPoint_map (S := S) t (A := 𝟙_ SSet.{0})
    rw [toUnit_unique (toUnit (𝟙_ SSet.{0})) (𝟙 _), Category.id_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _) e.inv] at h
    simpa using h
  refine IsPullback.of_right ?_ (sliceFamilies_proj sqS) (IsPullback.of_hasPullback _ _)
  rw [sliceFamilies_fst]
  exact sq'

end TangleGeneral.Glued
