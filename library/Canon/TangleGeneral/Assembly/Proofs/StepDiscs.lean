import Canon.TangleGeneral.Glued.Proofs.BandCylinder
import Canon.TangleGeneral.Labels.Proofs.PlaneSides.Tracks
import Canon.TangleGeneral.Labels.Proofs.SingularStarts

/-!
# The labels with discs over the caps

Over the planes, the paths starting low and high with respect to a unit vector glue along those
starting at height one half to a weakly contractible space.  So when a band over parameters maps
to the band starts and discs over it to the high starts by weak equivalences, and the band is read
in the low starts through a homotopic map, the cylinder of that map with the discs attached is
weakly contractible; the cylinder is read as labels by a weak equivalence, on the band by that
map, and the discs project to the parameters.

## Main definitions

* `TangleGeneral.discsProj`, `discsLabelRead`, `discsOrigin`: the projection, the reading and a
  vertex of the labels.

## Main results

* `TangleGeneral.isWeakEquivalence_toUnit_planeDiscs`
* `TangleGeneral.bandIso_discsProj`, `bandIso_discsLabelRead`: both on the band.
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial
open CartesianMonoidalCategory (toUnit)
open HigherTangle
open TangleGeneral.Glued (cylinderEnd cylinderRead labPart discPart labIso discIso bandIso
  bandPart_le_labPart bandPart_le_discPart)
open TangleGeneral.PathsTo (StartsAt singStartsMap)
open TangleGeneral.PlaneSides (low high band)

noncomputable section

namespace TangleGeneral

section Parts

variable {Bd Dc A L T : SSet.{0}} (lev : Bd ⟶ A) (i : Bd ⟶ Dc) [Mono i]

/-- The discs project to the parameters. -/
def discsProj (p : Dc ⟶ T) : (discPart (cylinderEnd lev) i : SSet.{0}) ⟶ T :=
  (discIso (cylinderEnd lev) i).inv ≫ p

omit [Mono i] in
/-- The projection is a weak equivalence when that of the discs is. -/
theorem isWeakEquivalence_discsProj {p : Dc ⟶ T} (hp : Canon.IsWeakEquivalence p) :
    Canon.IsWeakEquivalence (discsProj lev i p) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp hp

/-- On the band it is the projection of the band. -/
theorem bandIso_discsProj {p : Dc ⟶ T} {q : Bd ⟶ T} (h : i ≫ p = q) :
    (bandIso (cylinderEnd lev) i).hom ≫
      SSet.Subcomplex.homOfLE (bandPart_le_discPart (cylinderEnd lev) i) ≫ discsProj lev i p =
        q := by
  rw [← Category.assoc, Glued.bandIso_hom_homOfLE_discPart, discsProj, Category.assoc,
    Iso.hom_inv_id_assoc, h]

/-- The labels are read through the retraction of the cylinder. -/
def discsLabelRead (read : A ⟶ L) : (labPart (cylinderEnd lev) i : SSet.{0}) ⟶ L :=
  (labIso (cylinderEnd lev) i).inv ≫ cylinderRead lev read

/-- Reading is a weak equivalence when that of the low starts is. -/
theorem isWeakEquivalence_discsLabelRead {read : A ⟶ L} (h : Canon.IsWeakEquivalence read) :
    Canon.IsWeakEquivalence (discsLabelRead lev i read) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp (Glued.isWeakEquivalence_cylinderRead lev h)

/-- On the band it reads the band. -/
theorem bandIso_discsLabelRead (read : A ⟶ L) :
    (bandIso (cylinderEnd lev) i).hom ≫
      SSet.Subcomplex.homOfLE (bandPart_le_labPart (cylinderEnd lev) i) ≫
        discsLabelRead lev i read = lev ≫ read := by
  rw [← Category.assoc, Glued.bandIso_hom_homOfLE_labPart, discsLabelRead, Category.assoc,
    Iso.hom_inv_id_assoc, Glued.cylinderEnd_read]

/-- A vertex of the labels. -/
def discsOrigin (a : A _⦋0⦌) : (labPart (cylinderEnd lev) i : SSet.{0}) _⦋0⦌ :=
  (pushout.inl lev SSet.ι₀ ≫ (labIso (cylinderEnd lev) i).hom).app _ a

/-- It is read as the vertex. -/
theorem discsLabelRead_origin (read : A ⟶ L) (a : A _⦋0⦌) :
    (discsLabelRead lev i read).app _ (discsOrigin lev i a) = read.app _ a := by
  have h : (pushout.inl lev SSet.ι₀ ≫ (labIso (cylinderEnd lev) i).hom) ≫
      discsLabelRead lev i read = read := by
    rw [discsLabelRead, Category.assoc, Iso.hom_inv_id_assoc, cylinderRead, Glued.cylinderDesc,
      pushout.inl_desc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) a

end Parts

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E} {e : RealGrassmannian d E}

/-- The band starts are low. -/
theorem band_subset_low : band (d := d) u ⊆ low u :=
  (PlaneSides.low_inter_high u).symm.subset.trans Set.inter_subset_left

/-- The band starts are high. -/
theorem band_subset_high : band (d := d) u ⊆ high u :=
  (PlaneSides.low_inter_high u).symm.subset.trans Set.inter_subset_right

/-- **Labels with discs attached are weakly contractible.** `a` reads the band in the band starts
and `c` the discs in the high starts, compatibly and by weak equivalences; `H` moves `lev` to the
band starts inside the low ones. -/
theorem isWeakEquivalence_toUnit_planeDiscs (hn : ‖u‖ = 1) {Bd Dc : SSet.{0}} (i : Bd ⟶ Dc)
    [Mono i] (lev : Bd ⟶ TopCat.toSSet.obj (TopCat.of (StartsAt e (low u))))
    (a : Bd ⟶ TopCat.toSSet.obj (TopCat.of (StartsAt e (band u))))
    (c : Dc ⟶ TopCat.toSSet.obj (TopCat.of (StartsAt e (high u))))
    (H : Bd ⊗ Δ[1] ⟶ TopCat.toSSet.obj (TopCat.of (StartsAt e (low u))))
    (h₀ : SSet.ι₀ ≫ H = lev) (h₁ : SSet.ι₁ ≫ H = a ≫ singStartsMap band_subset_low)
    (hi : i ≫ c = a ≫ singStartsMap band_subset_high)
    (ha : Canon.IsWeakEquivalence a) (hc : Canon.IsWeakEquivalence c) :
    HigherCat.IsWeakEquivalence (toUnit (pushout (cylinderEnd lev) i)) := by
  have := PathsTo.mono_singStartsMap (e := e) (band_subset_high (d := d) (u := u))
  refine (Glued.isWeakEquivalence_toUnit_pushout_cylinderEnd_iff lev H h₀
    (g' := singStartsMap band_subset_low) (i' := singStartsMap band_subset_high) (b := 𝟙 _)
    (by rw [Category.comp_id, h₁]) hi ha (.of_isIso _) hc).2 ?_
  exact PathsTo.isWeakEquivalence_toUnit_pushout_singStarts (PlaneSides.low_inter_high u) _ _
    (PathsTo.isWeakEquivalence_toUnit_eitherStart (PlaneSides.isOpen_offUpright u)
      (PlaneSides.isOpen_offFlat u) (PlaneSides.offUpright_union_offFlat hn)
      (PlaneSides.low_subset hn) PlaneSides.high_subset (PlaneSides.isWeakEquivalence_low hn e)
      (PlaneSides.isWeakEquivalence_high hn e) (PlaneSides.low_inter_high u)
      (PlaneSides.band_subset hn) (PlaneSides.isWeakEquivalence_band hn e))

end TangleGeneral
