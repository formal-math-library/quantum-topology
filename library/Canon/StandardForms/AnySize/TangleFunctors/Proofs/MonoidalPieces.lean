import Canon.Lemmas.HigherCat.StrictModel
import Canon.Lemmas.FurtherTheorems.MonoidalTower.Deloopings
import Canon.TangleGeneral.Free.Proofs.Completion.Contractible
import Canon.TangleGeneral.Free.Proofs.Freeness.Adjoints
import Canon.TangleGeneral.Free.Proofs.Freeness.Descent
import Canon.TangleGeneral.Free.Proofs.Freeness.PointedSupport

/-!
# Small pieces of a monoidal delooping

A small subdiagram of a monoidal delooping in any universe lies in a small one onto which countable
diagrams retract.  That is the lift of a small monoidal delooping, which has the adjoints that the
large one has.

## Main results

* `StandardForms.AnySize.exists_isKMonoidal_le`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat TangleGeneral.Freeness
open CartesianMonoidalCategory (toUnit comp_toUnit)

noncomputable section

namespace StandardForms.AnySize

variable {N m : ℕ} {X : NUpleSimplicialSpace.{w} N}

/-- **A small part of a monoidal delooping lies in a small monoidal delooping**, which has the
adjoints that the large one has, and is an `∞`-groupoid when the large one is. -/
theorem exists_isKMonoidal_le (hm : m ≤ N) (hX : IsKMonoidal m 0 X) {S : SubDiagram X}
    (hS : S.IsSmall) : ∃ (Z : NUpleSimplicialSpace.{0} N) (i : Z ⋙ SSet.uliftFunctor.{w, 0} ⟶ X),
      (∀ K, Mono (i.app K)) ∧
      (∀ K n, S.obj (K, n) ⊆ (SSet.Subcomplex.range (i.app K)).obj n) ∧ IsKMonoidal m 0 Z ∧
      (∀ j, AdmitsAdjoints j X → AdmitsAdjoints j Z) ∧
      (IsEssentiallyConstant X → IsEssentiallyConstant Z) := by
  have hK : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.1.2.1 K.unop
  obtain ⟨Y, hSY, hYs, hY⟩ := exists_small_retractsCountable S hS
  obtain ⟨Z, ⟨e⟩⟩ := exists_iso_comp_uliftFunctor Y.diagram hYs.isSmallDiagram
  have hZ (L : Fin N → SimplexCategory) : SSet.KanComplex (Z.obj (op L)) := by
    have := hY.kanComplex hK (op L)
    have : SSet.KanComplex (SSet.uliftFunctor.{w}.obj (Z.obj (op L))) :=
      kanComplex_of_isIso (e.hom.app (op L))
    exact kanComplex_of_uliftFunctor.{w} _
  have h₀ (i : Fin N) (hi : (i : ℕ) < m) (L : Fin N → SimplexCategory) (hL : L i = ⦋0⦌) :
      IsWeakEquivalence (toUnit (Z.obj (op L))) :=
    isWeakEquivalence_toUnit_of_uliftFunctor.{w} (comp_toUnit (e.hom.app (op L)) ▸
      (isWeakEquivalence_of_isIso (e.hom.app (op L))).comp (hY.isWeakEquivalence_toUnit hK _
        (TangleGeneral.Free.isWeakEquivalence_toUnit_of_zero hX.1.1 hX.2 hm L hi hL)))
  have hm' (K) : Mono ((e.hom ≫ Y.incl).app K) := by
    have : Mono (Y.incl.app K) := ⟨fun _ _ => Y.incl_app_cancel K⟩
    exact mono_comp (e.hom.app K) (Y.incl.app K)
  refine ⟨Z, e.hom ≫ Y.incl, hm', fun K n a ha => ?_, ⟨⟨?_, hZ, fun i hi => ?_,
    fun i hi => ?_⟩, fun j hj i hi L => h₀ i (by omega) _ (by
      rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl])⟩, fun j hj => ?_,
    fun h L => ?_⟩
  · refine ⟨(e.inv.app K).app n ⟨a, hSY _ ha⟩, ?_⟩
    exact congrArg Subtype.val (ConcreteCategory.congr_hom
      (congr_app (congr_app e.inv_hom_id K) n) ⟨a, hSY _ ha⟩)
  · exact isNFoldSegal_of_uliftFunctor hZ ((hY.isNFoldSegal hK hX.1.1).of_iso e.symm)
  · exact satisfiesCSS_of_uliftFunctor hZ
      ((hY.satisfiesCSS hK hX.1.1 (hX.1.2.2.1 i hi)).of_iso e.symm)
  · exact FurtherTheorems.MonoidalTower.satisfiesSC_of_isWeakEquivalence_toUnit (h₀ i (by omega))
  · exact admitsAdjoints_of_uliftFunctor (admitsAdjoints_of_iso e.symm (hY.admitsAdjoints hj))
  · exact isWeakEquivalence_of_uliftFunctor_map.{w} (IsEssentiallyConstant.of_iso e.symm
      (fun L => hY.isWeakEquivalence_map hK _ (h L)) L)

end StandardForms.AnySize
