import Canon.StringNet.BulkExcitation
import Canon.Lemmas.StringNet.BulkExcitationFacts
import Canon.Lemmas.StringNet.TubeNotKaroubi
import Canon.Lemmas.TensorCat.TubeCenterEquivalence
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Retract

/-!
# Tests for the excitations in the bulk of a Levin–Wen model

* The completion: idempotents split (`isIdempotentComplete`), there are finite products
  (`hasFiniteProducts`), and a family of points on the circle is an excitation, fully faithfully,
  of which every excitation is a retract (`exists_fullyFaithful_tubeCat`).
* The points: two neighbouring points merge into one with the product colour and a point with
  the unit colour may be left out (`nonempty_merge`), and the category is abelian
  (`exists_abelian`).
* The source's theorem: the category is equivalent to the Drinfeld centre
  (`nonempty_equivalence_drinfeldCenter`).
* Values: for the vector spaces graded by a group with two elements, the toric code, there are
  four kinds of anyons (`exists_toric_excitations`), and the finite sums alone do not give the
  category, since there an idempotent of the empty circle does not split
  (`not_nonempty_equivalence_mat_toric`).
-/

noncomputable section

namespace StringNet.BulkExcitationSanity

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The category of excitations is idempotent complete. -/
theorem isIdempotentComplete : IsIdempotentComplete (BulkExcitation k C) :=
  inferInstanceAs (IsIdempotentComplete (Idempotents.Karoubi (Mat_ (TubeCat k C))))

/-- The category of excitations has finite products, its finite sums. -/
theorem hasFiniteProducts : HasFiniteProducts (BulkExcitation k C) := by
  have : HasFiniteBiproducts (Idempotents.Karoubi (Mat_ (TubeCat k C))) :=
    Idempotents.Karoubi.karoubi_hasFiniteBiproducts
  exact inferInstanceAs (HasFiniteProducts (Idempotents.Karoubi (Mat_ (TubeCat k C))))

/-- Two neighbouring points merge into one coloured by the product of their colours, and a point
with the unit colour may be left out, in the excitations as on the annulus. -/
theorem nonempty_merge (x y : C) (L : List C) :
    Nonempty (((Mat_.embedding (TubeCat k C)) ⋙ Idempotents.toKaroubi _).obj
        (TubeCat.obj k (x :: y :: L)) ≅
      (((Mat_.embedding (TubeCat k C)) ⋙ Idempotents.toKaroubi _).obj
        (TubeCat.obj k ((x ⊗ y) :: L)) : BulkExcitation k C)) ∧
    Nonempty (TubeCat.obj k (𝟙_ C :: L) ≅ TubeCat.obj k L) := by
  obtain ⟨i⟩ := nonempty_merge_iso k x y L
  exact ⟨⟨((Mat_.embedding (TubeCat k C)) ⋙ Idempotents.toKaroubi _).mapIso i⟩,
    nonempty_unit_point_iso k L⟩

/-- The category of excitations is abelian. -/
theorem exists_abelian : Nonempty (Abelian (BulkExcitation k C)) := by
  obtain ⟨a, -⟩ := exists_abelian_bulkExcitation k C
  exact ⟨a⟩

/-- The category of excitations is equivalent to the Drinfeld centre of `C`. -/
theorem nonempty_equivalence_drinfeldCenter :
    Nonempty (BulkExcitation k C ≌ DrinfeldCenter C) :=
  let ⟨e, _⟩ := TubeCat.exists_karoubi_mat_equivalence k C
  ⟨e⟩

/-- The families of coloured points on the circle, with the string nets on the annulus, form a
full subcategory of the excitations, and every excitation is cut out of one of them by an
idempotent. -/
theorem exists_fullyFaithful_tubeCat :
    ∃ F : TubeCat k C ⥤ BulkExcitation k C, F.Full ∧ F.Faithful ∧
      ∀ P : BulkExcitation k C, ∃ L : TubeCat k C, Nonempty (Retract P (F.obj L)) := by
  obtain ⟨G, _, hfull, hfaith, hG⟩ := TubeCat.exists_fullyFaithful_toCenter k C
  obtain ⟨e⟩ := nonempty_equivalence_drinfeldCenter k C
  refine ⟨G ⋙ e.inverse, inferInstance, inferInstance, fun P => ?_⟩
  obtain ⟨L, i, π, hiπ⟩ := hG (e.functor.obj P)
  exact ⟨L, ⟨(Retract.mk (X := P) (Y := e.inverse.obj (e.functor.obj P))
    (e.unitIso.hom.app P) (e.unitIso.inv.app P) (e.unitIso.hom_inv_id_app P)).trans
      ((Retract.mk i π hiπ).map e.inverse)⟩⟩

/-- The four anyons of the toric code: four excitations, no two isomorphic, which correspond to
the simple objects of the Drinfeld centre, and every simple object corresponds to one. -/
theorem exists_toric_excitations :
    ∃ (e : BulkExcitation ℂ ToricVec ≌ DrinfeldCenter ToricVec)
      (X : ZMod 2 × ZMod 2 → BulkExcitation ℂ ToricVec),
      (∀ t, Simple (e.functor.obj (X t))) ∧ (∀ s t, Nonempty (X s ≅ X t) → s = t) ∧
      ∀ Y : BulkExcitation ℂ ToricVec, Simple (e.functor.obj Y) → ∃ t, Nonempty (Y ≅ X t) := by
  obtain ⟨e⟩ := nonempty_equivalence_drinfeldCenter ℂ ToricVec
  obtain ⟨X, hs, hu, -⟩ := VecG.exists_toric_modular_data ℂ (by norm_num)
  have hsimple : ∀ t, Simple (e.functor.obj (e.inverse.obj (X t))) := fun t => by
    have : Simple ((𝟭 (DrinfeldCenter ToricVec)).obj (X t)) := hs t
    exact Simple.of_iso (e.counitIso.app (X t))
  refine ⟨e, fun t => e.inverse.obj (X t), hsimple, fun s t ⟨i⟩ => ?_, fun Y hY => ?_⟩
  · exact (hu (X s) (hs s)).unique ⟨Iso.refl _⟩
      ⟨(e.counitIso.app (X s)).symm ≪≫ e.functor.mapIso i ≪≫ e.counitIso.app (X t)⟩
  · obtain ⟨t, ⟨j⟩, -⟩ := hu _ hY
    exact ⟨t, ⟨e.unitIso.app Y ≪≫ e.inverse.mapIso j⟩⟩

/-- Finite sums of families of points do not exhaust the excitations of the toric code: the
idempotents have to be split. -/
theorem not_nonempty_equivalence_mat_toric :
    ¬ Nonempty (BulkExcitation ℂ ToricVec ≌ Mat_ (TubeCat ℂ ToricVec)) := fun ⟨e⟩ =>
  not_isIdempotentComplete_mat_tubeCat
    ((Idempotents.isIdempotentComplete_iff_of_equivalence e).mp (isIdempotentComplete ℂ ToricVec))

end StringNet.BulkExcitationSanity

end
