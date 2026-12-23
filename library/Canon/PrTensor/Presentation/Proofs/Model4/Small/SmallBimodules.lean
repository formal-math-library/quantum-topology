import Canon.PrTensor.Presentation.Proofs.Model4.Small.CentralCode
import Canon.PrTensor.Presentation.Proofs.Model4.Small.BimoduleEquivalence
import Canon.BraidedDualizability.Base.Proofs.CenteredEquivalence
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.Membership

/-!
# A small set of 2-morphisms of BrFus

A finite semisimple centered bimodule category between two 1-morphisms of BrFus is fixed up to
equivalence in BrFus by a code, so a small set of them meets every class.

## Main result

* `BraidedDualizability.BrTensModel.Small.exists_small_bimodules`
-/

open CategoryTheory MonoidalCategory PrTensor

universe u

namespace BraidedDualizability.BrTensModel.Small

variable {k : Type u} [Field k]

/-- A small set of 2-morphisms between two 1-morphisms of `BrFus` meets every class up to
inverse 3-morphisms. -/
theorem exists_small_bimodules (S : SubBrTens k) (hS : S.IsBrFus) {X Y : S.Obj}
    (C D : S.One X Y) :
    ∃ R : Set (S.Two C D), Small.{u} R ∧ ∀ M, ∃ N ∈ R, ∃ (f : S.Three M N) (g : S.Three N M),
      Nonempty (f.1 ≫ g.1 ≅ 𝟙 M.1) ∧ Nonempty (g.1 ≫ f.1 ≅ 𝟙 N.1) := by
  classical
  have hX : IsPrMultifusion k X.1.carrier := ((hS.2.1 X.1).1 X.2).1.2.1
  have hY : IsPrMultifusion k Y.1.bop.toTensCat.carrier := ((hS.2.1 Y.1).1 Y.2).1.2.1
  obtain ⟨a, jA, mA, _, _, hjA⟩ := exists_monCode X.1.toTensCat hX
  obtain ⟨b, jB, mB, _, _, hjB⟩ := exists_monCode Y.1.bop.toTensCat hY
  let jA' : a.Obj ⥤ X.1.carrier := jA
  let jB' : b.Obj ⥤ Y.1.bop.carrier := jB
  let : jA'.Monoidal := mA
  let : jB'.Monoidal := mB
  have hC := (hS.2.2.1 C.1).1 C.2
  have hD := (hS.2.2.1 D.1).1 D.2
  obtain ⟨sC, e, _, _, _, he, σ, -⟩ := exists_realises C.1 hC hX hY (jA'.prod jB')
    (fun p ↦ hjA.compact p.1) (fun p ↦ hjB.compact p.2)
  obtain ⟨sD, e', _, _, _, he', σ', -⟩ := exists_realises D.1 hD hX hY (jA'.prod jB')
    (fun p ↦ hjA.compact p.1) (fun p ↦ hjB.compact p.2)
  let jP (p : a.Obj × b.Obj) : X.1.carrier × Y.1.bop.carrier := (jA'.obj p.1, jB'.obj p.2)
  let T := {s : BimodCode k sC.alg.Obj sD.alg.Obj sC.value.obj sD.value.obj //
    ∃ M : S.Two C D, s.Realises e e' jP σ σ' M.1}
  refine ⟨Set.range fun s : T ↦ s.2.choose, small_range _, fun M ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_bimodCode M.1 ((hS.2.2.2.1 M.1).1 M.2) hC hD e e' he.compact
    he'.compact jP σ σ'
  let t : T := ⟨s, M, hs⟩
  obtain ⟨F, _⟩ := exists_hom_of_realises e e' he he' hjA hjB σ σ' s M.1 t.2.choose.1 hs
    t.2.choose_spec
  obtain ⟨E, -⟩ := exists_centeredEquivalence_hom_eq F
  obtain ⟨hf, hg⟩ := three_of_equivalence hS E
  exact ⟨_, ⟨t, rfl⟩, ⟨E.hom, hf⟩, ⟨E.inv, hg⟩, ⟨E.unit.symm⟩, ⟨E.counit⟩⟩

end BraidedDualizability.BrTensModel.Small
