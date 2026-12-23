import Canon.PrTensor.Presentation.Proofs.Model4.Small.CentralCode
import Canon.PrTensor.Presentation.Proofs.Model4.Small.CentralTransport
import Canon.PrTensor.SubBrTens
import Canon.BraidedDualizability.Base.Proofs.AlgebraProduct

/-!
# A small set of 1-morphisms of BrFus

A multifusion central algebra is fixed up to an equivalence of central algebras by a code, and the
codes form a small type. So, over products of the two objects with vector spaces, a small set of
1-morphisms of BrFus contains a product of each one with the identity of vector spaces.

## Main result

* `BraidedDualizability.BrTensModel.Small.exists_small_central_algebras`
-/

open CategoryTheory Limits MonoidalCategory

universe u

namespace BraidedDualizability.BrTensModel.Small

open PrTensor

variable {k : Type u} [Field k]

/-- A small set of 1-morphisms of `BrFus` contains, for every 1-morphism, a product of it with
the identity of vector spaces. -/
theorem exists_small_central_algebras (S : SubBrTens k) (hS : S.IsBrFus) (X Y X' Y' : S.Obj)
    (PX : BrTensCat.Product X.1 (BrTensCat.vect k) X'.1)
    (PY : BrTensCat.Product Y.1 (BrTensCat.vect k) Y'.1) :
    ∃ R : Set (S.One X' Y'), Small.{u} R ∧ ∀ C : S.One X Y, ∃ D ∈ R,
      Nonempty (CentralAlg.Product C.1 (CentralAlg.regular (BrTensCat.vect k)) PX PY D.1) := by
  classical
  have hX : IsPrMultifusion k X.1.carrier := ((hS.2.1 X.1).1 X.2).1.2.1
  have hY : IsPrMultifusion k Y.1.bop.toTensCat.carrier := ((hS.2.1 Y.1).1 Y.2).1.2.1
  obtain ⟨a, jA, mA, _, _, hjA⟩ := exists_monCode X.1.toTensCat hX
  obtain ⟨b, jB, mB, _, _, hjB⟩ := exists_monCode Y.1.bop.toTensCat hY
  let jA' : a.Obj ⥤ X.1.carrier := jA
  let jB' : b.Obj ⥤ Y.1.bop.carrier := jB
  let : jA'.Monoidal := mA
  let : jB'.Monoidal := mB
  let T := {s : CentCode k (a.Obj × b.Obj) // ∃ C : S.One X Y, s.Realises (jA'.prod jB') C.1}
  have hprod (C : S.One X Y) : ∃ D : S.One X' Y', Nonempty
      (CentralAlg.Product C.1 (CentralAlg.regular (BrTensCat.vect k)) PX PY D.1) := by
    obtain ⟨D, ⟨P⟩⟩ := exists_algProduct PX PY C.1 (CentralAlg.regular (BrTensCat.vect k))
    exact ⟨⟨D, S.one_product P C.2 (S.one_regular S.obj_vect)⟩, ⟨P⟩⟩
  refine ⟨Set.range fun s : T ↦ (hprod s.2.choose).choose, small_range _, fun C ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_realises C.1 ((hS.2.2.1 C.1).1 C.2) hX hY (jA'.prod jB')
    (fun p ↦ hjA.compact p.1) (fun p ↦ hjB.compact p.2)
  let t : T := ⟨s, C, hs⟩
  refine ⟨_, ⟨t, rfl⟩, ?_⟩
  obtain ⟨Φ, _, φ, _, hΦ, hμ, hε, hβ⟩ :=
    exists_equivalence_of_realises jA' jB' hjA hjB s C.1 t.2.choose.1 hs t.2.choose_spec
  exact nonempty_product_of_equivalence Φ hΦ φ hμ hε hβ (hprod t.2.choose).choose_spec.some

end BraidedDualizability.BrTensModel.Small
