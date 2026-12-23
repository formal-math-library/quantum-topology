import Canon.Lemmas.Hopf.SubalgebraHopf
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.SmallFrobenius.NormalSemisimple
import Canon.Lemmas.RingTheory.RingQuotHopf
import Canon.QuantumGroup.ReducedLusztigForm
import Canon.RingTheory.HopfAlgebra.HopfSubalgebra

/-!
# The Hopf algebra structures on the reduced quantum groups

The `K_i ^ p` are group-like, so Lusztig's quantum group over `ℂ` with `K_i ^ p = 1` is a quotient
Hopf algebra of Lusztig's quantum group, and the small quantum group is a Hopf subalgebra of it.

## Main definitions

* `QuantumGroup.CartanDatum.reducedLusztigQuantumGroup.instHopfAlgebraComplex`
* `QuantumGroup.CartanDatum.reducedSmallQuantumGroup.instHopfAlgebraComplex`
-/

noncomputable section

open scoped TensorProduct
open Coalgebra

namespace QuantumGroup.CartanDatum

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ) (p : ℕ)

/-- Each relation `K_i ^ p = 1` identifies two group-like elements. -/
theorem TorusPowRel.isGroupLikeElem ⦃x y : C.lusztigQuantumGroup ℂ q⦄
    (h : TorusPowRel C ℂ q p x y) : IsGroupLikeElem ℂ x ∧ IsGroupLikeElem ℂ y := by
  obtain ⟨i⟩ := h
  have hK : IsGroupLikeElem ℂ
      (RestrictedUq.K C.rootLatticeDatum ℂ q (Finsupp.single i 1) :
        C.lusztigQuantumGroup ℂ q) :=
    ⟨RestrictedUq.counit_K C.rootLatticeDatum ℂ q _, RestrictedUq.comul_K C.rootLatticeDatum ℂ q _⟩
  exact ⟨hK.pow (n := p), .one⟩

/-- Lusztig's quantum group with `K_i ^ p = 1` is the quotient Hopf algebra of Lusztig's quantum
group: comultiplication, counit and antipode are induced along the quotient map.

See more: egno-tensor-categories p.119
Convention: the source's coproduct `Δ E = E ⊗ K + 1 ⊗ E`; over `ℂ`, for every unit `q` and exponent `p`, with `p = 0` Lusztig's Hopf algebra itself. -/
instance reducedLusztigQuantumGroup.instHopfAlgebraComplex :
    HopfAlgebra ℂ (C.reducedLusztigQuantumGroup ℂ q p) :=
  fast_instance% RingQuot.hopfAlgebraOfGroupLike (TorusPowRel.isGroupLikeElem C q p)

/-- The comultiplication of the quotient on the image of an element. -/
theorem reducedLusztigQuantumGroup.comul_mk (x : C.lusztigQuantumGroup ℂ q) :
    comul (R := ℂ) (mk C ℂ q p x) =
      Algebra.TensorProduct.map (mk C ℂ q p) (mk C ℂ q p) (comul x) :=
  RingQuot.comulOfGroupLike_mk (TorusPowRel.isGroupLikeElem C q p) x

/-- The counit of the quotient on the image of an element. -/
theorem reducedLusztigQuantumGroup.counit_mk (x : C.lusztigQuantumGroup ℂ q) :
    counit (R := ℂ) (mk C ℂ q p x) = counit x :=
  RingQuot.counitOfGroupLike_mk (TorusPowRel.isGroupLikeElem C q p) x

/-- The antipode of the quotient on the image of an element. -/
theorem reducedLusztigQuantumGroup.antipode_mk (x : C.lusztigQuantumGroup ℂ q) :
    HopfAlgebra.antipode ℂ (mk C ℂ q p x) = mk C ℂ q p (HopfAlgebra.antipode ℂ x) :=
  RingQuot.antipodeOfGroupLike_mk (TorusPowRel.isGroupLikeElem C q p) x

/-- The reduced small quantum group is a Hopf subalgebra. -/
theorem isHopfSubalgebra_reducedSmallQuantumGroup :
    HopfAlgebra.IsHopfSubalgebra (C.reducedSmallQuantumGroup ℂ q p) where
  comul_mem := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := (isHopfSubalgebra_smallQuantumGroup C q).comul_mem y hy
    let f : C.smallQuantumGroup ℂ q →ₐ[ℂ] C.reducedSmallQuantumGroup ℂ q p :=
      ((reducedLusztigQuantumGroup.mk C ℂ q p).comp (C.smallQuantumGroup ℂ q).val).codRestrict _
        fun z => ⟨z, z.2, rfl⟩
    refine ⟨Algebra.TensorProduct.map f f t, ?_⟩
    show Algebra.TensorProduct.map _ _ (Algebra.TensorProduct.map f f t) =
      comul (reducedLusztigQuantumGroup.mk C ℂ q p y)
    rw [reducedLusztigQuantumGroup.comul_mk, ← ht]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => simp [map_add, ha, hb]
  antipode_mem := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, (isHopfSubalgebra_smallQuantumGroup C q).antipode_mem y hy,
      (reducedLusztigQuantumGroup.antipode_mk C q p y).symm⟩

/-- The small quantum group with `K_i ^ p = 1` as a Hopf algebra: the structure maps are the
restrictions of those of Lusztig's quantum group with `K_i ^ p = 1`.

See more: egno-tensor-categories p.121
See more: mpsw-cohomology-finite-dimensional p.30 -/
instance reducedSmallQuantumGroup.instHopfAlgebraComplex :
    HopfAlgebra ℂ (C.reducedSmallQuantumGroup ℂ q p) :=
  haveI : IsFractionRing ℂ ℂ := IsFractionRing.idem ℂ ℂ
  (C.reducedSmallQuantumGroup ℂ q p).hopfAlgebraOfFractionRing (K := ℂ)
    (fun x => by
      obtain ⟨t, ht⟩ := (isHopfSubalgebra_reducedSmallQuantumGroup C q p).comul_mem x x.2
      refine ⟨t, Eq.trans ?_ ht⟩
      clear ht
      show (C.reducedSmallQuantumGroup ℂ q p).tensorVal (K := ℂ) t =
        Algebra.TensorProduct.map _ _ t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add a b ha hb => simp [map_add, ha, hb])
    (fun _ => ⟨_, rfl⟩)
    (fun x => (isHopfSubalgebra_reducedSmallQuantumGroup C q p).antipode_mem x x.2)

end QuantumGroup.CartanDatum

end
