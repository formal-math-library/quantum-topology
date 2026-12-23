/-
Tests for the underlying object of an E_n-algebra.
-/
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.InfinityCat.TruthValuesDelta
import Canon.Published3.InfinityCat.UnderlyingObject

/-!
# Tests for the underlying object of an `E_n`-algebra

* The underlying object of an algebra in `C` belongs to the underlying infinity-category of `C`.
* For `n = 1` it is the object that `InfinityCat.algebraForget` gives.
* Among the truth values, with disjunction as each of the `n` tensor products, every truth value is
  the underlying object of exactly one `E_n`-algebra.
-/

namespace Published3

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

variable {n : ℕ} {C : SSet.{u}}

/-- The underlying object of an algebra in `C` lies over `([1], …, [1])`. -/
theorem app_underlyingObject (p : C ⟶ NDelta.{u} n) (A : NDelta.{u} n ⟶ C) (hA : A ≫ p = 𝟙 _) :
    p.app _ (underlyingObject A) = NDelta.corolla n :=
  congr($(NatTrans.congr_app hA (op ⦋0⦌)) (NDelta.corolla n))

/-- For `n = 1` the underlying object is the image under the forgetful map of algebra objects. -/
theorem algebraForget_eq_underlyingObject (p : C ⟶ NDelta.{u} 1) (A : NDelta.{u} 1 ⟶ C)
    (α : (algebraObjects p) _⦋0⦌) (h : α.1 = homVertexEquiv _ _ A) :
    ((algebraForget p).app _ α).1 = underlyingObject A := by
  change (evalVertex C (NDelta.corolla 1)).app _ α.1 = _
  rw [h, evalVertex_homVertexEquiv]
  rfl

/-- Example.  In the infinity-category of truth values, with disjunction as each of its `n` tensor
products, every object is the underlying object of exactly one `E_n`-algebra. -/
theorem existsUnique_underlyingObject_eq_truthValue (n : ℕ)
    (v : (deltaUnderlying n (PropFam.deltaProj.{u} n) : SSet.{u}) _⦋0⦌) :
    ∃! A, IsDeltaAlg (𝟙 (NDelta.{u} n)) (PropFam.deltaProj.{u} n) A ∧ underlyingObject A = v.1 := by
  have sq := PropFam.isPullback_deltaProj.{u} n
  obtain ⟨a, ha⟩ := PropFam.exists_eq_pullVertex_of_fibre (Φ := DeltaN.cut.{u} n) sq
    (op (DeltaN.corolla.{u} n)) v
  let P : Prop := a (Fin.cast (DeltaN.numCells_corolla.{u} n).symm 0)
  refine ⟨PropFam.constAlg sq P, ⟨(PropFam.isDeltaAlg_id_iff sq _).2 ⟨P, rfl⟩, ?_⟩, ?_⟩
  · refine (PropFam.constAlg_app sq P _).trans (Eq.trans ?_ ha.symm)
    exact congrArg _ (funext fun i => congrArg a (DeltaN.eq_of_numCells_corolla.{u} _ i))
  · rintro B ⟨hB, hBv⟩
    obtain ⟨Q, rfl⟩ := (PropFam.isDeltaAlg_id_iff sq B).1 hB
    have h'' := ((PropFam.constAlg_app sq Q (op (DeltaN.corolla.{u} n))).symm.trans hBv).trans ha
    have h := congrFun (PropFam.pullVertex_injective (Φ := DeltaN.cut.{u} n) sq _ h'')
      (Fin.cast (DeltaN.numCells_corolla.{u} n).symm 0)
    exact congrArg _ h

end

end Published3
