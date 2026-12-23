import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.IntegralForm
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Evaluation
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.UnitInterval


noncomputable section
open CategoryTheory TensorProduct MonoidalCategory
universe u

namespace QuantumGroup

variable (k : Type u) [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

def lusztigGen (g : Gen I) (n : ℕ) : lusztigForm k A d :=
  ⟨Uvrat.dividedPower k A d g n, Algebra.subset_adjoin (Or.inr ⟨(g, n), rfl⟩)⟩

def lusztigParam : lusztigForm k A d :=
  ⟨algebraMap _ _ (RatFunc.X : RatFunc k), Algebra.subset_adjoin (Or.inl (Or.inl rfl))⟩

abbrev LusztigAt (q : kˣ) : Type u := specialize k A d (lusztigForm k A d) q

instance (q : kˣ) : Ring (LusztigAt k A d q) := @RingQuot.instRing _ (lusztigForm k A d).toRing _

def LusztigAt.gen (q : kˣ) (g : Gen I) (n : ℕ) : LusztigAt k A d q :=
  RingQuot.mkAlgHom k _ (lusztigGen k A d g n)

def ratCounit : Uvrat k A d →ₐ[RatFunc k] RatFunc k :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) fun
    | .E _ => 0 | .F _ => 0 | .K _ => 1 | .Kinv _ => 1, by
    intro a b h
    cases h <;> simp [serreSum]⟩

def ratCounitReg (q : kˣ) : lusztigForm k A d →ₐ[k] regularAt k (q : k) :=
  (((ratCounit k A d).restrictScalars k).comp (lusztigForm k A d).val).codRestrict _ fun x => by
    have hq : (q : k) ≠ 0 := q.ne_zero
    have hgen (g : Gen I) :
        ratCounit k A d (UqAt.gen A d (ratParam k) g) ∈ regularAt k (q : k) := by
      rw [UqAt.gen, ratCounit, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      cases g <;> simp
    have hzero (i : I) : ratCounit k A d (UqAt.gen A d (ratParam k) (.E i)) = 0 ∧
        ratCounit k A d (UqAt.gen A d (ratParam k) (.F i)) = 0 := by
      constructor <;>
        rw [UqAt.gen, ratCounit, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    suffices lusztigForm k A d ≤ (regularAt k (q : k)).comap ((ratCounit k A d).restrictScalars k)
      from this x.2
    refine Algebra.adjoin_le ?_
    rintro x ((rfl | rfl) | ⟨⟨g, n⟩, rfl⟩)
    · change Polynomial.eval₂ _ _ (RatFunc.denom (ratCounit k A d (algebraMap _ _ _))) ≠ 0
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      simp only [RatFunc.denom_X, Polynomial.eval₂_one, ne_eq, one_ne_zero, not_false_eq_true]
    · change Polynomial.eval₂ _ _ (RatFunc.denom (ratCounit k A d (algebraMap _ _ _))) ≠ 0
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      intro h
      have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _
        (RatFunc.denom_inv_dvd RatFunc.X_ne_zero) h
      simp only [RatFunc.num_X, Polynomial.eval₂_X, hq] at this
    · change ratCounit k A d (Uvrat.dividedPower k A d g n) ∈ regularAt k (q : k)
      rcases g with i | i | i | i <;> cases n <;>
        simp only [Uvrat.dividedPower, balancedFactorial, Finset.range_zero, Finset.prod_empty,
          inv_one, pow_zero, one_smul, map_one, map_smul, map_pow, (hzero _).1, (hzero _).2, ne_eq,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, smul_eq_mul,
          mul_zero] <;>
        first | exact one_mem _ | exact zero_mem _ | exact pow_mem (hgen _) _

def counit (q : kˣ) : LusztigAt k A d q →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨(evalAt k (q : k)).comp (ratCounitReg k A d q), fun a b ⟨ha, hb⟩ => by
    obtain rfl : a = ⟨algebraMap _ _ (RatFunc.X : RatFunc k),
        Algebra.subset_adjoin (Or.inl (Or.inl rfl))⟩ := Subtype.ext ha
    obtain rfl : b = algebraMap k _ (q : k) := Subtype.ext hb
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    change RatFunc.eval (RingHom.id k) (q : k)
      (ratCounit k A d (algebraMap (RatFunc k) _ RatFunc.X)) = q
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, RatFunc.eval_X]⟩

def LusztigAt.smallQuantumGroup (q : kˣ) : Subalgebra k (LusztigAt k A d q) :=
  Algebra.adjoin k (Set.range fun g : Gen I => LusztigAt.gen k A d q g 1)

end QuantumGroup
