/-
Tests of the coordinate Hopf algebras of the Frobenius kernels of the general linear group.
-/
import Canon.Lemmas.Links3.AlgebraicGroup.GLFrobeniusKernel
import Canon.Published3.AlgebraicGroup.GLFrobeniusKernel
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The Frobenius kernels of the general linear group, tested

* The maps of algebras to `T` form the kernel of the `r`-th iterate of the Frobenius map on
  `GL_n(T)`, as a group.
* Over a reduced algebra this kernel is trivial, and so is the whole group scheme for `r = 0`.
* For `n = 1` the group scheme is the one of the `p ^ r`-th roots of unity.
-/

namespace Published3.GLFrobeniusKernelSanity

open GLFrobeniusKernel Polynomial TensorProduct WithConv

variable {k : Type*} [CommRing k] {n : Type*} [DecidableEq n] {p r : ℕ} [CharP k p] [Fact p.Prime]
  {T : Type*} [CommRing T] [Algebra k T]

/-- The points of the group scheme over `T` are the kernel of the iterated Frobenius map of
`GL_n(T)`. -/
theorem points (k : Type*) [CommRing k] (n : Type*) [DecidableEq n] [Fintype n] (p r : ℕ)
    [CharP k p] [Fact p.Prime] (T : Type*) [CommRing T] [Algebra k T] [ExpChar T p] :
    ∃ e : WithConv (GLFrobeniusKernel k n p r →ₐ[k] T) ≃*
        (Matrix.GeneralLinearGroup.map (n := n) (iterateFrobenius T p r)).ker,
      ∀ f i j, (e f).1 i j = f (entry k n p r i j) := by
  let F (f : WithConv (GLFrobeniusKernel k n p r →ₐ[k] T)) :
      (Matrix.GeneralLinearGroup.map (n := n) (iterateFrobenius T p r)).ker :=
    ⟨Units.map (AlgHom.mapMatrix f.ofConv).toMonoidHom
      (Matrix.nonsingInvUnit (entry k n p r) isUnit_det_entry),
      Units.ext (map_entry_map f.ofConv)⟩
  have hg (g : (Matrix.GeneralLinearGroup.map (n := n) (iterateFrobenius T p r)).ker) :
      g.1.1.map (frobeniusPow k p r T) = 1 := congrArg Units.val g.2
  refine ⟨{ toFun := F
            invFun g := toConv (lift g.1.1 (hg g))
            left_inv f := WithConv.ext (algHom_ext fun i j => lift_entry _ (hg (F f)) i j)
            right_inv g := Subtype.ext (Units.ext (Matrix.ext fun i j => lift_entry _ (hg g) i j))
            map_mul' f g := Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)) }, fun f i j => rfl⟩
  change (f * g) (entry k n p r i j) = ((entry k n p r).map f * (entry k n p r).map g) i j
  rw [AlgHom.convMul_apply, comul_entry, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- A reduced algebra has the trivial point alone. -/
theorem eq_of_isReduced [IsReduced T] (f g : GLFrobeniusKernel k n p r →ₐ[k] T) : f = g := by
  have h (f : GLFrobeniusKernel k n p r →ₐ[k] T) (i j : n) :
      f (entry k n p r i j) = (1 : Matrix n n T) i j := by
    rw [← sub_eq_zero, ← pow_eq_zero_iff (pow_pos (Fact.out : p.Prime).pos r).ne']
    change frobeniusPow k p r T _ = 0
    rw [map_sub, sub_eq_zero]
    refine (congrFun₂ (map_entry_map f) i j).trans ?_
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  exact algHom_ext fun i j => (h f i j).trans (h g i j).symm

/-- The group scheme is trivial for `r = 0`. -/
theorem bijective_algebraMap (k : Type*) [CommRing k] (n : Type*) [DecidableEq n] [Fintype n]
    (p : ℕ) [CharP k p] [Fact p.Prime] :
    Function.Bijective (algebraMap k (GLFrobeniusKernel k n p 0)) := by
  have h : (Algebra.ofId k (GLFrobeniusKernel k n p 0)).comp (Bialgebra.counitAlgHom k _) =
      AlgHom.id k _ := algHom_ext fun i j => by
    have h1 := congrFun₂ (entry_map (k := k) (n := n) (p := p) (r := 0)) i j
    rw [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_entry]
    refine Eq.trans ?_ (h1.symm.trans
      ((congrArg (entry k n p 0 i j ^ ·) (pow_zero p)).trans (pow_one _)))
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  exact ⟨Function.LeftInverse.injective (g := Coalgebra.counit) Bialgebra.counit_algebraMap,
    fun x => ⟨Coalgebra.counit x, AlgHom.congr_fun h x⟩⟩

/-- For `n = 1` the coordinate algebra is the one of the `p ^ r`-th roots of unity. -/
theorem rootsOfUnity (k : Type*) [CommRing k] (p r : ℕ) [CharP k p] [Fact p.Prime] :
    IsGroupLikeElem k (entry k Unit p r () ()) ∧
      ∃ e : GLFrobeniusKernel k Unit p r ≃ₐ[k] AdjoinRoot (X ^ p ^ r - 1 : k[X]),
        e (entry k Unit p r () ()) = AdjoinRoot.root _ := by
  have h : (Matrix.of fun _ _ : Unit => AdjoinRoot.root (X ^ p ^ r - 1 : k[X])).map
      (frobeniusPow k p r _) = 1 := by
    ext
    have := AdjoinRoot.eval₂_root (X ^ p ^ r - 1 : k[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, sub_eq_zero] at this
    exact this
  refine ⟨⟨counit_entry _ _, (comul_entry _ _).trans (Fintype.sum_unique _)⟩,
    .ofAlgHom (lift _ h) (AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (entry k Unit p r () ()) ?_)
      (AdjoinRoot.algHom_ext ?_) (algHom_ext fun _ _ => ?_), lift_entry _ h _ _⟩
  · rw [eval₂_sub, eval₂_X_pow, eval₂_one, sub_eq_zero]
    exact congrFun₂ entry_map () ()
  · rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, lift_entry _ h]
    rfl
  · rw [AlgHom.comp_apply, lift_entry _ h]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _

end Published3.GLFrobeniusKernelSanity
