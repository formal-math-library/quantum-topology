import Canon.Published2.InfinityCat.FullSliceForget
import Canon.FactorizationHomology.Basic
import Canon.Lemmas.InfinityCat.OverSliceNerve

/-!
# Tests for the projection from the objects over a diagram

* The objects of `D` over `t` are the fibre product of `D` and the slice, with this projection.
* Ordinary categories: a chain of objects over an object is sent to the chain of their sources.
* Factorization homology is a colimit over the disks over a manifold, projected to the disks.
-/

namespace Published2.FullSliceForgetSanity

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat FactorizationHomology

universe u

variable {C Y : SSet.{u}}

/-- The ∞-category `D_{/t}` is the fibre product of `D` and the slice over `t`. -/
theorem isPullback_forget (D : C.Subcomplex) (t : Y ⟶ C) :
    IsPullback (fullSlice.forget D t) (fullSlice D t).ι D.ι (altSliceOver.forget t) :=
  (IsPullback.mk' (Subcomplex.fromPreimage_ι D (altSliceOver.forget t)).symm
    (fun _ _ _ h _ => (cancel_mono (fullSlice D t).ι).1 h) fun _ u v h =>
      ⟨Subcomplex.lift u (by
          rintro m _ ⟨x, rfl⟩
          change (altSliceOver.forget t).app m (u.app m x) ∈ D.obj m
          exact Set.mem_of_eq_of_mem
            (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x) (v.app m x).2),
        Subcomplex.lift_ι _ _, (cancel_mono D.ι).1 (by
          ext m x
          exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) x)⟩).flip

/-- In the nerve of an ordinary category the projection sends a chain of objects of `D` over `d` to
the chain of their sources. -/
theorem forget_overToSlice {D : Type u} [SmallCategory D] (E : (nerve D).Subcomplex) (d : D)
    {n : ℕ} (s : ComposableArrows (Over d) n)
    (hs : (overToSlice d).app (op ⦋n⦌) s ∈
      (fullSlice E (SSet.yonedaEquiv.symm (nerveEquiv.symm d))).obj (op ⦋n⦌)) :
    ((fullSlice.forget E _).app (op ⦋n⦌) ⟨_, hs⟩).1 = s ⋙ Over.forget d :=
  congrArg (fun φ : nerve (Over d) ⟶ nerve D => φ.app (op ⦋n⦌) s) (overToSlice_comp_forget d)

/-- The vertex `x` is the factorization homology of `M` with coefficients in `A` if it is a colimit
of the diagram that sends a disk over `M`, projected to the disks, to its value under `A`. -/
theorem isDiskColimit_iff {n : ℕ} {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    (A : (DiskOp.{u} n : SSet.{u + 1}) ⟶ V) (M : Mfld.{u} n) (x : V _⦋0⦌) :
    IsFactorizationHomology.IsDiskColimit n q A M x ↔
      ∃ (h : (IsFactorizationHomology.diskOver n M : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (underlying q : SSet.{u + 1})) (x' : (underlying q : SSet.{u + 1}) _⦋0⦌),
        ι₀ ≫ h ≫ (underlying q).ι = fullSlice.forget _ _ ≫
          (DiskOp n).fromPreimage (underlying (MfldOp.proj n)).ι ≫ A ∧ x'.1 = x ∧
          IsColimitCocone h x' :=
  Iff.rfl

end Published2.FullSliceForgetSanity
