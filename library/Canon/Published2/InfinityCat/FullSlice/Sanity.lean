import Canon.FactorizationHomology.Basic
import Canon.InfinityCat.OverSlice.Sanity
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OverSliceCone
import Canon.Lemmas.InfinityCat.OverSliceNerve
import Canon.Published2.InfinityCat.FullSlice

/-!
# Tests for the objects of a full subcategory over a diagram

* For a single object `x`: the objects of `D_{/x}` correspond one to one to the morphisms from
  objects of `D` to `x`. The object `x` itself need not belong to `D`.
* The full subcategory of the slice spanned by the objects over `D` is `D_{/t}`.
* Ordinary categories: the slice of the nerve of a category over an object is the nerve of the
  category of objects over it, and `D_{/x}` consists of the chains of objects of `D` over `x`.
* The ∞-category of disks over a manifold is of this kind.
-/

namespace Published2.FullSliceSanity

open CategoryTheory Simplicial Opposite SSet InfinityCat OverSliceSanity

universe u

variable {C Y : SSet.{u}}

/-- Over an object `x`, the objects of `D_{/x}` correspond one to one to the morphisms from objects
of `D` to `x`, and the projection to `C` gives the source of the morphism. -/
theorem exists_equiv_morphisms (D : C.Subcomplex) (x : C _⦋0⦌) :
    ∃ e : (fullSlice D (SSet.yonedaEquiv.symm x)).obj (op ⦋0⦌) ≃
        {f : C _⦋1⦌ // C.δ 1 f ∈ D.obj (op ⦋0⦌) ∧ C.δ 0 f = x},
      ∀ s, C.δ 1 (e s).1 = (altSliceOver.forget (SSet.yonedaEquiv.symm x)).app _ s.1 := by
  let F : {f : C _⦋1⦌ // C.δ 1 f ∈ D.obj (op ⦋0⦌) ∧ C.δ 0 f = x} →
      (fullSlice D (SSet.yonedaEquiv.symm x)).obj (op ⦋0⦌) := fun f =>
    ⟨altSliceOver.coneVertex x f.1 f.2.2, by
      change (altSliceOver.forget _).app _ _ ∈ D.obj _
      rw [altSliceOver.forget_app_coneVertex]
      exact f.2.1⟩
  have hF : Function.Bijective F := by
    refine ⟨fun f f' h => Subtype.ext ?_, fun s => ?_⟩
    · have h₁ := altSliceOver.cocone_app_coneVertex x f.1 f.2.2
      rw [show altSliceOver.coneVertex x f.1 f.2.2 = altSliceOver.coneVertex x f'.1 f'.2.2 from
        congrArg Subtype.val h] at h₁
      exact h₁.symm.trans (altSliceOver.cocone_app_coneVertex x f'.1 f'.2.2)
    · obtain ⟨h, hs⟩ := altSliceOver.exists_eq_coneVertex x s.1
      have hD : (altSliceOver.forget (SSet.yonedaEquiv.symm x)).app _ s.1 ∈ D.obj (op ⦋0⦌) := s.2
      rw [hs, altSliceOver.forget_app_coneVertex] at hD
      exact ⟨⟨_, hD, h⟩, Subtype.ext hs.symm⟩
  refine ⟨(Equiv.ofBijective F hF).symm, fun s => ?_⟩
  obtain ⟨f, rfl⟩ := hF.2 s
  exact (congrArg (fun f => C.δ 1 f.1) ((Equiv.ofBijective F hF).symm_apply_apply f)).trans
    (altSliceOver.forget_app_coneVertex x f.1 f.2.2).symm

/-- Over an object `x`, an object of `D_{/x}` has source `y` for some morphism exactly when `y`
belongs to `D` and has a morphism to `x`. -/
theorem exists_mem_fullSlice_iff (D : C.Subcomplex) (x y : C _⦋0⦌) :
    (∃ s ∈ (fullSlice D (SSet.yonedaEquiv.symm x)).obj (op ⦋0⦌),
      (altSliceOver.forget (SSet.yonedaEquiv.symm x)).app _ s = y) ↔
        y ∈ D.obj (op ⦋0⦌) ∧ Nonempty (Edge y x) := by
  rw [← altSliceOver_vertex_iff_edge]
  exact ⟨fun ⟨s, hs, h⟩ => ⟨h ▸ hs, s, h⟩, fun ⟨hy, s, h⟩ => ⟨s, (h ▸ hy :), h⟩⟩

/-- The even numbers over `3`, in the ordered set of natural numbers: they are `0` and `2`, and `3`
is not among them. -/
theorem even_over_three (a : ℕ) :
    (∃ s ∈ (fullSlice (fullSubcomplex (nerve ℕ) {b | Even (nerveEquiv b)})
        (SSet.yonedaEquiv.symm (nerveEquiv.symm 3))).obj (op ⦋0⦌),
      ((altSliceOver.forget (SSet.yonedaEquiv.symm (nerveEquiv.symm 3))).app (op ⦋0⦌) s :
        (nerve ℕ) _⦋0⦌) = nerveEquiv.symm a) ↔ a = 0 ∨ a = 2 := by
  refine (exists_mem_fullSlice_iff (C := nerve ℕ) _ _ _).trans
    ((and_congr (vertex_mem_fullSubcomplex_iff (X := nerve ℕ) _)
      (nerve_nonempty_edge_iff_le a 3)).trans ?_)
  constructor
  · rintro ⟨⟨k, hk⟩, h⟩
    have hk : a = k + k := hk
    omega
  · rintro (rfl | rfl)
    exacts [⟨⟨0, rfl⟩, by omega⟩, ⟨⟨1, rfl⟩, by omega⟩]

/-- If `D` is the full subcategory spanned by a set `P` of objects, then `D_{/t}` is the full
subcategory of the slice spanned by the objects that lie over `P`. -/
theorem fullSlice_fullSubcomplex (P : Set (C _⦋0⦌)) (t : Y ⟶ C) :
    fullSlice (fullSubcomplex C P) t =
      fullSubcomplex (altSliceOver t) {s | (altSliceOver.forget t).app _ s ∈ P} := by
  ext Δ s
  refine forall_congr' fun v => ?_
  rw [← NatTrans.naturality_apply]
  rfl

/-- In the nerve of an ordinary category, whose slice over `d` is the nerve of the category of
objects over `d`, the part `D_{/d}` consists of the chains of objects of `D` over `d`. -/
theorem overToSlice_mem_fullSlice_iff {D : Type u} [SmallCategory D] (P : ObjectProperty D)
    (d : D) : IsIso (overToSlice d) ∧ ∀ {n : ℕ} (s : ComposableArrows (Over d) n),
      (overToSlice d).app (op ⦋n⦌) s ∈ (fullSlice (fullSubcomplex (nerve D) {c | P (nerveEquiv c)})
        (SSet.yonedaEquiv.symm (nerveEquiv.symm d))).obj (op ⦋n⦌) ↔ ∀ i, P (s.obj i).left := by
  refine ⟨isIso_overToSlice d, fun {n} s => ?_⟩
  have h : (altSliceOver.forget _).app (op ⦋n⦌) ((overToSlice d).app (op ⦋n⦌) s) =
      (nerveMap (Over.forget d)).app (op ⦋n⦌) s :=
    congrArg (fun φ : nerve (Over d) ⟶ nerve D => φ.app (op ⦋n⦌) s) (overToSlice_comp_forget d)
  have h' : (nerveMap (Over.forget d)).app (op ⦋n⦌) s ∈
      (fullSubcomplex (nerve D) {c | P (nerveEquiv c)}).obj (op ⦋n⦌) ↔ ∀ i, P (s.obj i).left :=
    ⟨fun hs i => hs (SimplexCategory.const ⦋0⦌ ⦋n⦌ i), fun hs v => hs (v.toOrderHom 0)⟩
  rw [← h', ← h]
  rfl

/-- The ∞-category of disks over a manifold `M`, over which factorization homology is a colimit, is
the ∞-category of the objects of `Disk_n` over `M`. -/
theorem diskOver_eq_fullSlice {n : ℕ} (M : FactorizationHomology.Mfld.{u} n) :
    FactorizationHomology.IsFactorizationHomology.diskOver n M =
      fullSlice ((FactorizationHomology.DiskOp n).preimage
          (underlying (FactorizationHomology.MfldOp.proj n)).ι)
        (SSet.yonedaEquiv.symm (FactorizationHomology.IsFactorizationHomology.mfldVertex n M)) :=
  rfl

end Published2.FullSliceSanity
