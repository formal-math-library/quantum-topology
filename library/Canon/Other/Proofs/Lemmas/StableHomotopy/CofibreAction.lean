import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelCone
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelFibreMaps
import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreExact
import Mathlib.Algebra.Group.Torsion

/-!
# The bottom degree of a mapping cone

When an element of the group fixes the kernel of an equivariant map one degree below and moves
classes of the target only by images, an additive map to a torsion free group that the element
negates is zero on the stable homotopy of the cone.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

open Spectrum

variable {G : Type} [Group G] [Finite G] {X Y : BorelSpectrum G}

/-- An additive map to a torsion free group that an element negates is zero on the cone of an
equivariant map when the element fixes the kernel one degree below and moves each class of the
target by an image. -/
theorem hom_borelCofibre_eq_zero (φ : X ⟶ Y) (g : G) {k : ℤ}
    (hker : ∀ a : X.V.StableHomotopyGroup (k - (1 : ℕ)),
      stableHomotopyMap φ.hom _ a = 0 → stableHomotopyMap (X.ρ g) _ a = a)
    (hfix : ∀ b : Y.V.StableHomotopyGroup k,
      ∃ x, stableHomotopyMap φ.hom k x = stableHomotopyMap (Y.ρ g) k b - b)
    {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    (f : (borelCofibre φ).V.StableHomotopyGroup k →+ A)
    (hf : ∀ c, f (stableHomotopyMap ((borelCofibre φ).ρ g) k c) = -f c) : f = 0 := by
  have two : ∀ a : A, a + a = 0 → a = 0 := fun a h =>
    IsAddTorsionFree.nsmul_right_injective (n := 2) two_ne_zero
      (show 2 • a = 2 • 0 by rw [nsmul_zero, two_nsmul, h])
  have hi : ∀ b, f (stableHomotopyMap (cofibreInclusion φ.hom) k b) = 0 := fun b => by
    refine two _ ?_
    have e : stableHomotopyMap ((borelCofibre φ).ρ g) k
        (stableHomotopyMap (cofibreInclusion φ.hom) k b) =
          stableHomotopyMap (cofibreInclusion φ.hom) k b := by
      obtain ⟨x, hx⟩ := hfix b
      refine (stableHomotopyMap_hom_ρ (borelCofibreInclusion φ) g b).symm.trans ?_
      refine sub_eq_zero.1 ((stableHomotopyMap_sub _ _ _).symm.trans ?_)
      rw [← hx]
      exact (exact_map_cofibreInclusion φ.hom k _).2 ⟨x, rfl⟩
    have h := hf (stableHomotopyMap (cofibreInclusion φ.hom) k b)
    rw [e] at h
    exact add_eq_zero_iff_eq_neg.2 h
  ext c
  have h₁ : cofibreBoundary φ.hom k (stableHomotopyMap ((borelCofibre φ).ρ g) k c) =
      cofibreBoundary φ.hom k c := by
    refine (cofibreBoundary_natural (X.ρ g) (Y.ρ g) (φ.comm g).symm c).trans ?_
    refine (X.V.shiftHomotopyEquiv 1 k).injective ((ofShift_shiftMap _ 1 _).trans (hker _ ?_))
    refine (ofShift_shiftMap φ.hom 1 _).symm.trans ?_
    rw [(exact_cofibreBoundary_shiftMap φ.hom k _).2 ⟨c, rfl⟩]
    exact (AddMonoidHom.mk' (Y.V.ofShift 1 k) fun a b => ofShift_add a b).map_zero
  obtain ⟨b, hb⟩ := (exact_cofibreInclusion_boundary φ.hom k
    (stableHomotopyMap ((borelCofibre φ).ρ g) k c - c)).1
      ((map_sub _ _ _).trans (sub_eq_zero.2 h₁))
  have h₂ := congrArg f hb
  rw [hi b, map_sub, hf c, eq_comm, sub_eq_zero] at h₂
  exact two _ (neg_eq_iff_add_eq_zero.1 h₂)

end StableHomotopy

end Canon

end
