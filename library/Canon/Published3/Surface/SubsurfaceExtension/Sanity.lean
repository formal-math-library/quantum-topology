/-
Tests for the extension of mapping classes from a subsurface.
-/
import Canon.Lemmas.Links3.Surface.SubsurfaceExtension
import Canon.Published3.Surface.SubsurfaceExtension
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FinCases

/-!
# Tests for the extension of mapping classes from a subsurface

* An extension fixes the boundary word exactly when the given automorphism fixes that of the
  subsurface, and extensions of elements of the Torelli group lie in the Torelli group.
* It acts on the generators of the chosen handles as the given automorphism; when these are the
  first handles, a mapping class fixes the generators of the others.
* When all handles are chosen, the extension is the automorphism itself, and the twist about the
  boundary of the subsurface is the twist about the boundary.
* The chain relation: in genus one the boundary twist is the sixth power of the product of the
  twists about `a` and `b`.
* In genus three the twist about the first and the last handle moves the middle one.
-/

namespace Published3.SubsurfaceExtensionSanity

open commutatorElement

open BoundaryAut

open FreeGroup (of)

variable {k g : ℕ} (e : Fin k ↪o Fin g)

/-! ### Extensions -/

/-- The mapping classes are extended to mapping classes, and other automorphisms are not. -/
theorem stabilise_mem (φ : MulAut (FreeGroup (Fin k × Fin 2))) :
    stabilise e φ ∈ BoundaryAut g ↔ φ ∈ BoundaryAut k :=
  stabilise_mem_iff e φ

/-- The extension on a generator of a chosen handle. -/
theorem stabilise_of (φ : MulAut (FreeGroup (Fin k × Fin 2))) (j : Fin k) (t : Fin 2) :
    stabilise e φ (of (e j, t)) = FreeGroup.map (Prod.map e id) (φ (of (j, t))) := by
  have h := stabilise_map e φ (of (j, t))
  rwa [FreeGroup.map.of] at h

/-- When the subsurface consists of the first `k` handles, the extension of a mapping class fixes
the generators of the other handles. -/
theorem stabilise_castLE (h : k ≤ g) {φ : MulAut (FreeGroup (Fin k × Fin 2))}
    (hφ : φ ∈ BoundaryAut k) (i : Fin g) (hi : k ≤ i) (t : Fin 2) :
    stabilise (Fin.castLEOrderEmb h) φ (of (i, t)) = of (i, t) := by
  have h1 := partialProd_extend (Fin.castLEOrderEmb h) (fun j =>
    ⁅of (j, (0 : Fin 2)), of (j, (1 : Fin 2))⁆) i.castSucc (Fin.last k) fun l =>
      iff_of_true (lt_of_lt_of_le l.2 hi) l.2
  have h2 : FreeGroup.mk (FlatConnection.surfaceWord k) = _ :=
    (mk_surfaceWord k).trans (by rw [Fin.partialProd, List.take_of_length_le (by simp)] : _ =
      Fin.partialProd (fun j : Fin k => ⁅of (j, (0 : Fin 2)), of (j, (1 : Fin 2))⁆) (Fin.last k))
  have h3 : φ (FreeGroup.mk (FlatConnection.surfaceWord k)) = _ := MulAction.mem_stabilizer_iff.1 hφ
  rw [stabilise_of_notMem _ φ (fun ⟨l, hl⟩ => absurd l.2 (by rw [← hl] at hi; exact not_lt.2 hi)) t
    (h2.trans h1.symm), h3, inv_mul_cancel, map_one, one_mul, inv_one, mul_one]

/-- When all handles are chosen, there is nothing to extend. -/
theorem stabilise_refl (φ : MulAut (FreeGroup (Fin g × Fin 2))) :
    stabilise (RelEmbedding.refl _) φ = φ := by
  refine MulEquiv.ext fun w => ?_
  have h := stabilise_map (RelEmbedding.refl _) φ w
  have h1 : (Prod.map (RelEmbedding.refl ((· ≤ ·) : Fin g → Fin g → Prop)) (id : Fin 2 → Fin 2)) =
      id := rfl
  rwa [h1, FreeGroup.map.id, FreeGroup.map.id] at h

/-! ### Twists -/

/-- The twist about the boundary of a subsurface lies in the Torelli group. -/
theorem subsurfaceTwist_mem_torelli : subsurfaceTwist e ∈ torelli g := by
  refine stabilise_mem_torelli e ⟨MulAction.mem_stabilizer_iff.2 ?_, fun x => ?_⟩
  · change MulAut.conj _ _ = _
    rw [MulAut.conj_apply, mul_inv_cancel_right]
  · rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- The left twist about `a`, which sends `b` to `b a⁻¹`. -/
def twistA : MulAut (FreeGroup (Fin 1 × Fin 2)) :=
  (FreeGroup.lift fun x => if x.2 = 1 then of x * (of (x.1, 0))⁻¹ else of x).toMulEquiv
    (FreeGroup.lift fun x => if x.2 = 1 then of x * of (x.1, 0) else of x)
    (FreeGroup.ext_hom _ _ (by decide)) (FreeGroup.ext_hom _ _ (by decide))

/-- The left twist about `b`, which sends `a` to `a b`. -/
def twistB : MulAut (FreeGroup (Fin 1 × Fin 2)) :=
  (FreeGroup.lift fun x => if x.2 = 0 then of x * of (x.1, 1) else of x).toMulEquiv
    (FreeGroup.lift fun x => if x.2 = 0 then of x * (of (x.1, 1))⁻¹ else of x)
    (FreeGroup.ext_hom _ _ (by decide)) (FreeGroup.ext_hom _ _ (by decide))

/-- **The chain relation.**  In genus one the twist about the boundary is `(t_a t_b)⁶`. -/
theorem subsurfaceTwist_one :
    subsurfaceTwist (RelEmbedding.refl ((· ≤ ·) : Fin 1 → Fin 1 → Prop)) =
      (twistA * twistB) ^ 6 := by
  rw [subsurfaceTwist, stabilise_refl]
  have h : ∀ x : Fin 1 × Fin 2, MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord 1)) (of x) =
      ((twistA * twistB) ^ 6) (of x) := by
    decide +kernel
  exact MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ h)

/-- In a surface of genus three, the choice of the first and the last handle. -/
def outer : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 2] (by decide)

/-- The boundary of the handle `i` of a surface of genus three. -/
def handle (i : Fin 3) : FreeGroup (Fin 3 × Fin 2) := ⁅of (i, (0 : Fin 2)), of (i, (1 : Fin 2))⁆

/-- The twist about the first and the last handle of a surface of genus three does not fix the loops
around the middle handle: it conjugates them by a commutator. -/
theorem subsurfaceTwist_outer (t : Fin 2) : subsurfaceTwist outer (of (1, t)) =
    ⁅handle 0 * handle 2, (handle 0)⁻¹⁆ * of (1, t) * ⁅handle 0 * handle 2, (handle 0)⁻¹⁆⁻¹ := by
  have h1 := partialProd_extend outer (fun j => ⁅of (j, (0 : Fin 2)), of (j, (1 : Fin 2))⁆)
    (1 : Fin 3).castSucc (0 : Fin 2).succ (by decide)
  rw [Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul] at h1
  rw [subsurfaceTwist, stabilise_of_notMem outer _ (by decide) t h1.symm]
  decide +kernel +revert

end Published3.SubsurfaceExtensionSanity
