import Canon.Published3.Soergel.CrossingRetract
import Canon.Soergel.Homotopy

/-!
# Tests for the skein relation for Rouquier complexes

* The projection and the inclusion on the generators.
* The equivalence is a strong deformation retraction of the cone onto the Koszul complex.
-/

namespace Published3.Soergel

open TensorProduct _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (i : Fin (n - 1))

/-- The cone of the crossing change is homotopy equivalent to the Koszul complex. -/
theorem homotopyEquivalent_crossingCone :
    (crossingCone k n i).HomotopyEquivalent (koszulDifference k n i) := by
  let H := crossingRetract k n i
  refine ⟨H.f, H.g, H.h, H.h', ⟨fun j => LinearMap.ext (H.hf.xl j),
    fun j => LinearMap.ext (H.hf.xr j),
    fun a b m hm => ?_⟩, LinearMap.ext H.f_d, ⟨fun j => LinearMap.ext (H.hg.xl j),
    fun j => LinearMap.ext (H.hg.xr j), fun a b m hm => ?_⟩, LinearMap.ext H.g_d,
    ⟨fun j => LinearMap.ext (H.hh.xl j), fun j => LinearMap.ext (H.hh.xr j), fun a b m hm => ?_⟩,
    ⟨fun j => LinearMap.ext (H.hh'.xl j), fun j => LinearMap.ext (H.hh'.xr j),
      fun a b m hm => ?_⟩, LinearMap.ext H.gf, LinearMap.ext H.fg⟩
  · have := H.hf.mem a b m hm
    rwa [add_zero a] at this
  · have := H.hg.mem a b m hm
    rwa [add_zero a] at this
  · have := H.hh.mem a b m hm
    rwa [add_zero a] at this
  · have := H.hh'.mem a b m hm
    rwa [add_zero a] at this

/-- The Koszul complex is a strong deformation retract of the cone: the map to the Koszul complex is
the identity on it, and the homotopy vanishes on the Koszul complex, is annihilated by the map to
it and squares to zero. -/
theorem crossingRetract_strong :
    (∀ m, (crossingRetract k n i).f ((crossingRetract k n i).g m) = m) ∧
      (∀ m, (crossingRetract k n i).h ((crossingRetract k n i).g m) = 0) ∧
      (∀ m, (crossingRetract k n i).f ((crossingRetract k n i).h m) = 0) ∧
      ∀ m, (crossingRetract k n i).h ((crossingRetract k n i).h m) = 0 := by
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · refine sub_eq_zero.mp (((crossingRetract k n i).fg m).trans ?_)
    exact (congrArg (· + _) (map_zero (koszulDifference k n i).d)).trans (add_zero _)
  · exact Prod.ext (Prod.ext (neg_zero (G := (soergel k n i).carrier)) rfl) rfl
  · exact Prod.ext rfl ((zero_add _).trans (map_zero (mulMap k n i)))
  · exact Prod.ext (Prod.ext (neg_zero (G := (soergel k n i).carrier)) rfl) rfl

/-- The equivalence is the identity on `R(-1)` and `R(1)`, and takes the generator of the bimodule
`B_i` of the negative crossing to the generator of `R(1)`. -/
theorem crossingRetract_f (f g : MvPolynomial (Fin n) k) :
    (crossingRetract k n i).f (((0 : (soergel k n i).carrier), f),
        (g, (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k))) =
      (g, f + 1) := by
  have h : mulMap k n i ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
      (1 : MvPolynomial (Fin n) k)) = 1 := by rw [mulMap_tmul, one_mul]
  exact Prod.ext rfl (congrArg (f + ·) h)

end Published3.Soergel
