import Canon.Published3.Soergel.MappingCone

/-!
# The crossing change between Rouquier complexes

The Rouquier complexes `F(σ_i) = (B_i → R(1))` and `F(σ_i⁻¹) = (R(-1) → B_i)` of the two crossings
of the strands `i` and `i + 1` share the bimodule `B_i`, which stands in homological degree zero in
both. The identity of `B_i` is a chain map from the first complex to the second. Its mapping cone
is equivalent to the Koszul complex of `x_i - x_(i+1)` (see
`Canon.Published3.Soergel.CrossingRetract`): this is the skein relation for Rouquier complexes.

## Main definitions

* `Published3.Soergel.crossingChange k n i`: the chain map.
* `Published3.Soergel.crossingCone k n i`: its mapping cone.
* `Published3.Soergel.koszulDifference k n i`: the complex `R(-1) → R(1)` with the multiplication by
  `x_i - x_(i+1)`.
-/

noncomputable section

open Soergel Soergel.BimoduleComplex

namespace Published3.Soergel

variable (k : Type) [CommRing k] (n : ℕ)

/-- The crossing change `ψ_i : F(σ_i) → F(σ_i⁻¹)` from the Rouquier complex `B_i → R(1)` of the
positive crossing of the strands `i` and `i + 1` to the Rouquier complex `R(-1) → B_i` of the
negative one: the identity on `B_i`, which stands in homological degree zero in both complexes, and
zero on `R(1)`.

See more: gorsky-hogancamp-hilbert-schemes-y p.40
Convention: the source's morphism of y-ified complexes at y = 0. -/
def crossingChange (i : Fin (n - 1)) :
    (positiveEH k n i).carrier →ₗ[k] (negativeEH k n i).carrier :=
  LinearMap.inr k (regular k n).carrier (soergel k n i).carrier ∘ₗ
    LinearMap.fst k (soergel k n i).carrier (regular k n).carrier

/-- The crossing change is a homomorphism of bimodules that preserves both degrees. -/
theorem isHom_crossingChange (i : Fin (n - 1)) :
    (positiveEH k n i).IsHom (negativeEH k n i) 0 (crossingChange k n i) := by
  refine ⟨fun j => ?_, fun j => ?_, fun a b m hm => ?_⟩
  · exact LinearMap.ext fun m => Prod.ext (map_zero ((regular k n).xl j)).symm rfl
  · exact LinearMap.ext fun m => Prod.ext (map_zero ((regular k n).xr j)).symm rfl
  · rw [add_zero]
    exact ⟨zero_mem _, hm.1⟩

/-- The crossing change commutes with the differentials. -/
theorem crossingChange_comp_d (i : Fin (n - 1)) :
    crossingChange k n i ∘ₗ (positiveEH k n i).d =
      (negativeEH k n i).d ∘ₗ crossingChange k n i := by
  refine LinearMap.ext fun m => Prod.ext ?_ ?_
  · exact (map_zero (((regular k n).shift 1 (-1)).d)).symm
  · exact ((add_zero _).trans (map_zero (unitMap k n i))).symm

/-- The mapping cone of the crossing change `F(σ_i) → F(σ_i⁻¹)`.

See more: ghm-tautological-classes-symmetry p.32
See more: gorsky-hogancamp-hilbert-schemes-y p.40
See more: gorsky-hogancamp-hilbert-schemes-y p.68
Convention: the complexes of Gorsky and Hogancamp are y-ified; this is the cone at y = 0. -/
def crossingCone (i : Fin (n - 1)) : BimoduleComplex k n :=
  mappingCone (crossingChange k n i) (isHom_crossingChange k n i) (crossingChange_comp_d k n i)

/-- The multiplication by `x_i - x_(i+1)` is a homomorphism of bimodules from `R(-1)`, in
homological degree `-1`, to `R(1)`, in homological degree zero. -/
theorem isHom_xl_sub_xl (i : Fin (n - 1)) :
    ((regular k n).shift 1 (-1)).IsHom ((regular k n).shift (-1) 0) 1
      ((regular k n).xl (lo n i) - (regular k n).xl (hi n i)) := by
  have h (M : BimoduleComplex k n) (i j l : Fin n) :
      (M.xl i - M.xl j) ∘ₗ M.xl l = M.xl l ∘ₗ (M.xl i - M.xl j) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, M.xl_comm i, M.xl_comm j]
  refine ⟨h (regular k n) _ _, h (regular k n) _ _, fun a b m hm => ?_⟩
  have hlo := (regular k n).xl_mem (lo n i) _ _ m hm
  have hhi := (regular k n).xl_mem (hi n i) _ _ m hm
  rw [show a - 1 + 2 = a - -1 by ring, show b - -1 = b + 1 - 0 by ring] at hlo hhi
  exact sub_mem hlo hhi

/-- The shifts of the polynomial ring `R` have zero differential, so that every map between two of
them is a chain map. -/
theorem shift_comp_add_comp_shift (a b c d : ℤ)
    (φ : ((regular k n).shift a b).carrier →ₗ[k] ((regular k n).shift c d).carrier) :
    ((regular k n).shift c d).d ∘ₗ φ + φ ∘ₗ ((regular k n).shift a b).d = 0 :=
  comp_add_comp_eq_zero _ _ φ (shift_d_eq_zero _ _ _ rfl) (shift_d_eq_zero _ _ _ rfl)

/-- The Koszul complex of the element `x_i - x_(i+1)` of the polynomial ring `R`: the complex
`R(-1) → R(1)` of bimodules, with `R(1)` in homological degree zero, whose differential is the
multiplication by `x_i - x_(i+1)`.

See more: ghm-tautological-classes-symmetry p.32
See more: gorsky-hogancamp-hilbert-schemes-y p.40
Convention: the complex of Gorsky and Hogancamp is y-ified; this is the one at y = 0. -/
def koszulDifference (i : Fin (n - 1)) : BimoduleComplex k n :=
  cone ((regular k n).shift 1 (-1)) ((regular k n).shift (-1) 0)
    ((regular k n).xl (lo n i) - (regular k n).xl (hi n i)) (isHom_xl_sub_xl k n i)
    (shift_comp_add_comp_shift k n _ _ _ _ _)

end Published3.Soergel
