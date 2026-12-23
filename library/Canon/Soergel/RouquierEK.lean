import Canon.Soergel.Rouquier

/-!
# The Rouquier complex of a braid word in the normalisation of Elias and Khovanov

Elias and Khovanov attach to the braid generator `T_i` the two-term complex `R → B_i{-1}` and to
its inverse the complex `B_i{1} → R`, where `R` is the polynomial ring and `B_i` the bimodule of
the `i`-th simple transposition; a braid word gets the tensor product of the complexes of its
letters. The gradings differ from those of Elias and Hogancamp (`Soergel.rouquierEH`) by a shift
for every letter, and the generator here has the shape of the inverse generator there.

## Main definitions

* `Soergel.rouquierEK k n w`: the Rouquier complex `F_w` of the braid word `w` on `n` strands,
  over the ring of coefficients `k`, in the normalisation of Elias and Khovanov. It is the tensor
  product of the complexes `Soergel.generatorEK k n i` of the generators and
  `Soergel.inverseEK k n i` of their inverses.
-/

namespace Soergel

variable (k : Type) [CommRing k] (n : ℕ)

/-- The complex `F_i = (R → B_i{-1})` of the braid generator `T_i` in the normalisation of Elias
and Khovanov: `R` in homological degree `-1`, the bimodule `B_i` with its degrees lowered by one
in homological degree zero, and the differential that sends `1` to `x_i ⊗ 1 - 1 ⊗ x_(i+1)`. -/
noncomputable def generatorEK (i : Fin (n - 1)) : BimoduleComplex k n :=
  (BimoduleComplex.cone ((regular k n).shift 1 (-1)) (soergel k n i) (unitMap k n i)
    ⟨unitMap_comp_xl k n i, unitMap_comp_xr k n i, fun a b m hm => by
      have h := unitMap_mem k n i _ _ m hm
      rwa [show a - 1 + 1 = a by ring, show b - -1 = b + 1 by ring] at h⟩
    (BimoduleComplex.comp_add_comp_eq_zero _ _ _
      (BimoduleComplex.shift_d_eq_zero _ _ _ rfl) rfl)).shift (-1) 0

/-- The complex `F_i⁻¹ = (B_i{1} → R)` of the inverse of the braid generator `T_i` in the
normalisation of Elias and Khovanov: the bimodule `B_i` with its degrees raised by one in
homological degree zero, `R` in homological degree one, and the multiplication as differential. -/
noncomputable def inverseEK (i : Fin (n - 1)) : BimoduleComplex k n :=
  (BimoduleComplex.cone (soergel k n i) ((regular k n).shift (-1) 1) (mulMap k n i)
    ⟨mulMap_comp_xl k n i, mulMap_comp_xr k n i, fun a b m hm => by
      have h := mulMap_mem k n i _ _ m hm
      rwa [show a + 1 = a - -1 by ring, show b = b + 1 - 1 by ring] at h⟩
    (BimoduleComplex.comp_add_comp_eq_zero _ _ _ rfl
      (BimoduleComplex.shift_d_eq_zero _ _ _ rfl))).shift 1 0

/-- The Rouquier complex `F_w` of a braid word `w` on `n` strands in the normalisation of Elias
and Khovanov, a complex of graded bimodules over the polynomial ring `R` in `n` variables of
degree two: the tensor product over `R`, in the order of the word, of the two-term complexes of
its letters. The generator `T_i` contributes `F_i = (R → B_i{-1})`, with `R` in homological
degree `-1`, `B_i{-1}` in homological degree zero, and the differential that sends `1` to
`x_i ⊗ 1 - 1 ⊗ x_(i+1)`, the same element as `1 ⊗ x_i - x_(i+1) ⊗ 1`. The inverse of `T_i`
contributes `F_i⁻¹ = (B_i{1} → R)`, with `B_i{1}` in homological degree zero, `R` in homological
degree one, and the multiplication as differential. The empty word gives `R` in homological
degree zero. Here `B_i` is `R ⊗ R` over the polynomials symmetric in `x_i` and `x_(i+1)`, with
`1 ⊗ 1` in degree `-1`, and `{m}` raises all degrees by `m`; so `1 ⊗ 1` has degree `-2` in
`B_i{-1}` and degree `0` in `B_i{1}`, and both differentials preserve the degree.

See more: elias-khovanov-diagrammatics-soergel p.12
See more: elias-williamson-hodge-soergel p.32
See more: elias-khovanov-diagrammatics-soergel p.12
See more: elias-williamson-hodge-soergel p.32
Convention: a braid word on `n` strands (the source writes `n + 1`) is a list of pairs `(i, e)`, strands counted from zero, with `(i, true)` the generator `T_i` of the strands `i`, `i + 1` and `(i, false)` its inverse; gradings as in Elias and Khovanov, `B_i = R ⊗ R{-1}` with `{m}` raising degrees by `m`; any commutative ring of coefficients; the complex itself is given, which represents the object of the homotopy category. -/
noncomputable def rouquierEK (w : List (Fin (n - 1) × Bool)) : BimoduleComplex k n :=
  w.foldr (fun x M =>
    BimoduleComplex.tensor (if x.2 then generatorEK k n x.1 else inverseEK k n x.1) M)
    (regular k n)

end Soergel
