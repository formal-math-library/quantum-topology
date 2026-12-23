import Canon.Lemmas.Links3.Soergel.CrossingMaps

/-!
# The skein relation for Rouquier complexes

The mapping cone of the crossing change `F(σ_i) → F(σ_i⁻¹)` contains the bimodule `B_i` twice,
joined by the identity. Cancelling the two copies leaves the Koszul complex of `x_i - x_(i+1)`.

* `Published3.Soergel.crossingRetract k n i`: the homotopy equivalence between the two.
-/

noncomputable section

open Soergel Soergel.BimoduleComplex LinearMap

namespace Published3.Soergel

variable (k : Type) [CommRing k] (n : ℕ)

/-- The homotopy equivalence between the mapping cone of the crossing change and the Koszul complex
of `x_i - x_(i+1)` that arises by cancelling the two copies of `B_i` in the cone. The map to the
Koszul complex is the identity on `R(-1)` and `R(1)`, the multiplication on the `B_i` of the
negative crossing and zero on that of the positive one; the map back is the identity on `R(1)`, and
on `R(-1)` it is the identity minus the map to the `B_i` of the positive crossing. The homotopy on
the cone is minus the identity from the `B_i` of the negative crossing to that of the positive one.

See more: gorsky-hogancamp-hilbert-schemes-y p.40
See more: gorsky-hogancamp-hilbert-schemes-y p.68
Convention: the source's equivalence of y-ified complexes at y = 0. -/
def crossingRetract (i : Fin (n - 1)) : HtpyData (crossingCone k n i) (koszulDifference k n i) :=
  let R := (regular k n).carrier
  let B := (soergel k n i).carrier
  { f := (fst k R B ∘ₗ snd k (B × R) (R × B)).prod
      ((snd k B R).coprod (mulMap k n i ∘ₗ snd k R B))
    g := ((-unitMap k n i ∘ₗ fst k R R).prod (snd k R R)).prod (inl k R B ∘ₗ fst k R R)
    h := inl k (B × R) (R × B) ∘ₗ inl k B R ∘ₗ (-(snd k R B ∘ₗ snd k (B × R) (R × B)))
    h' := 0
    hf := (crossingMaps k n i).isBimodHom_projection
    hg := (crossingMaps k n i).isBimodHom_inclusion
    hh := (crossingMaps k n i).isBimodHom_homotopy
    hh' := (crossingMaps k n i).retract.hh'
    f_d := (crossingMaps k n i).retract.f_d
    g_d := (crossingMaps k n i).retract.g_d
    gf := (crossingMaps k n i).retract.gf
    fg := (crossingMaps k n i).retract.fg }

end Published3.Soergel
