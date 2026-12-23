import Canon.Topology.Knot.Khovanov.Invariance
import Mathlib.LinearAlgebra.Pi

noncomputable section

open CategoryTheory Limits Khovanov

namespace Khovanov.InvarianceWidening.TangencyBeta

/-- The module `ℤ^ℕ` of integer sequences.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-11-and-10-summands. -/
abbrev Seq : Type := ℕ → ℤ

/-- The shift `h ↦ (h 1, h 2, …)`, onto with kernel the sequences supported at `0`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-11-and-10-summands. -/
def shiftL : Seq →ₗ[ℤ] Seq := LinearMap.funLeft ℤ ℤ Nat.succ

/-- The coordinates of `sect k`: `k · h 0` at `0`, `h n` at `n + 1`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-11-and-10-summands. -/
def sectCoord (k : ℤ) : ℕ → (Seq →ₗ[ℤ] ℤ)
  | 0 => k • LinearMap.proj 0
  | n + 1 => LinearMap.proj n

/-- The section `h ↦ (k · h 0, h 0, h 1, …)` of the shift.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-11-and-10-summands. -/
def sect (k : ℤ) : Seq →ₗ[ℤ] Seq := LinearMap.pi (sectCoord k)

/-- `shift ∘ sect k = id`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-11-and-10-summands. -/
theorem sect_shift (k : ℤ) :
    ModuleCat.ofHom (sect k) ≫ ModuleCat.ofHom shiftL = 𝟙 (ModuleCat.of ℤ Seq) :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)

/-- The skew square on `{0, 1}` with every vertex `ℤ^ℕ`: the edge `{0} → {0, 1}` (along `1`) is
the shift, the edge `{1} → {0, 1}` (along `0`) the identity, the edges out of `∅` zero.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, unnumbered, eq. (103)-(104).
Catalogue: qt-con-the-map-between-the-11-and-10-summands. -/
abbrev shiftSquare : SkewCube (Fin 2) (ModuleCat.{0} ℤ) where
  obj _ := ModuleCat.of ℤ Seq
  map L c _ := if c = 1 ∧ 0 ∈ L then ModuleCat.ofHom shiftL else
    if c = 0 ∧ 1 ∈ L then 𝟙 _ else 0
  anticomm L a b ha hb hab hba := by
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ : L = ∅ ∧ (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) := by
      clear hba; revert ha hb hab; revert L a b; decide
    all_goals simp

/-- `|{0}| = q` when `|L| = p = q + 1` and `L = {0, 1}`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-11-and-10-summands. -/
theorem card_singleton_zero_of_univ {p q : ℤ} (hpq : p + -1 = q)
    (L : {L : Finset (Fin 2) // (L.card : ℤ) = p}) (h : L.1 = Finset.univ) :
    (({0} : Finset (Fin 2)).card : ℤ) = q := by
  have := L.2; rw [h] at this; simp at this; simp; omega

/-- The components of `β = betaAt k`: `sect k : V({0, 1}) → V({0})` on the vertex `{0, 1}`, zero
on the other vertices.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-11-and-10-summands. -/
def betaV (k : ℤ) (p q : ℤ) (hpq : p + -1 = q) :
    shiftSquare.complexX p ⟶ shiftSquare.complexX q :=
  biproduct.desc fun L => if h : L.1 = Finset.univ then
    ModuleCat.ofHom (sect k) ≫
      biproduct.ι (fun L' : {L' : Finset (Fin 2) // (L'.card : ℤ) = q} => shiftSquare.obj L'.1)
        ⟨{0}, card_singleton_zero_of_univ hpq L h⟩ else 0

/-- `betaV` on the summand of a vertex.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-11-and-10-summands. -/
theorem ι_betaV (k : ℤ) (p q : ℤ) (hpq : p + -1 = q) (L) :
    biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = p} => shiftSquare.obj L.1) L ≫
      betaV k p q hpq = if h : L.1 = Finset.univ then
    ModuleCat.ofHom (sect k) ≫
      biproduct.ι (fun L' : {L' : Finset (Fin 2) // (L'.card : ℤ) = q} => shiftSquare.obj L'.1)
        ⟨{0}, card_singleton_zero_of_univ hpq L h⟩ else 0 :=
  biproduct.ι_desc _ _

/-- `|{0, 1}| = 1 + 1`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-11-and-10-summands. -/
theorem card_univ_two : ((Finset.univ : Finset (Fin 2)).card : ℤ) = 1 + 1 := by simp

end Khovanov.InvarianceWidening.TangencyBeta
