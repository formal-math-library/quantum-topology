import Canon.Topology.Knot.Khovanov.Invariance
import Mathlib.LinearAlgebra.Pi

noncomputable section

open CategoryTheory Limits Khovanov

namespace Khovanov.InvarianceWidening.TangencyAlpha

/-- The module `ℤ^ℕ` of integer sequences.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
abbrev Seq : Type := ℕ → ℤ

/-- The shift `h ↦ (h 1, h 2, …)`, onto with kernel the sequences supported at `0`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
def shiftL : Seq →ₗ[ℤ] Seq := LinearMap.funLeft ℤ ℤ Nat.succ

/-- The coordinates of `sect k`: `k · h 0` at `0`, `h n` at `n + 1`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
def sectCoord (k : ℤ) : ℕ → (Seq →ₗ[ℤ] ℤ)
  | 0 => k • LinearMap.proj 0
  | n + 1 => LinearMap.proj n

/-- The section `h ↦ (k · h 0, h 0, h 1, …)` of the shift.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
def sect (k : ℤ) : Seq →ₗ[ℤ] Seq := LinearMap.pi (sectCoord k)

/-- `shift ∘ sect k = id`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
theorem sect_shift (k : ℤ) :
    ModuleCat.ofHom (sect k) ≫ ModuleCat.ofHom shiftL = 𝟙 (ModuleCat.of ℤ Seq) :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)

/-- The skew square on `{0, 1}` with every vertex `ℤ^ℕ`: the edge `{0} → {0, 1}` (along `1`) is
the shift, the edge `{1} → {0, 1}` (along `0`) the identity, the edges out of `∅` zero.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (103)-(104), pdf p. 27.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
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
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
theorem card_singleton_zero_of_univ {p q : ℤ} (hpq : p + -1 = q)
    (L : {L : Finset (Fin 2) // (L.card : ℤ) = p}) (h : L.1 = Finset.univ) :
    (({0} : Finset (Fin 2)).card : ℤ) = q := by
  have := L.2; rw [h] at this; simp at this; simp; omega

/-- The components of `β = betaAt k`: `sect k : V({0, 1}) → V({0})` on the vertex `{0, 1}`, zero
on the other vertices.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
def betaV (k : ℤ) (p q : ℤ) (hpq : p + -1 = q) :
    shiftSquare.complexX p ⟶ shiftSquare.complexX q :=
  biproduct.desc fun L => if h : L.1 = Finset.univ then
    ModuleCat.ofHom (sect k) ≫
      biproduct.ι (fun L' : {L' : Finset (Fin 2) // (L'.card : ℤ) = q} => shiftSquare.obj L'.1)
        ⟨{0}, card_singleton_zero_of_univ hpq L h⟩ else 0

/-- `betaV` on the summand of a vertex.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
theorem ι_betaV (k : ℤ) (p q : ℤ) (hpq : p + -1 = q) (L) :
    biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = p} => shiftSquare.obj L.1) L ≫
      betaV k p q hpq = if h : L.1 = Finset.univ then
    ModuleCat.ofHom (sect k) ≫
      biproduct.ι (fun L' : {L' : Finset (Fin 2) // (L'.card : ℤ) = q} => shiftSquare.obj L'.1)
        ⟨{0}, card_singleton_zero_of_univ hpq L h⟩ else 0 :=
  biproduct.ι_desc _ _

/-- `|{0, 1}| = 1 + 1`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
theorem card_univ_two : ((Finset.univ : Finset (Fin 2)).card : ℤ) = 1 + 1 := by simp

/-- `betaV` lands in the summand `10`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (106), pdf p. 28.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
theorem betaV_mem (k p q : ℤ) (hpq : p + -1 = q) (x : shiftSquare.complexX p) :
    (betaV k p q hpq).hom x ∈ shiftSquare.faceSummand 0 1 true false q := by
  have hx := congrArg (fun g => g.hom x) (biproduct.total
    (f := fun L : {L : Finset (Fin 2) // (L.card : ℤ) = p} => shiftSquare.obj L.1))
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] at hx
  rw [← hx, map_sum]
  refine sum_mem fun L _ => ?_
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ι_betaV]
  split_ifs with h
  · rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    exact Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem (by simp) (LinearMap.mem_range_self _ _))
  · rw [ModuleCat.hom_zero, LinearMap.zero_apply]
    exact zero_mem _

/-- A vertex `L` with `0 ∉ L` and `insert 0 L = {0, 1}` is `{1}`.

See more: Khovanov, A categorification of the Jones polynomial, §5.3, eq. (105), pdf p. 28.
Catalogue: qt-con-the-map-between-the-01-and-10-summands. -/
theorem eq_one_of_insert_zero : ∀ L L' : Finset (Fin 2), 0 ∉ L → insert 0 L = L' →
    L' = Finset.univ → L = {1} := by
  decide

end Khovanov.InvarianceWidening.TangencyAlpha
