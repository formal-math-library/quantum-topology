import Canon.RepresentationTheory.Categorification.Rouquier.NilHeckePolynomial
import Canon.RepresentationTheory.Categorification.TwoKacMoody.TwoCategory.Basic
import Canon.RepresentationTheory.Categorification.TwoKacMoody.DegenerateAffineHecke
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Simple

noncomputable section
universe u v
open CategoryTheory FreeAlgebra QuiverHecke

/-- `A-free`: the free `A`-modules of finite rank, as a property of objects of `A-Mod`.
See more: Rouquier, *2-Kac–Moody algebras*, §2.1, unnumbered.
Catalogue: qt-not-module-category-notation. -/
def ModuleCat.isFreeFG (A : Type u) [Ring A] : ObjectProperty (ModuleCat.{v} A) :=
  fun M => Module.Free A M ∧ Module.Finite A M

/-- `A-free`, the full subcategory of `A-Mod` on the free modules of finite rank.
See more: Rouquier, *2-Kac–Moody algebras*, §2.1, unnumbered.
Catalogue: qt-not-module-category-notation. -/
abbrev FreeFGModuleCat (A : Type u) [Ring A] : Type _ :=
  (ModuleCat.isFreeFG.{u, v} A).FullSubcategory

namespace AffineHecke

/-- Generators `X_a`, `X_a⁻¹`, `T_i` of `H_n`. See more: Rouquier, *2-Kac–Moody algebras*, p. 31,
prose. Catalogue: qt-def-affine-hecke-algebra. -/
inductive Gen (n : ℕ)
  | /-- `X_a`. -/ x (a : Fin n) | /-- `X_a⁻¹`. -/ xInv (a : Fin n)
  | /-- `T_i`. -/ t (i : Fin (n - 1))

variable {k : Type*} [CommRing k] (q : k) {n : ℕ}

/-- The relations of `H_n` (Rouquier §3.1.3–3.1.4): `X_a X_a⁻¹ = X_a⁻¹ X_a = 1`, commuting `X`'s,
`(T_i - q)(T_i + 1) = 0`, braid relations, `T_i X_a = X_a T_i` (`a ≠ i, i+1`) and
`T_i X_{i+1} - X_i T_i = (q - 1) X_{i+1}`. See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose.
Catalogue: qt-def-affine-hecke-algebra. -/
inductive Rel : FreeAlgebra k (Gen n) → FreeAlgebra k (Gen n) → Prop
  | /-- `X_a X_a⁻¹ = 1`. -/ inv_l (a : Fin n) : Rel (ι k (.x a) * ι k (.xInv a)) 1
  | /-- `X_a⁻¹ X_a = 1`. -/ inv_r (a : Fin n) : Rel (ι k (.xInv a) * ι k (.x a)) 1
  | /-- `X`'s commute. -/ comm (a b : Fin n) :
      Rel (ι k (.x a) * ι k (.x b)) (ι k (.x b) * ι k (.x a))
  | /-- `(T_i - q)(T_i + 1) = 0`. -/ quad (i : Fin (n - 1)) :
      Rel ((ι k (.t i) - algebraMap k _ q) * (ι k (.t i) + 1)) 0
  | /-- Distant `T`'s commute. -/ far (i j : Fin (n - 1)) (h : i.1 + 1 < j.1) :
      Rel (ι k (.t i) * ι k (.t j)) (ι k (.t j) * ι k (.t i))
  | /-- `T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}`. -/ braid (i j : Fin (n - 1)) (h : j.1 = i.1 + 1) :
      Rel (ι k (.t i) * ι k (.t j) * ι k (.t i)) (ι k (.t j) * ι k (.t i) * ι k (.t j))
  | /-- `T_i X_a = X_a T_i`, `a ≠ i, i + 1`. -/ commX (i : Fin (n - 1)) (a : Fin n)
      (h₁ : a ≠ lft i) (h₂ : a ≠ rgt i) : Rel (ι k (.t i) * ι k (.x a)) (ι k (.x a) * ι k (.t i))
  | /-- `T_i X_{i+1} - X_i T_i = (q - 1) X_{i+1}`. -/ mixed (i : Fin (n - 1)) :
      Rel (ι k (.t i) * ι k (.x (rgt i)) - ι k (.x (lft i)) * ι k (.t i))
        (algebraMap k _ (q - 1) * ι k (.x (rgt i)))

end AffineHecke
/-- The affine Hecke algebra `H_n` of `GL_n` over `k` with parameter `q` (`H_0 = k`,
`H_1 = k[X^{±1}]`). See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose.
Catalogue: qt-def-affine-hecke-algebra. -/
abbrev AffineHecke (k : Type*) [CommRing k] (q : k) (n : ℕ) : Type _ :=
  RingQuot (AffineHecke.Rel (k := k) q (n := n))

namespace AffineHecke

variable (k : Type*) [CommRing k] (q : k) {n : ℕ}

/-- The unit `X_a ∈ H_n`, with inverse `X_a⁻¹`. See more: Rouquier, *2-Kac–Moody algebras*, p. 31,
prose. Catalogue: qt-def-affine-hecke-algebra. -/
def X (a : Fin n) : (AffineHecke k q n)ˣ where
  val := RingQuot.mkAlgHom k (Rel q) (ι k (.x a))
  inv := RingQuot.mkAlgHom k (Rel q) (ι k (.xInv a))
  val_inv := by rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.inv_l a), map_one]
  inv_val := by rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.inv_r a), map_one]

/-- `T_i ∈ H_n`. See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose.
Catalogue: qt-def-affine-hecke-algebra. -/
def T (i : Fin (n - 1)) : AffineHecke k q n := RingQuot.mkAlgHom k (Rel q) (ι k (.t i))

variable (n) in
/-- `k[X_1^{±1}, …, X_n^{±1}] ⊆ H_n`. See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose.
Catalogue: qt-def-support-at-a-point-submodule-ma. -/
abbrev laurent : Subalgebra k (AffineHecke k q n) := Algebra.adjoin k
  (Set.range (fun a : Fin n => (X k q a).1) ∪ Set.range fun a : Fin n => (X k q a)⁻¹.1)

variable {k} (M : Type*) [AddCommGroup M] [Module (AffineHecke k q n) M]

/-- `M_a`: the `k[X^{±1}]`-submodule of `m` supported at `a ∈ (kˣ)^n` (each `X_j - a_j` nilpotent
on `m`). See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose.
Catalogue: qt-def-support-at-a-point-submodule-ma. -/
def weightSpace (a : Fin n → kˣ) : Submodule (laurent k q n) M where
  carrier := {m | ∀ j, ∃ N : ℕ, ((X k q j : AffineHecke k q n) - algebraMap k _ (a j)) ^ N • m = 0}
  zero_mem' j := ⟨0, smul_zero _⟩
  add_mem' {m m'} hm hm' j := by
    obtain ⟨N, hN⟩ := hm j; obtain ⟨N', hN'⟩ := hm' j
    exact ⟨N' + N, by rw [smul_add, pow_add, mul_smul, hN, smul_zero, zero_add, ← pow_add, add_comm,
      pow_add, mul_smul, hN', smul_zero]⟩
  smul_mem' c m hm j := by
    obtain ⟨N, hN⟩ := hm j
    have hX (b : Fin n) : Commute (X k q j : AffineHecke k q n) (X k q b) := by
      have h := RingQuot.mkAlgHom_rel k (Rel.comm (q := q) j b)
      rw [map_mul, map_mul] at h
      exact h
    have hc : Commute ((X k q j : AffineHecke k q n) - algebraMap k _ (a j)) c :=
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute c.2 fun y hy => by
        rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · exact (hX b).sub_left (Algebra.commutes _ _)
        · exact (hX b).units_inv_right.sub_left (Algebra.commutes _ _)
    exact ⟨N, by rw [Subalgebra.smul_def, ← mul_smul, (hc.pow_left N).eq, mul_smul, hN, smul_zero]⟩

variable (n) in
/-- `M ∈ C_Γ` (`Γ = I_q`): `M = ⊕_{a ∈ Γ^n} M_a` (the `M_a` are independent and span `M`).
See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose. Catalogue: qt-def-the-category-c. -/
def IsSupportedOn (I : Set kˣ) : Prop :=
  iSupIndep (fun a : Fin n → I => weightSpace q M fun j => (a j : kˣ)) ∧
    ⨆ a : Fin n → I, weightSpace q M (fun j => (a j : kˣ)) = ⊤

variable (k n) in
/-- `C_Γ`, `Γ = I_q` (full subcategory of `kH_n`-modules). See more: Rouquier, *2-Kac–Moody
algebras*, p. 31, prose. Catalogue: qt-def-the-category-c. -/
abbrev SupportedMod (I : Set kˣ) : Type _ :=
  ObjectProperty.FullSubcategory fun M : ModuleCat.{v} (AffineHecke k q n) => IsSupportedOn q n M I

end AffineHecke

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ} {D : C.RootDatum X Y}

/-- `c⁺_{i,λ} = (i·i)/2 · (1 + ⟨i,λ⟩)`. See more: Khovanov–Lauda, *A diagrammatic approach to
categorification of quantum groups III*, eq. (2.19)-(2.20). Catalogue: qt-not-c-i. -/
def Matrix.RootDatum.SymmetrizedForm.cPlus (S : D.SymmetrizedForm) (i : I) (μ : X) : ℚ :=
  S.form (D.simpleRoot i) (D.simpleRoot i) / 2 * (1 + D.pairing (D.simpleCoroot i) μ)

/-- `c⁻_{i,λ} = (i·i)/2 · (1 - ⟨i,λ⟩)`. See more: Khovanov–Lauda, *A diagrammatic approach to
categorification of quantum groups III*, eq. (2.19)-(2.20). Catalogue: qt-not-c-i. -/
def Matrix.RootDatum.SymmetrizedForm.cMinus (S : D.SymmetrizedForm) (i : I) (μ : X) : ℚ :=
  S.form (D.simpleRoot i) (D.simpleRoot i) / 2 * (1 - D.pairing (D.simpleCoroot i) μ)

variable {S : D.SymmetrizedForm} {k : Type*} [CommRing k]

/-- The upward crossing `ψ : E_j E_i → E_i E_j`: `t_ij⁻¹` times the conjugate, along
`E_i ⊣ F_i`, `E_j ⊣ F_j`, of the downward crossing `τ : F_j F_i → F_i F_j` (the crossing drawn left
of the cups). See more: Webster, *Knot invariants and higher representation theory*, p. 23-24,
unnumbered (prose, start of Section 3.4).
Catalogue: qt-con-the-natural-transformation-psi-e-j-e-i-to-e-i-e-j-for-the-up. -/
def KLR.upwardCrossing {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    (P : KLR.QParameters S k) (i j : I) {Ei Ej Fi Fj : 𝒞 ⥤ 𝒞} (hi : Ei ⊣ Fi) (hj : Ej ⊣ Fj)
    (τ : Fi ⋙ Fj ⟶ Fj ⋙ Fi) : Ei ⋙ Ej ⟶ Ej ⋙ Ei :=
  Ring.inverse (P.t i j) • (conjugateEquiv (hj.comp hi) (hi.comp hj)).symm τ

namespace Stendhal

/-- `i^(j) = (-i_1, …, -i_j, c, -i_{j+1}, …, -i_n)`: the entries of `i` taken as downward
strands, with an upward `c`-labelled strand inserted after the first `j` of them.
See more: Webster, *Knot invariants and higher representation theory*, p. 44-45, prose.
Catalogue: qt-not-shifted-stendhal-triples-i-j-j-and-i-j-j. -/
def insertUpward (i : List I) (j : ℕ) (c : I) : List (I × ℤˣ) :=
  (i.take j).map (·, -1) ++ (c, 1) :: (i.drop j).map (·, -1)

/-- `κ^(j)(m) = κ(m) + δ_{κ(m) ≥ j}`. See more: Webster, *Knot invariants and higher representation
theory*, p. 44-45, prose. Catalogue: qt-not-shifted-stendhal-triples-i-j-j-and-i-j-j. -/
def kappaInsert {ℓ : ℕ} (κ : Fin ℓ → ℕ) (j : ℕ) (m : Fin ℓ) : ℕ :=
  if j ≤ κ m then κ m + 1 else κ m

/-- `i_(j) = (-i_1, …, -i_j, -i_{j+2}, …, -i_n)` (the `(j+1)`-st strand deleted; no-op if `j ≥ n`).
See more: Webster, *Knot invariants and higher representation theory*, p. 44-45, prose.
Catalogue: qt-not-shifted-stendhal-triples-i-j-j-and-i-j-j. -/
def deleteStrand (i : List I) (j : ℕ) : List (I × ℤˣ) := (i.eraseIdx j).map (·, -1)

/-- `κ_(j)(m) = κ(m) - δ_{κ(m) ≥ j+1}`. See more: Webster, *Knot invariants and higher representation
theory*, p. 44-45, prose. Catalogue: qt-not-shifted-stendhal-triples-i-j-j-and-i-j-j. -/
def kappaDelete {ℓ : ℕ} (κ : Fin ℓ → ℕ) (j : ℕ) (m : Fin ℓ) : ℕ :=
  if j + 1 ≤ κ m then κ m - 1 else κ m

/-- `μ^(j) = Σ_{κ(m)<j} λ_m - Σ_{k ≤ j} α_{i_k}`, the weight right of the `j`-th black strand.
See more: Webster, *Knot invariants and higher representation theory*, p. 44-45, prose.
Catalogue: qt-not-shifted-stendhal-triples-i-j-j-and-i-j-j. -/
def shiftedWeight (D : C.RootDatum X Y) (lams : List X) (κ : Fin lams.length → ℕ) (i : List I)
    (j : ℕ) : X :=
  (∑ m : Fin lams.length with κ m < j, lams.get m) - ((i.take j).map D.simpleRoot).sum

end Stendhal
