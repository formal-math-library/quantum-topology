import Canon.Lemmas.Links3.Soergel.BottSamelsonKoszul

/-!
# The Hochschild cohomology of the bimodule `B_i`

In the Koszul complex that computes the Hochschild cohomology of `B_i` one of the differentials is
not zero: the product with `x_i ⊗ 1 - 1 ⊗ x_i`. Its kernel is the image of the map `R → B_i` with
`1 ↦ x_i ⊗ 1 - 1 ⊗ x_(i+1)`, and the quotient of `B_i` by its image is `R`, with the class of
`1 ⊗ 1` as generator. So the Hochschild cohomology of `B_i` is a sum of copies of the polynomial
ring `R`, one for every set of variables.

## Main definitions

* `Published3.Soergel.bottSamelsonCohomology k n i a j`: the isomorphism between the families of
  polynomials indexed by the sets of `j` variables and the part of internal degree `a` of the `j`-th
  Hochschild cohomology of `B_i`.
-/

open TensorProduct

namespace Published3.Soergel

open _root_.Soergel _root_.Soergel.BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The families of polynomials that describe the part of internal degree `a` of the `j`-th
Hochschild cohomology of `B_i`: a polynomial `f_S` for every set `S` of `j` variables, of degree
`a + 2 j + 1` if `x_i` lies in `S` and of degree `a + 2 j - 1` if it does not. -/
abbrev BottSamelsonFamily (a j : ℤ) : Type :=
  (S : {S : Finset (Fin n) // (S.card : ℤ) = j}) →
    polyPiece k n (if lo n i ∈ S.1 then a + 2 * j + 1 else a + 2 * j - 1)

variable {k n i}

/-- The member of a family at a set of variables; it is zero if the set does not have `j`
elements. -/
noncomputable def BottSamelsonFamily.value {a j : ℤ} (f : BottSamelsonFamily k n i a j)
    (S : Finset (Fin n)) : MvPolynomial (Fin n) k :=
  if h : (S.card : ℤ) = j then f ⟨S, h⟩ else 0

theorem BottSamelsonFamily.value_add {a j : ℤ} (f g : BottSamelsonFamily k n i a j)
    (S : Finset (Fin n)) : (f + g).value S = f.value S + g.value S := by
  by_cases h : (S.card : ℤ) = j <;> simp [value, h]

theorem BottSamelsonFamily.value_smul {a j : ℤ} (c : k) (f : BottSamelsonFamily k n i a j)
    (S : Finset (Fin n)) : (c • f).value S = c • f.value S := by
  by_cases h : (S.card : ℤ) = j <;> simp [value, h]

variable (k n i)

/-- The Koszul cochain of a family `(f_S)`. Its value at a set `S` that contains `x_i` is `f_S ⊗ 1`.
At a set `S` that does not contain `x_i` it is the image of `f_S` under the map of bimodules
`R → B_i` with `1 ↦ x_i ⊗ 1 - 1 ⊗ x_(i+1)`; if `S` contains `x_(i+1)`, then `f_T ⊗ 1` is subtracted
from it, where `T` is `S` with `x_i` in the place of `x_(i+1)`. -/
noncomputable def bottSamelsonCochain {a j : ℤ} (f : BottSamelsonFamily k n i a j)
    (S : Finset (Fin n)) : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  if lo n i ∈ S then f.value S ⊗ₜ 1
  else unitMap k n i (f.value S) -
    if hi n i ∈ S then f.value (insert (lo n i) (S.erase (hi n i))) ⊗ₜ 1 else 0

variable {k n i}

theorem BottSamelsonFamily.value_mem {a j : ℤ} (f : BottSamelsonFamily k n i a j)
    (S : Finset (Fin n)) :
    f.value S ∈ polyPiece k n (if lo n i ∈ S then a + 2 * j + 1 else a + 2 * j - 1) := by
  by_cases h : (S.card : ℤ) = j
  · rw [value, dif_pos h]
    exact (f ⟨S, h⟩).2
  · rw [value, dif_neg h]
    exact zero_mem _

theorem BottSamelsonFamily.value_eq_zero {a j : ℤ} (f : BottSamelsonFamily k n i a j)
    {S : Finset (Fin n)} (h : (S.card : ℤ) ≠ j) : f.value S = 0 :=
  dif_neg h

theorem bottSamelsonCochain_of_mem {a j : ℤ} (f : BottSamelsonFamily k n i a j)
    {S : Finset (Fin n)} (h : lo n i ∈ S) : bottSamelsonCochain k n i f S = f.value S ⊗ₜ 1 :=
  if_pos h

theorem foldedValue_bottSamelsonCochain {a j : ℤ} (f : BottSamelsonFamily k n i a j)
    {S : Finset (Fin n)} (h : lo n i ∉ S) :
    foldedValue k n i (bottSamelsonCochain k n i f) S = unitMap k n i (f.value S) := by
  have h1 : bottSamelsonCochain k n i f S = unitMap k n i (f.value S) -
      if hi n i ∈ S then f.value (insert (lo n i) (S.erase (hi n i))) ⊗ₜ 1 else 0 := if_neg h
  rw [foldedValue, h1]
  by_cases hh : hi n i ∈ S
  · rw [if_pos hh, if_pos hh, bottSamelsonCochain_of_mem f ((lo_mem_swapSet n i S).mpr hh),
      swapSet_eq_insert n i S h hh, sub_add_cancel]
  · rw [if_neg hh, if_neg hh, sub_zero, add_zero]

theorem tmul_one_mem_soergelPiece {a : ℤ} {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n a) :
    f ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) ∈ soergelPiece k n i a :=
  Submodule.subset_span ⟨a, f, 1, hf, by rw [sub_self]; exact one_mem_polyPiece k n, rfl⟩

theorem bottSamelsonCochain_mem_piece {a j : ℤ} (f : BottSamelsonFamily k n i a j)
    (S : Finset (Fin n)) : bottSamelsonCochain k n i f S ∈ soergelPiece k n i (a + 2 * j + 1) := by
  by_cases h : lo n i ∈ S
  · rw [bottSamelsonCochain_of_mem f h]
    have h1 := f.value_mem S
    rw [if_pos h] at h1
    exact tmul_one_mem_soergelPiece h1
  · have h1 := f.value_mem S
    rw [if_neg h] at h1
    rw [bottSamelsonCochain, if_neg h]
    refine sub_mem ?_ ?_
    · have h2 : unitMap k n i (f.value S) ∈ soergelPiece k n i (a + 2 * j - 1 + 1 + 1) :=
        unitMap_mem k n i (a + 2 * j - 1) 0 _ h1
      rwa [sub_add_cancel] at h2
    · split_ifs with hh
      · have h2 := f.value_mem (insert (lo n i) (S.erase (hi n i)))
        rw [if_pos (Finset.mem_insert_self _ _)] at h2
        exact tmul_one_mem_soergelPiece h2
      · exact zero_mem _

theorem bottSamelsonCochain_eq_zero {a j : ℤ} (f : BottSamelsonFamily k n i a j)
    {S : Finset (Fin n)} (h : (S.card : ℤ) ≠ j) : bottSamelsonCochain k n i f S = 0 := by
  by_cases hl : lo n i ∈ S
  · rw [bottSamelsonCochain_of_mem f hl, f.value_eq_zero h, zero_tmul]
  · rw [bottSamelsonCochain, if_neg hl, f.value_eq_zero h, map_zero, zero_sub, neg_eq_zero]
    split_ifs with hh
    · rw [← swapSet_eq_insert n i S hl hh, f.value_eq_zero (by rwa [card_swapSet]), zero_tmul]
    · rfl

variable (k n i) in
/-- The cochain of a family, as a linear map. -/
noncomputable def bottSamelsonCochainHom (a j : ℤ) :
    BottSamelsonFamily k n i a j →ₗ[k] Finset (Fin n) → (soergel k n i).carrier where
  toFun := bottSamelsonCochain k n i
  map_add' f g := by
    funext S
    change bottSamelsonCochain k n i (f + g) S =
      bottSamelsonCochain k n i f S + bottSamelsonCochain k n i g S
    by_cases h : lo n i ∈ S <;> by_cases h' : hi n i ∈ S <;>
      simp only [bottSamelsonCochain, h, h', if_true, if_false, BottSamelsonFamily.value_add,
        add_tmul, map_add] <;> abel
  map_smul' c f := by
    funext S
    change bottSamelsonCochain k n i (c • f) S = c • bottSamelsonCochain k n i f S
    by_cases h : lo n i ∈ S <;> by_cases h' : hi n i ∈ S <;>
      simp [bottSamelsonCochain, h, h', BottSamelsonFamily.value_smul, ← smul_tmul', smul_sub]

theorem bottSamelsonCochainHom_mem_hochschildCocycle {a j : ℤ} (f : BottSamelsonFamily k n i a j) :
    bottSamelsonCochainHom k n i a j f ∈ (soergel k n i).hochschildCocycle a j 0 := by
  refine Submodule.mem_inf.mpr
    ⟨fun S => ⟨bottSamelsonCochain_mem_piece f S, bottSamelsonCochain_eq_zero f⟩, ?_⟩
  refine LinearMap.mem_ker.mpr (eq_zero_of_foldedValue_eq_zero k n i (fun S h => ?_)
    fun S h => foldedValue_koszulD_soergel k n i _ S h)
  refine (koszulD_soergel_of_mem k n i (bottSamelsonCochain k n i f) S h).trans ?_
  rw [foldedValue_bottSamelsonCochain f (Finset.notMem_erase _ S), differenceElement_mul_unitMap,
    smul_zero]

variable (k n i) in
/-- The class in Hochschild cohomology of the cochain of a family. -/
noncomputable def bottSamelsonClass (a j : ℤ) :
    BottSamelsonFamily k n i a j →ₗ[k] (soergel k n i).hochschildCohomology a j 0 :=
  Submodule.mkQ _ ∘ₗ
    (bottSamelsonCochainHom k n i a j).codRestrict _ bottSamelsonCochainHom_mem_hochschildCocycle

theorem bottSamelsonClass_injective (a j : ℤ) :
    Function.Injective (bottSamelsonClass k n i a j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  obtain ⟨ψ, -, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hf
  have hψ' : ∀ S, (soergel k n i).koszulD ψ S = bottSamelsonCochain k n i f S := congrFun hψ
  have h0 : ∀ S, f.value S = 0 := by
    intro S
    by_cases h : lo n i ∈ S
    · have h1 := (koszulD_soergel_of_mem k n i ψ S h).symm.trans (hψ' S)
      rw [bottSamelsonCochain_of_mem f h] at h1
      have h2 := congrArg (mulMap k n i) h1
      rwa [map_zsmul, mulMap_differenceElement_mul, smul_zero, mulMap_tmul, mul_one, eq_comm] at h2
    · refine unitMap_injective k n i ?_
      rw [map_zero, ← foldedValue_bottSamelsonCochain f h,
        ← foldedValue_koszulD_soergel k n i ψ S h]
      exact congrArg (fun φ => foldedValue k n i φ S) hψ.symm
  funext S
  have h1 := h0 S.1
  rw [BottSamelsonFamily.value, dif_pos S.2] at h1
  exact Subtype.ext h1

/-- Every cocycle of `B_i` is the cochain of a family up to a coboundary. -/
theorem exists_family {a j : ℤ}
    (φ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (h1 : ∀ S, φ S ∈ soergelPiece k n i (a + 2 * j + 1)) (h1' : ∀ S, (S.card : ℤ) ≠ j → φ S = 0)
    (h2 : ∀ S, (soergel k n i).koszulD φ S = 0) :
    ∃ f : BottSamelsonFamily k n i a j, ∃ ψ ∈ (soergel k n i).hochschildCochain a (j - 1) 0,
      (soergel k n i).koszulD ψ = bottSamelsonCochain k n i f - φ := by
  have h3 : ∀ S : Finset (Fin n), ∃ f ∈ polyPiece k n (if lo n i ∈ S then a + 2 * j + 1
        else a + 2 * j - 1), (lo n i ∈ S → mulMap k n i (φ S) = f) ∧
        (lo n i ∉ S → foldedValue k n i φ S = unitMap k n i f) := by
    intro S
    by_cases h : lo n i ∈ S
    · refine ⟨mulMap k n i (φ S), ?_, fun _ => rfl, fun h' => absurd h h'⟩
      rw [if_pos h]
      exact mulMap_mem k n i _ 0 _ (h1 S)
    · have h4 : differenceElement k n i (lo n i) * foldedValue k n i φ S = 0 := by
        have h5 : koszulSign (insert (lo n i) S) (lo n i) • (differenceElement k n i (lo n i) *
            foldedValue k n i φ ((insert (lo n i) S).erase (lo n i))) = 0 :=
          (koszulD_soergel_of_mem k n i φ _ (Finset.mem_insert_self _ _)).symm.trans (h2 _)
        have h6 := congrArg (koszulSign (insert (lo n i) S) (lo n i) • ·) h5
        rwa [Finset.erase_insert h, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at h6
      have h5 : foldedValue k n i φ S ∈ soergelPiece k n i (a + 2 * j + 1) := by
        rw [foldedValue]
        split_ifs
        · exact add_mem (h1 _) (h1 _)
        · exact add_mem (h1 _) (zero_mem _)
      obtain ⟨f, hf, hf'⟩ := exists_unitMap k n i _ _ h5 h4
      refine ⟨f, ?_, fun h' => absurd h' h, fun _ => hf'.symm⟩
      rw [if_neg h]
      rwa [show a + 2 * j + 1 - 2 = a + 2 * j - 1 by ring] at hf
  choose f hf hf1 hf2 using h3
  let F : BottSamelsonFamily k n i a j := fun S => ⟨f S.1, hf S.1⟩
  have hF : ∀ S, (S.card : ℤ) = j → F.value S = f S := fun S h => dif_pos h
  refine ⟨F, exists_koszulD_eq k n i a j _
    (fun S => sub_mem (bottSamelsonCochain_mem_piece F S) (h1 S)) (fun S hS => ?_)
    (fun S h => ?_) fun S h => ?_⟩
  · rw [Pi.sub_apply, bottSamelsonCochain_eq_zero F hS, h1' S hS, sub_zero]
  · rw [Pi.sub_apply, map_sub, bottSamelsonCochain_of_mem F h, mulMap_tmul, mul_one]
    by_cases hS : (S.card : ℤ) = j
    · rw [hF S hS, hf1 S h, sub_self]
    · rw [F.value_eq_zero hS, h1' S hS, map_zero, sub_zero]
  · rw [foldedValue_sub, foldedValue_bottSamelsonCochain F h]
    by_cases hS : (S.card : ℤ) = j
    · rw [hF S hS, hf2 S h, sub_self]
    · rw [F.value_eq_zero hS, map_zero, foldedValue, h1' S hS, h1' _ (by rwa [card_swapSet])]
      simp

theorem bottSamelsonClass_surjective (a j : ℤ) :
    Function.Surjective (bottSamelsonClass k n i a j) := by
  intro x
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  have h1 := (Submodule.mem_inf.mp hφ).1
  obtain ⟨f, ψ, hψ, h⟩ := exists_family φ (fun S => (h1 S).1) (fun S => (h1 S).2)
    (congrFun (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2))
  exact ⟨f, (Submodule.Quotient.eq _).mpr ⟨ψ, hψ, h⟩⟩

variable (k n i)

/-- **The Hochschild cohomology of the bimodule `B_i`.** It is a sum of copies of the polynomial
ring in `n` variables, one for every set `S` of variables, placed in Hochschild degree `|S|`. So the
part of internal degree `a` of the `j`-th Hochschild cohomology is isomorphic to the families
`(f_S)` of polynomials, one for every set `S` of `j` variables. For a cocycle of this class:

* If `x_i` lies in `S`, then `f_S` has degree `a + 2 j + 1` and is the image of the value of the
  cocycle at `S` under the multiplication `f ⊗ g ↦ f g`.
* If `x_i` does not lie in `S`, then `f_S` has degree `a + 2 j - 1`, and
  `f_S · (x_i ⊗ 1 - 1 ⊗ x_(i+1))` is the value of the cocycle at `S` plus, if `x_(i+1)` lies in `S`,
  its value at the set with `x_i` in the place of `x_(i+1)`.

The Poincaré series is `(1 - Q²)⁻ⁿ (1 + Q⁻² A)ⁿ⁻¹ (Q + Q⁻³ A)`, where `Q` records the internal and
`A` the Hochschild degree.

See more: elias-hogancamp-torus-link-homology p.26
Convention: the variables are counted from zero, and `i : Fin (n - 1)` stands for the transposition of the `i`-th and the `(i + 1)`-st. -/
noncomputable def bottSamelsonCohomology (a j : ℤ) :
    BottSamelsonFamily k n i a j ≃ₗ[k] (soergel k n i).hochschildCohomology a j 0 :=
  LinearEquiv.ofBijective (bottSamelsonClass k n i a j)
    ⟨bottSamelsonClass_injective a j, bottSamelsonClass_surjective a j⟩

end Published3.Soergel
