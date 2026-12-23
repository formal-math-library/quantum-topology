import Canon.Skein.Planar.BMW.Comparison

noncomputable section

namespace BMWComparisonSanity

open PlanarAlgebra

/-- The value at `n = 4`, box in columns `0, 1`: the upright box takes top marks `0, 1` and bottom
marks `6, 7`; columns `2` and `3` are vertical strings `2–5` and `3–4`.
See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
theorem boxAt_four_zero : BMWPicture.boxAt 4 0 =
    [(0, 0, 1, 0), (0, 1, 1, 1), (0, 6, 1, 2), (0, 7, 1, 3), (0, 2, 0, 5), (0, 3, 0, 4)] := by
  decide

/-- The value at `n = 4`, box in columns `1, 2`: the box, turned by one click, takes top marks
`1, 2` and bottom marks `5, 6`; columns `0` and `3` are vertical strings `0–7` and `3–4`.
See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
theorem boxAt_four_one : BMWPicture.boxAt 4 1 =
    [(0, 1, 1, 1), (0, 2, 1, 2), (0, 5, 1, 3), (0, 6, 1, 0), (0, 0, 0, 7), (0, 3, 0, 4)] := by
  decide

/-- The strings fit the shading, in every column: a string from the outer box to the inner one joins
marks of equal parity, and a string from the outer box to itself marks of unequal parity.
See more: Jones, Planar algebras I, Definition 1.7 and Example 2.4.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
theorem boxAt_parity {n i : ℕ} (hi : i + 1 < n) :
    ∀ q ∈ BMWPicture.boxAt n i, (q.2.1 % 2 = q.2.2.2 % 2 ↔ q.1 ≠ q.2.2.1) := by
  intro q hq
  simp only [BMWPicture.boxAt, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
    List.mem_filter, List.mem_range] at hq
  rcases hq with rfl | rfl | rfl | rfl | ⟨j, ⟨hj, -⟩, rfl⟩
  iterate 4 simp only [ne_eq]; omega
  have h : 2 * n - 1 - j + (j + 1) = 2 * n := by omega
  generalize 2 * n - 1 - j = m at h
  simp only [ne_eq, not_true_eq_false, iff_false]
  omega

/-- The ends `(disc, mark)` of a join list.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
def ends (js : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  js.flatMap fun e => [(e.1, e.2.1), (e.2.2.1, e.2.2.2)]

/-- The marks of an `n`-box with one inner `2`-box: `(0, 0), …, (0, 2n - 1)`, `(1, 0), …, (1, 3)`.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
def marksWithBox (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * n)).map (fun j => (0, j)) ++ (List.range 4).map fun j => (1, j)

/-- `js` uses every mark of `ms` exactly once and no other.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
def isPerfectOn (ms : List (ℕ × ℕ)) (js : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (ends js).length == ms.length && ms.all fun m => (ends js).count m == 1

/-- For `n = 2, …, 5` and every admissible column `i`, `boxAt n i` joins every outer mark and
every box mark exactly once: a reading that lost a vertical string or doubled a box mark fails.
See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
theorem boxAt_perfect : ((List.range 4).map (· + 2)).all fun n =>
    (List.range (n - 1)).all fun i => isPerfectOn (marksWithBox n) (BMWPicture.boxAt n i) := by
  decide

/-- The identity `5`-tangle joins top mark `j` to bottom mark `9 - j`.
See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
theorem identity_five : BMWPicture.identity 5 =
    [(0, 0, 0, 9), (0, 1, 0, 8), (0, 2, 0, 7), (0, 3, 0, 6), (0, 4, 0, 5)] := by decide

variable {K : Type*} [Field K] {a x : Kˣ} {n : ℕ}

/-- The character `B_n → Kˣ` sending every `σ_i` to `l`.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
def constChar {n : ℕ} (l : Kˣ) : BraidGroup n →* Kˣ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => l) <| by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
      map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of, mul_inv_eq_one]
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, (CoxeterMatrix.A (n - 1)).symmetric j i]
    simp [List.map_const', List.prod_replicate, CoxeterSystem.length_alternatingWord]

/-- `l = 2` in `ℚ`.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
def lTwo : ℚˣ := Units.mk0 2 (by norm_num)

/-- `m = l + l⁻¹ = 5/2` in `ℚ`, where the loop value `δ` of `BW_n(2, 5/2)` is `0`.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
def mFive : ℚˣ := Units.mk0 (5 / 2) (by norm_num)

/-- The algebra map `ℚ[B_n] → ℚ`, `σ_i ↦ 2`.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
def charAlg (n : ℕ) : MonoidAlgebra ℚ (BraidGroup n) →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ (BraidGroup n) ((Units.coeHom ℚ).comp (constChar lTwo))

/-- The character sends `σ_i` to `l`.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
theorem constChar_sigma {n : ℕ} (l : Kˣ) (i : Fin (n - 1)) :
    constChar l (BraidGroup.sigma i) = l :=
  PresentedGroup.toGroup.of _

/-- `σ_i ↦ 2` in `ℚ`.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
theorem charAlg_sigma {n : ℕ} (i : Fin (n - 1)) :
    charAlg n (MonoidAlgebra.of ℚ _ (BraidGroup.sigma i)) = 2 := by
  rw [charAlg, MonoidAlgebra.lift_of, MonoidHom.comp_apply, constChar_sigma]
  simp [lTwo]

/-- `σ_i⁻¹ ↦ 1/2` in `ℚ`.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
theorem charAlg_sigma_inv {n : ℕ} (i : Fin (n - 1)) :
    charAlg n (MonoidAlgebra.of ℚ _ (BraidGroup.sigma i)⁻¹) = 1 / 2 := by
  rw [charAlg, MonoidAlgebra.lift_of, MonoidHom.comp_apply, map_inv, map_inv, constChar_sigma]
  simp [lTwo]

/-- At `m = 5/2` the cap `e_i = m⁻¹ (σ_i + σ_i⁻¹) − 1` goes to `(2/5)(2 + 1/2) − 1 = 0`.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
theorem charAlg_cap {n : ℕ} (i : Fin (n - 1)) : charAlg n (BirmanWenzl.cap mFive i) = 0 := by
  rw [BirmanWenzl.cap, map_sub, map_smul, map_add, charAlg_sigma, charAlg_sigma_inv, map_one]
  simp [mFive]
  norm_num

/-- The character `BW_n(2, 5/2) → ℚ`, `g_i ↦ 2`, `e_i ↦ 0`: every relation of `BirmanWenzl.Rel`
has `e` in both sides.

See more: Jones, Planar algebras I, Example 2.4, pdf p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
def bwChar (n : ℕ) : BirmanWenzlAlgebra ℚ lTwo mFive n →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨charAlg n, by
    intro p q h
    cases h <;> simp [charAlg_cap]⟩

/-- In `BW_n(2, 5/2)` the two crossings `g_i`, `g_i⁻¹` differ: so a comparison map sends the
`R`-box and the `Q`-box in the same columns to different elements, and if we read the source
as identifying them, the claim so formalised fails in Lean wherever such classes exist.
See more: Jones, Planar algebras I, Example 2.4, p. 32.
Catalogue: qt-con-bmw-planar-to-classical-comparison-map. -/
theorem g_ne_g_inv {n : ℕ} (i : Fin (n - 1)) :
    (BirmanWenzlAlgebra.g i : BirmanWenzlAlgebra ℚ lTwo mFive n) ≠
      BirmanWenzlAlgebra.mk (MonoidAlgebra.of ℚ _ (BraidGroup.sigma i)⁻¹) := by
  intro h
  have h2 := congrArg (bwChar n) h
  have hgm : (BirmanWenzlAlgebra.g i : BirmanWenzlAlgebra ℚ lTwo mFive n) =
      BirmanWenzlAlgebra.mk (MonoidAlgebra.of ℚ _ (BraidGroup.sigma i)) := rfl
  rw [hgm] at h2
  have hg : bwChar n (BirmanWenzlAlgebra.mk (MonoidAlgebra.of ℚ _ (BraidGroup.sigma i))) = 2 := by
    rw [bwChar, BirmanWenzlAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply]
    exact charAlg_sigma i
  have hq : bwChar n (BirmanWenzlAlgebra.mk (MonoidAlgebra.of ℚ _ (BraidGroup.sigma i)⁻¹)) =
      1 / 2 := by
    rw [bwChar, BirmanWenzlAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply]
    exact charAlg_sigma_inv i
  rw [hg, hq] at h2
  norm_num at h2

end BMWComparisonSanity
