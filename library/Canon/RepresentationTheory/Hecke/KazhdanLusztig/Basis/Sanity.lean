import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Basis
import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Sanity
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.KLBasisSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

theorem length_le_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) : cs.length u ≤ cs.length w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => obtain ⟨_, _, _, hlt⟩ := hbc; exact ih.trans hlt.le

theorem length_lt_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) (hne : u ≠ w) :
    cs.length u < cs.length w := by
  induction h with
  | refl => exact absurd rfl hne
  | tail hab hbc _ =>
    obtain ⟨_, _, _, hlt⟩ := hbc; exact (length_le_of_bruhatLE cs hab).trans_lt hlt

theorem bruhatLE_one_simple (i : B) : cs.BruhatLE 1 (cs.simple i) :=
  Relation.ReflTransGen.single ⟨cs.simple i, cs.isReflection_simple i, (one_mul _).symm, by simp⟩

theorem not_bruhatLE_simple_one (i : B) : ¬cs.BruhatLE (cs.simple i) 1 := fun h ↦ by
  have := length_le_of_bruhatLE cs h
  rw [length_simple, length_one] at this
  omega

theorem interval_one_simple (i : B) :
    {y | cs.BruhatLE 1 y ∧ 1 ≠ y ∧ cs.BruhatLE y (cs.simple i)} = {cs.simple i} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hy, hys⟩
    by_contra hne
    have := length_lt_of_bruhatLE cs hys hne
    rw [length_simple, Nat.lt_one_iff, length_eq_zero_iff] at this
    exact hy this.symm
  · rintro rfl
    exact ⟨bruhatLE_one_simple cs i, (simple_ne_one cs i).symm, Relation.ReflTransGen.refl⟩

theorem lowerSet_one : {x | cs.BruhatLE x (1 : W)} = {1} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun h ↦ cs.length_eq_zero_iff.mp ?_, fun h ↦ by rw [h]; exact Relation.ReflTransGen.refl⟩
  have := length_le_of_bruhatLE cs h
  rw [length_one] at this
  omega

theorem lowerSet_simple (i : B) : {x | cs.BruhatLE x (cs.simple i)} = {1, cs.simple i} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hx : x = cs.simple i
    · exact Or.inr hx
    have := length_lt_of_bruhatLE cs h hx
    rw [length_simple, Nat.lt_one_iff, length_eq_zero_iff] at this
    exact Or.inl this
  · rintro (rfl | rfl)
    · exact bruhatLE_one_simple cs i
    · exact Relation.ReflTransGen.refl

theorem length_simple_mul_simple {i j : B} (hij : cs.simple i ≠ cs.simple j) :
    cs.length (cs.simple i * cs.simple j) = 2 := by
  rcases cs.length_simple_mul (cs.simple j) i with h | h
  · rw [h, length_simple]
  · rw [length_simple, Nat.add_eq_right, length_eq_zero_iff, mul_eq_one_iff_eq_inv,
      inv_simple] at h
    exact absurd h hij

theorem coeff_T (m n : ℤ) : (T m : ℤ[T;T⁻¹]).coeff n = if m = n then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem chosen_one : Classical.choose (cs.exists_isReduced (1 : W)) = [] := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (1 : W))
  generalize Classical.choose (cs.exists_isReduced (1 : W)) = ω at hred hprod ⊢
  rw [IsReduced, ← hprod, length_one] at hred
  cases ω with
  | nil => rfl
  | cons a l => simp at hred

theorem chosen_simple (i : B) : ∃ j, Classical.choose (cs.exists_isReduced (cs.simple i)) = [j] ∧
    cs.simple j = cs.simple i := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  generalize Classical.choose (cs.exists_isReduced (cs.simple i)) = ω at hred hprod ⊢
  have hlen : ω.length = 1 := by rw [IsReduced, ← hprod, length_simple] at hred; exact hred.symm
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨j, rfl, by rw [hprod, wordProd_singleton]⟩

section Params

variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

theorem generator_congr {i j : B} (h : cs.simple j = cs.simple i) (ha : p.a j = p.a i)
    (hb : p.b j = p.b i) : cs.iwahoriHeckeGenerator p j = cs.iwahoriHeckeGenerator p i := by
  apply Subtype.ext
  show cs.iwahoriHeckeOperator p j = cs.iwahoriHeckeOperator p i
  simp only [iwahoriHeckeOperator, IsLeftDescent, h, ha, hb]
  congr 1
  funext w
  by_cases hc : cs.length (cs.simple i * w) < cs.length w <;> simp [hc]

theorem standard_one : cs.iwahoriHeckeStandard p 1 = 1 := by
  simp [iwahoriHeckeStandard, iwahoriHeckeWord, chosen_one]

theorem standard_simple (i : B) (ha : ∀ j, p.a j = p.a i) (hb : ∀ j, p.b j = p.b i) :
    cs.iwahoriHeckeStandard p (cs.simple i) = cs.iwahoriHeckeGenerator p i := by
  obtain ⟨j, hj, hs⟩ := chosen_simple cs i
  rw [iwahoriHeckeStandard, hj, iwahoriHeckeWord, List.map_singleton, List.prod_singleton]
  exact generator_congr cs p hs (ha j) (hb j)

theorem generator_apply {i : B} {w : W} (hw : ¬cs.IsLeftDescent w i) (r : R) :
    (cs.iwahoriHeckeGenerator p i : Module.End R (W →₀ R)) (Finsupp.single w r) =
      Finsupp.single (cs.simple i * w) r := by
  simp [iwahoriHeckeGenerator, iwahoriHeckeOperator, hw]

theorem generator_apply_of_descent {i : B} {w : W} (hw : cs.IsLeftDescent w i) (r : R) :
    (cs.iwahoriHeckeGenerator p i : Module.End R (W →₀ R)) (Finsupp.single w r) =
      Finsupp.single w (p.a i * r) + Finsupp.single (cs.simple i * w) (p.b i * r) := by
  simp [iwahoriHeckeGenerator, iwahoriHeckeOperator, hw, mul_comm]

/-- The quadratic relation `T_s² = a_s T_s + b_s`, computed in the regular module. -/
theorem generator_mul_self (i : B) :
    cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p i =
      p.a i • cs.iwahoriHeckeGenerator p i + p.b i • 1 := by
  apply Subtype.ext
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  by_cases hw : cs.IsLeftDescent w i
  · have h' : ¬cs.IsLeftDescent (cs.simple i * w) i :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hw
    simp [generator_apply_of_descent cs p hw, generator_apply cs p h',
      cs.simple_mul_simple_cancel_left, mul_comm]
  · have h' : cs.IsLeftDescent (cs.simple i * w) i := by
      rwa [cs.isLeftDescent_iff_not_isLeftDescent_mul, not_not] at hw
    simp [generator_apply cs p hw, generator_apply_of_descent cs p h',
      cs.simple_mul_simple_cancel_left, mul_comm]

/-- `♭` fixes `T_s` (Lusztig §3.4), for parameters constant on `S`. -/
theorem heckeFlat_generator (i : B) (ha : ∀ j, p.a j = p.a i) (hb : ∀ j, p.b j = p.b i) :
    cs.heckeFlat p (cs.iwahoriHeckeGenerator p i) = cs.iwahoriHeckeGenerator p i := by
  show Finsupp.linearCombination R (fun w ↦ cs.iwahoriHeckeStandard p w⁻¹)
    ((cs.iwahoriHeckeGenerator p i : Module.End R (W →₀ R)) (Finsupp.single 1 1)) = _
  rw [generator_apply cs p (cs.not_isLeftDescent_one i), mul_one,
    Finsupp.linearCombination_single, one_smul]
  show cs.iwahoriHeckeStandard p (cs.simple i)⁻¹ = _
  rw [inv_simple, standard_simple cs p i ha hb]

/-- `♭` is an ANTI-automorphism: `(T_{s_i} T_{s_j})♭ = T_{s_j} T_{s_i}` in a rank-2 Coxeter system
with `s_i s_j ≠ s_j s_i` (Lusztig §3.4: `T_w♭ = T_{w⁻¹}`). -/
theorem heckeFlat_generator_mul_generator {i j : B} (hB : ∀ k, k = i ∨ k = j)
    (hij : cs.simple i ≠ cs.simple j) (hc : cs.simple i * cs.simple j ≠ cs.simple j * cs.simple i) :
    cs.heckeFlat p (cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p j) =
      cs.iwahoriHeckeGenerator p j * cs.iwahoriHeckeGenerator p i := by
  have hd : ¬cs.IsLeftDescent (cs.simple j) i := by
    rw [IsLeftDescent, length_simple_mul_simple cs hij, length_simple]; omega
  have hT : ((cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p j :
      cs.iwahoriHeckeAlgebra p) : Module.End R (W →₀ R)) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i * cs.simple j) 1 := by
    simp [generator_apply cs p (cs.not_isLeftDescent_one j), generator_apply cs p hd]
  have hw' := length_simple_mul_simple cs (Ne.symm hij)
  have hword : Classical.choose (cs.exists_isReduced (cs.simple j * cs.simple i)) = [j, i] := by
    obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple j * cs.simple i))
    generalize Classical.choose (cs.exists_isReduced (cs.simple j * cs.simple i)) = ω
      at hred hprod ⊢
    have hlen : ω.length = 2 := by rw [IsReduced, ← hprod, hw'] at hred; exact hred.symm
    obtain ⟨k₁, k₂, rfl⟩ := List.length_eq_two.mp hlen
    rw [wordProd_cons, wordProd_singleton] at hprod
    rcases hB k₁ with rfl | rfl <;> rcases hB k₂ with rfl | rfl
    · rw [simple_mul_simple_self] at hprod; rw [hprod, length_one] at hw'; omega
    · exact absurd hprod.symm hc
    · rfl
    · rw [simple_mul_simple_self] at hprod; rw [hprod, length_one] at hw'; omega
  show Finsupp.linearCombination R (fun w ↦ cs.iwahoriHeckeStandard p w⁻¹)
    (((cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p j : cs.iwahoriHeckeAlgebra p) :
      Module.End R (W →₀ R)) (Finsupp.single 1 1)) = _
  rw [hT, Finsupp.linearCombination_single, one_smul]
  show cs.iwahoriHeckeStandard p (cs.simple i * cs.simple j)⁻¹ = _
  rw [mul_inv_rev, inv_simple, inv_simple, iwahoriHeckeStandard, hword]
  simp [iwahoriHeckeWord]

end Params

theorem lusztig_a (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) (i : B) :
    (CoxeterMatrix.HeckeParameters.lusztig L hL).a i = T (L i) - T (-L i) := rfl

theorem lusztig_b (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) (i : B) :
    (CoxeterMatrix.HeckeParameters.lusztig L hL).b i = 1 := rfl

/-- Test (AJS §17.3): with `(T_s + 1)(T_s − t²) = 0`, `T_s² = (t² − 1) T_s + t²`. -/
theorem generic_generator_mul_self (i : B) :
    cs.iwahoriHeckeGenerator (.generic M) i * cs.iwahoriHeckeGenerator (.generic M) i =
      (T 2 - 1 : ℤ[T;T⁻¹]) • cs.iwahoriHeckeGenerator (.generic M) i + (T 2 : ℤ[T;T⁻¹]) • 1 :=
  generator_mul_self cs _ i

/-- Test (Lusztig §4.1): `v̄ = v⁻¹`. -/
theorem invert_T_one : invert (T 1 : ℤ[T;T⁻¹]) = T (-1) := invert_T 1

variable (c : ℤ)

/-- Lusztig's quadratic relation `T_s² = (v_s − v_s⁻¹) T_s + 1`, i.e.
`(T_s − v_s)(T_s + v_s⁻¹) = 0`. -/
theorem lusztig_generator_mul_self (i : B) :
    cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i *
        cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i =
      (T c - T (-c) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i
        + 1 :=
  (generator_mul_self cs _ i).trans (by rw [lusztig_b, one_smul]; rfl)

/-- `T_s⁻¹ = T_s − (v_s − v_s⁻¹)` (Lusztig §3.2). -/
theorem lusztig_generator_mul_inv (i : B) :
    cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i *
      (cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i -
        (T c - T (-c) : ℤ[T;T⁻¹]) • 1) = 1 := by
  rw [mul_sub, lusztig_generator_mul_self, mul_smul_comm, mul_one]
  abel

/-- `d(v · T_e) = v⁻¹ T_e` (so `d(T_e) = T_e`, `d(v) = v⁻¹`), any parameters. -/
theorem heckeBar_smul_one (p : M.HeckeParameters ℤ[T;T⁻¹]) :
    cs.heckeBar p ((T 1 : ℤ[T;T⁻¹]) • 1) = (T (-1) : ℤ[T;T⁻¹]) • 1 := by
  simp [heckeBar, chosen_one]

/-- Test (de Cataldo–Migliorini §4.4): `T̄_s = T_s⁻¹ = q⁻¹ T_s + (q⁻¹ − 1)` in the generic
normalisation `(T_s − q)(T_s + 1) = 0`, `q = T 2`. -/
theorem heckeBar_generic_generator (i : B) :
    cs.heckeBar (.generic M) (cs.iwahoriHeckeGenerator (.generic M) i) =
      (T (-2) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeGenerator (.generic M) i +
        (T (-2) - 1 : ℤ[T;T⁻¹]) • 1 := by
  obtain ⟨j, hj, hs⟩ := chosen_simple cs i
  have hg := generator_congr cs (.generic M) hs rfl rfl
  have h22 : (T (-2) * T 2 : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have hinv : Ring.inverse (T 2 : ℤ[T;T⁻¹]) = T (-2) :=
    Ring.inverse_unit ⟨T 2, T (-2), by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  simp only [heckeBar, generator_apply cs _ (cs.not_isLeftDescent_one i), mul_one,
    Finsupp.mapRange_single, map_one, Finsupp.linearCombination_single, one_smul, hj,
    List.map_singleton, List.prod_singleton, hg]
  show Ring.inverse (T 2 : ℤ[T;T⁻¹]) • (cs.iwahoriHeckeGenerator (.generic M) i -
    (T 2 - 1 : ℤ[T;T⁻¹]) • 1) = _
  rw [hinv]
  match_scalars <;> first | ring1 | linear_combination h22 | linear_combination -h22

/-- Test (Lusztig §3.5): `T_s† = −T_s⁻¹ = −(T_s − (v_s − v_s⁻¹))`. -/
theorem heckeDagger_generator (i : B) :
    cs.heckeDagger (fun _ ↦ c) (fun _ _ _ ↦ rfl)
        (cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i) =
      -(cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i -
        (T c - T (-c) : ℤ[T;T⁻¹]) • 1) := by
  obtain ⟨j, hj, hs⟩ := chosen_simple cs i
  have hg := generator_congr cs (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) hs rfl rfl
  show Finsupp.linearCombination ℤ[T;T⁻¹] _
    ((cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i :
      Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)) = _
  simp only [generator_apply cs _ (cs.not_isLeftDescent_one i), mul_one,
    Finsupp.linearCombination_single, one_smul, hj, List.map_singleton, List.prod_singleton, hg,
    lusztig_a]

/-- `T_s† T_s = −1`, i.e. `T_s† = −T_s⁻¹` (Lusztig §3.5). -/
theorem heckeDagger_generator_mul_self (i : B) :
    cs.heckeDagger (fun _ ↦ c) (fun _ _ _ ↦ rfl)
        (cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i) *
      cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i = -1 := by
  rw [heckeDagger_generator, neg_mul, sub_mul, lusztig_generator_mul_self, smul_mul_assoc,
    one_mul]
  abel

/-- Degenerate: `1† = 1` (`T_1 = 1`, empty reduced word). -/
theorem heckeDagger_one (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) :
    cs.heckeDagger L hL 1 = 1 := by
  show Finsupp.linearCombination ℤ[T;T⁻¹] _
    (((1 : cs.iwahoriHeckeAlgebra (.lusztig L hL)) :
      Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)) = _
  simp [chosen_one]

/-- Soergel's/Fiebig's `T`-normalisation `T_s² = v⁻² + (v⁻² − 1) T_s` (a specific parameter
family, used only as an example). -/
def fiebigParams (M : CoxeterMatrix B) : M.HeckeParameters ℤ[T;T⁻¹] :=
  ⟨fun _ ↦ T (-2) - 1, fun _ ↦ T (-2), fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

theorem klPolynomial_self (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) (w : W) :
    cs.klPolynomial L hL w w = 1 := by
  simp [klPolynomial, klPolynomialAux]

theorem heckeBarStandard_simple (i : B) :
    cs.heckeBarStandard (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) =
      Finsupp.single (cs.simple i) (1 : ℤ[T;T⁻¹]) -
        (T c - T (-c) : ℤ[T;T⁻¹]) • Finsupp.single 1 (1 : ℤ[T;T⁻¹]) := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  unfold heckeBarStandard
  generalize Classical.choose (cs.exists_isReduced (cs.simple i)) = ω at hred hprod ⊢
  have hlen : ω.length = 1 := by rw [IsReduced, ← hprod, length_simple] at hred; exact hred.symm
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  rw [wordProd_singleton] at hprod
  simp [hprod, iwahoriHeckeOperator, cs.not_isLeftDescent_one]

theorem klPolynomial_one_simple (hc : 0 < c) (i : B) :
    cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T (-c) := by
  have hr : cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T (-c) - T c := by
    rw [heckeBarCoeff, heckeBarStandard_simple]
    simp [simple_ne_one]
  rw [klPolynomial, length_simple, length_one, Nat.sub_zero, klPolynomialAux,
    if_neg (simple_ne_one cs i).symm, interval_one_simple, finsum_mem_singleton, hr]
  ext n
  simp only [klPolynomialAux, if_true, mul_one, map_sub, invert_T, neg_neg,
    AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply, Finsupp.filter_apply,
    AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_T]
  split_ifs <;> omega

theorem bruhatLE_getLast : ∀ (y : W) (c : List W),
    (y :: c).IsChain (fun a b ↦ cs.BruhatLE a b ∧ a ≠ b) →
      cs.BruhatLE y ((y :: c).getLast (List.cons_ne_nil y c))
  | _, [], _ => Relation.ReflTransGen.refl
  | _, z :: c, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast_cons (List.cons_ne_nil z c)]
    exact h.1.1.trans (bruhatLE_getLast z c h.2)

theorem length_lt_getLast (y z : W) (c : List W)
    (h : (y :: z :: c).IsChain (fun a b ↦ cs.BruhatLE a b ∧ a ≠ b)) :
    cs.length y < cs.length ((z :: c).getLast (List.cons_ne_nil z c)) := by
  rw [List.isChain_cons_cons] at h
  exact (length_lt_of_bruhatLE cs h.1.1 h.1.2).trans_le
    (length_le_of_bruhatLE cs (bruhatLE_getLast cs z c h.2))

theorem chains_self (w : W) :
    {c : List W | (w :: c).IsChain (fun a b ↦ cs.BruhatLE a b ∧ a ≠ b) ∧
      (w :: c).getLast (List.cons_ne_nil w c) = w} = {[]} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  match c with
  | [] => simp
  | z :: c =>
    simp only [reduceCtorEq, iff_false, not_and]
    intro h hl
    have := length_lt_getLast cs w z c h
    rw [← List.getLast_cons (List.cons_ne_nil z c) (a := w), hl] at this
    exact lt_irrefl _ this

theorem chains_one_simple (i : B) :
    {c : List W | ((1 : W) :: c).IsChain (fun a b ↦ cs.BruhatLE a b ∧ a ≠ b) ∧
      ((1 : W) :: c).getLast (List.cons_ne_nil 1 c) = cs.simple i} = {[cs.simple i]} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  match c with
  | [] => simp [(simple_ne_one cs i).symm]
  | [z] =>
    constructor
    · rintro ⟨-, hl⟩; simpa using hl
    · intro hz
      obtain rfl : z = cs.simple i := by simpa using hz
      exact ⟨by simp [bruhatLE_one_simple cs i, (simple_ne_one cs i).symm], by simp⟩
  | z :: z' :: c =>
    simp only [List.cons.injEq, reduceCtorEq, and_false, iff_false, not_and]
    intro h hl
    rw [List.isChain_cons_cons] at h
    have h1 := length_lt_of_bruhatLE cs h.1.1 h.1.2
    have h2 := length_lt_getLast cs z z' c h.2
    have hl' : (z' :: c).getLast (List.cons_ne_nil z' c) = cs.simple i := by
      rwa [List.getLast_cons (List.cons_ne_nil z (z' :: c)),
        List.getLast_cons (List.cons_ne_nil z' c)] at hl
    rw [hl', length_simple] at h2
    rw [length_one] at h1
    omega

theorem chainSum_self (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) (w : W) :
    cs.klInversionChainSum L hL w w = 1 := by
  rw [klInversionChainSum, chains_self, finsum_mem_singleton]
  simp

theorem chainSum_eq_zero_of_not_le (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) {y w : W}
    (h : ¬cs.BruhatLE y w) : cs.klInversionChainSum L hL y w = 0 := by
  rw [klInversionChainSum, finsum_mem_eq_zero_of_forall_eq_zero]
  rintro c ⟨hc, hl⟩
  exact absurd (hl ▸ bruhatLE_getLast cs y c hc) h

theorem chainSum_one_simple (hc : 0 < c) (i : B) :
    cs.klInversionChainSum (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = -T (-c) := by
  rw [klInversionChainSum, chains_one_simple, finsum_mem_singleton]
  simp [klPolynomial_one_simple cs c hc]

/-- Degenerate: `c_1 = T_1 = 1`. -/
theorem klBasis_one (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) : cs.klBasis L hL 1 = 1 := by
  rw [klBasis, lowerSet_one, finsum_mem_singleton, klPolynomial_self, standard_one, one_smul]

/-- `c_s = T_s + v_s⁻¹` (Lusztig's normalisation; `C'_s = q^{-1/2}(T_s + 1)`). -/
theorem klBasis_simple (hc : 0 < c) (i : B) :
    cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) =
      cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i +
        (T (-c) : ℤ[T;T⁻¹]) • 1 := by
  rw [klBasis, lowerSet_simple, finsum_mem_pair (simple_ne_one cs i).symm,
    klPolynomial_one_simple cs c hc, klPolynomial_self, standard_one,
    standard_simple cs _ i (fun _ ↦ rfl) (fun _ ↦ rfl), one_smul, add_comm]

/-- Test (de Cataldo–Migliorini, Remark 4.4.5): `C_s = q^{-1/2}(T_s − q)`, which in Lusztig's
normalisation (`T_s = v⁻¹ T_s^{cl}`) reads `−c_s† = T_s − v_s`. -/
theorem neg_heckeDagger_klBasis_simple (hc : 0 < c) (i : B) :
    -cs.heckeDagger (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl)
        (cs.simple i)) =
      cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i - (T c : ℤ[T;T⁻¹]) • 1 := by
  rw [klBasis_simple cs c hc, map_add, map_smul, heckeDagger_generator, heckeDagger_one]
  module

/-- Characterisation (bar-invariance), easiest instance: `c̄_s = c_s`. -/
theorem heckeBar_klBasis_simple (hc : 0 < c) (i : B) :
    cs.heckeBar (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl)
        (cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i)) =
      cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) := by
  obtain ⟨j, hj, hs⟩ := chosen_simple cs i
  have hg := generator_congr cs (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) hs rfl rfl
  have h1 : ((cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl) i +
      (T (-c) : ℤ[T;T⁻¹]) • 1 : cs.iwahoriHeckeAlgebra (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl)) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 + Finsupp.single 1 (T (-c)) := by
    simp [generator_apply cs _ (cs.not_isLeftDescent_one i)]
  rw [klBasis_simple cs c hc, heckeBar, h1, Finsupp.mapRange_add (map_add _),
    Finsupp.mapRange_single, Finsupp.mapRange_single, map_add, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single]
  simp only [map_one, invert_T, neg_neg, one_smul, hj, chosen_one, List.map_singleton,
    List.prod_singleton, List.map_nil, List.prod_nil, hg, lusztig_a, lusztig_b, Ring.inverse_one]
  module

theorem negInv_T_one :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (-1) : IsUnit (T (-1) : ℤ[T;T⁻¹])).unit) (T 1) =
      -T (-1) := by
  rw [eval₂_T, zpow_one, Units.val_neg, IsUnit.unit_spec]

theorem negInv_T_neg_one :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (-1) : IsUnit (T (-1) : ℤ[T;T⁻¹])).unit)
      (T (-1)) = -T 1 := by
  set x := -(isUnit_T (-1) : IsUnit (T (-1) : ℤ[T;T⁻¹])).unit
  have hx : (x : ℤ[T;T⁻¹]) * -T 1 = 1 := by
    rw [Units.val_neg, IsUnit.unit_spec, neg_mul_neg, ← T_add]; rfl
  rw [eval₂_T, zpow_neg_one, ← mul_one ((x⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]), ← hx, ← mul_assoc,
    Units.inv_mul, one_mul]

/-- `φ(v · T_e) = −v⁻¹ T_e` for `φ : v ↦ −v⁻¹` (any parameters): the coefficient map is
neither `invert` (`v ↦ v⁻¹`) nor `v ↦ −v`. -/
theorem heckeNegInv_smul_one (p : M.HeckeParameters ℤ[T;T⁻¹]) :
    cs.heckeNegInv p ((T 1 : ℤ[T;T⁻¹]) • 1) = -(T (-1) : ℤ[T;T⁻¹]) • 1 := by
  have h1 : (((T 1 : ℤ[T;T⁻¹]) • 1 : cs.iwahoriHeckeAlgebra p) :
      Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) = Finsupp.single 1 (T 1) := by
    rw [Subalgebra.coe_smul, Subalgebra.coe_one, LinearMap.smul_apply, Module.End.one_apply,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [heckeNegInv, h1, Finsupp.mapRange_single, Finsupp.linearCombination_single, negInv_T_one,
    standard_one]

/-- Degenerate: `φ(c_1) = φ(1) = 1 = C_1` (`L = ℓ`). -/
theorem heckeNegInv_klBasis_one :
    cs.heckeNegInv (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl)
      (cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) 1) = 1 := by
  rw [klBasis_one, heckeNegInv, Subalgebra.coe_one, Module.End.one_apply, Finsupp.mapRange_single,
    map_one, Finsupp.linearCombination_single, one_smul, standard_one]

/-- Test (de Cataldo–Migliorini, Remark 4.4.5): `C_s = q^{-1/2}(T_s − q T_e)`, which in Lusztig's
normalisation (`L = ℓ`, `T_s = v⁻¹ T_s^{cl}`, `q = v²`) reads `φ(c_s) = T_s − v` for the ring change
`φ : v ↦ −v⁻¹`: the coefficient of `T_e` is `−v`, of negative sign and positive degree. -/
theorem heckeNegInv_klBasis_simple (i : B) :
    cs.heckeNegInv (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl)
        (cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i)) =
      cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl) i - (T 1 : ℤ[T;T⁻¹]) • 1 := by
  have h1 : ((cs.iwahoriHeckeGenerator (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl) i +
      (T (-1) : ℤ[T;T⁻¹]) • 1 : cs.iwahoriHeckeAlgebra (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl)) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 + Finsupp.single 1 (T (-1)) := by
    rw [Subalgebra.coe_add, LinearMap.add_apply, generator_apply cs _ (cs.not_isLeftDescent_one i),
      mul_one, Subalgebra.coe_smul, Subalgebra.coe_one, LinearMap.smul_apply, Module.End.one_apply,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [klBasis_simple cs 1 one_pos, heckeNegInv, h1, Finsupp.mapRange_add (map_add _),
    Finsupp.mapRange_single, Finsupp.mapRange_single, map_add, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, map_one, negInv_T_neg_one, one_smul, standard_one,
    standard_simple cs _ i (fun _ ↦ rfl) (fun _ ↦ rfl), neg_smul, ← sub_eq_add_neg]

/-- The example above in type `A₁` (`W = {1, s}`, `L = ℓ`), the object written out:
`φ(c_s) = T_s − v`. -/
theorem heckeNegInv_klBasis_simple_A₁ :
    (CoxeterMatrix.A 1).toCoxeterSystem.heckeNegInv (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl)
        ((CoxeterMatrix.A 1).toCoxeterSystem.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
          ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0)) =
      (CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeGenerator
          (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl) 0 - (T 1 : ℤ[T;T⁻¹]) • 1 :=
  heckeNegInv_klBasis_simple _ 0

/-- `φ(v · T_e) = −v⁻¹ T_e` in type `A₁` with `L = ℓ`, the object written out. -/
theorem heckeNegInv_smul_one_A₁ :
    (CoxeterMatrix.A 1).toCoxeterSystem.heckeNegInv (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl)
        ((T 1 : ℤ[T;T⁻¹]) • 1) = -(T (-1) : ℤ[T;T⁻¹]) • 1 :=
  heckeNegInv_smul_one _ _

/-- Test (Lusztig §13.1): `f_{1,s,s} = 1` (`T_1 = 1`). -/
theorem klStructureConstF_one_simple (i : B) :
    cs.klStructureConstF (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) (cs.simple i) = 1 := by
  rw [klStructureConstF, standard_one, standard_simple cs _ i (fun _ ↦ rfl) (fun _ ↦ rfl), one_mul]
  simp [generator_apply cs _ (cs.not_isLeftDescent_one i)]

/-- Order of multiplication: `T_{s_i} T_{s_j} = T_{s_i s_j}`, so `f_{s_i, s_j, s_i s_j} = 1`. -/
theorem klStructureConstF_simple_simple {i j : B} (hij : cs.simple i ≠ cs.simple j) :
    cs.klStructureConstF (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) (cs.simple j)
      (cs.simple i * cs.simple j) = 1 := by
  have hd : ¬cs.IsLeftDescent (cs.simple j) i := by
    rw [IsLeftDescent, length_simple_mul_simple cs hij, length_simple]; omega
  rw [klStructureConstF, standard_simple cs _ i (fun _ ↦ rfl) (fun _ ↦ rfl),
    standard_simple cs _ j (fun _ ↦ rfl) (fun _ ↦ rfl)]
  simp [generator_apply cs _ (cs.not_isLeftDescent_one j), generator_apply cs _ hd]

/-- `T_s = c_s − v_s⁻¹ c_1`, so `f'_{1,s,1} = −v_s⁻¹`. -/
theorem klStructureConstF'_one_simple_one (hc : 0 < c) (i : B) :
    cs.klStructureConstF' (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) 1 = -T (-c) := by
  rw [klStructureConstF', standard_one, standard_simple cs _ i (fun _ ↦ rfl) (fun _ ↦ rfl), one_mul,
    klBasisCoeff, generator_apply cs _ (cs.not_isLeftDescent_one i), mul_one,
    Finsupp.sum_single_index (mul_zero _), chainSum_one_simple cs c hc, mul_one]

/-- `f'_{1,s,s} = 1`. -/
theorem klStructureConstF'_one_simple_self (i : B) :
    cs.klStructureConstF' (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) (cs.simple i) = 1 := by
  rw [klStructureConstF', standard_one, standard_simple cs _ i (fun _ ↦ rfl) (fun _ ↦ rfl), one_mul,
    klBasisCoeff, generator_apply cs _ (cs.not_isLeftDescent_one i), mul_one,
    Finsupp.sum_single_index (mul_zero _), chainSum_self, mul_one]

theorem klBasis_simple_apply (hc : 0 < c) (i : B) :
    ((cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) :
      cs.iwahoriHeckeAlgebra (.lusztig (fun _ ↦ c) fun _ _ _ ↦ rfl)) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 + Finsupp.single 1 (T (-c)) := by
  rw [klBasis_simple cs c hc]
  simp [generator_apply cs _ (cs.not_isLeftDescent_one i)]

/-- Test (Lusztig §13.1): `h_{1,s,s} = 1` (`c_1 = 1`). -/
theorem klStructureConstH_one_simple_self (hc : 0 < c) (i : B) :
    cs.klStructureConstH (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) (cs.simple i) = 1 := by
  rw [klStructureConstH, klBasis_one, one_mul, klBasisCoeff, klBasis_simple_apply cs c hc,
    Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
    Finsupp.sum_single_index (mul_zero _), Finsupp.sum_single_index (mul_zero _), chainSum_self,
    chainSum_eq_zero_of_not_le cs _ _ (not_bruhatLE_simple_one cs i)]
  simp

/-- `c_1 c_s = c_s` has no `c_1`-component: `h_{1,s,1} = 0` (checks the `c`-coordinates are the
inverse `q'` of `p`, since `T_s` itself has `c_1`-coordinate `−v_s⁻¹`). -/
theorem klStructureConstH_one_simple_one (hc : 0 < c) (i : B) :
    cs.klStructureConstH (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) 1 = 0 := by
  rw [klStructureConstH, klBasis_one, one_mul, klBasisCoeff, klBasis_simple_apply cs c hc,
    Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
    Finsupp.sum_single_index (mul_zero _), Finsupp.sum_single_index (mul_zero _),
    chainSum_one_simple cs c hc, chainSum_self]
  ring

/-- Test (Elias–Williamson, Remark 6.10): `g_{x,x} = 1`. -/
theorem inverseKLPolynomial_self (x : W) : cs.inverseKLPolynomial x x = 1 := by
  rw [inverseKLPolynomial, chainSum_self, map_one]

/-- `H_s = H̲_s − v`: `g_{1,s} = −v` (Soergel's normalisation). -/
theorem inverseKLPolynomial_one_simple (i : B) : cs.inverseKLPolynomial 1 (cs.simple i) = -T 1 := by
  rw [inverseKLPolynomial, chainSum_one_simple cs 1 one_pos, map_neg, invert_T, neg_neg]

theorem smul_injective_vv {x y : cs.iwahoriHeckeAlgebra (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl)}
    (h : (T 1 + T (-1) : ℤ[T;T⁻¹]) • x = (T 1 + T (-1) : ℤ[T;T⁻¹]) • y) : x = y := by
  have hne : (T 1 + T (-1) : ℤ[T;T⁻¹]) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff 1) h0
    simp [AddMonoidAlgebra.coeff_add] at this
  apply Subtype.ext
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring (Finsupp.ext fun u ↦ ?_)
  have := congrArg (fun z : cs.iwahoriHeckeAlgebra (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl) ↦
    ((z : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single w 1)) u) h
  exact mul_left_cancel₀ hne this

/-- Characterisation: `(v + v⁻¹)(b_x ∗ b_y) = b_x b_y` whenever `b_x b_y` is divisible. -/
theorem smul_klStar {x y : W} (hex : ∃ h, (T 1 + T (-1) : ℤ[T;T⁻¹]) • h =
    cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) x * cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) y) :
    (T 1 + T (-1) : ℤ[T;T⁻¹]) • cs.klStar x y =
      cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) x * cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) y :=
  Classical.epsilon_spec hex

/-- `b_s ∗ b_s = b_s` (`b_s² = (v + v⁻¹) b_s`). -/
theorem klStar_simple_simple (i : B) :
    cs.klStar (cs.simple i) (cs.simple i) =
      cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i) := by
  have hq := generator_mul_self cs (.lusztig (fun _ ↦ (1 : ℤ)) fun _ _ _ ↦ rfl) i
  simp only [lusztig_a, lusztig_b] at hq
  have hud : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have hsq : (T 1 + T (-1) : ℤ[T;T⁻¹]) • cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i) =
      cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i) *
        cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i) := by
    rw [klBasis_simple cs 1 one_pos]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hq]
    match_scalars <;> first | ring1 | linear_combination hud
  exact smul_injective_vv cs ((smul_klStar cs ⟨_, hsq⟩).trans hsq.symm)

/-- `(v + v⁻¹) b_s = b_s b_s`. -/
theorem smul_klBasis_simple (i : B) :
    (T 1 + T (-1) : ℤ[T;T⁻¹]) • cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i) =
      cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i) *
        cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i) := by
  have hq := generator_mul_self cs (.lusztig (fun _ ↦ (1 : ℤ)) fun _ _ _ ↦ rfl) i
  simp only [lusztig_a, lusztig_b] at hq
  have hud : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  rw [klBasis_simple cs 1 one_pos]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hq]
  match_scalars <;> first | ring1 | linear_combination hud

section RankTwo

variable {i j : B} (hB : ∀ k, k = i ∨ k = j) (hij : cs.simple i ≠ cs.simple j)
  (hc : cs.simple i * cs.simple j ≠ cs.simple j * cs.simple i)
include hB hij

omit hB in
/-- `{x | x ≤ s_i s_j} = {1, s_i, s_j, s_i s_j}` in rank 2. -/
theorem lowerSet_simple_mul_simple (hB : ∀ k, k = i ∨ k = j) :
    {x | cs.BruhatLE x (cs.simple i * cs.simple j)} =
      {1, cs.simple i, cs.simple j, cs.simple i * cs.simple j} := by
  have hi := KazhdanLusztigSanity.bruhatLE_simple_simple_mul_simple cs hij
  have hj := KazhdanLusztigSanity.bruhatLE_simple_right_simple_mul_simple cs hij
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_cases hxw : x = cs.simple i * cs.simple j
    · exact Or.inr (Or.inr (Or.inr hxw))
    have h2 := length_lt_of_bruhatLE cs hx hxw
    rw [length_simple_mul_simple cs hij] at h2
    by_cases h0 : cs.length x = 0
    · exact Or.inl (cs.length_eq_zero_iff.mp h0)
    obtain ⟨k, rfl⟩ := (cs.length_eq_one_iff (w := x)).mp (by omega)
    rcases hB k with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact (bruhatLE_one_simple cs i).trans hi
    · exact hi
    · exact hj
    · exact Relation.ReflTransGen.refl

include hc in
/-- `T_{s_i s_j} = T_{s_i} T_{s_j}` in rank 2 with `s_i s_j ≠ s_j s_i`, for parameters constant on
`S` (the chosen reduced word of `s_i s_j` is `[i, j]`). -/
theorem standard_simple_mul_simple {R : Type*} [CommRing R] (p : M.HeckeParameters R) :
    cs.iwahoriHeckeStandard p (cs.simple i * cs.simple j) =
      cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p j := by
  have hw := length_simple_mul_simple cs hij
  have hword : Classical.choose (cs.exists_isReduced (cs.simple i * cs.simple j)) = [i, j] := by
    obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple i * cs.simple j))
    generalize Classical.choose (cs.exists_isReduced (cs.simple i * cs.simple j)) = ω
      at hred hprod ⊢
    have hlen : ω.length = 2 := by rw [IsReduced, ← hprod, hw] at hred; exact hred.symm
    obtain ⟨k₁, k₂, rfl⟩ := List.length_eq_two.mp hlen
    rw [wordProd_cons, wordProd_singleton] at hprod
    rcases hB k₁ with rfl | rfl <;> rcases hB k₂ with rfl | rfl
    · rw [simple_mul_simple_self] at hprod; rw [hprod, length_one] at hw; omega
    · rfl
    · exact absurd hprod hc
    · rw [simple_mul_simple_self] at hprod; rw [hprod, length_one] at hw; omega
  rw [iwahoriHeckeStandard, hword]
  simp [iwahoriHeckeWord]

include hc in
/-- `c_{s_i s_j} = c_{s_i} c_{s_j}` (`L = ℓ`) in rank 2 with `m_{ij} ≥ 3`:
`p_{1, s_i s_j} = v⁻²`, `p_{s_i, s_i s_j} = p_{s_j, s_i s_j} = v⁻¹`. -/
theorem klBasis_simple_mul_simple :
    cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i * cs.simple j) =
      cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i) *
        cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple j) := by
  have hw := length_simple_mul_simple cs hij
  have hiw : cs.simple i ≠ cs.simple i * cs.simple j := fun h ↦ by simp [← h] at hw
  have hjw : cs.simple j ≠ cs.simple i * cs.simple j := fun h ↦ by simp [← h] at hw
  have h1w : (1 : W) ≠ cs.simple i * cs.simple j := fun h ↦ by simp [← h] at hw
  have hpj : cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple j)
      (cs.simple i * cs.simple j) = T (-1) := by
    rw [klPolynomial, hw, length_simple]
    exact KazhdanLusztigSanity.klPolynomialAux_one_of_length_one cs 1 hij one_pos
      (cs.length_simple j) (KazhdanLusztigSanity.bruhatLE_simple_right_simple_mul_simple cs hij)
      (KazhdanLusztigSanity.heckeBarCoeff_simple_right_simple_mul_simple cs 1 hB hij)
  have hvv : (T (-1) * T (-1) : ℤ[T;T⁻¹]) = T (-2) := by rw [← T_add]; norm_num
  rw [klBasis, lowerSet_simple_mul_simple cs hij hB,
    finsum_mem_insert _ (by simp [(simple_ne_one cs i).symm, (simple_ne_one cs j).symm, h1w])
      (Set.toFinite _),
    finsum_mem_insert _ (by simp [hij, hiw]) (Set.toFinite _), finsum_mem_pair hjw,
    KazhdanLusztigSanity.klPolynomial_one_simple_mul_simple cs 1 hB hij one_pos,
    KazhdanLusztigSanity.klPolynomial_simple_simple_mul_simple cs 1 hB hij one_pos, hpj,
    klPolynomial_self, standard_one, standard_simple cs _ i (fun _ ↦ rfl) (fun _ ↦ rfl),
    standard_simple cs _ j (fun _ ↦ rfl) (fun _ ↦ rfl), standard_simple_mul_simple cs hB hij hc,
    klBasis_simple cs 1 one_pos, klBasis_simple cs 1 one_pos]
  simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    one_smul, smul_smul, hvv]
  abel

include hc in
/-- Libedinsky §3.2.4 in an alternating case (`x = s_i` ends in `s_i`, `y = s_i s_j` starts with
`s_i`), rank 2, `m_{ij} ≥ 3`: `b_{s_i} ∗ b_{s_i s_j} = b_{s_i s_j}`, since
`b_{s_i} b_{s_i s_j} = b_{s_i}² b_{s_j} = (v + v⁻¹) b_{s_i s_j}`. -/
theorem klStar_simple_simple_mul_simple :
    cs.klStar (cs.simple i) (cs.simple i * cs.simple j) =
      cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i * cs.simple j) := by
  have h : (T 1 + T (-1) : ℤ[T;T⁻¹]) •
      cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i * cs.simple j) =
      cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i) *
        cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple i * cs.simple j) := by
    rw [klBasis_simple_mul_simple cs hB hij hc, ← mul_assoc, ← smul_klBasis_simple,
      smul_mul_assoc]
  exact smul_injective_vv cs ((smul_klStar cs ⟨_, h⟩).trans h.symm)

end RankTwo

theorem eq_of_mk_eq_mk_empty {u v : W}
    (h : (Quotient.mk _ u : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup ∅))) =
      Quotient.mk _ v) : u = v := by
  have h' := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  have hbot : cs.parabolicSubgroup ∅ = ⊥ := by
    rw [parabolicSubgroup, Set.image_empty, Subgroup.closure_empty]
  rw [hbot, Subgroup.mem_bot, mul_inv_eq_one] at h'
  exact h'.symm

/-- Degenerate `Θ = ∅` (`W_∅ = 1`): `ϕ(W_∅ v) = ϕ(v)`. -/
theorem extendByLongestCosetRep_empty {X : Type*} (ϕ : W → X) (v : W) :
    cs.extendByLongestCosetRep ∅ ϕ (Quotient.mk _ v) = ϕ v := by
  unfold extendByLongestCosetRep longestCosetRep
  split_ifs with h
  · rw [eq_of_mk_eq_mk_empty cs h.choose_spec.1]
  · exact (h ⟨v, rfl, fun u hu ↦ by rw [eq_of_mk_eq_mk_empty cs hu]⟩).elim

theorem mem_closure_simple {i : B} {u : W} (hu : u ∈ Subgroup.closure {cs.simple i}) :
    u = 1 ∨ u = cs.simple i := by
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact Or.inr hx
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [cs.simple_mul_simple_self]
  | inv x _ hx => rcases hx with rfl | rfl <;> simp [cs.inv_simple]

/-- `W_{s}\W ∋ W_{s} = {1, s}`: `ϕ(C) = ϕ(s)`, the LONGEST representative, not `ϕ(1)`. -/
theorem extendByLongestCosetRep_singleton_one {X : Type*} (ϕ : W → X) (i : B) :
    cs.extendByLongestCosetRep {i} ϕ (Quotient.mk _ 1) = ϕ (cs.simple i) := by
  have hmem : ∀ u : W, (Quotient.mk _ u :
      Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup {i}))) = Quotient.mk _ 1 →
      u = 1 ∨ u = cs.simple i := by
    intro u hu
    have h' := QuotientGroup.rightRel_apply.mp (Quotient.exact hu)
    rw [one_mul, parabolicSubgroup, Set.image_singleton] at h'
    rcases mem_closure_simple cs h' with h | h
    · exact Or.inl (inv_eq_one.mp h)
    · exact Or.inr (by rw [← inv_inv u, h, inv_simple])
  have hs : (Quotient.mk _ (cs.simple i) :
      Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup {i}))) = Quotient.mk _ 1 :=
    Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
      rw [one_mul, inv_simple]
      exact Subgroup.subset_closure (Set.mem_image_of_mem cs.simple (Set.mem_singleton i))))
  unfold extendByLongestCosetRep longestCosetRep
  split_ifs with h
  · congr 1
    obtain ⟨h1, h2⟩ := h.choose_spec
    rcases hmem _ h1 with h' | h'
    · have := h2 _ hs
      rw [h', length_one, length_simple] at this
      omega
    · exact h'
  · exact (h ⟨cs.simple i, hs, fun v hv ↦ by rcases hmem v hv with rfl | rfl <;> simp⟩).elim

/-- `(v T_s)² = v² b_s + v a_s (v T_s)` for parameters constant on `S`, from
`T_s² = a_s T_s + b_s`. -/
theorem lengthScaled_simple_sq (p : M.HeckeParameters ℤ[T;T⁻¹]) (i : B)
    (ha : ∀ j, p.a j = p.a i) (hb : ∀ j, p.b j = p.b i) :
    cs.iwahoriHeckeLengthScaled p (cs.simple i) ^ 2 =
      (T 2 * p.b i) • 1 + (T 1 * p.a i) • cs.iwahoriHeckeLengthScaled p (cs.simple i) := by
  have h : (T 1 * T 1 : ℤ[T;T⁻¹]) = T 2 := by rw [← T_add]; norm_num
  rw [iwahoriHeckeLengthScaled, length_simple, standard_simple cs p i ha hb, Nat.cast_one, pow_two,
    smul_mul_smul_comm, generator_mul_self]
  match_scalars <;> first | ring1 | linear_combination p.b i * h

/-- The example parameters of this file are Soergel's: `fiebigParams M = HeckeParameters.soergel M`
(`a_s = v⁻² − 1`, `b_s = v⁻²`). -/
theorem fiebigParams_eq_soergel (M : CoxeterMatrix B) :
    fiebigParams M = CoxeterMatrix.HeckeParameters.soergel M := rfl

/-- `T̃_w` is `v^{ℓ(w)} T_w` at Soergel's parameters, read as operators on the regular module: the
helper `iwahoriHeckeLengthScaled` at `HeckeParameters.soergel M`.
Catalogue: rt-not-normalised-kazhdan-lusztig-standard-hecke-basis-element-t-w. -/
theorem normalisedStandard_eq_lengthScaled_soergel (w : W) :
    (cs.iwahoriHeckeNormalisedStandard w : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) =
      cs.iwahoriHeckeLengthScaled (.soergel M) w := rfl

/-- Degenerate: `v^{ℓ(1)} T_1 = 1` for any parameters. -/
theorem lengthScaled_one (p : M.HeckeParameters ℤ[T;T⁻¹]) :
    cs.iwahoriHeckeLengthScaled p 1 = 1 := by
  simp [iwahoriHeckeLengthScaled, standard_one]

/-- Degenerate: Soergel's `T̃_1 = T_1 = 1`. -/
theorem normalisedStandard_soergel_one : cs.iwahoriHeckeNormalisedStandard (1 : W) = 1 :=
  lengthScaled_one cs _

/-- Soergel's relation `T̃_s² = 1 + (v⁻¹ − v) T̃_s` for `T̃_s = v T_s` at his parameters
`T_s² = v⁻² + (v⁻² − 1) T_s`.
Catalogue: rt-not-normalised-kazhdan-lusztig-standard-hecke-basis-element-t-w. -/
theorem normalisedStandard_simple_sq (i : B) :
    cs.iwahoriHeckeNormalisedStandard (cs.simple i) ^ 2 =
      1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • cs.iwahoriHeckeNormalisedStandard (cs.simple i) := by
  have h1 : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have h2 : (T 1 * T (-2) : ℤ[T;T⁻¹]) = T (-1) := by rw [← T_add]; norm_num
  rw [iwahoriHeckeNormalisedStandard, lengthScaled_simple_sq cs _ i (fun _ ↦ rfl) (fun _ ↦ rfl)]
  show (T 2 * T (-2) : ℤ[T;T⁻¹]) • 1 + (T 1 * (T (-2) - 1) : ℤ[T;T⁻¹]) • _ = _
  rw [h1, one_smul, mul_sub, h2, mul_one]

/-- Soergel's relation `T̃_s² = 1 + (v⁻¹ − v) T̃_s` in type `A₁` (`W = {1, s}`), the object
written out.
Catalogue: rt-not-normalised-kazhdan-lusztig-standard-hecke-basis-element-t-w. -/
theorem normalisedStandard_simple_sq_A₁ :
    (CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeNormalisedStandard
        ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) ^ 2 =
      1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) •
        (CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeNormalisedStandard
          ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) :=
  normalisedStandard_simple_sq _ 0

/-- At the generic parameters `T_s² = (v² − 1) T_s + v²`, `v T_s` satisfies
`(v T_s)² = v⁴ + (v³ − v) (v T_s)`: it is not Soergel's `T̃_s`. -/
theorem lengthScaled_generic_simple_sq (i : B) :
    cs.iwahoriHeckeLengthScaled (.generic M) (cs.simple i) ^ 2 =
      (T 4 : ℤ[T;T⁻¹]) • 1 +
        (T 3 - T 1 : ℤ[T;T⁻¹]) • cs.iwahoriHeckeLengthScaled (.generic M) (cs.simple i) := by
  have h4 : (T 2 * T 2 : ℤ[T;T⁻¹]) = T 4 := by rw [← T_add]; norm_num
  have h3 : (T 1 * T 2 : ℤ[T;T⁻¹]) = T 3 := by rw [← T_add]; norm_num
  rw [lengthScaled_simple_sq cs _ i (fun _ ↦ rfl) (fun _ ↦ rfl)]
  show (T 2 * T 2 : ℤ[T;T⁻¹]) • 1 + (T 1 * (T 2 - 1) : ℤ[T;T⁻¹]) • _ = _
  rw [h4, mul_sub, h3, mul_one]

/-- The separating object: in type `A₁`, `v T_s` at the generic parameters (what the formula
`v^{ℓ(w)} T_w` gives there) does NOT satisfy Soergel's relation `T̃_s² = 1 + (v⁻¹ − v) T̃_s`: the
coefficient of `T_e` in its square is `v⁴`, not `1`. -/
theorem lengthScaled_generic_simple_sq_ne_A₁ :
    ¬ ((CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeLengthScaled (.generic _)
          ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) ^ 2 =
        1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) •
          (CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeLengthScaled (.generic _)
            ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0)) := by
  intro h
  set cs := (CoxeterMatrix.A 1).toCoxeterSystem
  have hs : cs.iwahoriHeckeStandard (.generic _) (cs.simple 0) =
      cs.iwahoriHeckeGenerator (.generic _) 0 :=
    standard_simple cs _ 0 (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hne : cs.simple 0 ≠ 1 := simple_ne_one cs 0
  have hds : cs.IsLeftDescent (cs.simple 0) 0 := by
    rw [IsLeftDescent, simple_mul_simple_self, length_one, length_simple]
    omega
  rw [iwahoriHeckeLengthScaled, hs, pow_two] at h
  have h2 := congrArg (fun x : cs.iwahoriHeckeAlgebra (.generic _) ↦
    ((x : Module.End ℤ[T;T⁻¹] ((CoxeterMatrix.A 1).Group →₀ ℤ[T;T⁻¹]))
      (Finsupp.single 1 1)) 1) h
  simp only [Subalgebra.coe_mul, Subalgebra.coe_smul, Subalgebra.coe_add, Subalgebra.coe_one,
    Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    generator_apply cs _ (cs.not_isLeftDescent_one 0), mul_one, Finsupp.smul_single,
    generator_apply_of_descent cs _ hds, simple_mul_simple_self, Finsupp.add_apply,
    Finsupp.smul_apply] at h2
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne,
    Finsupp.single_eq_of_ne' hne, length_simple, zero_add, add_zero] at h2
  have h4 : (T 1 * (T 2 * T 1) : ℤ[T;T⁻¹]) = T 0 := by
    rw [T_zero, ← h2, smul_eq_mul, smul_eq_mul, mul_one, Nat.cast_one]
    rfl
  rw [← T_add, ← T_add] at h4
  have h3 := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff 0) h4
  simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h3
  norm_num at h3

/-- Bridge to `Hecke.Basic`: for the rescaling `D : δ_w ↦ v^{ℓ(w)} δ_w` of the regular module,
`T̃_s ∘ D = D ∘ h_s` (so `D⁻¹ T̃_s D = h_s`), with `h_s` the generator `heckeOperator` of Soergel's
normalisation `h_s² = 1 + (v⁻¹ − v) h_s`.
Catalogue: rt-not-normalised-kazhdan-lusztig-standard-hecke-basis-element-t-w. -/
theorem normalisedStandard_simple_comp_lengthScale (i : B) :
    (cs.iwahoriHeckeNormalisedStandard (cs.simple i) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) ∘ₗ
        Finsupp.linearCombination ℤ[T;T⁻¹]
          (fun w ↦ Finsupp.single w (T (cs.length w : ℤ) : ℤ[T;T⁻¹])) =
      Finsupp.linearCombination ℤ[T;T⁻¹]
          (fun w ↦ Finsupp.single w (T (cs.length w : ℤ) : ℤ[T;T⁻¹])) ∘ₗ
        cs.heckeOperator i := by
  have hs := standard_simple cs (.soergel M) i (fun _ ↦ rfl) (fun _ ↦ rfl)
  have ha : (CoxeterMatrix.HeckeParameters.soergel M).a i = T (-2) - 1 := rfl
  have hb : (CoxeterMatrix.HeckeParameters.soergel M).b i = T (-2) := rfl
  have h2 : (T 1 * T (-2) : ℤ[T;T⁻¹]) = T (-1) := by rw [← T_add]; norm_num
  have h0 : (T 1 * T (-2) * T 1 : ℤ[T;T⁻¹]) = 1 := by rw [← T_add, ← T_add]; simp
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
    one_smul]
  rw [normalisedStandard_eq_lengthScaled_soergel, iwahoriHeckeLengthScaled, hs, length_simple,
    Subalgebra.coe_smul, LinearMap.smul_apply, heckeOperator, Finsupp.linearCombination_single,
    one_smul]
  by_cases hw : cs.IsLeftDescent w i
  · have hl : cs.length (cs.simple i * w) + 1 = cs.length w := by
      rcases cs.length_simple_mul w i with h | h
      · exact absurd hw (by rw [IsLeftDescent]; omega)
      · exact h
    rw [if_pos hw, generator_apply_of_descent cs _ hw, ha, hb, map_add, map_smul,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
      smul_add, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single, add_comm]
    congr 2
    · rw [← hl]
      push_cast
      rw [T_add]
      linear_combination T (cs.length (cs.simple i * w) : ℤ) * h0
    · rw [smul_eq_mul, smul_eq_mul]
      linear_combination T (cs.length w : ℤ) * h2
  · have hl : cs.length (cs.simple i * w) = cs.length w + 1 := by
      rcases cs.length_simple_mul w i with h | h
      · exact h
      · exact absurd (by rw [IsLeftDescent]; omega) hw
    rw [if_neg hw, generator_apply cs _ hw, Finsupp.linearCombination_single, one_smul,
      Finsupp.smul_single, hl]
    congr 1
    push_cast
    rw [T_add, smul_eq_mul, mul_comm]

/-- `T̃_1 = 1` for the normalised standard basis `iwahoriHeckeNormalisedStandard`, which is
taken at Soergel's parameters `HeckeParameters.soergel M`. The analogous formula for arbitrary
parameters `p` is stated for the helper `iwahoriHeckeLengthScaled`, see `lengthScaled_one`. -/
theorem normalisedStandard_one_at_soergel : cs.iwahoriHeckeNormalisedStandard (1 : W) = 1 := by
  rw [iwahoriHeckeNormalisedStandard, lengthScaled_one]

/-- Soergel's quadratic relation `T̃_s T̃_s = 1 + (v⁻¹ − v) T̃_s` for the normalised standard
basis `iwahoriHeckeNormalisedStandard`, which is taken at `HeckeParameters.soergel M` (equal to
the example parameters `fiebigParams M`). -/
theorem normalisedStandard_simple_mul_self_at_soergel (i : B) :
    cs.iwahoriHeckeNormalisedStandard (cs.simple i) *
        cs.iwahoriHeckeNormalisedStandard (cs.simple i) =
      1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • cs.iwahoriHeckeNormalisedStandard (cs.simple i) := by
  rw [← pow_two]
  exact normalisedStandard_simple_sq cs i

end CoxeterSystem.KLBasisSanity
