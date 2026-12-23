import Canon.Lemmas.ComplementaryLemmas.ArithmeticTheory.Theory
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace ArithmeticQFTSanity

open CategoryTheory ArithmeticTopology Limits

universe u w u₁

/-- `ℚ` is an arithmetic 3-manifold.
Catalogue: rt-def-arithmetic-topology. -/
theorem isArithmeticManifold_three_rat : IsArithmeticManifold 3 ℚ := by
  show NumberField ℚ ∨ _
  exact Or.inl inferInstance

/-- `ℂ((t))` is an arithmetic 1-manifold (a geometric local field).
Catalogue: rt-def-arithmetic-topology. -/
theorem isArithmeticManifold_one_laurentSeries_complex :
    IsArithmeticManifold 1 (LaurentSeries ℂ) := by
  show ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k),
    Nonempty (LaurentSeries ℂ ≃+* LaurentSeries k)
  exact ⟨ℂ, inferInstance, inferInstance, ⟨RingEquiv.refl _⟩⟩

/-- No field is an arithmetic 0-manifold or an arithmetic 4-manifold.
Catalogue: rt-def-arithmetic-topology. -/
theorem not_isArithmeticManifold_zero_four (K : Type) [Field K] :
    ¬ IsArithmeticManifold 0 K ∧ ¬ IsArithmeticManifold 4 K :=
  ⟨fun h => h, fun h => h⟩

/-- `ℂ(t)`, the function field of the line over the algebraically closed field `ℂ` (a geometric
global field), is an arithmetic 2-manifold.
Catalogue: rt-def-arithmetic-topology. -/
theorem isArithmeticManifold_two_ratFunc_complex : IsArithmeticManifold 2 (RatFunc ℂ) := by
  unfold IsArithmeticManifold
  exact Or.inr ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Exclusion at a valid dimension: `ℚ` is not an arithmetic 1-manifold (it is not `k((t))` with
`k` algebraically closed, since `-1` is not a square in `ℚ`).
Catalogue: rt-def-arithmetic-topology. -/
theorem not_isArithmeticManifold_one_rat : ¬ IsArithmeticManifold 1 ℚ := by
  unfold IsArithmeticManifold
  rintro ⟨k, _, _, ⟨e⟩⟩
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by norm_num : 0 < 2)
  have h2 : (e.symm (HahnSeries.C i)) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, hi, map_neg, map_one, map_neg, map_one]
  nlinarith [sq_nonneg (e.symm (HahnSeries.C i))]

/-- `Spec ℤ`, the arithmetic 3-manifold of `ℚ`. -/
abbrev specZ : ArithmeticThreeManifold.{0} := .ringOfIntegers ℚ

/-- The trivial 3d theory on `Spec ℤ` (lines `ℚ`, vacuum `1`, value `∏ x_v`) satisfies gluing, and
its number on the closed 3-manifold is `1`.
Catalogue: rt-def-3d-arithmetic-quantum-field-theory. -/
theorem exists_threeDimensionalQFT_closedValue_eq_one :
    ∃ Z : ThreeDimensionalQFT.{0, 0, 0} ℚ specZ, Z.closedValue = 1 := by
  refine ⟨{ space := fun _ => ModuleCat.of ℚ ℚ
            vacuum := fun _ => (1 : ℚ)
            partition := fun S => MultilinearMap.mkPiAlgebra ℚ S ℚ
            glue := fun S w x => ?_ }, ?_⟩
  · let g : specZ.Point → ℚ := fun p => if h : p ∈ S then (x ⟨p, h⟩ : ℚ) else 1
    change ∏ v : ↥(insert w S), g v = ∏ v : ↥S, (x v : ℚ)
    calc ∏ v : ↥(insert w S), g v = ∏ p ∈ insert w S, g p := Finset.prod_coe_sort _ _
      _ = ∏ p ∈ S, g p :=
        (Finset.prod_subset (Finset.subset_insert w S) fun p _ hp => dif_neg hp).symm
      _ = ∏ v : ↥S, g v := (Finset.prod_coe_sort _ _).symm
      _ = ∏ v : ↥S, (x v : ℚ) := Finset.prod_congr rfl fun v _ => dif_pos v.2
  · change ∏ v : ↥(∅ : Finset specZ.Point), ((Finset.notMem_empty _ v.2).elim : ℚ) = 1
    exact Finset.prod_eq_one fun (v : ↥(∅ : Finset specZ.Point)) _ =>
      (Finset.notMem_empty _ v.2).elim

/-- Filling one puncture: the closed value is the value of `X ∖ {w}` at the vacuum of `Spec O_w`.
Catalogue: rt-def-3d-arithmetic-quantum-field-theory. -/
theorem ThreeDimensionalQFT.closedValue_eq_partition_vacuum {E : Type} [Field E]
    {X : ArithmeticThreeManifold.{0}} (Z : ThreeDimensionalQFT.{0, 0, 0} E X) (w : X.Point) :
    Z.closedValue = Z.partition (insert w ∅) fun v => Z.vacuum v := by
  have h := Z.glue ∅ w fun v => (Finset.notMem_empty _ v.2).elim
  rw [ThreeDimensionalQFT.closedValue, ← h]
  congr 1

/-- Non-instance: a theory whose vacuum vanishes at some place has closed value `0` (so no theory
has vanishing vacuum and closed value `1`).
Catalogue: rt-def-3d-arithmetic-quantum-field-theory. -/
theorem ThreeDimensionalQFT.closedValue_eq_zero_of_vacuum {E : Type} [Field E]
    {X : ArithmeticThreeManifold.{0}} (Z : ThreeDimensionalQFT.{0, 0, 0} E X) (w : X.Point)
    (hw : Z.vacuum w = 0) : Z.closedValue = 0 := by
  rw [closedValue_eq_partition_vacuum Z w]
  exact (Z.partition _).map_coord_zero ⟨w, Finset.mem_insert_self w ∅⟩ hw

section FourDimensional

variable {E : Type u} [Field E] {X : ArithmeticThreeManifold.{w}}
  (Z : FourDimensionalQFT.{u, w, u₁} E X)

/-- Filling one puncture: the closed value is isomorphic to the value of `X ∖ {w}` at the vacuum.
Catalogue: rt-def-4-dimensional-arithmetic-quantum-field-theory. -/
theorem FourDimensionalQFT.closedValue_iso_value_vacuum (w : X.Point) :
    Nonempty (Z.closedValue ≅ (Z.value (insert w ∅)).obj fun v => Z.vacuum v) := by
  refine ⟨(Z.glue ∅ w (Finset.notMem_empty w)).app _ ≪≫ eqToIso ?_⟩
  dsimp only [Functor.comp_obj]
  congr 1

/-- Iterated gluing: for every finite link `S` (e.g. a two-point link `{w, w'}`), the closed value
is isomorphic to the value of `X ∖ S` with the vacua placed at all the punctures.
Catalogue: rt-def-4-dimensional-arithmetic-quantum-field-theory. -/
theorem FourDimensionalQFT.closedValue_iso_value_vacua (S : Finset X.Point) :
    Nonempty (Z.closedValue ≅ (Z.value S).obj fun v => Z.vacuum v) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨eqToIso (by
      unfold FourDimensionalQFT.closedValue
      congr 1
      exact Subsingleton.elim _ _)⟩
  | @insert w S hw ih =>
    obtain ⟨e⟩ := ih
    refine ⟨e ≪≫ (Z.glue S w hw).app _ ≪≫ eqToIso ?_⟩
    rw [Functor.comp_obj]
    congr 1
    funext v
    rw [extendByVacuum_obj]
    split_ifs <;> rfl

attribute [local instance] FourDimensionalQFT.preadditive FourDimensionalQFT.linear

/-- If the object at one puncture is zero, then so is the value.
Catalogue: rt-def-4-dimensional-arithmetic-quantum-field-theory. -/
theorem FourDimensionalQFT.isZero_value (S : Finset X.Point) (x : ∀ v : S, Z.cat v) (v : S)
    (h : IsZero (x v)) : IsZero ((Z.value S).obj x) := by
  obtain ⟨L, hL⟩ := Z.exists_multilinear S x x
  rw [IsZero.iff_id_eq_zero, ← (Z.value S).map_id, ← hL]
  exact L.map_coord_zero v (h.eq_of_src _ _)

/-- If the vacuum of one place is a zero object, for example if the category of that place has only
zero objects, then the vector space of `X` is zero.
Catalogue: rt-def-4-dimensional-arithmetic-quantum-field-theory. -/
theorem FourDimensionalQFT.isZero_closedValue (w : X.Point) (h : IsZero (Z.vacuum w)) :
    IsZero Z.closedValue :=
  (isZero_value Z _ _ ⟨w, Finset.mem_insert_self w ∅⟩ h).of_iso
    (closedValue_iso_value_vacuum Z w).some

/-- A scalar that acts on the object at one puncture acts on the value by the same scalar.
Catalogue: rt-def-4-dimensional-arithmetic-quantum-field-theory. -/
theorem FourDimensionalQFT.map_update_smul_id (S : Finset X.Point) (x : ∀ v : S, Z.cat v) (v : S)
    (c : E) :
    (Z.value S).map (X := x) (Y := x) (Function.update (fun v => 𝟙 (x v)) v (c • 𝟙 (x v))) =
      c • 𝟙 _ := by
  obtain ⟨L, hL⟩ := Z.exists_multilinear S x x
  rw [← hL, L.map_update_smul, Function.update_eq_self, hL]
  exact congrArg _ ((Z.value S).map_id x)

end FourDimensional

section Brauer

variable (X : ArithmeticThreeManifold.{0})

/-- The local form `f ↦ f 0 + s f 1` on functions on `Br(F_v)[2] = ℤ/2`; `s = ±1` are the
characters. -/
def charForm (s : ℚ) : (ZMod 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj 0 + s • LinearMap.proj 1

theorem charForm_vacuum (s : ℚ) : charForm s (Pi.single 0 1) = 1 := by
  simp [charForm]

/-- The invertible theory `x ↦ ∏_v (x_v 0 + s x_v 1)` on `X ∖ S`. -/
def prodForm (s : ℚ) (S : Finset X.Point) :
    MultilinearMap ℚ (fun _ : S => ZMod 2 → ℚ) ℚ :=
  (MultilinearMap.mkPiAlgebra ℚ S ℚ).compLinearMap fun _ => charForm s

theorem prodForm_glue (s : ℚ) (S : Finset X.Point) (w : X.Point)
    (x : ∀ _ : S, ZMod 2 → ℚ) :
    prodForm X s (insert w S)
      (fun v => if h : (v : X.Point) ∈ S then x ⟨v, h⟩ else (Pi.single 0 1 : ZMod 2 → ℚ)) =
      prodForm X s S x := by
  let g : X.Point → ℚ := fun p =>
    charForm s (if h : p ∈ S then x ⟨p, h⟩ else (Pi.single 0 1 : ZMod 2 → ℚ))
  change ∏ v : ↥(insert w S), g v = ∏ v : ↥S, charForm s (x v)
  calc ∏ v : ↥(insert w S), g v = ∏ p ∈ insert w S, g p := Finset.prod_coe_sort _ _
    _ = ∏ p ∈ S, g p := (Finset.prod_subset (Finset.subset_insert w S) fun p _ hp => by
          simp only [g, dif_neg hp, charForm_vacuum]).symm
    _ = ∏ v : ↥S, g v := (Finset.prod_coe_sort _ _).symm
    _ = ∏ v : ↥S, charForm s (x v) := Finset.prod_congr rfl fun v _ => by
          simp only [g, dif_pos v.2]

theorem univ_zmod_two : (Finset.univ : Finset (ZMod 2)) = {0, 1} := rfl

theorem prodForm_apply_eq_sum (s : ℚ) (S : Finset X.Point) (x : ∀ _ : S, ZMod 2 → ℚ) :
    prodForm X s S x = ∑ a : S → ZMod 2, s ^ (∑ v, (a v).val) * ∏ v, x v (a v) := by
  have hloc : ∀ v : S, charForm s (x v) = ∑ j : ZMod 2, s ^ j.val * x v j := fun v => by
    rw [univ_zmod_two, Finset.sum_pair (by decide)]
    have h1 : (1 : ZMod 2).val = 1 := rfl
    simp [charForm, h1]
  change ∏ v : S, charForm s (x v) = _
  simp only [hloc, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem half_one_add_neg_one_pow (n : ℕ) :
    (1 / 2 : ℚ) * (1 ^ n + (-1) ^ n) = if (n : ZMod 2) = 0 then 1 else 0 := by
  rw [one_pow]
  split_ifs with h <;> rw [ZMod.natCast_eq_zero_iff_even] at h
  · rw [h.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; norm_num

/-- The 3d `ℤ/2` Brauer-class theory on an arithmetic 3-manifold `X`. -/
def brauerTwo3d : ThreeDimensionalQFT.{0, 0, 0} ℚ X where
  space _ := ModuleCat.of ℚ (ZMod 2 → ℚ)
  vacuum _ := (Pi.single 0 1 : ZMod 2 → ℚ)
  partition S := (1 / 2 : ℚ) • (prodForm X 1 S + prodForm X (-1) S)
  glue S w x := by
    simp only [smul_apply, add_apply]
    rw [prodForm_glue, prodForm_glue]

/-- The 3d value is the sum over the global classes `c ∈ Br(X ∖ S)[2]`, i.e. over the tuples
`c : S → ℤ/2` with `∑ c_v = 0`, of `∏_v f_v(c_v)`. -/
theorem brauerTwo3d_partition_eq_sum (S : Finset X.Point) (x : ∀ _ : S, ZMod 2 → ℚ) :
    (brauerTwo3d X).partition S x =
      ∑ c : S → ZMod 2 with ∑ v, c v = 0, ∏ v, x v (c v) := by
  change (1 / 2 : ℚ) * (prodForm X 1 S x + prodForm X (-1) S x) = _
  rw [prodForm_apply_eq_sum, prodForm_apply_eq_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_mul, ← mul_assoc, half_one_add_neg_one_pow, Nat.cast_sum]
  simp only [ZMod.natCast_val, ZMod.cast_id', id]
  split_ifs <;> simp

section FourDimensional

open ComplementaryLemmas.ArithmeticTheory

/-- The 4d `ℤ/2` Brauer-class theory on an arithmetic 3-manifold `X`: the category of `Spec F_v` is
that of the finite-dimensional vector spaces graded by `Br(F_v)[2] = ℤ/2`, the vacuum is the line in
degree `0`, and the value of `X ∖ S` on graded spaces `V_v` is the direct sum over the global
classes `c ∈ Br(X ∖ S)[2]` of `⨂_v V_v(c_v)`. -/
abbrev brauerTwo4d : FourDimensionalQFT.{0, 0, 0} ℚ X :=
  theory X

/-- The graded line in degree `a`. -/
def line (a : ZMod 2) : GradedSpace ℚ (ZMod 2) :=
  ⟨1, fun _ => a⟩

/-- The objects at the punctures are seen by the value: lines in degrees `a_v` have a value of
dimension one if the `a_v` are the local components of a global class, that is if their sum is zero,
and otherwise the value is zero. -/
theorem finrank_brauerTwo4d_value (S : Finset X.Point) (a : S → ZMod 2) :
    Module.finrank ℚ (((brauerTwo4d X).value S).obj fun v => line (a v)) =
      if ∑ v, a v = 0 then 1 else 0 := by
  have h (s : X.Point → ℕ) : s ∈ classes S (fun v => line (a v)) ↔ s = 0 ∧ ∑ v, a v = 0 := by
    change s ∈ box S (fun _ => 1) ∧ _ ↔ _
    rw [mem_box]
    refine and_congr_left fun _ => ⟨fun h => funext fun p => ?_, fun h => by simp [h]⟩
    by_cases hp : p ∈ S
    · exact Nat.lt_one_iff.1 (h.2 ⟨p, hp⟩)
    · exact h.1 p hp
  change Module.finrank ℚ (span ℚ (classes S fun v => line (a v))) = _
  split_ifs with ha
  · rw [show classes S (fun v => line (a v)) = {0} from
      Set.ext fun s => (h s).trans (and_iff_left ha), finrank_span, Nat.card_unique]
  · rw [show classes S (fun v => line (a v)) = ∅ from
      Set.ext fun s => (h s).trans (iff_of_false (fun h => ha h.2) id), finrank_span,
      Nat.card_of_isEmpty]

end FourDimensional

end Brauer

/-- `ℙ¹_{𝔽₂}`, the arithmetic 3-manifold of `𝔽₂(t)`; its closed points are the places of
`𝔽₂(t)/𝔽₂`. -/
abbrev projectiveLineF2 : ArithmeticThreeManifold.{0} :=
  .curve (ZMod 2) (RatFunc (ZMod 2))

/-- The 3d `ℤ/2` Brauer-class theory (arithmetic Dijkgraaf–Witten type) on `X = ℙ¹_{𝔽₂}`: the
space of `Spec F_v` is `ℚ^{Br(F_v)[2]} = ℚ^{ℤ/2}`, the vacuum of `Spec O_v` is `δ₀` (the unramified
class), and `Z(X ∖ S)(f) = ∑_{c ∈ Br(X ∖ S)[2]} ∏_{v ∈ S} f_v(c_v)`
(`brauerTwo3d_partition_eq_sum`). -/
def qft3BrauerTwo : ThreeDimensionalQFT.{0, 0, 0} ℚ projectiveLineF2 :=
  brauerTwo3d projectiveLineF2

/-- The number of the closed 3-manifold `ℙ¹_{𝔽₂}`: one global class (`Br(ℙ¹)[2] = 0`). -/
theorem qft3BrauerTwo_closedValue : qft3BrauerTwo.closedValue = 1 :=
  (brauerTwo3d_partition_eq_sum projectiveLineF2 ∅ _).trans (by simp)

/-- One puncture: `Z(X ∖ {v})(f) = f 0`, the ramified class at a single place is not global. -/
theorem qft3BrauerTwo_partition_singleton (v : projectiveLineF2.Point)
    (f : ∀ _ : ({v} : Finset projectiveLineF2.Point), ZMod 2 → ℚ) :
    qft3BrauerTwo.partition {v} f = f ⟨v, Finset.mem_singleton_self v⟩ 0 := by
  change (1 / 2 : ℚ) * (∏ u : ↥({v} : Finset projectiveLineF2.Point), charForm 1 (f u) +
    ∏ u : ↥({v} : Finset projectiveLineF2.Point), charForm (-1) (f u)) = _
  rw [Fintype.prod_subsingleton _ ⟨v, Finset.mem_singleton_self v⟩,
    Fintype.prod_subsingleton _ ⟨v, Finset.mem_singleton_self v⟩]
  simp only [charForm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]
  ring

/-- The 4d `ℤ/2` Brauer-class theory on `X = ℙ¹_{𝔽₂}`. -/
def qft4BrauerTwo : FourDimensionalQFT.{0, 0, 0} ℚ projectiveLineF2 :=
  brauerTwo4d projectiveLineF2

/-- The vector space of the closed 3-manifold `ℙ¹_{𝔽₂}` is a line: there is one global class. -/
theorem finrank_qft4BrauerTwo_closedValue : Module.finrank ℚ qft4BrauerTwo.closedValue = 1 :=
  ComplementaryLemmas.ArithmeticTheory.finrank_closedValue _

end ArithmeticQFTSanity

