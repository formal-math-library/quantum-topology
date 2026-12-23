/-
Tests for the Temperley–Lieb fusion categories.
-/
import Canon.TemperleyLieb.FusionCategory
import Canon.Lemmas.TemperleyLieb.EnvelopeFusion
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the Temperley–Lieb fusion categories

The loop value `d = -A² - A⁻²` at `A = 1` and `A = i`, its product with `A²`, and the vanishing
of the Chebyshev value `Δ (r - 1)` at `d` when `A ^ 4` is a primitive root of unity of order `r`;
the members of the ideal of negligible morphisms are the matrices with negligible entries, so
that two matrices have the same class exactly when their entries differ by negligible morphisms
of the Temperley–Lieb category; the functor `proj` from the completed category is surjective on
objects and on morphisms; a closed loop is worth `d`; the unit object is `V_0`, the object
`simple A 0`, and is not zero, for every `A`. When `A ^ 4` is a primitive root of unity of order `r ≥ 2`: the category is semisimple, the
objects `V_0, …, V_{r-2}` are simple with scalar endomorphisms, pairwise non-isomorphic, and
every simple object is isomorphic to one of them; `V_{r-1}` is a zero object although the
Jones–Wenzl idempotent on `r - 1` strands exists; for `r ≥ 3` the fusion rules of the source
hold, and in particular `V_{r-2} ⊗ V_{r-2}` is the unit object `V_0`; for `r = 2`, the degenerate
case, every simple object is isomorphic to `V_0`.
-/

namespace TemperleyLiebB.FusionCategorySanity

open CategoryTheory MonoidalCategory Limits CategoryTheory.Semisimple

universe u

/-! ### The loop value -/

/-- Value. At `A = 1` the loop value is `-2`. -/
theorem loopValue_one : fusionCat.loopValue 1 = -2 := by
  norm_num [fusionCat.loopValue]

/-- Value. At `A = i` the loop value is `2`. -/
theorem loopValue_I : fusionCat.loopValue Complex.I = 2 := by
  norm_num [fusionCat.loopValue]

/-- The loop value is `-(A ^ 4 + 1) / A ^ 2`: it is the sum of `q = -A ^ 2` and its inverse. -/
theorem loopValue_mul_sq (A : ℂ) (hA : A ≠ 0) : fusionCat.loopValue A * A ^ 2 = -(A ^ 4 + 1) := by
  unfold fusionCat.loopValue
  field_simp
  ring

/-- When `A ^ 4` is a primitive root of unity of order `r ≥ 2`, the Chebyshev values
`Δ 0, …, Δ (r - 2)` at the loop value do not vanish: up to sign they are the quantum integers
`[1], …, [r - 1]`. -/
theorem eval_S_loopValue_ne_zero {A : ℂ} {r : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A ^ 4) r) (n : ℕ) (hn : n < r - 1) :
    (Polynomial.Chebyshev.S ℂ n).eval (fusionCat.loopValue A) ≠ 0 := by
  have hA0 : A ≠ 0 := fun h => hA.ne_zero (by omega) (by rw [h]; norm_num)
  have h1 : -A ^ 2 * -(A ^ 2)⁻¹ = 1 := by field_simp
  have h2 : IsPrimitiveRoot ((-A ^ 2) ^ 2) r := by
    have e : (-A ^ 2) ^ 2 = A ^ 4 := by ring
    rw [e]
    exact hA
  have h := eval_S_ne_zero_of_lt_pred h1 h2 hr n hn
  have e : fusionCat.loopValue A = -A ^ 2 + -(A ^ 2)⁻¹ := by unfold fusionCat.loopValue; ring
  rw [e]
  exact h

/-- When `A ^ 4` is a primitive root of unity of order `r ≥ 2`, the Chebyshev value `Δ (r - 1)`
at the loop value vanishes: the quantum integer `[r]` is zero. -/
theorem eval_S_loopValue_eq_zero {A : ℂ} {r : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A ^ 4) r) :
    (Polynomial.Chebyshev.S ℂ ((r - 1 : ℕ) : ℤ)).eval (fusionCat.loopValue A) = 0 := by
  have hA0 : A ≠ 0 := fun h => hA.ne_zero (by omega) (by rw [h]; norm_num)
  have h1 : -A ^ 2 * -(A ^ 2)⁻¹ = 1 := by field_simp
  have h2 : IsPrimitiveRoot ((-A ^ 2) ^ 2) r := by
    have e : (-A ^ 2) ^ 2 = A ^ 4 := by ring
    rw [e]
    exact hA
  have h := eval_S_natPred_eq_zero h1 h2 hr
  have e : fusionCat.loopValue A = -A ^ 2 + -(A ^ 2)⁻¹ := by unfold fusionCat.loopValue; ring
  rw [e]
  exact h

/-! ### The negligible morphisms and the quotient functor -/

/-- The functor from the idempotent completion of the Temperley–Lieb category with direct sums
added to the Temperley–Lieb fusion category: the identity on objects, and on morphisms the
passage to classes modulo the negligible morphisms. -/
noncomputable def proj (A : ℂ) :
    Mat_ (Idempotents.Karoubi (TLCat ℂ (fusionCat.loopValue A))) ⥤ fusionCat A :=
  (fusionCat.negligible ℂ (fusionCat.loopValue A)).quotientFunctor

/-- The object `V_a` of the Temperley–Lieb fusion category: the class of the one-member family
of the object `(a, p_a)` of the idempotent completion, where `p_a` is the Jones–Wenzl idempotent
on `a` strands. -/
noncomputable def simple (A : ℂ) (a : ℕ) : fusionCat A :=
  (proj A).obj ((Mat_.embedding _).obj (jwKaroubi ℂ (fusionCat.loopValue A) a))

/-- The members of the ideal of negligible morphisms are the matrices all of whose entries are
negligible morphisms of the Temperley–Lieb category: the entry is a morphism `x` from `m` to `n`
points, and it is negligible when the Markov trace of `y ≫ x` vanishes for every `y`. -/
theorem mem_negligible_iff {k : Type u} [Field k] {δ : k}
    {M N : Mat_ (Idempotents.Karoubi (TLCat k δ))} (F : M ⟶ N) :
    F ∈ (fusionCat.negligible k δ).hom M N ↔ ∀ i j, IsNegligible k δ (F i j).f :=
  forall_sum_markovTrace_comp_eq_zero_iff F

/-- Two matrices of morphisms have the same class in the Temperley–Lieb fusion category exactly
when their entries differ by negligible morphisms of the Temperley–Lieb category. -/
theorem proj_map_eq_iff (A : ℂ)
    {M N : Mat_ (Idempotents.Karoubi (TLCat ℂ (fusionCat.loopValue A)))} (F G : M ⟶ N) :
    (proj A).map F = (proj A).map G ↔
      ∀ i j, IsNegligible ℂ (fusionCat.loopValue A) ((F i j).f - (G i j).f) := by
  have h := (fusionCat.negligible ℂ (fusionCat.loopValue A)).quotientFunctor_map_eq_iff F G
  have e : ∀ i j, ((F - G) i j).f = (F i j).f - (G i j).f := fun i j =>
    map_sub (Idempotents.Karoubi.inclusionHom (M.X i) (N.X j)) (F i j) (G i j)
  refine h.trans ((mem_negligible_iff (F - G)).trans ?_)
  exact forall_congr' fun i => forall_congr' fun j => by rw [e]

/-- Every object of the Temperley–Lieb fusion category is a finite family of objects of the
idempotent completion of the Temperley–Lieb category. -/
theorem proj_obj_surjective (A : ℂ) : Function.Surjective (proj A).obj :=
  (fusionCat.negligible ℂ (fusionCat.loopValue A)).quotientFunctor_obj_surjective

/-- Every morphism of the Temperley–Lieb fusion category is the class of a matrix of
morphisms. -/
theorem proj_map_surjective (A : ℂ)
    (M N : Mat_ (Idempotents.Karoubi (TLCat ℂ (fusionCat.loopValue A)))) :
    Function.Surjective ((proj A).map : (M ⟶ N) → _) :=
  (fusionCat.negligible ℂ (fusionCat.loopValue A)).quotientFunctor_map_surjective M N

/-- A closed loop is worth `d`: the class of a cup followed by a cap, an endomorphism of the
object `0` of the Temperley–Lieb category, is the loop value times the identity. -/
theorem proj_map_cup_comp_cap (A : ℂ) (c : Diagram 0 2) (d : Diagram 2 0) :
    (proj A).map ((Mat_.embedding _).map ((Idempotents.toKaroubi _).map
      ((Finsupp.single c 1 : TLCat.obj ℂ (fusionCat.loopValue A) 0 ⟶ TLCat.obj ℂ (fusionCat.loopValue A) 2) ≫
        (Finsupp.single d 1 : TLCat.obj ℂ (fusionCat.loopValue A) 2 ⟶
          TLCat.obj ℂ (fusionCat.loopValue A) 0)))) =
      fusionCat.loopValue A • 𝟙 _ := by
  have h : ∀ (c : Diagram 0 2) (d : Diagram 2 0), c.comp d = Diagram.id 0 ∧ c.loops d = 1 := by
    decide
  have h1 : (Finsupp.single c 1 : TLCat.obj ℂ (fusionCat.loopValue A) 0 ⟶
      TLCat.obj ℂ (fusionCat.loopValue A) 2) ≫
      (Finsupp.single d 1 : TLCat.obj ℂ (fusionCat.loopValue A) 2 ⟶
        TLCat.obj ℂ (fusionCat.loopValue A) 0) =
      fusionCat.loopValue A • 𝟙 (TLCat.obj ℂ (fusionCat.loopValue A) 0) := by
    refine (compose_single_single (fusionCat.loopValue A) c d 1 1).trans ?_
    rw [(h c d).1, (h c d).2]
    show Finsupp.single (Diagram.id 0) (1 * 1 * fusionCat.loopValue A ^ 1) =
      fusionCat.loopValue A • Finsupp.single (Diagram.id 0) (1 : ℂ)
    simp
  have h2 : (Idempotents.toKaroubi (TLCat ℂ (fusionCat.loopValue A))).map
      (fusionCat.loopValue A • 𝟙 (TLCat.obj ℂ (fusionCat.loopValue A) 0)) =
      fusionCat.loopValue A • 𝟙 ((Idempotents.toKaroubi _).obj (TLCat.obj ℂ (fusionCat.loopValue A) 0)) :=
    Idempotents.Karoubi.hom_ext _ _ rfl
  rw [h1, h2]
  exact (envelopeFunctor_map_smul (fusionCat.negligible ℂ (fusionCat.loopValue A)) (fusionCat.loopValue A)
    (𝟙 _)).trans (congrArg (fusionCat.loopValue A • ·)
      ((envelopeFunctor (fusionCat.negligible ℂ (fusionCat.loopValue A))).map_id _))

/-! ### The unit object -/

/-- For every `A` the object `V_0` is the unit object. -/
theorem nonempty_simple_zero_iso_unit (A : ℂ) :
    Nonempty (simple A 0 ≅ 𝟙_ (fusionCat A)) := by
  have h : simple A 0 = 𝟙_ (fusionCat A) := by
    unfold simple
    rw [jwKaroubi_zero]
    rfl
  exact ⟨eqToIso h⟩

/-- For every `A` the unit object is not a zero object: the identity of the object `0` of the
Temperley–Lieb category has trace `1`, so it is not negligible. -/
theorem id_unit_ne_zero (A : ℂ) : 𝟙 (𝟙_ (fusionCat A)) ≠ 0 :=
  id_tensorUnit_envelopeQuotient_ne_zero (fusionCat.negligible ℂ (fusionCat.loopValue A))
    fun F => mem_negligible_iff F

/-! ### The simple objects at a root of unity -/

section Root

variable {A : ℂ} {r : ℕ}

/-- When `A ^ 4` is a primitive root of unity of order `r ≥ 2`, the objects `V_0, …, V_{r-2}`
form a Hom-orthogonal family of nonzero objects, and every object is a finite direct sum of
members of the family. -/
theorem exists_homOrthogonal_simple (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A ^ 4) r) :
    ∃ _ : HomOrthogonal (fun i : Fin (r - 1) => simple A i),
      (∀ (i : Fin (r - 1)) (g : simple A i ⟶ simple A i),
        ∃ c : ℂ, g = c • 𝟙 _) ∧
      (∀ i : Fin (r - 1), 𝟙 (simple A i) ≠ 0) ∧
      ∀ Y : fusionCat A, Nonempty (Decomposition
        (fun i : Fin (r - 1) => simple A i) Y) :=
  envelopeQuotient_schur (fusionCat.negligible ℂ (fusionCat.loopValue A))
    (fun F => mem_negligible_iff F) (r - 1)
    (fun l hl => eval_S_loopValue_ne_zero hr hA l hl) (eval_S_loopValue_eq_zero hr hA)

/-- When `A ^ 4` is a primitive root of unity of order `r ≥ 2`, the Temperley–Lieb fusion
category is semisimple. -/
theorem isSemisimple_fusionCat (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A ^ 4) r) :
    TensorCat.IsSemisimple (fusionCat A) := by
  obtain ⟨o, hsc, hne, hdec⟩ := exists_homOrthogonal_simple hr hA
  exact (isSemisimple_of_forall_decomposition o hsc hne hdec).1

/-- When `A ^ 4` is a primitive root of unity of order `r ≥ 2`, the objects `V_0, …, V_{r-2}` are
simple. -/
theorem simple_simple (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A ^ 4) r) (a : ℕ) (ha : a ≤ r - 2) :
    Simple (simple A a) := by
  obtain ⟨o, hsc, hne, hdec⟩ := exists_homOrthogonal_simple hr hA
  exact (isSemisimple_of_forall_decomposition o hsc hne hdec).2.1 ⟨a, by omega⟩

/-- The endomorphisms of the objects `V_0, …, V_{r-2}` are the scalars. -/
theorem exists_eq_smul_id (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A ^ 4) r) (a : ℕ) (ha : a ≤ r - 2)
    (g : simple A a ⟶ simple A a) : ∃ c : ℂ, g = c • 𝟙 _ := by
  obtain ⟨o, hsc, hne, hdec⟩ := exists_homOrthogonal_simple hr hA
  exact hsc ⟨a, by omega⟩ g

/-- The objects `V_0, …, V_{r-2}` are pairwise non-isomorphic. -/
theorem eq_of_nonempty_simple_iso (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A ^ 4) r) (a b : ℕ)
    (ha : a ≤ r - 2) (hb : b ≤ r - 2)
    (h : Nonempty (simple A a ≅ simple A b)) : a = b := by
  obtain ⟨o, hsc, hne, hdec⟩ := exists_homOrthogonal_simple hr hA
  exact congrArg Fin.val ((isSemisimple_of_forall_decomposition o hsc hne hdec).2.2.1
    ⟨a, by omega⟩ ⟨b, by omega⟩ h)

/-- Every simple object is isomorphic to one of `V_0, …, V_{r-2}`: there are exactly `r - 1`
simple objects up to isomorphism. -/
theorem exists_iso_simple_of_simple (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A ^ 4) r)
    (Y : fusionCat A) (hY : Simple Y) :
    ∃ a : ℕ, a ≤ r - 2 ∧ Nonempty (Y ≅ simple A a) := by
  obtain ⟨o, hsc, hne, hdec⟩ := exists_homOrthogonal_simple hr hA
  obtain ⟨i, hi⟩ := (isSemisimple_of_forall_decomposition o hsc hne hdec).2.2.2 Y hY
  exact ⟨i, by have := i.2; omega, hi⟩

/-- The object `V_{r-1}` is a zero object: the Jones–Wenzl idempotent on `r - 1` strands exists
but its trace vanishes, so it is negligible. -/
theorem isZero_simple_pred (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A ^ 4) r) :
    IsZero (simple A (r - 1)) :=
  isZero_envelopeFunctor_obj_jwKaroubi (fusionCat.negligible ℂ (fusionCat.loopValue A))
    (fun F => mem_negligible_iff F) (r - 1)
    (fun l hl => eval_S_loopValue_ne_zero hr hA l hl) (eval_S_loopValue_eq_zero hr hA)

/-- A non-example: the object `V_{r-1}` is not simple. -/
theorem not_simple_simple_pred (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A ^ 4) r) :
    ¬ Simple (simple A (r - 1)) := fun _ =>
  Simple.not_isZero (simple A (r - 1)) (isZero_simple_pred hr hA)

/-- **The fusion rules.** When `A ^ 4` is a primitive root of unity of order `r ≥ 3`, for
`a, b ≤ r - 2` the tensor product `V_a ⊗ V_b` is the direct sum of the `V_c`, each once, over
`c = |a - b|, |a - b| + 2, …` up to `min (a + b, 2 (r - 2) - a - b)`. -/
theorem fusion_rule (hr : 3 ≤ r) (hA : IsPrimitiveRoot (A ^ 4) r) (a b : ℕ) (ha : a ≤ r - 2)
    (hb : b ≤ r - 2) :
    ∃ B : Bicone
        (fun c : {c : ℕ // |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
            (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * ((r - 2 : ℕ) : ℤ) - (a : ℤ) - (b : ℤ)) ∧
            (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} => simple A c.1),
      Nonempty B.IsBilimit ∧
        Nonempty (simple A a ⊗ simple A b ≅ B.pt) := by
  have e : r - 2 + 1 = r - 1 := by omega
  exact envelopeQuotient_fusion (fusionCat.negligible ℂ (fusionCat.loopValue A))
    (fun F => mem_negligible_iff F) (r - 2) (by omega)
    (fun l hl => eval_S_loopValue_ne_zero (by omega) hA l (by omega))
    (by rw [e]; exact eval_S_loopValue_eq_zero (by omega) hA) a b ha hb

/-- When `A ^ 4` is a primitive root of unity of order `r ≥ 3`, the last simple object is
invertible: `V_{r-2} ⊗ V_{r-2}` is the unit object `V_0`, the sum in the fusion rules having the
single term `c = 0`. -/
theorem nonempty_simple_last_tensor_self_iso (hr : 3 ≤ r) (hA : IsPrimitiveRoot (A ^ 4) r) :
    Nonempty (simple A (r - 2) ⊗ simple A (r - 2) ≅ simple A 0) := by
  obtain ⟨B, ⟨hB⟩, ⟨e⟩⟩ := fusion_rule hr hA (r - 2) (r - 2) le_rfl le_rfl
  let j0 : {c : ℕ // |((r - 2 : ℕ) : ℤ) - ((r - 2 : ℕ) : ℤ)| ≤ (c : ℤ) ∧
      (c : ℤ) ≤ min (((r - 2 : ℕ) : ℤ) + ((r - 2 : ℕ) : ℤ))
        (2 * ((r - 2 : ℕ) : ℤ) - ((r - 2 : ℕ) : ℤ) - ((r - 2 : ℕ) : ℤ)) ∧
      (c : ℤ) ≡ ((r - 2 : ℕ) : ℤ) + ((r - 2 : ℕ) : ℤ) [ZMOD 2]} :=
    ⟨0, by simp, by simp; omega, by unfold Int.ModEq; omega⟩
  let _ : Unique {c : ℕ // |((r - 2 : ℕ) : ℤ) - ((r - 2 : ℕ) : ℤ)| ≤ (c : ℤ) ∧
      (c : ℤ) ≤ min (((r - 2 : ℕ) : ℤ) + ((r - 2 : ℕ) : ℤ))
        (2 * ((r - 2 : ℕ) : ℤ) - ((r - 2 : ℕ) : ℤ) - ((r - 2 : ℕ) : ℤ)) ∧
      (c : ℤ) ≡ ((r - 2 : ℕ) : ℤ) + ((r - 2 : ℕ) : ℤ) [ZMOD 2]} :=
    ⟨⟨j0⟩, fun j => Subtype.ext (by have := j.2.2.1; change j.1 = 0; omega)⟩
  have ht : B.π j0 ≫ B.ι j0 = 𝟙 B.pt := by
    have h := CategoryTheory.Limits.IsBilimit.total hB
    rwa [Fintype.sum_unique] at h
  exact ⟨e ≪≫ ⟨B.π j0, B.ι j0, ht, bicone_ι_π_self B j0⟩⟩

/-- The degenerate case: when `A ^ 4 = -1`, a primitive root of unity of order `2`, the loop
value is `0`. -/
theorem loopValue_eq_zero (hA : A ^ 4 = -1) : fusionCat.loopValue A = 0 := by
  have hA0 : A ≠ 0 := fun h => by rw [h] at hA; norm_num at hA
  have h := loopValue_mul_sq A hA0
  rw [hA, neg_add_cancel, neg_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hA0)

/-- The degenerate case: when `A ^ 4` is a primitive root of unity of order `2`, every simple
object is isomorphic to the unit object `V_0`. -/
theorem nonempty_iso_unit_of_simple (hA : IsPrimitiveRoot (A ^ 4) 2) (Y : fusionCat A)
    (hY : Simple Y) : Nonempty (Y ≅ 𝟙_ (fusionCat A)) := by
  obtain ⟨a, ha, ⟨e⟩⟩ := exists_iso_simple_of_simple (le_refl 2) hA Y hY
  obtain rfl : a = 0 := by omega
  obtain ⟨e'⟩ := nonempty_simple_zero_iso_unit A
  exact ⟨e ≪≫ e'⟩

end Root

end TemperleyLiebB.FusionCategorySanity
