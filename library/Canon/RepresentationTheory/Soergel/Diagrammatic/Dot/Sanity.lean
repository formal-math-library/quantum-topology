import Canon.RepresentationTheory.Soergel.Diagrammatic.Dot
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Soundness
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for the dots of the Soergel calculus

* Dots join a one-letter sequence to the empty one, raise the degree by one and are not zero.
* For given colour and shift there is one dot in each direction; a dot out of the unit followed
  by the dot of the same colour into the unit is the box of the root; a start dot at a merge
  vertex disappears.
* Identities, trivalent vertices, zero and twice a dot are not dots.
* The example is the symmetric group on three letters permuting the coordinates of `ℚ³`.
-/

noncomputable section

open Module CategoryTheory MonoidalCategory

namespace CoxeterMatrix.Realization.DiagrammaticBottSamelsonCategory.DotSanity

section General

variable {B : Type*} [Finite B] {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W} {hb : P.IsBalanced}
  {hd : P.IsDemazureSurjective} {X Y : DiagrammaticBottSamelsonCategory P cs hb hd}

/-- One of the two ends of a dot is a one-letter sequence and the other the empty sequence. -/
theorem word_of_isDot {f : X ⟶ Y} (hf : IsDot f) :
    ∃ s, (X.word = [s] ∧ Y.word = []) ∨ (X.word = [] ∧ Y.word = [s]) := by
  cases hf with
  | endDot s n => exact ⟨s, Or.inl ⟨rfl, rfl⟩⟩
  | startDot s n => exact ⟨s, Or.inr ⟨rfl, rfl⟩⟩

/-- A dot has degree one. -/
theorem shift_of_isDot {f : X ⟶ Y} (hf : IsDot f) : Y.shift = X.shift + 1 := by
  cases hf <;> rfl

/-- A dot from `B_s(n)` to `B_∅(n + 1)` is the end dot. -/
theorem eq_endDot_of_isDot {f : X ⟶ Y} (hf : IsDot f) {s : B} {n : ℤ} (hX : X = mk [s] n)
    (hY : Y = mk [] (n + 1)) : eqToHom hX.symm ≫ f ≫ eqToHom hY = endDot s n := by
  cases hf with
  | endDot t m =>
    obtain rfl : t = s := List.singleton_inj.1 (congrArg word hX)
    obtain rfl : m = n := congrArg shift hX
    simp
  | startDot t m => exact absurd (congrArg word hX).symm (List.cons_ne_nil _ _)

/-- A dot from `B_∅(n)` to `B_s(n + 1)` is the start dot. -/
theorem eq_startDot_of_isDot {f : X ⟶ Y} (hf : IsDot f) {s : B} {n : ℤ} (hX : X = mk [] n)
    (hY : Y = mk [s] (n + 1)) : eqToHom hX.symm ≫ f ≫ eqToHom hY = startDot s n := by
  cases hf with
  | endDot t m => exact absurd (congrArg word hX) (List.cons_ne_nil _ _)
  | startDot t m =>
    obtain rfl : t = s := List.singleton_inj.1 (congrArg word hY)
    obtain rfl : m = n := congrArg shift hX
    simp

/-- Of colour `s` and shift `n` exactly one dot goes into the unit object. -/
theorem isDot_iff_eq_endDot (s : B) (n : ℤ)
    (f : (mk [s] n : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ mk [] (n + 1)) :
    IsDot f ↔ f = endDot s n :=
  ⟨fun hf => by simpa using eq_endDot_of_isDot hf rfl rfl, fun hf => hf ▸ .endDot s n⟩

/-- Of colour `s` and shift `n` exactly one dot goes out of the unit object. -/
theorem isDot_iff_eq_startDot (s : B) (n : ℤ)
    (f : (mk [] n : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ mk [s] (n + 1)) :
    IsDot f ↔ f = startDot s n :=
  ⟨fun hf => by simpa using eq_startDot_of_isDot hf rfl rfl, fun hf => hf ▸ .startDot s n⟩

/-- The barbell: the start dot of a colour followed by its end dot is the box of the root. -/
theorem startDot_comp_endDot (s : B) :
    (startDot s 0 : (mk [] 0 : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ _) ≫
        endDot s (0 + 1) =
      homMk _ _ (Realization.word [⟨[], .box 2 ⟨_, P.root_mem_doubledIntGrading s⟩, []⟩])
        (Realization.word_mem (by
          simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
            Generator.top, Generator.degree])) := by
  refine homMk_eq_homMk_iff.2 ?_
  rw [← word_append]
  exact relation_mem_relationCombinations (IsDefiningRelation.barbell s)

/-- The merge vertex of colour `s`. -/
def merge (s : B) (n : ℤ) :
    (mk [s, s] n : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ mk [s] (n - 1) :=
  homMk _ _ (Realization.word [⟨[], .merge s, []⟩]) (Realization.word_mem (by
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]))

/-- The start dot is the unit of the merge vertex. -/
theorem startDot_whiskerRight_comp_merge (s : B) :
    (startDot s 0 : (mk [] 0 : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ _) ▷ mk [s] 0 ≫
        merge s ((0 + 1) + 0) =
      eqToHom (congrArg₂ mk (List.nil_append [s]) (by simp [])) := by
  simp only [DiagrammaticBottSamelsonCategory.startDot, merge, homMk_whiskerRight, eqToHom_eq]
  refine homMk_eq_homMk_iff.2 ?_
  simp only [whisker_word, ← word_append]
  exact relation_mem_relationCombinations (IsDefiningRelation.unitLeft s)

/-- A trivalent vertex is not a dot. -/
theorem not_isDot_merge (s : B) (n : ℤ) :
    ¬ IsDot (merge s n : (mk [s, s] n : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ _) :=
  fun hf => by
    obtain ⟨t, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := word_of_isDot hf
    · exact absurd (congrArg List.length h1) (by simp)
    · exact absurd h1 (List.cons_ne_nil _ _)

/-- An identity is not a dot. -/
theorem not_isDot_id : ¬ IsDot (𝟙 X) := fun hf => by
  have := shift_of_isDot hf
  omega

/-- A morphism with a nonzero entry in the localization matrix is not zero. -/
theorem homMk_ne_zero {c : P.LayerAlgebra}
    {hc : c ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)} {e f : List Bool}
    (he : e.length = X.word.length) (hf : f.length = Y.word.length)
    (h0 : matrixEntry cs e f c ≠ 0) : homMk X Y c hc ≠ 0 := fun h1 => by
  have h2 := matrixEntry_eq_zero_of_mem_relationCombinations hd
    (homMk_eq_homMk_iff.1 (h1 : homMk X Y c hc = homMk X Y 0 (zero_mem _))) he hf
  rw [sub_zero] at h2
  exact h0 h2

/-- A dot is not zero. -/
theorem ne_zero_of_isDot {f : X ⟶ Y} (hf : IsDot f) : f ≠ 0 := by
  cases hf with
  | endDot s n =>
    exact homMk_ne_zero (e := [false]) (f := []) rfl rfl (by
      simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, matrixEntry_word, wordEntry,
        Layer.top, Generator.top, List.append_nil, List.length_nil]
      simp only [bitLists, Finset.sum_singleton, Layer.entry_endDot]
      simp [Generator.entry, subexpression, fractionAction_one])
  | startDot s n =>
    exact homMk_ne_zero (e := []) (f := [false]) rfl rfl (by
      simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, matrixEntry_word, wordEntry,
        Layer.top, Generator.top, List.append_nil, List.nil_append, List.length_cons,
        List.length_nil, sum_bitLists_succ]
      simp only [bitLists, Finset.sum_singleton, Layer.entry_startDot]
      simp [Generator.entry, subexpression, fractionAction_one, fractionRoot_ne_zero hd s])

/-- Twice a dot is not a dot. -/
theorem not_isDot_add_self (s : B) (n : ℤ) :
    ¬ IsDot ((endDot s n : (mk [s] n : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ _) +
      endDot s n) := fun hf =>
  ne_zero_of_isDot (.endDot (cs := cs) (hb := hb) (hd := hd) s n)
    (add_eq_left.1 ((isDot_iff_eq_endDot s n _).1 hf))

/-- The zero morphism is not a dot. -/
theorem not_isDot_zero : ¬ IsDot (0 : X ⟶ Y) := fun hf => ne_zero_of_isDot hf rfl

end General

section TypeA

/-- The linear form `x_s - x_(s+1)` on `ℚ³`. -/
def coordinateDifference (s : Fin 2) : Dual ℚ (Fin 3 → ℚ) :=
  (LinearMap.proj s.castSucc : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) - LinearMap.proj s.succ

/-- The form `x_s - x_(s+1)` subtracts the two coordinates. -/
theorem coordinateDifference_apply (s : Fin 2) (v : Fin 3 → ℚ) :
    coordinateDifference s v = v s.castSucc - v s.succ := rfl

/-- The simple transposition `s` of `Fin 3` permutes the coordinates of `ℚ³`: its coroot is
`e_s - e_(s+1)` and its root `x_s - x_(s+1)`. -/
def permutationRealization : (CoxeterMatrix.A 2).Realization ℚ (Fin 3 → ℚ) where
  coroot s := Pi.single s.castSucc 1 - Pi.single s.succ 1
  root := coordinateDifference
  root_coroot s := by fin_cases s <;> simp [coordinateDifference_apply] <;> norm_num
  isLiftable i j := by
    refine LinearMap.ext fun v => funext fun r => ?_
    fin_cases i <;> fin_cases j <;> fin_cases r <;>
      simp [CoxeterMatrix.A, pow_succ, preReflection_apply, coordinateDifference_apply]
  twoColorQuantum_eq_zero s t hst _ := by
    fin_cases s <;> fin_cases t <;>
      first
        | exact absurd rfl hst
        | simp [CoxeterMatrix.A, twoColorQuantum, coordinateDifference_apply]

/-- The permutation realization is balanced. -/
theorem isBalanced_permutationRealization : permutationRealization.IsBalanced :=
  fun s t hst _ _ => by
    fin_cases s <;> fin_cases t <;>
      first
        | exact absurd rfl hst
        | simp [CoxeterMatrix.A, twoColorQuantum, permutationRealization, coordinateDifference_apply]

/-- The permutation realization is Demazure surjective. -/
theorem isDemazureSurjective_permutationRealization :
    permutationRealization.IsDemazureSurjective := fun s =>
  ⟨fun c => ⟨Pi.single s.castSucc c, by
      fin_cases s <;> simp [permutationRealization, coordinateDifference_apply]⟩,
    fun c => ⟨c • LinearMap.proj s.castSucc, by
      fin_cases s <;> simp [permutationRealization, coordinateDifference_apply]⟩⟩

/-- Colours `0`, `1` of type `A₂`: there are dots, and a dot of one colour is no morphism out of
the other colour. -/
theorem exists_isDot_typeA (s : Fin 2) :
    ∃ X Y : DiagrammaticBottSamelsonCategory permutationRealization
        (CoxeterMatrix.A 2).toCoxeterSystem isBalanced_permutationRealization
        isDemazureSurjective_permutationRealization,
      ∃ f : X ⟶ Y, IsDot f ∧ X.word = [s] ∧ Y.word = [] ∧ f ≠ 0 :=
  ⟨_, _, endDot s 0, .endDot s 0, rfl, rfl, ne_zero_of_isDot (.endDot s 0)⟩

end TypeA

end CoxeterMatrix.Realization.DiagrammaticBottSamelsonCategory.DotSanity

end
