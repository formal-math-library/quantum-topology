/-
Tests for the central projections of a string algebra.
-/
import Canon.Published3.GraphAlgebra.StringProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases

/-!
# Tests for the central projections of a string algebra

For partial isometries with orthogonal ranges the strings multiply as matrix units, and
`stringProjection s a v n` is the unit of their matrix algebra for the last vertex `v`.
-/

namespace Published3.StringProjectionSanity

open Quiver

variable {V A : Type*} [Quiver V] [Ring A] [StarRing A] {s : ∀ {v w : V}, (v ⟶ w) → A} {p : V → A}

/-- The edges of the graph act by partial isometries: an edge from `v` to `w` has the initial
projection `p w`, its range lies in that of `p v`, and different edges from `v` have orthogonal
ranges. -/
structure IsFamily (s : ∀ {v w : V}, (v ⟶ w) → A) (p : V → A) : Prop where
  proj_mul : ∀ {v w : V} (e : v ⟶ w), p v * s e = s e
  mul_proj : ∀ {v w : V} (e : v ⟶ w), s e * p w = s e
  star_mul : ∀ {v w : V} (e : v ⟶ w), star (s e) * s e = p w
  star_mul_of_ne : ∀ {v w w' : V} (e : v ⟶ w) (f : v ⟶ w'),
    (⟨w, e⟩ : Σ w, v ⟶ w) ≠ ⟨w', f⟩ → star (s e) * s f = 0

/-- A walk acts by a partial isometry. -/
theorem star_weight_mul (hs : IsFamily s p) {a b c : V} (ξ : Path a b) (f : b ⟶ c) :
    star (ξ.weight s) * (ξ.weight s * s f) = s f := by
  induction ξ generalizing c with
  | nil => simp
  | cons ξ e ih =>
    calc star ((ξ.cons e).weight s) * ((ξ.cons e).weight s * s f)
        = star (s e) * (star (ξ.weight s) * (ξ.weight s * s e)) * s f := by
          simp only [Path.weight_cons, star_mul, mul_assoc]
      _ = s f := by rw [ih, hs.star_mul, hs.proj_mul]

/-- Different walks with the same number of steps from one vertex have orthogonal ranges. -/
theorem star_weight_mul_of_ne (hs : IsFamily s p) {a b c : V} (ξ : Path a b) (η : Path a c)
    (h : ξ.length = η.length) (hne : (⟨b, ξ⟩ : Σ b, Path a b) ≠ ⟨c, η⟩) :
    star (ξ.weight s) * η.weight s = 0 := by
  induction ξ generalizing c with
  | nil =>
    cases η with
    | nil => exact absurd rfl hne
    | cons η f => simp at h
  | @cons b b' ξ e ih =>
    cases η with
    | nil => simp at h
    | @cons c _ η f =>
      rw [Path.weight_cons, Path.weight_cons, star_mul]
      by_cases h' : (⟨b, ξ⟩ : Σ b, Path a b) = ⟨c, η⟩
      · cases h'
        rw [mul_assoc, star_weight_mul hs]
        exact hs.star_mul_of_ne e f fun h'' => hne (by cases h''; rfl)
      · rw [mul_assoc, ← mul_assoc (star (ξ.weight s)), ih η (by simpa using h) h', zero_mul,
          mul_zero]

/-- A walk with at least one step acts by a partial isometry whose initial projection is that of
its last vertex. -/
theorem weight_mul_proj (hs : IsFamily s p) {a b : V} (ξ : Path a b) (h : ξ.length ≠ 0) :
    star (ξ.weight s) * ξ.weight s = p b ∧ ξ.weight s * p b = ξ.weight s := by
  cases ξ with
  | nil => simp at h
  | cons ξ e =>
    refine ⟨?_, by rw [Path.weight_cons, mul_assoc, hs.mul_proj]⟩
    rw [Path.weight_cons, star_mul, mul_assoc, star_weight_mul hs, hs.star_mul]

/-- The strings of positive length multiply as matrix units: `(ξ, η) (η, ζ) = (ξ, ζ)`. -/
theorem string_mul_string (hs : IsFamily s p) {a b : V} (ξ η ζ : Path a b) (hξ : ξ.length ≠ 0)
    (hη : η.length ≠ 0) :
    ξ.weight s * star (η.weight s) * (η.weight s * star (ζ.weight s)) =
      ξ.weight s * star (ζ.weight s) := by
  rw [mul_assoc, ← mul_assoc (star _), (weight_mul_proj hs η hη).1, ← mul_assoc,
    (weight_mul_proj hs ξ hξ).2]

/-- The product `(ξ, η) (ξ', η')` of two strings of the same length is `0` for `ξ' ≠ η`. -/
theorem string_mul_string_of_ne (hs : IsFamily s p) {a b c : V} (ξ η : Path a b) (ξ' η' : Path a c)
    (h : η.length = ξ'.length) (hne : (⟨b, η⟩ : Σ b, Path a b) ≠ ⟨c, ξ'⟩) :
    ξ.weight s * star (η.weight s) * (ξ'.weight s * star (η'.weight s)) = 0 := by
  rw [mul_assoc, ← mul_assoc (star _), star_weight_mul_of_ne hs η ξ' h hne, zero_mul, mul_zero]

variable {a v w : V} {n : ℕ}

/-- The projection is self-adjoint. -/
theorem star_stringProjection : star (stringProjection s a v n) = stringProjection s a v n := by
  refine ((starAddEquiv (R := A)).map_finsum _).trans (finsum_congr fun ξ => ?_)
  simp

/-- The projection for `v` fixes the walks with the last vertex `v`. -/
theorem stringProjection_mul_weight (hs : IsFamily s p)
    [Finite {ξ : Path a v // ξ.length = n}] (ξ : Path a v) (h : ξ.length = n) :
    stringProjection s a v n * ξ.weight s = ξ.weight s := by
  have := Fintype.ofFinite {ξ : Path a v // ξ.length = n}
  rw [stringProjection, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.sum_eq_single ⟨ξ, h⟩]
  · rcases eq_or_ne ξ.length 0 with h0 | h0
    · cases ξ with
      | nil => simp
      | cons ξ e => simp at h0
    · obtain ⟨h1, h2⟩ := weight_mul_proj hs ξ h0
      rw [mul_assoc, h1, h2]
  · rintro ⟨η, hη⟩ - hne
    rw [mul_assoc, star_weight_mul_of_ne hs η ξ (hη.trans h.symm) fun h' => hne (by cases h'; rfl),
      mul_zero]
  · simp

/-- The projection for `v` is `0` on the walks with another last vertex. -/
theorem stringProjection_mul_weight_of_ne (hs : IsFamily s p)
    [Finite {ξ : Path a v // ξ.length = n}] (hv : w ≠ v) (ξ : Path a w) (h : ξ.length = n) :
    stringProjection s a v n * ξ.weight s = 0 := by
  have := Fintype.ofFinite {ξ : Path a v // ξ.length = n}
  rw [stringProjection, finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_eq_zero fun η _ => ?_
  rw [mul_assoc, star_weight_mul_of_ne hs η.1 ξ (η.2.trans h.symm) fun h' => hv (by cases h'; rfl),
    mul_zero]

/-- The projection for `v` is central: it fixes the strings with the last vertex `v` from both
sides, and the product with the other strings is `0` from both sides. -/
theorem stringProjection_central (hs : IsFamily s p) [Finite {ξ : Path a v // ξ.length = n}]
    (ξ η : Path a w) (hξ : ξ.length = n) (hη : η.length = n) :
    stringProjection s a v n * (ξ.weight s * star (η.weight s)) =
      ξ.weight s * star (η.weight s) * stringProjection s a v n := by
  rw [← mul_assoc, mul_assoc _ _ (stringProjection s a v n), ← star_stringProjection (s := s),
    ← star_mul, star_stringProjection]
  rcases eq_or_ne w v with rfl | hv
  · rw [stringProjection_mul_weight hs ξ hξ, stringProjection_mul_weight hs η hη]
  · rw [stringProjection_mul_weight_of_ne hs hv ξ hξ, stringProjection_mul_weight_of_ne hs hv η hη,
      star_zero, zero_mul, mul_zero]

/-- The projection is an idempotent. -/
theorem stringProjection_mul_self (hs : IsFamily s p) [Finite {ξ : Path a v // ξ.length = n}] :
    stringProjection s a v n * stringProjection s a v n = stringProjection s a v n := by
  have := Fintype.ofFinite {ξ : Path a v // ξ.length = n}
  have h : stringProjection s a v n =
      ∑ ξ : {ξ : Path a v // ξ.length = n}, ξ.1.weight s * star (ξ.1.weight s) :=
    finsum_eq_sum_of_fintype _
  conv_lhs => rw [h, Finset.mul_sum, ← h]
  rw [h]
  exact Finset.sum_congr rfl fun ξ _ => by
    rw [← mul_assoc, ← h, stringProjection_mul_weight hs ξ.1 ξ.2]

/-- A walk of `n + 1` steps is a walk of `n` steps and an edge. -/
theorem bijective_cons (a w : V) (n : ℕ) : Function.Bijective
    fun x : Σ v, {ξ : Path a v // ξ.length = n} × (v ⟶ w) =>
      (⟨x.2.1.1.cons x.2.2, congrArg (· + 1) x.2.1.2⟩ : {ξ : Path a w // ξ.length = n + 1}) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, ⟨ξ, hξ⟩, e⟩ ⟨v', ⟨η, hη⟩, f⟩ h
    cases h
    rfl
  · rintro ⟨ξ, h⟩
    cases ξ with
    | nil => simp at h
    | cons ξ e => exact ⟨⟨_, ⟨ξ, by simpa using h⟩, e⟩, rfl⟩

/-- On a finite graph there are finitely many walks of `n` steps from `a` to `v`. -/
theorem finite_walk [Finite V] [∀ v w : V, Finite (v ⟶ w)] (a v : V) (n : ℕ) :
    Finite {ξ : Path a v // ξ.length = n} := by
  induction n generalizing v with
  | zero =>
    have : Subsingleton {ξ : Path a v // ξ.length = 0} := ⟨fun ξ η => by
      obtain ⟨ξ, hξ⟩ := ξ
      obtain rfl := Path.eq_of_length_zero ξ hξ
      exact Subtype.ext ((Path.eq_nil_of_length_zero ξ hξ).trans
        (Path.eq_nil_of_length_zero η.1 η.2).symm)⟩
    infer_instance
  | succ n ih => exact Finite.of_surjective _ (bijective_cons a v n).2

/-- If the ranges of the edges from every vertex fill its projection, the projections for walks of
`n + 1` steps add up to that of the first vertex. -/
theorem sum_stringProjection (hs : IsFamily s p) [Fintype V] [∀ v w : V, Fintype (v ⟶ w)]
    (hsum : ∀ v, ∑ w, ∑ e : v ⟶ w, s e * star (s e) = p v) :
    ∑ v, stringProjection s a v (n + 1) = p a := by
  have := fun n v => finite_walk a v n
  have := fun n v => Fintype.ofFinite {ξ : Path a v // ξ.length = n}
  have h1 : ∀ n, ∑ w, stringProjection s a w (n + 1) =
      ∑ v, ∑ ξ : {ξ : Path a v // ξ.length = n}, ξ.1.weight s * p v * star (ξ.1.weight s) := by
    intro n
    have h2 : ∀ w, stringProjection s a w (n + 1) =
        ∑ v, ∑ ξ : {ξ : Path a v // ξ.length = n}, ∑ e : v ⟶ w,
          ξ.1.weight s * (s e * star (s e)) * star (ξ.1.weight s) := by
      intro w
      rw [stringProjection, ← finsum_comp _ (bijective_cons a w n), finsum_eq_sum_of_fintype,
        Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_prod_type]
      simp [mul_assoc]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum]
  induction n with
  | zero =>
    rw [h1, Finset.sum_eq_single a]
    · have h0 : ∀ ξ : {ξ : Path a a // ξ.length = 0}, ξ = ⟨.nil, rfl⟩ := fun ξ =>
        Subtype.ext (Path.eq_nil_of_length_zero ξ.1 ξ.2)
      rw [Fintype.sum_eq_single ⟨.nil, rfl⟩ fun ξ h => absurd (h0 ξ) h]
      simp
    · exact fun v _ hv => Finset.sum_eq_zero fun ξ _ =>
        absurd (Path.eq_of_length_zero ξ.1 ξ.2).symm hv
    · simp
  | succ n ih =>
    rw [h1, ← ih]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [stringProjection, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [(weight_mul_proj hs ξ.1 (by simp [ξ.2])).2]

/-- For walks of one step the sum is over the edges. -/
theorem stringProjection_one : stringProjection s a v 1 = ∑ᶠ e : a ⟶ v, s e * star (s e) := by
  refine (finsum_eq_of_bijective (fun e => ⟨e.toPath, rfl⟩) ⟨fun e f h => ?_, ?_⟩ fun e => ?_).symm
  · cases h
    rfl
  · rintro ⟨ξ, h⟩
    cases ξ with
    | nil => simp at h
    | cons ξ e =>
      cases ξ with
      | nil => exact ⟨e, rfl⟩
      | cons ξ f => simp at h
  · simp [Hom.toPath]

/-- Walks without steps: the projection is `1` for the vertex `a` and `0` for all others. -/
theorem stringProjection_zero [DecidableEq V] :
    stringProjection s a v 0 = if v = a then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [stringProjection, finsum_eq_single _ (⟨.nil, rfl⟩ : {ξ : Path v v // ξ.length = 0})
      fun ξ h => absurd (Subtype.ext (Path.eq_nil_of_length_zero ξ.1 ξ.2)) h]
    simp
  · have : IsEmpty {ξ : Path a v // ξ.length = 0} :=
      ⟨fun ξ => h (Path.eq_of_length_zero ξ.1 ξ.2).symm⟩
    exact finsum_of_isEmpty _

/-- The vertices of a graph with two edges, both from `source` to `target`. -/
inductive Fork
  | source
  | target

instance : Quiver Fork := ⟨fun v w => {_i : Fin 2 // v = .source ∧ w = .target}⟩

/-- The edges of the graph act on `ℂ ^ 3`: they take the vector number `0` to the vectors number `1`
and `2`. -/
def edge {v w : Fork} (e : v ⟶ w) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.single e.1.succ 0 1

/-- The projections of the two vertices. -/
def vertex : Fork → Matrix (Fin 3) (Fin 3) ℂ
  | .source => Matrix.diagonal ![0, 1, 1]
  | .target => Matrix.diagonal ![1, 0, 0]

/-- The edges of the graph act by partial isometries. -/
theorem isFamily_edge : IsFamily edge vertex where
  proj_mul := by
    rintro v w ⟨i, rfl, rfl⟩
    fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [edge, vertex]
  mul_proj := by
    rintro v w ⟨i, rfl, rfl⟩
    fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [edge, vertex]
  star_mul := by
    rintro v w ⟨i, rfl, rfl⟩
    fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
      simp [edge, vertex, Matrix.star_eq_conjTranspose]
  star_mul_of_ne := by
    rintro v w w' ⟨i, rfl, rfl⟩ ⟨j, hv, rfl⟩ hne
    have hij : i ≠ j := fun hij => hne (by subst hij; rfl)
    simp [edge, Matrix.star_eq_conjTranspose, Matrix.single_mul_single_of_ne, hij]

/-- The two walks from `source` to `target` have the ranges of the vectors number `1` and `2`. -/
theorem stringProjection_edge :
    stringProjection edge .source .target 1 = Matrix.diagonal ![0, 1, 1] := by
  refine stringProjection_one.trans ?_
  have h := finsum_comp_equiv (Equiv.subtypeUnivEquiv (α := Fin 2) (p := fun _ =>
    Fork.source = .source ∧ Fork.target = .target) fun _ => ⟨rfl, rfl⟩)
      (f := fun i => Matrix.single i.succ 0 1 * star (Matrix.single i.succ (0 : Fin 3) (1 : ℂ)))
  refine h.trans ?_
  rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  ext j k
  fin_cases j <;> fin_cases k <;> simp [Matrix.star_eq_conjTranspose]

end Published3.StringProjectionSanity
