import Canon.Published3.TensorCat.SixjSymbols
import Canon.FusionTheory.Basic.Sanity
import Canon.Lemmas.FusionTheory.Examples
import Canon.Lemmas.Links3.TensorCat.SixjGroup

/-!
# Tests for systems of 6j-symbols

* `Laws`: splittings with the vacuum, the two ways of counting trees, the inverse matrices, and the
  two further triangle equations.
* `Groups`: for the multiplication of a finite group the 6j-symbols are the normalised
  three-cocycles; a function that is no cocycle.
* `FusionTheories`: fusion theories are the 6j-symbols over the complex numbers with unitary
  matrices and with dual labels.
-/

namespace Published3.SixjSymbolsSanity

universe u w

open SixjSymbols

section Laws

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] (D : SixjSymbols k M)

/-- A label splits in one way into itself and the vacuum, and not into another label and the
vacuum. -/
theorem card_V_vacuum_right (a b : M) :
    Fintype.card (D.V a D.one b) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Fintype.card_eq_one_iff.mpr ⟨D.unitL a, D.unitL_unique a⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h (D.vacuum_right a b x)⟩

/-- A label splits in one way into the vacuum and itself, and not into the vacuum and another
label. -/
theorem card_V_vacuum_left (a b : M) :
    Fintype.card (D.V D.one a b) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Fintype.card_eq_one_iff.mpr ⟨D.unitR a, D.unitR_unique a⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h (D.vacuum_left a b x)⟩

/-- A label splits into three given labels in as many ways through the left trees as through the
right trees: the fusion rules are associative. -/
theorem card_leftTrees_eq_card_rightTrees (a b c u : M) :
    ∑ e, Fintype.card (D.V a b e) * Fintype.card (D.V e c u) =
      ∑ f, Fintype.card (D.V a f u) * Fintype.card (D.V b c f) := by
  have h := Matrix.square_of_invertible (Matrix.of (D.F a b c u)) (Matrix.of (D.Finv a b c u))
    (by ext l l'; simpa [Matrix.mul_apply, Matrix.one_apply] using D.F_mul_Finv a b c u l l')
    (by ext r r'; simpa [Matrix.mul_apply, Matrix.one_apply] using D.Finv_mul_F a b c u r r')
  simpa only [Fintype.card_sigma, Fintype.card_prod] using h

/-- The inverse matrices are determined by the 6j-symbols. -/
theorem Finv_unique (a b c u : M)
    (G : (Σ f, D.V a f u × D.V b c f) → (Σ e, D.V a b e × D.V e c u) → k)
    (hG : ∀ l l', ∑ r, D.F a b c u l r * G r l' = if l = l' then 1 else 0) :
    G = D.Finv a b c u := by
  have h1 : Matrix.of (D.Finv a b c u) * Matrix.of (D.F a b c u) = 1 := by
    ext r r'
    simpa [Matrix.mul_apply, Matrix.one_apply] using D.Finv_mul_F a b c u r r'
  have h2 : Matrix.of (D.F a b c u) * Matrix.of G = 1 := by
    ext l l'
    simpa [Matrix.mul_apply, Matrix.one_apply] using hG l l'
  have h3 : Matrix.of G = Matrix.of (D.Finv a b c u) := by
    rw [← Matrix.one_mul (Matrix.of G), ← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
  exact h3

/-- The two splittings of the vacuum into twice the vacuum agree. -/
theorem unitR_one : D.unitR D.one = D.unitL D.one :=
  D.unitL_unique _ _

/-- A vacuum line on the right can be removed before or after an associativity isomorphism: the
matrix `F a b one u` is the identity. It follows from the pentagon equation and the triangle
equation with the vacuum in the middle. -/
theorem F_vacuum_right (a b u : M) (ψ ψ' : D.V a b u) :
    D.F a b D.one u ⟨u, ψ, D.unitL u⟩ ⟨b, ψ', D.unitL b⟩ = if ψ = ψ' then 1 else 0 := by
  let X : Matrix (D.V a b u) (D.V a b u) k := fun ψ ψ' =>
    D.F a b D.one u ⟨u, ψ, D.unitL u⟩ ⟨b, ψ', D.unitL b⟩
  let Y : Matrix (D.V a b u) (D.V a b u) k := fun ψ ψ' =>
    D.Finv a b D.one u ⟨b, ψ, D.unitL b⟩ ⟨u, ψ', D.unitL u⟩
  have ht (a : M) := D.triangle a D.one a (D.unitL a) (D.unitL a)
  have hXX : X * X = X := by
    ext ψ ψ'
    have h := D.pentagon a b D.one D.one u u u b D.one ψ (D.unitL u) (D.unitL u) ψ'
      (D.unitL b) (D.unitL D.one)
    rw [Finset.sum_eq_single (D.unitL u) (fun x _ hx => absurd (D.unitL_unique u x) hx)
      (fun h => absurd (Finset.mem_univ _) h), ← unitR_one, ht, if_pos rfl, one_mul,
      Finset.sum_eq_single b] at h
    · rw [Matrix.mul_apply]
      refine Eq.trans (Finset.sum_congr rfl fun χ _ => ?_) h.symm
      rw [Finset.sum_eq_single (D.unitL b) (fun x _ hx => absurd (D.unitL_unique b x) hx)
        (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (D.unitL b) (fun x _ hx => absurd (D.unitL_unique b x) hx)
        (fun h => absurd (Finset.mem_univ _) h), ht, if_pos rfl, mul_one]
    · intro r _ hr
      have : IsEmpty (D.V b D.one r) := ⟨fun x => hr (D.vacuum_right b r x).symm⟩
      exact Finset.sum_eq_zero fun χ _ => Fintype.sum_empty _
    · exact fun h => absurd (Finset.mem_univ _) h
  have hXY : X * Y = 1 := by
    ext ψ ψ'
    have h := D.F_mul_Finv a b D.one u ⟨u, ψ, D.unitL u⟩ ⟨u, ψ', D.unitL u⟩
    rw [Fintype.sum_sigma, Finset.sum_eq_single b, Fintype.sum_prod_type] at h
    · rw [Matrix.mul_apply, Matrix.one_apply]
      refine Eq.trans (Finset.sum_congr rfl fun χ _ => ?_) (h.trans ?_)
      · rw [Finset.sum_eq_single (D.unitL b) (fun x _ hx => absurd (D.unitL_unique b x) hx)
          (fun h => absurd (Finset.mem_univ _) h)]
      · simp
    · intro f _ hf
      have : IsEmpty (D.V a f u × D.V b D.one f) := ⟨fun x => hf (D.vacuum_right b f x.2).symm⟩
      exact Fintype.sum_empty _
    · exact fun h => absurd (Finset.mem_univ _) h
  have hX : X = 1 := calc
    X = X * (X * Y) := by rw [hXY, mul_one]
    _ = 1 := by rw [← mul_assoc, hXX, hXY]
  exact (congrFun (congrFun hX ψ) ψ').trans (Matrix.one_apply ..)

/-- A vacuum line on the left can be removed before or after an associativity isomorphism: the
matrix `F one a b u` is the identity. -/
theorem F_vacuum_left (a b u : M) (ψ ψ' : D.V a b u) :
    D.F D.one a b u ⟨a, D.unitR a, ψ⟩ ⟨u, D.unitR u, ψ'⟩ = if ψ = ψ' then 1 else 0 := by
  let X : Matrix (D.V a b u) (D.V a b u) k := fun ψ ψ' =>
    D.F D.one a b u ⟨a, D.unitR a, ψ⟩ ⟨u, D.unitR u, ψ'⟩
  let Y : Matrix (D.V a b u) (D.V a b u) k := fun ψ ψ' =>
    D.Finv D.one a b u ⟨u, D.unitR u, ψ⟩ ⟨a, D.unitR a, ψ'⟩
  have ht (a : M) := D.triangle D.one a a (D.unitR a) (D.unitR a)
  have hXX : X * X = X := by
    ext ψ ψ'
    have h := D.pentagon D.one D.one a b u D.one a u u (D.unitL D.one) (D.unitR a) ψ (D.unitR u)
      (D.unitR u) ψ'
    rw [Finset.sum_eq_single (D.unitR u) (fun x _ hx => absurd (D.unitR_unique u x) hx)
      (fun h => absurd (Finset.mem_univ _) h), ht, if_pos rfl, mul_one,
      Finset.sum_eq_single a] at h
    · rw [Matrix.mul_apply]
      refine Eq.trans ?_ h.symm
      rw [Finset.sum_eq_single (D.unitR a) (fun x _ hx => absurd (D.unitR_unique a x) hx)
        (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (D.unitR a) (fun x _ hx => absurd (D.unitR_unique a x) hx)
        (fun h => absurd (Finset.mem_univ _) h)]
      exact Finset.sum_congr rfl fun χ _ => by rw [ht, if_pos rfl, one_mul]
    · intro r _ hr
      have : IsEmpty (D.V D.one r a) := ⟨fun x => hr (D.vacuum_left r a x)⟩
      exact Fintype.sum_empty _
    · exact fun h => absurd (Finset.mem_univ _) h
  have hXY : X * Y = 1 := by
    ext ψ ψ'
    have h := D.F_mul_Finv D.one a b u ⟨a, D.unitR a, ψ⟩ ⟨a, D.unitR a, ψ'⟩
    rw [Fintype.sum_sigma, Finset.sum_eq_single u, Fintype.sum_prod_type,
      Finset.sum_eq_single (D.unitR u) (fun x _ hx => absurd (D.unitR_unique u x) hx)
      (fun h => absurd (Finset.mem_univ _) h)] at h
    · rw [Matrix.mul_apply, Matrix.one_apply]
      exact h.trans (by simp)
    · intro f _ hf
      have : IsEmpty (D.V D.one f u × D.V a b f) := ⟨fun x => hf (D.vacuum_left f u x.1)⟩
      exact Fintype.sum_empty _
    · exact fun h => absurd (Finset.mem_univ _) h
  have hX : X = 1 := calc
    X = X * (X * Y) := by rw [hXY, mul_one]
    _ = 1 := by rw [← mul_assoc, hXX, hXY]
  exact (congrFun (congrFun hX ψ) ψ').trans (Matrix.one_apply ..)

end Laws

section Groups

variable {k : Type u} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]

/-- A function with nonzero values on triples of elements of a finite group gives 6j-symbols for
the multiplication of the group exactly when it is a normalised three-cocycle. -/
theorem exists_iff_isCocycle (ω : G → G → G → kˣ) :
    (∃ D : SixjSymbols k G, D.V = (fun a b c => PLift (a * b = c)) ∧
      ∀ a b c u l r, D.F a b c u l r = ω a b c) ↔
    (∀ a b, ω a 1 b = 1) ∧
      ∀ a b c d, ω (a * b) c d * ω a b (c * d) = ω a b c * ω a (b * c) d * ω b c d := by
  constructor
  · rintro ⟨⟨V, one, unitL, unitR, F, Finv, _, _, _, _, _, _, htri, hpent⟩, hV, hF⟩
    simp only at hV hF
    subst hV
    obtain rfl : one = 1 := (one_mul one).symm.trans (unitL 1).down
    refine ⟨fun a b => ?_, fun x y z w => ?_⟩
    · have e := htri a b (a * b) ⟨rfl⟩ ⟨rfl⟩
      rw [hF, if_pos rfl] at e
      exact Units.ext e
    · have e := hpent x y z w (x * y * z * w) (x * y) (x * y * z) (y * (z * w)) (z * w) ⟨rfl⟩ ⟨rfl⟩
        ⟨rfl⟩ ⟨by simp only [mul_assoc]⟩ ⟨rfl⟩ ⟨rfl⟩
      rw [Fintype.sum_subsingleton _ ⟨(mul_assoc (x * y) z w).symm⟩, Fintype.sum_eq_single (y * z),
        Fintype.sum_subsingleton _ ⟨(mul_assoc x y z).symm⟩, Fintype.sum_subsingleton _ ⟨rfl⟩,
        Fintype.sum_subsingleton _ ⟨mul_assoc y z w⟩] at e
      · simp only [hF] at e
        exact mod_cast e
      · intro r hr
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun i _ => absurd i.down.symm hr
  · exact fun h => ⟨ofCocycle ω h.1 h.2, rfl, fun _ _ _ _ _ _ => rfl⟩

/-- The function on the group of order two with the value `2` at three times the nontrivial element
and the values `1` elsewhere gives no 6j-symbols: it violates the pentagon equation. -/
theorem not_exists_two :
    ¬ ∃ D : SixjSymbols ℚ ℤˣ, D.V = (fun a b c => PLift (a * b = c)) ∧
      ∀ a b c u l r, D.F a b c u l r = if a = -1 ∧ b = -1 ∧ c = -1 then 2 else 1 := by
  rintro ⟨⟨V, one, unitL, unitR, F, Finv, _, _, _, _, _, _, _, hpent⟩, hV, hF⟩
  simp only at hV hF
  subst hV
  have e := hpent (-1) (-1) (-1) (-1) 1 1 (-1) (-1) 1 ⟨by decide⟩ ⟨by decide⟩ ⟨by decide⟩
    ⟨by decide⟩ ⟨by decide⟩ ⟨by decide⟩
  simp only [hF] at e
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)] at e
  norm_num [Units.ext_iff] at e

end Groups

section FusionTheories

variable {M : Type w} [Fintype M] [DecidableEq M]

/-- The 6j-symbols of a fusion theory. -/
def ofFusionTheory (T : FusionTheory M) : SixjSymbols ℂ M where
  V := T.V
  one := T.one
  unitL := T.unitL
  unitR := T.unitR
  F := T.F
  Finv a b c u r l := star (T.F a b c u l r)
  unitL_unique := T.unitL_unique
  unitR_unique := T.unitR_unique
  vacuum_right := T.vacuum_right
  vacuum_left := T.vacuum_left
  F_mul_Finv := T.F_mul_star
  Finv_mul_F := T.star_F_mul
  triangle := FusionTheory.BasicTest.F_vacuum_middle T
  pentagon := T.pentagon

/-- The 6j-symbols over the complex numbers are those of a fusion theory exactly when their
matrices are unitary and every label has an antiparticle with a nonzero amplitude. -/
theorem exists_ofFusionTheory_eq_iff (D : SixjSymbols ℂ M) :
    (∃ T : FusionTheory M, ofFusionTheory T = D) ↔
      (∀ a b c u l r, D.Finv a b c u r l = star (D.F a b c u l r)) ∧
        ∀ a, ∃ (a' : M) (x : D.V a a' D.one) (y : D.V a' a D.one),
          D.F a a' a a ⟨D.one, x, D.unitR a⟩ ⟨D.one, D.unitL a, y⟩ ≠ 0 := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨fun _ _ _ _ _ _ => rfl, fun a => ⟨T.dual a, T.cup a, T.cupRev a, T.duality a⟩⟩
  · rintro ⟨h, h'⟩
    choose dual cup cupRev hdual using h'
    refine ⟨⟨D.V, D.one, dual, D.F, D.unitL, D.unitR, cup, cupRev, D.unitL_unique, D.unitR_unique,
      D.vacuum_right, D.vacuum_left, fun a b c u l l' => ?_, fun a b c u r r' => ?_,
      fun x w u ψ => (D.triangle x w u ψ ψ).trans (if_pos rfl), D.pentagon, hdual⟩, ?_⟩
    · simpa only [h] using D.F_mul_Finv a b c u l l'
    · simpa only [h] using D.Finv_mul_F a b c u r r'
    · rcases D with ⟨V, one, unitL, unitR, F, Finv, _, _, _, _, _, _, _, _⟩
      unfold ofFusionTheory
      congr 1
      funext a b c u r l
      exact (h a b c u l r).symm

/-- In the Fibonacci theory three particles `τ` of total charge `τ` have the 6j-symbol `φ⁻¹` between
the trees with the vacuum inside, for the golden ratio `φ`. -/
theorem F_fibonacci (ξ η ξ' η') :
    (ofFusionTheory FusionTheory.fibonacci).F true true true true ⟨false, ξ, η⟩ ⟨false, ξ', η'⟩ =
      (Real.goldenRatio : ℂ)⁻¹ :=
  Anyon.fibF_amplitude

end FusionTheories

end Published3.SixjSymbolsSanity
