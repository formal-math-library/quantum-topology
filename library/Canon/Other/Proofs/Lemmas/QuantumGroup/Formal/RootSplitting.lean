import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RootExtension

/-!
# Even and odd parts in the extension to series in a square root

A series in `√ℏ` is uniquely `u(ℏ) + √ℏ v(ℏ)`. This passes to the quotients by the relations: a
class in a completed tensor power of `U_√ℏ` vanishes just when both parts vanish in that of
`U_ℏ`, so `U_√ℏ` is `U_ℏ ⊕ √ℏ U_ℏ`.
-/

open scoped TensorProduct
open PowerSeries Finset

noncomputable section

namespace Canon

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

namespace HAdic

/-- The even part: the series of the coefficients of even degree. -/
def evenPart (u : PowerSeries A) : PowerSeries A := mk fun n ↦ coeff (2 * n) u

/-- The odd part: the series of the coefficients of odd degree. -/
def oddPart (u : PowerSeries A) : PowerSeries A := mk fun n ↦ coeff (2 * n + 1) u

/-- The even part is additive. -/
theorem evenPart_add (u v : PowerSeries A) : evenPart (u + v) = evenPart u + evenPart v := by
  ext n; simp [evenPart]

/-- The odd part is additive. -/
theorem oddPart_add (u v : PowerSeries A) : oddPart (u + v) = oddPart u + oddPart v := by
  ext n; simp [oddPart]

/-- The even part of a series in `ℏ²` is that series. -/
theorem evenPart_squareParameter (u : PowerSeries A) :
    evenPart (squareParameter (k := k) u) = u := by
  ext n; simp [evenPart, coeff_squareParameter]

/-- A series in `ℏ²` has no odd part. -/
theorem oddPart_squareParameter (u : PowerSeries A) :
    oddPart (squareParameter (k := k) u) = 0 := by
  ext n; simp [oddPart, coeff_squareParameter]

/-- Multiplication by `ℏ` takes the odd part to the even part. -/
theorem evenPart_X_mul (u : PowerSeries A) : evenPart (X * u) = X * oddPart u := by
  ext n
  cases n with
  | zero => simp [evenPart]
  | succ m => simp [evenPart, oddPart, coeff_succ_X_mul, mul_add]

/-- Multiplication by `ℏ` takes the even part to the odd part. -/
theorem oddPart_X_mul (u : PowerSeries A) : oddPart (X * u) = evenPart u := by
  ext n
  simp [evenPart, oddPart, coeff_succ_X_mul]

/-- A series is determined by its two parts. -/
theorem ext_parts {u v : PowerSeries A} (he : evenPart u = evenPart v)
    (ho : oddPart u = oddPart v) : u = v := by
  ext n
  rcases n.even_or_odd' with ⟨m, rfl | rfl⟩
  · simpa [evenPart] using congrArg (coeff m) he
  · simpa [oddPart] using congrArg (coeff m) ho

/-- Every series is its even part plus `√ℏ` times its odd part. -/
theorem parts_add (u : PowerSeries A) :
    squareParameter (k := k) (evenPart u) + X * squareParameter (k := k) (oddPart u) = u :=
  ext_parts (by simp [evenPart_add, evenPart_X_mul, evenPart_squareParameter,
      oddPart_squareParameter])
    (by simp [oddPart_add, oddPart_X_mul, evenPart_squareParameter, oddPart_squareParameter])

/-- The parts of a product. -/
theorem parts_mul (u v : PowerSeries A) :
    evenPart (u * v) = evenPart u * evenPart v + X * (oddPart u * oddPart v) ∧
      oddPart (u * v) = evenPart u * oddPart v + oddPart u * evenPart v := by
  have h : u * v = squareParameter (k := ℤ) (evenPart u * evenPart v + X * (oddPart u * oddPart v))
      + X * squareParameter (k := ℤ) (evenPart u * oddPart v + oddPart u * evenPart v) := by
    conv_lhs => rw [← parts_add (k := ℤ) u, ← parts_add (k := ℤ) v]
    simp only [map_add, map_mul, mul_add, add_mul]
    rw [show squareParameter (k := ℤ) (X : PowerSeries A) = X * X by
      simpa [sq] using squareParameter_X_pow (k := ℤ) (A := A) 1]
    simp only [← mul_assoc, (commute_X _).eq]
    abel
  rw [h, evenPart_add, oddPart_add, evenPart_X_mul, oddPart_X_mul]
  simp only [evenPart_squareParameter, oddPart_squareParameter, mul_zero, add_zero, zero_add,
    and_self]

end HAdic

namespace FormalQuantumGroup

open HAdic

variable [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

/-- A series in `√ℏ` lies in the ideal of relations just when both parts lie in that of the
completed tensor power of `U_ℏ`. -/
theorem mem_rootRelationIdeal_iff (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    u ∈ rootRelationIdeal a d n ↔
      evenPart u ∈ relationIdeal d a n ∧ oddPart u ∈ relationIdeal d a n := by
  set S : Set (PowerSeries (⨂[k] _ : Fin n, Free I k)) :=
    {x | ∃ (i : Fin n) (r : _), Rel d a r ∧ legSeries (k := k) i r = x}
  constructor
  · intro hu
    have key (N : ℕ) : evenPart u ∈ TwoSidedIdeal.span (S ∪ {X ^ N}) ∧
        oddPart u ∈ TwoSidedIdeal.span (S ∪ {X ^ N}) := by
      set T := TwoSidedIdeal.span (S ∪ {X ^ N})
      let J : TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin n, Free I k)) :=
        .mk' {x | evenPart x ∈ T ∧ oddPart x ∈ T}
          ⟨by convert T.zero_mem; ext; simp [evenPart],
            by convert T.zero_mem; ext; simp [oddPart]⟩
          (fun hx hy ↦ ⟨by rw [evenPart_add]; exact T.add_mem hx.1 hy.1,
            by rw [oddPart_add]; exact T.add_mem hx.2 hy.2⟩)
          (fun {x} hx ↦ ⟨by convert T.neg_mem hx.1; ext; simp [evenPart],
            by convert T.neg_mem hx.2; ext; simp [oddPart]⟩)
          (fun {x y} hy ↦ ⟨by
              rw [(parts_mul x y).1]
              exact T.add_mem (T.mul_mem_left _ _ hy.1)
                (T.mul_mem_left _ _ (T.mul_mem_left _ _ hy.2)),
            by
              rw [(parts_mul x y).2]
              exact T.add_mem (T.mul_mem_left _ _ hy.2) (T.mul_mem_left _ _ hy.1)⟩)
          (fun {x y} hx ↦ ⟨by
              rw [(parts_mul x y).1]
              exact T.add_mem (T.mul_mem_right _ _ hx.1)
                (T.mul_mem_left _ _ (T.mul_mem_right _ _ hx.2)),
            by
              rw [(parts_mul x y).2]
              exact T.add_mem (T.mul_mem_right _ _ hx.1) (T.mul_mem_right _ _ hx.2)⟩)
      have hle : TwoSidedIdeal.span (squareParameter (k := k) '' S ∪ {X ^ (2 * N)}) ≤ J := by
        refine TwoSidedIdeal.span_le.2 ?_
        rintro y (⟨z, hz, rfl⟩ | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
        · exact ⟨by rw [evenPart_squareParameter]; exact TwoSidedIdeal.subset_span (Or.inl hz),
            by rw [oddPart_squareParameter]; exact T.zero_mem⟩
        · rw [← squareParameter_X_pow (k := k)]
          exact ⟨by rw [evenPart_squareParameter]; exact TwoSidedIdeal.subset_span (Or.inr rfl),
            by rw [oddPart_squareParameter]; exact T.zero_mem⟩
      have := hle ((TwoSidedIdeal.mem_iInf _).1 hu (2 * N))
      rwa [TwoSidedIdeal.mem_mk'] at this
    exact ⟨(TwoSidedIdeal.mem_iInf _).2 fun N ↦ (key N).1,
      (TwoSidedIdeal.mem_iInf _).2 fun N ↦ (key N).2⟩
  · rintro ⟨he, ho⟩
    refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
    set J := TwoSidedIdeal.span (squareParameter (k := k) '' S ∪ {X ^ N})
    have hle : TwoSidedIdeal.span (S ∪ {X ^ N}) ≤
        TwoSidedIdeal.comap (squareParameter (k := k)) J := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro y (hy | rfl) <;> refine (TwoSidedIdeal.mem_comap _).2 ?_
      · exact TwoSidedIdeal.subset_span (Or.inl ⟨y, hy, rfl⟩)
      · rw [squareParameter_X_pow, two_mul, pow_add]
        exact J.mul_mem_left _ _ (TwoSidedIdeal.subset_span (Or.inr rfl))
    rw [← parts_add (k := k) u]
    exact J.add_mem ((TwoSidedIdeal.mem_comap _).1 (hle ((TwoSidedIdeal.mem_iInf _).1 he N)))
      (J.mul_mem_left _ _ ((TwoSidedIdeal.mem_comap _).1 (hle ((TwoSidedIdeal.mem_iInf _).1 ho N))))

/-- Two series give the same class over `U_√ℏ` just when their parts do so over `U_ℏ`. -/
theorem rootMk_eq_iff_parts (u v : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    rootMk a d n u = rootMk a d n v ↔ evenPart u - evenPart v ∈ relationIdeal d a n ∧
      oddPart u - oddPart v ∈ relationIdeal d a n := by
  rw [rootMk_eq_rootMk_iff, mem_rootRelationIdeal_iff,
    show evenPart (u - v) = evenPart u - evenPart v by ext; simp [evenPart],
    show oddPart (u - v) = oddPart u - oddPart v by ext; simp [oddPart]]

end FormalQuantumGroup

end Canon

end
