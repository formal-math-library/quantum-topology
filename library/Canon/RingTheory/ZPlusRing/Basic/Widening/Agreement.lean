import Canon.RingTheory.ZPlusRing.Basic

noncomputable section

namespace ZPlusRing

variable {ι A : Type*} [Ring A]

open Classical in
/-- The printed pairing law of a weak based ring, `τ(bᵢ bⱼ) = dᵢ δ_{ij*}`, for a map `i ↦ i*`
of the index set and integers `dᵢ`: for all `i`, `j`, `τ(bᵢ bⱼ)` equals `dᵢ` when `i = j*` and
`0` otherwise.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §3.8, unnumbered. -/
def WeakPairing (R : ZPlusRing ι A) (dual : ι → ι) (d : ι → ℤ) : Prop :=
  ∀ i j, R.tau (R.basis i * R.basis j) = d i * if i = dual j then 1 else 0

/-- For an involution `i ↦ i*`, the printed pairing law `τ(bᵢ bⱼ) = dᵢ δ_{ij*}` holds exactly
when `τ(bᵢ b_{i*}) = dᵢ` and `τ(bᵢ bⱼ) = 0` for `i ≠ j*`, the two laws of the structure. -/
theorem weakPairing_iff (R : ZPlusRing ι A) {dual : ι → ι} (hdual : Function.Involutive dual)
    (d : ι → ℤ) :
    R.WeakPairing dual d ↔ (∀ i, R.tau (R.basis i * R.basis (dual i)) = d i) ∧
      ∀ i j, i ≠ dual j → R.tau (R.basis i * R.basis j) = 0 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [h, if_pos (hdual i).symm, mul_one]
    · rw [h, if_neg hij, mul_zero]
  · rintro ⟨h₁, h₂⟩ i j
    by_cases hij : i = dual j
    · rw [if_pos hij, mul_one, ← h₁ i, hij, hdual j]
    · rw [if_neg hij, mul_zero, h₂ i j hij]

/-- Under the printed pairing law with positive `dᵢ`, `τ(bᵢ bⱼ)` is nonzero exactly when
`i = j*`: the involution is read off from the multiplication. -/
theorem tau_mul_ne_zero_iff_of_weakPairing (R : ZPlusRing ι A) {dual : ι → ι} {d : ι → ℤ}
    (hd : ∀ i, 0 < d i) (h : R.WeakPairing dual d) (i j : ι) :
    R.tau (R.basis i * R.basis j) ≠ 0 ↔ i = dual j := by
  classical
  rw [h]
  by_cases hij : i = dual j
  · simp only [hij, if_true, mul_one, ne_eq, iff_true]
    exact (hd _).ne'
  · simp only [hij, if_false, mul_zero, ne_eq, not_true_eq_false]

/-- The involution `i ↦ i*` and the positive integers `dᵢ` of the printed pairing law
`τ(bᵢ bⱼ) = dᵢ δ_{ij*}` are determined by the Z₊-ring: two such pairs are equal. -/
theorem weakPairing_unique (R : ZPlusRing ι A) {dual dual' : ι → ι} {d d' : ι → ℤ}
    (hdual : Function.Involutive dual) (hd : ∀ i, 0 < d i) (hd' : ∀ i, 0 < d' i)
    (h : R.WeakPairing dual d) (h' : R.WeakPairing dual' d') :
    dual = dual' ∧ d = d' := by
  have hdd : dual = dual' := by
    funext j
    exact (R.tau_mul_ne_zero_iff_of_weakPairing hd' h' (dual j) j).1
      ((R.tau_mul_ne_zero_iff_of_weakPairing hd h (dual j) j).2 rfl)
  subst hdd
  refine ⟨rfl, funext fun i => ?_⟩
  have e := ((R.weakPairing_iff hdual d).1 h).1 i
  have e' := ((R.weakPairing_iff hdual d').1 h').1 i
  rw [← e, ← e']

end ZPlusRing

namespace WeakBasedRing

variable {ι A : Type*} [Ring A]

/-- A weak based ring satisfies the printed pairing law `τ(bᵢ bⱼ) = dᵢ δ_{ij*}`. -/
theorem weakPairing (W : WeakBasedRing ι A) : W.toZPlusRing.WeakPairing W.dual W.d :=
  (W.toZPlusRing.weakPairing_iff W.dual_involutive W.d).2 ⟨W.tau_mul_dual, W.tau_mul_of_ne⟩

/-- In a weak based ring, `τ(bᵢ bⱼ) ≠ 0` exactly when `j = i*`. -/
theorem tau_mul_ne_zero_iff (W : WeakBasedRing ι A) (i j : ι) :
    W.toZPlusRing.tau (W.basis i * W.basis j) ≠ 0 ↔ j = W.dual i := by
  rw [W.toZPlusRing.tau_mul_ne_zero_iff_of_weakPairing W.d_pos W.weakPairing]
  constructor
  · rintro rfl
    exact (W.dual_involutive j).symm
  · rintro rfl
    exact (W.dual_involutive i).symm

/-- In a weak based ring, `i* = j` exactly when `τ(bᵢ bⱼ) ≠ 0`. -/
theorem dual_eq_iff (W : WeakBasedRing ι A) (i j : ι) :
    W.dual i = j ↔ W.toZPlusRing.tau (W.basis i * W.basis j) ≠ 0 := by
  rw [W.tau_mul_ne_zero_iff, eq_comm]

/-- In a weak based ring, `dᵢ = τ(bᵢ b_{i*})`. -/
theorem d_eq (W : WeakBasedRing ι A) (i : ι) :
    W.d i = W.toZPlusRing.tau (W.basis i * W.basis (W.dual i)) :=
  (W.tau_mul_dual i).symm

/-- Two weak based rings on the same Z₊-ring have the same involution `i ↦ i*` and the same
integers `dᵢ`. -/
theorem dual_eq_and_d_eq (W W' : WeakBasedRing ι A) (h : W.toZPlusRing = W'.toZPlusRing) :
    W.dual = W'.dual ∧ W.d = W'.d := by
  have h' := W'.weakPairing
  rw [← h] at h'
  exact W.toZPlusRing.weakPairing_unique W.dual_involutive W.d_pos W'.d_pos W.weakPairing h'

/-- Extensionality: a weak based ring is determined by its Z₊-ring; the involution `i ↦ i*` and
the integers `dᵢ` are fixed by the basis and the multiplication. -/
theorem ext {W W' : WeakBasedRing ι A} (h : W.toZPlusRing = W'.toZPlusRing) : W = W' := by
  obtain ⟨hdual, hd⟩ := dual_eq_and_d_eq W W' h
  obtain ⟨R, dual, _, _, d, _, _, _⟩ := W
  obtain ⟨R', dual', _, _, d', _, _, _⟩ := W'
  dsimp only at h hdual hd
  subst h hdual hd
  rfl

/-- Two weak based rings are equal exactly when their Z₊-rings are equal. -/
theorem ext_iff {W W' : WeakBasedRing ι A} : W = W' ↔ W.toZPlusRing = W'.toZPlusRing :=
  ⟨fun h => h ▸ rfl, ext⟩

end WeakBasedRing

end
