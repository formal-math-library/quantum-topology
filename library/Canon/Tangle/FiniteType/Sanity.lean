import Canon.Tangle.FiniteType
import Canon.Tangle.SingularStringLink.Sanity
import Canon.Lemmas.SharedLemmasB.LongKnotStrings
import Canon.Lemmas.Checks.VassilievSkein
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.KinkCurves
import Canon.Lemmas.Tangle.StrandLinking
import Canon.Lemmas.Tangle.PassSingular
import Canon.Lemmas.Tangle.ResolutionIsotopy

/-!
# Tests for Vassiliev invariants of string links

Constant functions are Vassiliev invariants of order `0`; the invariants of order at most `d` form
a subgroup of the functions, a submodule when the values lie in a module, and these subgroups
increase with `d`; an invariant of order `0` takes the same value on the two resolutions of a
singular string link with one double point; a function that changes along an isotopy, such as a
coordinate of the point at a fixed parameter, is not a Vassiliev invariant of any order; without
strings, or where there are no string links at all, every function is one; only the values on the
string links matter; the order can be tested on the singular string links with one double point
more than the order, and on a single complete resolution of each singular string link; the
linking integral of two strands is a Vassiliev invariant of order at most `1` that is not of
order `0`, and divided by `8π` it has the values of the linking number on the singular string
links with one double point; two string links told apart by it are not isotopic; its `d`-th power
is a Vassiliev invariant of order at most `d` and not of order `d - 1`, so that there are
invariants of every order, and its exponential is an isotopy invariant that is not of finite type;
string links over the same points and of the same height are fixed-end isotopic as soon as they
are so after a rescaling of the box, so that a Vassiliev invariant is an invariant of isotopy in
either sense; stretching the box carries the invariants for one height to those for another;
an invariant of the string links on some of the strings gives an invariant of the same order of
the string links on all of them, computed after the other strings are dropped; the order of an
invariant is that of its extension by the Vassiliev skein relation; an invariant of the string
links on one string gives an invariant of long knots of the same order.
-/

namespace TangleB.FiniteTypeSanity

open Set
open scoped ContDiff

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- A constant function is a Vassiliev invariant of string links, of order `0` and so of every
order: on a singular string link with at least one double point the signs of the resolutions
cancel. -/
theorem isVassilievStringLinkInvariant_const (p : Fin n → ℝ) (h : ℝ) (d : ℕ) (c : A) :
    IsVassilievStringLinkInvariant p h d fun _ => c := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun k K T hk _ _ => ?_⟩
  have hsign : ∀ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card =
        ∏ j, if ε j = false then (-1 : ℤ) else 1 := by
    intro ε
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hsum : ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card =
      0 := by
    simp_rw [hsign]
    have h1 := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool))
      (fun (_ : Fin k) (b : Bool) => if b = false then (-1 : ℤ) else 1)
    rw [Fintype.piFinset_univ] at h1
    rw [← h1]
    have hk' : k ≠ 0 := by omega
    simp [hk']
  rw [← Finset.sum_smul, hsum, zero_smul]

/-- The zero function is a Vassiliev invariant of order `0`. -/
theorem isVassilievStringLinkInvariant_zero (p : Fin n → ℝ) (h : ℝ) :
    IsVassilievStringLinkInvariant p h 0 (0 : TangleB n 0 → A) :=
  isVassilievStringLinkInvariant_const p h 0 0

/-- The Vassiliev invariants of order at most `d` are of order at most `d'` for every
`d' ≥ d`. -/
theorem isVassilievStringLinkInvariant_mono {p : Fin n → ℝ} {h : ℝ} {d d' : ℕ}
    {v : TangleB n 0 → A} (hv : IsVassilievStringLinkInvariant p h d v) (hd : d ≤ d') :
    IsVassilievStringLinkInvariant p h d' v :=
  ⟨hv.1, fun k K T hk hK hT => hv.2 k K T (lt_of_le_of_lt hd hk) hK hT⟩

/-- The sum of two Vassiliev invariants of order at most `d` is one. -/
theorem isVassilievStringLinkInvariant_add {p : Fin n → ℝ} {h : ℝ} {d : ℕ}
    {v w : TangleB n 0 → A} (hv : IsVassilievStringLinkInvariant p h d v)
    (hw : IsVassilievStringLinkInvariant p h d w) :
    IsVassilievStringLinkInvariant p h d (v + w) := by
  refine ⟨fun L L' hL hL' hh hiso => ?_, fun k K T hk hK hT => ?_⟩
  · show v L + w L = v L' + w L'
    rw [hv.1 L L' hL hL' hh hiso, hw.1 L L' hL hL' hh hiso]
  · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [hv.2 k K T hk hK hT, hw.2 k K T hk hK hT, add_zero]

/-- The negative of a Vassiliev invariant of order at most `d` is one. -/
theorem isVassilievStringLinkInvariant_neg {p : Fin n → ℝ} {h : ℝ} {d : ℕ}
    {v : TangleB n 0 → A} (hv : IsVassilievStringLinkInvariant p h d v) :
    IsVassilievStringLinkInvariant p h d (-v) := by
  refine ⟨fun L L' hL hL' hh hiso => ?_, fun k K T hk hK hT => ?_⟩
  · show -v L = -v L'
    rw [hv.1 L L' hL hL' hh hiso]
  · simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
    rw [hv.2 k K T hk hK hT, neg_zero]

/-- If the group of values is a module over a ring, a scalar multiple of a Vassiliev invariant
of order at most `d` is one: with sums and the zero function, the invariants of order at most
`d` form a submodule of the functions. -/
theorem isVassilievStringLinkInvariant_smul {R : Type*} [Ring R] [Module R A] {p : Fin n → ℝ}
    {h : ℝ} {d : ℕ} {v : TangleB n 0 → A} (r : R) (hv : IsVassilievStringLinkInvariant p h d v) :
    IsVassilievStringLinkInvariant p h d (r • v) := by
  refine ⟨fun L L' hL hL' hh hiso => ?_, fun k K T hk hK hT => ?_⟩
  · show r • v L = r • v L'
    rw [hv.1 L L' hL hL' hh hiso]
  · have h0 := hv.2 k K T hk hK hT
    calc ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • (r • v) (T ε)
        = r • ∑ ε : Fin k → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun ε _ => smul_comm _ r _
      _ = 0 := by rw [h0, smul_zero]

/-- An invariant of order `0` does not see a crossing change: it takes the same value on the two
resolutions of a singular string link with one double point, the one with a positive crossing and
the one with a negative crossing. -/
theorem eq_of_isVassilievStringLinkInvariant_zero {p : Fin n → ℝ} {h : ℝ} {v : TangleB n 0 → A}
    (hv : IsVassilievStringLinkInvariant p h 0 v) (K : SingularStringLink p 1)
    (hK : K.height = h) (T : (Fin 1 → Bool) → TangleB n 0) (hT : K.IsResolution T) :
    v (T fun _ => true) = v (T fun _ => false) := by
  have h0 := hv.2 1 K T one_pos hK hT
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool] at h0
  have e1 : ((Equiv.funUnique (Fin 1) Bool).symm true) = fun _ => true := rfl
  have e2 : ((Equiv.funUnique (Fin 1) Bool).symm false) = fun _ => false := rfl
  rw [e1, e2] at h0
  simp only [Bool.true_eq_false, Finset.filter_false, Finset.card_empty, pow_zero, one_smul,
    Finset.filter_true, Finset.card_univ, Fintype.card_fin, pow_one, neg_smul] at h0
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

/-- The depth of the point at the parameter `1/4` changes along an isotopy of long knots, so
this function on tangles is not a Vassiliev invariant of any order. -/
theorem not_isVassilievStringLinkInvariant_coordinate (h : ℝ) (hh : 0 < h) (d : ℕ) :
    ¬ IsVassilievStringLinkInvariant ![3 / 4] h d
      fun T : TangleB 1 0 => (T.arc 0 (1 / 4)).2.1 := by
  rintro ⟨hinv, -⟩
  have hc0 : (1 / 8 : ℝ) ≠ 0 := by norm_num
  have hc : |(1 / 8 : ℝ)| ≤ 1 / 8 := by norm_num [abs_of_pos]
  have hpos : ∀ s : ℝ, 1 + s ^ 2 ≠ 0 := fun s => by positivity
  obtain ⟨F, hF⟩ : ∃ F : ℝ → TangleB 1 0,
      F = fun s => kinkResolution h hh (1 / 8) hc0 hc (1 + s ^ 2) (hpos s) := ⟨_, rfl⟩
  have harc : ∀ s i, (F s).arc i = kinkUnfold h (1 / 8) (1 + s ^ 2) := by
    intro s i
    rw [hF]
    rfl
  have hsmooth : IsSmoothFamily F := by
    refine IsSmoothFamily.of_forall (fun s => by rw [hF]; rfl) (fun s => by rw [hF]; rfl)
      (fun i => ?_) (fun j => j.elim0)
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((1 : ℝ) + q.1 ^ 2, q.2) := by fun_prop
    have h2 := (kinkUnfold_contDiff h (1 / 8)).comp h1
    have e : (fun q : ℝ × ℝ => (F q.1).arc i q.2) =
        (fun x : ℝ × ℝ => kinkUnfold h (1 / 8) x.1 x.2) ∘
          fun q : ℝ × ℝ => ((1 : ℝ) + q.1 ^ 2, q.2) := by
      funext q
      rw [harc]
      rfl
    rw [e]
    exact h2
  have hends : HasFixedEnds F :=
    HasFixedEnds.of_forall
      (fun s i => by rw [harc, harc, kinkUnfold_zero_right, kinkUnfold_zero_right])
      (fun s i => by rw [harc, harc, kinkUnfold_one_right, kinkUnfold_one_right])
  have hL : ∀ s, (F s).IsStringLink ![3 / 4] := by
    intro s
    refine ⟨by rw [hF]; rfl, fun i => ?_⟩
    have hht : (F s).height = h := by rw [hF]; rfl
    rw [harc, kinkUnfold_zero_right, kinkUnfold_one_right, hht]
    fin_cases i
    exact ⟨rfl, rfl⟩
  have hval := hinv (F 0) (F 1) (hL 0) (hL 1) (by rw [hF]; rfl)
    ⟨F, hsmooth, hends, IsReparam.refl _, IsReparam.refl _⟩
  simp only [harc, kinkUnfold] at hval
  norm_num at hval

/-- Without strings there is only the empty string link of each height and no singular string
link with a double point, so every function is a Vassiliev invariant of order `0`. -/
theorem isVassilievStringLinkInvariant_of_no_strings (p : Fin 0 → ℝ) (h : ℝ) (d : ℕ)
    (v : TangleB 0 0 → A) : IsVassilievStringLinkInvariant p h d v := by
  refine ⟨fun L L' hL hL' _ hiso => ?_, fun k K T hk _ _ => ?_⟩
  · have e : L = L' := TangleB.ext_of (hL.1.trans hL'.1.symm) hiso.height_eq
      (fun i => i.elim0) (fun j => j.elim0)
    rw [e]
  · exact (K.branch ⟨0, by omega⟩ true).1.elim0

/-- Where there are no string links there is no condition: if `h ≤ 0`, or some `p i` lies outside
the open unit interval, or two of the `p i` coincide, there are neither string links nor singular
string links over `p` of height `h`, and every function is a Vassiliev invariant of every
order. -/
theorem isVassilievStringLinkInvariant_of_no_string_links {p : Fin n → ℝ} {h : ℝ}
    (hp : h ≤ 0 ∨ (∃ i, p i ∉ Ioo (0 : ℝ) 1) ∨ ¬ Function.Injective p) (d : ℕ)
    (v : TangleB n 0 → A) : IsVassilievStringLinkInvariant p h d v := by
  have key : ∀ (k : ℕ) (K : SingularStringLink p k), K.height = h → False := by
    intro k K hK
    rcases hp with hh | ⟨i, hi⟩ | hinj
    · exact absurd K.height_pos (by rw [hK]; exact not_lt.2 hh)
    · exact hi (K.point_mem i)
    · exact hinj K.point_injective
  exact ⟨fun L L' hL _ hh _ => (key 0 hL.toSingular hh).elim,
    fun k K T _ hK _ => (key k K hK).elim⟩

/-- Only the values on the string links over `p` of height `h` matter: two functions on tangles
that agree on these string links are Vassiliev invariants of order at most `d` together. -/
theorem isVassilievStringLinkInvariant_congr {p : Fin n → ℝ} {h : ℝ} {d : ℕ}
    {v w : TangleB n 0 → A}
    (hvw : ∀ L : TangleB n 0, L.IsStringLink p → L.height = h → v L = w L) :
    IsVassilievStringLinkInvariant p h d v ↔ IsVassilievStringLinkInvariant p h d w := by
  have key : ∀ v w : TangleB n 0 → A,
      (∀ L : TangleB n 0, L.IsStringLink p → L.height = h → v L = w L) →
      IsVassilievStringLinkInvariant p h d v → IsVassilievStringLinkInvariant p h d w := by
    intro v w hvw hv
    refine ⟨fun L L' hL hL' hh hiso => ?_, fun k K T hk hK hT => ?_⟩
    · rw [← hvw L hL hh, ← hvw L' hL' (hiso.height_eq.symm.trans hh)]
      exact hv.1 L L' hL hL' hh hiso
    · rw [← hv.2 k K T hk hK hT]
      refine Finset.sum_congr rfl fun ε _ => ?_
      obtain ⟨hs, hht⟩ := SingularStringLink.IsResolution.isStringLink hT ε
      rw [hvw (T ε) hs (hht.trans hK)]
  exact ⟨key v w hvw, key w v fun L hL hh => (hvw L hL hh).symm⟩

/-- The order can be tested on the singular string links with exactly `d + 1` double points: an
invariant of string links is a Vassiliev invariant of order at most `d` as soon as its alternating
sums over the complete resolutions of these vanish. Indeed the alternating sum over a complete
resolution of a singular string link with one more double point is the difference of the sums
over its two halves, which are complete resolutions of the singular string links obtained by
replacing the last double point by a positive and by a negative crossing (the Vassiliev skein
relation). -/
theorem isVassilievStringLinkInvariant_iff_succ (p : Fin n → ℝ) (h : ℝ) (d : ℕ)
    (v : TangleB n 0 → A) :
    IsVassilievStringLinkInvariant p h d v ↔
      (∀ L L' : TangleB n 0, L.IsStringLink p → L'.IsStringLink p → L.height = h →
        L.FixedEndIsotopic L' → v L = v L') ∧
      ∀ (K : SingularStringLink p (d + 1)) (T : (Fin (d + 1) → Bool) → TangleB n 0),
        K.height = h → K.IsResolution T →
          ∑ ε : Fin (d + 1) → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  have hcard : ∀ (k : ℕ) (ε : Fin k → Bool) (b : Bool),
      (Finset.univ.filter fun j : Fin (k + 1) =>
        (Fin.snoc ε b : Fin (k + 1) → Bool) j = false).card =
        (Finset.univ.filter fun j => ε j = false).card + if b = false then 1 else 0 := by
    intro k ε b
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsplit : ∀ (k : ℕ) (f : (Fin (k + 1) → Bool) → A),
      ∑ ε : Fin (k + 1) → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f ε =
        ∑ ε : Fin k → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f (Fin.snoc ε true) -
          ∑ ε : Fin k → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
              f (Fin.snoc ε false) := by
    intro k f
    rw [← (Fin.snocEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have e : ∀ (b : Bool) (y : Fin k → Bool),
        (Fin.snocEquiv fun _ : Fin (k + 1) => Bool) (b, y) = Fin.snoc y b := fun b y => rfl
    simp only [e, hcard, reduceCtorEq, if_false, if_true, add_zero, pow_succ, mul_neg, mul_one,
      neg_smul, Finset.sum_neg_distrib]
    abel
  constructor
  · rintro ⟨hinv, hvan⟩
    exact ⟨hinv, fun K T hK hT => hvan (d + 1) K T (Nat.lt_succ_self d) hK hT⟩
  · rintro ⟨hinv, hvan⟩
    refine ⟨hinv, fun k K T hdk hK hT => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = d + 1 + m := ⟨k - (d + 1), by omega⟩
    clear hdk
    induction m with
    | zero => exact hvan K T hK hT
    | succ m ih =>
      obtain ⟨K₁, K₂, h1, h2, -, -, hT1, hT2⟩ := hT.exists_faces
      refine (hsplit (d + 1 + m) fun ε => v (T ε)).trans ?_
      rw [ih K₁ _ (h1.trans hK) hT1, ih K₂ _ (h2.trans hK) hT2, sub_zero]

/-! ### The choice of the complete resolution does not matter -/

/-- The vanishing condition may be tested on a single complete resolution of each singular string
link: every singular string link has a complete resolution, any two complete resolutions consist
of isotopic string links, and an invariant takes the same value on isotopic string links. So the
alternating sum depends on the singular string link alone: it is the value on it of the extension
of the invariant by the Vassiliev skein relation. -/
theorem isVassilievStringLinkInvariant_iff_exists_isResolution (p : Fin n → ℝ) (h : ℝ) (d : ℕ)
    (v : TangleB n 0 → A) :
    IsVassilievStringLinkInvariant p h d v ↔
      (∀ L L' : TangleB n 0, L.IsStringLink p → L'.IsStringLink p → L.height = h →
        L.FixedEndIsotopic L' → v L = v L') ∧
      ∀ (k : ℕ) (K : SingularStringLink p k), d < k → K.height = h →
        ∃ T : (Fin k → Bool) → TangleB n 0, K.IsResolution T ∧
          ∑ ε : Fin k → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  constructor
  · rintro ⟨hinv, hvan⟩
    refine ⟨hinv, fun k K hk hK => ?_⟩
    obtain ⟨T, hT⟩ := K.exists_isResolution
    exact ⟨T, hT, hvan k K T hk hK hT⟩
  · rintro ⟨hinv, hex⟩
    refine ⟨hinv, fun k K T hk hK hT => ?_⟩
    obtain ⟨T', hT', hsum⟩ := hex k K hk hK
    rw [← hsum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    obtain ⟨hs, hht⟩ := SingularStringLink.IsResolution.isStringLink hT ε
    obtain ⟨hs', -⟩ := SingularStringLink.IsResolution.isStringLink hT' ε
    rw [hinv (T ε) (T' ε) hs hs' (hht.trans hK) (hT.fixedEndIsotopic hT' ε)]

/-! ### An invariant of order one: the linking integral of two strands -/

/-- On a complete resolution of a singular string link with two double points the alternating
sum of the linking integrals of two distinct strands vanishes: the change of the linking
integral at the first double point does not depend on how the second one is resolved. -/
theorem sum_strandLinking_eq_zero {p : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    (K : SingularStringLink p 2) (T : (Fin 2 → Bool) → TangleB n 0) (hT : K.IsResolution T) :
    ∑ ε : Fin 2 → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
      (T ε).strandLinking i j = 0 := by
  obtain ⟨F, hF, hTF⟩ := hT
  have hval : ∀ ε, (T ε).strandLinking i j =
      Curve.strandLinking (F (fun m => if ε m then 1 else -1) i)
        (F (fun m => if ε m then 1 else -1) j) :=
    fun ε => Curve.strandLinking_congr ((hTF ε).2.2 i) ((hTF ε).2.2 j)
  have hc : ∀ a b : Bool, (fun m : Fin 2 => if ![a, b] m then (1 : ℝ) else -1) =
      Function.update ![(0 : ℝ), if b then 1 else -1] 0 (if a then 1 else -1) := by
    intro a b
    funext m
    fin_cases m <;> cases a <;> cases b <;> simp
  have hJ : ∀ b : Bool, (T ![true, b]).strandLinking i j - (T ![false, b]).strandLinking i j =
      if ((K.branch 0 true).1 = i ∧ (K.branch 0 false).1 = j) ∨
          ((K.branch 0 true).1 = j ∧ (K.branch 0 false).1 = i) then 8 * Real.pi else 0 := by
    intro b
    have key := hF.strandLinking_update_sub hij 0 ![(0 : ℝ), if b then 1 else -1]
      (fun m' hm' => by
        fin_cases m'
        · exact absurd rfl hm'
        · cases b <;> simp)
    rw [hval, hval, hc, hc]
    simpa using key
  have h1 : (Finset.univ.filter fun m : Fin 2 => ![true, true] m = false).card = 0 := by decide
  have h2 : (Finset.univ.filter fun m : Fin 2 => ![false, true] m = false).card = 1 := by decide
  have h3 : (Finset.univ.filter fun m : Fin 2 => ![true, false] m = false).card = 1 := by decide
  have h4 : (Finset.univ.filter fun m : Fin 2 => ![false, false] m = false).card = 2 := by decide
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [finTwoArrowEquiv_symm_apply, h1, h2, h3, h4]
  have e1 := hJ true
  have e2 := hJ false
  simp only [pow_zero, pow_one, one_smul, neg_smul, even_two, Even.neg_pow, one_pow]
  linarith

/-- The linking integral of two distinct strands is a Vassiliev invariant of order at most `1` of
string links, over any points and in a box of any height: it is an isotopy invariant, and its
change at a double point does not depend on how a second double point is resolved. -/
theorem isVassilievStringLinkInvariant_strandLinking (p : Fin n → ℝ) (h : ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    IsVassilievStringLinkInvariant p h 1 fun T : TangleB n 0 => T.strandLinking i j := by
  rw [isVassilievStringLinkInvariant_iff_succ]
  exact ⟨fun L L' hL hL' _ hiso => hL.strandLinking_eq_of_fixedEndIsotopic hL' hiso hij,
    fun K T _ hT => sum_strandLinking_eq_zero hij K T hT⟩

/-- On the two string links that resolve the double point between a vertical strand and a strand
winding through it, the linking integral of the two strands differs by `8π`: the positive
resolution has the larger value. -/
theorem strandLinking_passResolutions (h : ℝ) (hh : 0 < h) :
    (passResolutions h hh fun _ => true).strandLinking 0 1 -
      (passResolutions h hh fun _ => false).strandLinking 0 1 = 8 * Real.pi := by
  have key := (isUnfolding_passSingular h hh).strandLinking_update_sub (i := 0) (j := 1)
    (by decide) 0 0 (fun m' hm' => absurd (Subsingleton.elim m' 0) hm')
  rw [if_pos (Or.inr ⟨rfl, rfl⟩)] at key
  simpa [strandLinking, passResolutions_arc] using key

/-- The linking integral of the two strands is not a Vassiliev invariant of order `0` of the
string links on two strings: it changes when the double point between a vertical strand and a
strand winding through it is resolved positively instead of negatively. So its order is
exactly `1`. -/
theorem not_isVassilievStringLinkInvariant_zero_strandLinking (h : ℝ) (hh : 0 < h) :
    ¬ IsVassilievStringLinkInvariant ![1 / 4, 3 / 4] h 0
      fun T : TangleB 2 0 => T.strandLinking 0 1 := by
  intro hv
  have e := eq_of_isVassilievStringLinkInvariant_zero hv (passSingular h hh) rfl _
    (isResolution_passSingular h hh)
  have hd := strandLinking_passResolutions h hh
  have hpi := Real.pi_pos
  rw [e, sub_self] at hd
  linarith

/-- **The linking number is a Vassiliev invariant of order one.** For two distinct strings `i`
and `j` there is a real-valued Vassiliev invariant `v` of order at most `1` of the string links
over any points with the values of the linking number on the singular string links with one
double point: the value on the positive resolution minus the value on the negative one is `1`
if the double point is a crossing point of the strings `i` and `j`, and `0` if it is a double
point of one string or involves another string. -/
theorem exists_isVassilievStringLinkInvariant_linking (p : Fin n → ℝ) (h : ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    ∃ v : TangleB n 0 → ℝ, IsVassilievStringLinkInvariant p h 1 v ∧
      ∀ (K : SingularStringLink p 1) (T : (Fin 1 → Bool) → TangleB n 0), K.IsResolution T →
        v (T fun _ => true) - v (T fun _ => false) =
          if ((K.branch 0 true).1 = i ∧ (K.branch 0 false).1 = j) ∨
            ((K.branch 0 true).1 = j ∧ (K.branch 0 false).1 = i) then 1 else 0 := by
  have hpi : (8 * Real.pi) ≠ 0 := by positivity
  refine ⟨(8 * Real.pi)⁻¹ • fun T : TangleB n 0 => T.strandLinking i j,
    isVassilievStringLinkInvariant_smul _ (isVassilievStringLinkInvariant_strandLinking p h hij),
    fun K T hT => ?_⟩
  obtain ⟨F, hF, hTF⟩ := hT
  have hval : ∀ ε, (T ε).strandLinking i j =
      Curve.strandLinking (F (fun m => if ε m then 1 else -1) i)
        (F (fun m => if ε m then 1 else -1) j) :=
    fun ε => Curve.strandLinking_congr ((hTF ε).2.2 i) ((hTF ε).2.2 j)
  have key := hF.strandLinking_update_sub hij 0 0
    (fun m' hm' => absurd (Subsingleton.elim m' 0) hm')
  have hc : ∀ b : Bool, (fun _ : Fin 1 => if b then (1 : ℝ) else -1) =
      Function.update (0 : Fin 1 → ℝ) 0 (if b then 1 else -1) := by
    intro b
    funext m
    rw [Subsingleton.elim m 0, Function.update_self]
  have h1 := hc true
  have h2 := hc false
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  show (8 * Real.pi)⁻¹ • (T fun _ => true).strandLinking i j -
    (8 * Real.pi)⁻¹ • (T fun _ => false).strandLinking i j = _
  rw [hval, hval]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [h1, h2, smul_eq_mul, smul_eq_mul, ← mul_sub, key]
  split_ifs
  · exact inv_mul_cancel₀ hpi
  · exact mul_zero _

/-- There is a Vassiliev invariant of order exactly `1` of the string links on two strings: of
order at most `1` and not of order `0`. -/
theorem exists_isVassilievStringLinkInvariant_one_not_zero (h : ℝ) (hh : 0 < h) :
    ∃ v : TangleB 2 0 → ℝ, IsVassilievStringLinkInvariant ![1 / 4, 3 / 4] h 1 v ∧
      ¬ IsVassilievStringLinkInvariant ![1 / 4, 3 / 4] h 0 v := by
  obtain ⟨v, hv, hval⟩ :=
    exists_isVassilievStringLinkInvariant_linking ![1 / 4, 3 / 4] h (i := 0) (j := 1) (by decide)
  refine ⟨v, hv, fun hv0 => ?_⟩
  have e := eq_of_isVassilievStringLinkInvariant_zero hv0 (passSingular h hh) rfl _
    (isResolution_passSingular h hh)
  have hd := hval (passSingular h hh) _ (isResolution_passSingular h hh)
  rw [if_pos (Or.inr ⟨rfl, rfl⟩), e, sub_self] at hd
  exact zero_ne_one hd

/-- There are two string links on two strings over the same points and of the same height that
are told apart by a Vassiliev invariant of order `1`, and so are not isotopic with fixed end
points. -/
theorem exists_isStringLink_not_fixedEndIsotopic (h : ℝ) (hh : 0 < h) :
    ∃ L L' : TangleB 2 0, L.IsStringLink ![1 / 4, 3 / 4] ∧ L'.IsStringLink ![1 / 4, 3 / 4] ∧
      L.height = h ∧ L'.height = h ∧ ¬ L.FixedEndIsotopic L' ∧
      ∃ v : TangleB 2 0 → ℝ, IsVassilievStringLinkInvariant ![1 / 4, 3 / 4] h 1 v ∧ v L ≠ v L' := by
  obtain ⟨v, hv, hval⟩ :=
    exists_isVassilievStringLinkInvariant_linking ![1 / 4, 3 / 4] h (i := 0) (j := 1) (by decide)
  have hd := hval (passSingular h hh) _ (isResolution_passSingular h hh)
  rw [if_pos (Or.inr ⟨rfl, rfl⟩)] at hd
  have hne : v (passResolutions h hh fun _ => true) ≠ v (passResolutions h hh fun _ => false) :=
    fun e => by
      rw [e, sub_self] at hd
      exact zero_ne_one hd
  exact ⟨_, _, isStringLink_passResolutions h hh _, isStringLink_passResolutions h hh _, rfl, rfl,
    fun hiso => hne (hv.1 _ _ (isStringLink_passResolutions h hh _)
      (isStringLink_passResolutions h hh _) rfl hiso), v, hv, hne⟩

/-! ### Invariants of every order, and an invariant that is not of finite type -/

/-- The `d`-th power of the linking integral of two distinct strands is a Vassiliev invariant of
order at most `d` of string links, over any points and in a box of any height. -/
theorem isVassilievStringLinkInvariant_strandLinking_pow (p : Fin n → ℝ) (h : ℝ) {i j : Fin n}
    (hij : i ≠ j) (d : ℕ) :
    IsVassilievStringLinkInvariant p h d fun T : TangleB n 0 => T.strandLinking i j ^ d :=
  ⟨fun L L' hL hL' _ hiso => by
    show L.strandLinking i j ^ d = L'.strandLinking i j ^ d
    rw [hL.strandLinking_eq_of_fixedEndIsotopic hL' hiso hij],
    fun _ _ _ hdk _ hT => hT.sum_strandLinking_pow_eq_zero hij hdk⟩

/-- The `(d + 1)`-st power of the linking integral of the two strands is not a Vassiliev
invariant of order at most `d` of the string links on two strings: on a complete resolution of
the singular string link in which one strand winds `d + 1` times through the other, its
alternating sum is `(d + 1)! (8π) ^ (d + 1)`. -/
theorem not_isVassilievStringLinkInvariant_strandLinking_pow_succ (h : ℝ) (hh : 0 < h) (d : ℕ) :
    ¬ IsVassilievStringLinkInvariant ![1 / 2, 3 / 4] h d
      fun T : TangleB 2 0 => T.strandLinking 0 1 ^ (d + 1) := by
  intro hv
  obtain ⟨T, hT⟩ := (coilSingular (d + 1) h hh).exists_complete_resolution
  have hsum := hv.2 (d + 1) (coilSingular (d + 1) h hh) T (Nat.lt_succ_self d) rfl hT
  rw [hT.sum_strandLinking_pow_self (by decide : (0 : Fin 2) ≠ 1)
    (fun m => Or.inr ⟨rfl, rfl⟩)] at hsum
  have hpi := Real.pi_pos
  exact absurd hsum (by positivity)

/-- **There are Vassiliev invariants of every order.** For every `d` there is a Vassiliev
invariant of the string links on two strings of order at most `d + 1` that is not of order at
most `d`: the conditions of order at most `d` form a strictly decreasing chain. -/
theorem exists_isVassilievStringLinkInvariant_succ_not (h : ℝ) (hh : 0 < h) (d : ℕ) :
    ∃ v : TangleB 2 0 → ℝ, IsVassilievStringLinkInvariant ![1 / 2, 3 / 4] h (d + 1) v ∧
      ¬ IsVassilievStringLinkInvariant ![1 / 2, 3 / 4] h d v :=
  ⟨_, isVassilievStringLinkInvariant_strandLinking_pow _ h (by decide) (d + 1),
    not_isVassilievStringLinkInvariant_strandLinking_pow_succ h hh d⟩

/-- **Not every invariant of string links is of finite type.** The exponential of the linking
integral of the two strands is an invariant of the string links on two strings up to isotopy
with fixed end points, but it is not a Vassiliev invariant of any order: on a complete
resolution of the singular string link in which one strand winds `d + 1` times through the
other, its alternating sum is `(exp (8π) - 1) ^ (d + 1)` times its value on the all-negative
resolution, which is not zero. -/
theorem exists_invariant_not_isVassilievStringLinkInvariant (h : ℝ) (hh : 0 < h) :
    ∃ v : TangleB 2 0 → ℝ,
      (∀ L L' : TangleB 2 0, L.IsStringLink ![1 / 2, 3 / 4] → L'.IsStringLink ![1 / 2, 3 / 4] →
        L.FixedEndIsotopic L' → v L = v L') ∧
      ∀ d, ¬ IsVassilievStringLinkInvariant ![1 / 2, 3 / 4] h d v := by
  refine ⟨fun T => Real.exp (T.strandLinking 0 1), fun L L' hL hL' hiso => by
    show Real.exp _ = Real.exp _
    rw [hL.strandLinking_eq_of_fixedEndIsotopic hL' hiso (by decide)], fun d hv => ?_⟩
  obtain ⟨T, hT⟩ := (coilSingular (d + 1) h hh).exists_complete_resolution
  have hsum := hv.2 (d + 1) (coilSingular (d + 1) h hh) T (Nat.lt_succ_self d) rfl hT
  rw [hT.sum_exp_strandLinking (by decide : (0 : Fin 2) ≠ 1) (fun m => Or.inr ⟨rfl, rfl⟩)] at hsum
  have h1 : Real.exp (8 * Real.pi) - 1 ≠ 0 := by
    have hpos : (0 : ℝ) < 8 * Real.pi := by positivity
    have := Real.one_lt_exp_iff.2 hpos
    linarith
  exact mul_ne_zero (pow_ne_zero _ h1) (Real.exp_pos _).ne' hsum

/-! ### The two isotopy relations agree on string links -/

/-- For two string links over the same points and of the same height the two relations of the
book coincide: they are isotopic, that is, fixed-end isotopic after a rescaling
`(x, y, z) ↦ (f x, y, g z)` of the box of the first, exactly when they are fixed-end isotopic.
The rescaling keeps the box and permutes the end points in an increasing way, so it fixes them,
and it is then itself a fixed-end isotopy. -/
theorem isotopic_iff_fixedEndIsotopic_of_isStringLink {p : Fin n → ℝ} {L L' : TangleB n 0}
    (hL : L.IsStringLink p) (hL' : L'.IsStringLink p) (hh : L.height = L'.height) :
    L.IsotopicB L' ↔ L.FixedEndIsotopic L' := by
  refine ⟨fun h => ?_, FixedEndIsotopic.isotopic⟩
  obtain ⟨T₁, ⟨f, g, hvia⟩, hfix⟩ := h.exists_rescaling
  have hw₁ : T₁.width = L.width := hfix.width_eq.trans (hL'.1.trans hL.1.symm)
  have hh₁ : T₁.height = L.height := hfix.height_eq.trans hh.symm
  obtain ⟨σ, hσ⟩ := hfix.exists_perm_endPoint
  have hfp : ∀ i, f (p i) = p i := by
    refine hvia.diffeo_fst.strictMono.apply_eq_of_forall_apply_eq_perm (σ := σ) fun i => ?_
    have h0 : L'.arc (σ i) 0 = T₁.arc i 0 := hσ (i, false)
    rw [hvia.arc_eq i 0, (hL.2 i).1, (hL'.2 (σ i)).1] at h0
    exact (congrArg Prod.fst h0).symm
  refine (hvia.fixedEndIsotopic hw₁ hh₁ fun i => ⟨?_, ?_⟩).trans hfix
  · rw [hvia.arc_eq i 0, (hL.2 i).1]
    show (f (p i), (0 : ℝ), g L.height) = (p i, 0, L.height)
    rw [hfp i, hvia.snd_height, hh₁]
  · rw [hvia.arc_eq i 1, (hL.2 i).2]
    show (f (p i), (0 : ℝ), g 0) = (p i, 0, 0)
    rw [hfp i, hvia.snd_zero]

/-- A Vassiliev invariant of string links takes the same value on two string links over the
given points and of the given height that are isotopic after a rescaling of the box: it is an
invariant of the isotopy classes of string links in either sense of the book. -/
theorem eq_of_isotopic_of_isVassilievStringLinkInvariant {p : Fin n → ℝ} {h : ℝ} {d : ℕ}
    {v : TangleB n 0 → A} (hv : IsVassilievStringLinkInvariant p h d v) {L L' : TangleB n 0}
    (hL : L.IsStringLink p) (hL' : L'.IsStringLink p) (hh : L.height = h) (hh' : L'.height = h)
    (hiso : L.IsotopicB L') : v L = v L' :=
  hv.1 L L' hL hL' hh
    ((isotopic_iff_fixedEndIsotopic_of_isStringLink hL hL' (hh.trans hh'.symm)).1 hiso)

/-- The converse of the separation conjecture holds: two string links over the same points that
are isotopic with fixed end points are not told apart by any Vassiliev invariant, of any order
and with values in any abelian group. -/
theorem forall_isVassilievStringLinkInvariant_eq_of_fixedEndIsotopic {p : Fin n → ℝ} {h : ℝ}
    {L L' : TangleB n 0} (hL : L.IsStringLink p) (hL' : L'.IsStringLink p) (hh : L.height = h)
    (hiso : L.FixedEndIsotopic L') (B : Type) [AddCommGroup B] (d : ℕ) (v : TangleB n 0 → B)
    (hv : IsVassilievStringLinkInvariant p h d v) : v L = v L' :=
  hv.1 L L' hL hL' hh hiso

/-! ### The height of the box does not matter -/

/-- Fixed-end isotopic tangles have the same height, so the invariance condition may be stated
for two string links of height `h`. -/
theorem isVassilievStringLinkInvariant_iff_heights (p : Fin n → ℝ) (h : ℝ) (d : ℕ)
    (v : TangleB n 0 → A) :
    IsVassilievStringLinkInvariant p h d v ↔
      (∀ L L' : TangleB n 0, L.IsStringLink p → L'.IsStringLink p → L.height = h →
        L'.height = h → L.FixedEndIsotopic L' → v L = v L') ∧
      ∀ (k : ℕ) (K : SingularStringLink p k) (T : (Fin k → Bool) → TangleB n 0),
        d < k → K.height = h → K.IsResolution T →
          ∑ ε : Fin k → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 :=
  ⟨fun hv => ⟨fun L L' hL hL' hh _ hiso => hv.1 L L' hL hL' hh hiso, hv.2⟩,
    fun hv => ⟨fun L L' hL hL' hh hiso =>
      hv.1 L L' hL hL' hh (hiso.height_eq.symm.trans hh) hiso, hv.2⟩⟩

/-- **The height of the box does not matter.** Stretching the box by a factor `c > 0` carries
the Vassiliev invariants of order at most `d` of the string links of height `h` to those of the
string links of height `c h`: for every invariant `v` of the former there is an invariant `w` of
the latter whose value on the image `L'` of a string link `L` under `(x, y, z) ↦ (x, y, c z)` is
the value of `v` on `L`. -/
theorem exists_isVassilievStringLinkInvariant_stretch {p : Fin n → ℝ} {h c : ℝ} (hc : 0 < c)
    {d : ℕ} {v : TangleB n 0 → A} (hv : IsVassilievStringLinkInvariant p h d v) :
    ∃ w : TangleB n 0 → A, IsVassilievStringLinkInvariant p (c * h) d w ∧
      ∀ L L' : TangleB n 0, L.IsStringLink p → L'.IsStringLink p → L.height = h →
        L'.height = c * h →
        (∀ i t, L'.arc i t = ((L.arc i t).1, (L.arc i t).2.1, c * (L.arc i t).2.2)) →
        w L' = v L := by
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  have hcc : ∀ x : ℝ, c⁻¹ * (c * x) = x := fun x => inv_mul_cancel_left₀ hc.ne' x
  refine ⟨fun T => v (T.stretch c⁻¹ hc'), ⟨fun L L' hL hL' hh hiso =>
    hv.1 _ _ (hL.stretch hc') (hL'.stretch hc') (by rw [TangleB.stretch_height, hh, hcc])
      (hiso.stretch hc'), fun k K T hdk hK hT =>
    hv.2 k (K.stretch c⁻¹ hc') _ hdk (by rw [SingularStringLink.stretch_height, hK, hcc])
      (hT.stretch hc')⟩, fun L L' hL hL' hh hh' harc => ?_⟩
  show v (L'.stretch c⁻¹ hc') = v L
  congr 1
  refine TangleB.ext_of (by rw [TangleB.stretch_width, hL'.1, hL.1])
    (by rw [TangleB.stretch_height, hh', hh, hcc]) (fun i t => ?_) (fun j => j.elim0)
  rw [TangleB.stretch_arc, harc, hcc]

/-! ### Dropping components -/

/-- **Dropping components.** Let `f` be an injective map from `n'` indices to the `n` strings.
There is an operation `D` that drops from every tangle with `n` arcs the arcs outside the range
of `f`: the tangle `D T` has the box of `T` and the arcs `T.arc (f i)`. Every Vassiliev invariant
`v'` of order at most `d` of the string links over the points `p (f i)` gives the Vassiliev
invariant `T ↦ v' (D T)` of order at most `d` of the string links over the points `p i`: to
compute it, drop the strings outside the range of `f` and apply `v'`. -/
theorem exists_isVassilievStringLinkInvariant_comp_drop {n' : ℕ} (p : Fin n → ℝ) (h : ℝ) (d : ℕ)
    {f : Fin n' → Fin n} (hf : Function.Injective f) :
    ∃ D : TangleB n 0 → TangleB n' 0,
      (∀ T, (D T).width = T.width ∧ (D T).height = T.height ∧ ∀ i, (D T).arc i = T.arc (f i)) ∧
      ∀ v' : TangleB n' 0 → A, IsVassilievStringLinkInvariant (fun i => p (f i)) h d v' →
        IsVassilievStringLinkInvariant p h d fun T => v' (D T) := by
  refine ⟨fun T => T.dropArcs f hf, fun T => ⟨rfl, rfl, fun i => rfl⟩, fun v' hv' => ?_⟩
  refine ⟨fun L L' hL hL' hLh hiso => hv'.1 _ _ (hL.dropArcs f hf) (hL'.dropArcs f hf) hLh
    (hL.fixedEndIsotopic_dropArcs hL' hiso f hf), fun k K T hdk hKh hres => ?_⟩
  by_cases hall : ∀ j b, (K.branch j b).1 ∈ Set.range f
  · -- all double points lie on the strings that are kept
    choose g hg using hall
    exact hv'.2 k (K.dropStrands f hf g hg) _ hdk hKh (hres.dropArcs f hf g hg)
  · -- a double point lies on a string that is dropped: its two resolutions become isotopic
    simp only [not_forall] at hall
    obtain ⟨j, b, hjb⟩ := hall
    obtain ⟨F, hF, hTF⟩ := id hres
    refine sum_neg_one_pow_smul_eq_zero_of_update j (fun ε => v' ((T ε).dropArcs f hf))
      fun ε => ?_
    exact (hv'.1 _ _ ((hTF ε).1.dropArcs f hf) ((hTF _).1.dropArcs f hf)
      ((hTF ε).2.1.trans hKh) (hres.fixedEndIsotopic_dropArcs_update f hf ⟨b, hjb⟩ ε _)).symm

/-! ### The Vassiliev skein relation -/

/-- **The extension by the Vassiliev skein relation.** A function `v` that takes the same value on
isotopic string links has exactly one extension `w` to singular string links for which the value on
a singular string link is the difference of the values after one double point has been replaced by a
positive and by a negative crossing. The function `v` is of order at most `d` exactly when `w`
vanishes on all singular string links with more than `d` double points. -/
theorem exists_extension_isVassilievStringLinkInvariant_iff {p : Fin n → ℝ} {v : TangleB n 0 → A}
    (hv : ∀ L L' : TangleB n 0, L.IsStringLink p → L'.IsStringLink p → L.FixedEndIsotopic L' →
      v L = v L') :
    ∃ w : ∀ k, SingularStringLink p k → A,
      (∀ w', Checks.VassilievSkein.IsExtension v w' ↔ w' = w) ∧
      ∀ (h : ℝ) (d : ℕ), IsVassilievStringLinkInvariant p h d v ↔
        ∀ (k : ℕ) (K : SingularStringLink p k), d < k → K.height = h → w k K = 0 := by
  obtain ⟨w, hw, hu⟩ := Checks.VassilievSkein.existsUnique_isExtension hv
  refine ⟨w, fun w' => ⟨hu w', fun h => h ▸ hw⟩, fun h d => ⟨fun h0 k K hk hK => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨T, hT⟩ := K.exists_isResolution
    exact (hw.eq_sum hT).trans (h0.2 k K T hk hK hT)
  · exact ⟨fun L L' hL hL' _ => hv L L' hL hL', fun k K T hk hK hT =>
      (hw.eq_sum hT).symm.trans (h0 k K hk hK)⟩

/-! ### Long knots -/

/-- **One string: long knots.** A smooth injective map `j` of Euclidean space into the box turns
every long knot `K` into a string link `S K` on one string, over the point `x` and of height `h`:
the string follows the image of the curve `K`. Every Vassiliev invariant of order at most `d` of
these string links gives one of long knots of the same order, in the sense of
`Knot.LongKnot.IsVassilievOfOrderLE`: its value on a long knot is that on the string link. -/
theorem exists_isVassilievOfOrderLE_longKnot {x h : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) :
    ∃ (j : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ) (S : Knot.LongKnot → TangleB 1 0),
      ContDiff ℝ ∞ j ∧ Function.Injective j ∧
      (∀ K, (S K).IsStringLink (fun _ => x) ∧ (S K).height = h ∧
        ∀ t : ℝ, (S K).arc 0 (Real.sigmoid t) = j (K t)) ∧
      ∀ (d : ℕ) (v : TangleB 1 0 → A), IsVassilievStringLinkInvariant (fun _ => x) h d v →
        Knot.LongKnot.IsVassilievOfOrderLE d fun K => v (S K) := by
  obtain ⟨c, rfl⟩ : ∃ c, Real.sigmoid c = x :=
    ⟨_, SharedLemmasB.LongKnotStrings.sigmoid_parameter hx⟩
  exact ⟨_, SharedLemmasB.LongKnotStrings.string c hh,
    SharedLemmasB.LongKnotStrings.contDiff_squeeze c h,
    SharedLemmasB.LongKnotStrings.squeeze_injective hh,
    fun K => ⟨SharedLemmasB.LongKnotStrings.isStringLink_string c hh K, rfl,
      fun t => SharedLemmasB.LongKnotStrings.strand_sigmoid t⟩,
    fun d v hv => SharedLemmasB.LongKnotStrings.isVassilievOfOrderLE c hh hv⟩

end TangleB.FiniteTypeSanity
