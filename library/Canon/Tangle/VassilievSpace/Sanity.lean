import Canon.Tangle.VassilievSpace
import Canon.Tangle.FiniteType.Sanity
import Canon.Lemmas.Tangle.LinkingFloor
import Canon.Lemmas.Tangle.PassSingular
import Canon.Lemmas.Tangle.Unfolding
import Canon.Lemmas.Tangle.ResolutionIsotopy

/-!
# Tests for the modules `V_n` of finite type invariants of string links

The classes of string links: two string links have the same class exactly when they are isotopic
with fixed end points, every class is the class of a string link, there are different classes on
two strings and only one class without strings, and the functions on the classes are the isotopy
invariants of string links.

The modules `V_n`: a function on the classes lies in `V_n` exactly when its alternating sums over
the complete resolutions of the singular string links with more than `n` double points vanish,
and it is enough to take those with `n + 1` double points; the elements of `V_n` are the
Vassiliev invariants of order at most `n`; the constants lie in `V_0`, the `V_n` increase with
`n`, and an element of `V_0` does not see a crossing change; without strings `V_n` is
everything; the invariants of the string links in a box of another height are the elements of
`V_n` read after stretching the box. For values in a commutative ring of characteristic zero, so over `ℚ`, the `d`-th
power of the integer part of the linking number of two strings lies in `V_d` and not in
`V_{d - 1}`, so that the `V_n` increase strictly on two strings; a power of `2` with that
exponent is a rational invariant in no `V_n`, so that the union of the `V_n` is not everything.
Lastly `V_n` is the annihilator of the `(n + 1)`-st term of the Vassiliev filtration of the
formal linear combinations of classes of string links.
-/

namespace TangleB.VassilievSpaceSanity

variable {k : ℕ} {p : Fin k → ℝ}

/-! ### String links up to isotopy -/

/-- Two string links over `p` in the box of height `1` have the same class exactly when they are
isotopic with fixed end points. -/
theorem mk_eq_mk_iff {L L' : TangleB k 0} (hL : L.IsStringLink p) (hh : L.height = 1)
    (hL' : L'.IsStringLink p) (hh' : L'.height = 1) :
    StringLinkClass.mk L hL hh = StringLinkClass.mk L' hL' hh' ↔ L.FixedEndIsotopic L' := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have hr : Equivalence fun M M' : UnitStringLink p => M.1.FixedEndIsotopic M'.1 :=
    ⟨fun M => FixedEndIsotopic.refl M.1, fun h => h.symm, fun h h' => h.trans h'⟩
  exact hr.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- Every class is the class of a string link over `p` in the box of height `1`. -/
theorem exists_mk_eq (c : StringLinkClass p) :
    ∃ (L : TangleB k 0) (hL : L.IsStringLink p) (hh : L.height = 1),
      StringLinkClass.mk L hL hh = c := by
  induction c using Quot.ind with
  | _ M => exact ⟨M.1, M.2.1, M.2.2, rfl⟩

/-- The functions on the classes are the invariants of string links: for a function `v` on
tangles that takes the same value on string links that are isotopic with fixed end points there
is exactly one function on the classes whose value at the class of a string link `L` is `v L`. -/
theorem existsUnique_apply_mk_eq {A : Type*} (v : TangleB k 0 → A)
    (hv : ∀ L L' : TangleB k 0, L.IsStringLink p → L'.IsStringLink p → L.height = 1 →
      L.FixedEndIsotopic L' → v L = v L') :
    ∃! f : StringLinkClass p → A, ∀ L hL hh, f (StringLinkClass.mk L hL hh) = v L := by
  refine ⟨Quot.lift (fun M : UnitStringLink p => v M.1)
    (fun M M' h => hv M.1 M'.1 M.2.1 M'.2.1 M.2.2 h), fun L hL hh => rfl, fun g hg => ?_⟩
  funext c
  obtain ⟨L, hL, hh, rfl⟩ := exists_mk_eq c
  exact hg L hL hh

/-- Conversely a function on the classes is an invariant: it takes the same value on the classes
of two string links that are isotopic with fixed end points. -/
theorem apply_mk_eq_of_fixedEndIsotopic {A : Type*} (f : StringLinkClass p → A)
    {L L' : TangleB k 0} (hL : L.IsStringLink p) (hh : L.height = 1) (hL' : L'.IsStringLink p)
    (hh' : L'.height = 1) (h : L.FixedEndIsotopic L') :
    f (StringLinkClass.mk L hL hh) = f (StringLinkClass.mk L' hL' hh') := by
  rw [(mk_eq_mk_iff hL hh hL' hh').2 h]

/-- On two strings there are string links with different classes: the two resolutions of the
double point between a vertical strand and a strand winding through it. -/
theorem exists_mk_ne :
    ∃ (L L' : TangleB 2 0) (hL : L.IsStringLink ![1 / 4, 3 / 4]) (hh : L.height = 1)
      (hL' : L'.IsStringLink ![1 / 4, 3 / 4]) (hh' : L'.height = 1),
      StringLinkClass.mk L hL hh ≠ StringLinkClass.mk L' hL' hh' := by
  refine ⟨passResolutions 1 one_pos fun _ => true, passResolutions 1 one_pos fun _ => false,
    isStringLink_passResolutions 1 one_pos _, rfl, isStringLink_passResolutions 1 one_pos _, rfl,
    fun h => ?_⟩
  have hiso := (mk_eq_mk_iff _ _ _ _).1 h
  have e := (isStringLink_passResolutions 1 one_pos _).strandLinking_eq_of_fixedEndIsotopic
    (isStringLink_passResolutions 1 one_pos _) hiso (by decide : (0 : Fin 2) ≠ 1)
  have hd := FiniteTypeSanity.strandLinking_passResolutions 1 one_pos
  have hpi := Real.pi_pos
  rw [e, sub_self] at hd
  linarith

/-- Without strings there is only one class, that of the empty string link. -/
theorem subsingleton_of_no_strings (p : Fin 0 → ℝ) : Subsingleton (StringLinkClass p) := by
  refine ⟨fun c c' => ?_⟩
  obtain ⟨L, hL, hh, rfl⟩ := exists_mk_eq c
  obtain ⟨L', hL', hh', rfl⟩ := exists_mk_eq c'
  have e : L = L' := TangleB.ext_of (hL.1.trans hL'.1.symm) (hh.trans hh'.symm)
    (fun i => i.elim0) (fun j => j.elim0)
  subst e
  rfl

/-! ### A function on the classes as a function on tangles -/

/-- On a string link over `p` in the box of height `1` the function on tangles got from a
function on the classes takes the value at the class. -/
theorem toTangleFunction_apply {A : Type*} [Zero A] (f : StringLinkClass p → A)
    {L : TangleB k 0} (hL : L.IsStringLink p) (hh : L.height = 1) :
    StringLinkClass.toTangleFunction f L = f (StringLinkClass.mk L hL hh) :=
  dif_pos ⟨hL, hh⟩

/-- On a tangle that is not a string link over `p` in the box of height `1` the function on
tangles got from a function on the classes vanishes. -/
theorem toTangleFunction_of_not {A : Type*} [Zero A] (f : StringLinkClass p → A)
    {L : TangleB k 0} (h : ¬ (L.IsStringLink p ∧ L.height = 1)) :
    StringLinkClass.toTangleFunction f L = 0 :=
  dif_neg h

/-! ### Membership in `V_n` -/

section Ring

variable {R : Type*} [CommRing R]

/-- A function on the classes lies in `V_n` exactly when, for every singular string link in the
box of height `1` with more than `n` double points and every complete resolution of it, the
alternating sum of its values at the classes of the members of the resolution vanishes. Nothing
is asked of invariance, which a function on the classes has by itself. -/
theorem mem_vassilievStringLinkInvariants_iff (f : StringLinkClass p → R) (n : ℕ) :
    f ∈ vassilievStringLinkInvariants R p n ↔
      ∀ (j : ℕ) (K : SingularStringLink p j) (T : (Fin j → Bool) → TangleB k 0)
        (c : (Fin j → Bool) → StringLinkClass p), n < j → K.height = 1 → K.IsResolution T →
        (∀ ε, ∃ hL hh, c ε = StringLinkClass.mk (T ε) hL hh) →
        ∑ ε : Fin j → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card • f (c ε) = 0 := by
  constructor
  · rintro ⟨-, hf⟩ j K T c hj hK hT hc
    rw [← hf j K T hj hK hT]
    refine Finset.sum_congr rfl fun ε _ => ?_
    obtain ⟨hL, hh, e⟩ := hc ε
    rw [e, toTangleFunction_apply f hL hh]
  · intro h
    refine ⟨fun L L' hL hL' hh hiso => ?_, fun j K T hj hK hT => ?_⟩
    · have hh' : L'.height = 1 := hiso.height_eq.symm.trans hh
      rw [toTangleFunction_apply f hL hh, toTangleFunction_apply f hL' hh',
        apply_mk_eq_of_fixedEndIsotopic f hL hh hL' hh' hiso]
    · have hs := fun ε => SingularStringLink.IsResolution.isStringLink hT ε
      rw [← h j K T (fun ε => StringLinkClass.mk (T ε) (hs ε).1 ((hs ε).2.trans hK)) hj hK hT
        fun ε => ⟨_, _, rfl⟩]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [toTangleFunction_apply f (hs ε).1 ((hs ε).2.trans hK)]

/-- **The elements of `V_n` are the Vassiliev invariants of order at most `n`.** A function `v`
on tangles is a Vassiliev invariant of order at most `n` of the string links over `p` in the box
of height `1` exactly when its values on these string links are those of an element of `V_n` at
their classes. -/
theorem exists_mem_vassilievStringLinkInvariants_iff (v : TangleB k 0 → R) (n : ℕ) :
    (∃ f ∈ vassilievStringLinkInvariants R p n,
        ∀ L hL hh, f (StringLinkClass.mk L hL hh) = v L) ↔
      IsVassilievStringLinkInvariant p 1 n v := by
  constructor
  · rintro ⟨f, hf, hfv⟩
    refine (FiniteTypeSanity.isVassilievStringLinkInvariant_congr fun L hL hh => ?_).1 hf
    rw [toTangleFunction_apply f hL hh, hfv]
  · intro hv
    obtain ⟨f, hf, -⟩ := existsUnique_apply_mk_eq (p := p) v
      fun L L' hL hL' hh hiso => hv.1 L L' hL hL' hh hiso
    refine ⟨f, (FiniteTypeSanity.isVassilievStringLinkInvariant_congr fun L hL hh => ?_).2 hv, hf⟩
    rw [toTangleFunction_apply f hL hh, hf]

/-- **The height of the box does not matter.** For the string links over `p` in a box of any
height `h > 0`, the Vassiliev invariants of order at most `n` are again the elements of `V_n`,
read on the string link stretched to the height `1`: a function `v` on tangles is such an
invariant exactly when there is an `f` in `V_n` whose value at the class of the image of `L`
under `(x, y, z) ↦ (x, y, z / h)` is `v L`, for every string link `L` over `p` of height `h`. -/
theorem isVassilievStringLinkInvariant_iff_exists_mem_stretch {h : ℝ} (hh : 0 < h)
    (v : TangleB k 0 → R) (n : ℕ) :
    IsVassilievStringLinkInvariant p h n v ↔
      ∃ f ∈ vassilievStringLinkInvariants R p n,
        ∀ (L : TangleB k 0) (hL : L.IsStringLink p) (hLh : L.height = h),
          f (StringLinkClass.mk (L.stretch h⁻¹ (inv_pos.2 hh)) (hL.stretch (inv_pos.2 hh))
            (by rw [TangleB.stretch_height, hLh, inv_mul_cancel₀ hh.ne'])) = v L := by
  have hh' : 0 < h⁻¹ := inv_pos.2 hh
  constructor
  · intro hv
    obtain ⟨w, hw, hwv⟩ := FiniteTypeSanity.exists_isVassilievStringLinkInvariant_stretch hh' hv
    rw [inv_mul_cancel₀ hh.ne'] at hw
    obtain ⟨f, hf, hfw⟩ := (exists_mem_vassilievStringLinkInvariants_iff w n).2 hw
    refine ⟨f, hf, fun L hL hLh => ?_⟩
    rw [hfw]
    exact hwv L _ hL (hL.stretch hh') hLh
      (by rw [TangleB.stretch_height, hLh]) fun i t => TangleB.stretch_arc L _ hh' i t
  · rintro ⟨f, hf, hfv⟩
    obtain ⟨w, hw, hwf⟩ := FiniteTypeSanity.exists_isVassilievStringLinkInvariant_stretch hh
      (show IsVassilievStringLinkInvariant p 1 n (StringLinkClass.toTangleFunction f) from hf)
    rw [mul_one] at hw
    refine (FiniteTypeSanity.isVassilievStringLinkInvariant_congr fun L hL hLh => ?_).1 hw
    have h1 : (L.stretch h⁻¹ hh').height = 1 := by
      rw [TangleB.stretch_height, hLh, inv_mul_cancel₀ hh.ne']
    rw [hwf (L.stretch h⁻¹ hh') L (hL.stretch hh') hL h1 (by rw [hLh, mul_one]) fun i t => by
      rw [TangleB.stretch_arc, mul_inv_cancel_left₀ hh.ne'],
      toTangleFunction_apply f (hL.stretch hh') h1, hfv L hL hLh]

/-- Membership in `V_n` can be tested on the singular string links with exactly `n + 1` double
points. -/
theorem mem_vassilievStringLinkInvariants_iff_succ (f : StringLinkClass p → R) (n : ℕ) :
    f ∈ vassilievStringLinkInvariants R p n ↔
      ∀ (K : SingularStringLink p (n + 1)) (T : (Fin (n + 1) → Bool) → TangleB k 0)
        (c : (Fin (n + 1) → Bool) → StringLinkClass p), K.height = 1 → K.IsResolution T →
        (∀ ε, ∃ hL hh, c ε = StringLinkClass.mk (T ε) hL hh) →
        ∑ ε : Fin (n + 1) → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card • f (c ε) = 0 := by
  constructor
  · intro h K T c hK hT hc
    exact (mem_vassilievStringLinkInvariants_iff f n).1 h (n + 1) K T c (Nat.lt_succ_self n) hK
      hT hc
  · intro h
    have hf : IsVassilievStringLinkInvariant p 1 n (StringLinkClass.toTangleFunction f) := by
      rw [FiniteTypeSanity.isVassilievStringLinkInvariant_iff_succ]
      refine ⟨fun L L' hL hL' hh hiso => ?_, fun K T hK hT => ?_⟩
      · have hh' : L'.height = 1 := hiso.height_eq.symm.trans hh
        rw [toTangleFunction_apply f hL hh, toTangleFunction_apply f hL' hh',
          apply_mk_eq_of_fixedEndIsotopic f hL hh hL' hh' hiso]
      · have hs := fun ε => SingularStringLink.IsResolution.isStringLink hT ε
        rw [← h K T (fun ε => StringLinkClass.mk (T ε) (hs ε).1 ((hs ε).2.trans hK)) hK hT
          fun ε => ⟨_, _, rfl⟩]
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [toTangleFunction_apply f (hs ε).1 ((hs ε).2.trans hK)]
    exact hf

/-- The constant functions lie in `V_0`, and so in every `V_n`. -/
theorem const_mem_vassilievStringLinkInvariants (c : R) (n : ℕ) :
    (fun _ : StringLinkClass p => c) ∈ vassilievStringLinkInvariants R p n := by
  obtain ⟨f, hf, hfc⟩ := (exists_mem_vassilievStringLinkInvariants_iff (p := p) (fun _ => c) n).2
    (FiniteTypeSanity.isVassilievStringLinkInvariant_const p 1 n c)
  have e : f = fun _ => c := by
    funext x
    obtain ⟨L, hL, hh, rfl⟩ := exists_mk_eq x
    exact hfc L hL hh
  rwa [← e]

/-- The submodules `V_n` increase with `n`. -/
theorem vassilievStringLinkInvariants_mono {n n' : ℕ} (h : n ≤ n') :
    vassilievStringLinkInvariants R p n ≤ vassilievStringLinkInvariants R p n' :=
  fun _ hf => FiniteTypeSanity.isVassilievStringLinkInvariant_mono hf h

/-- An element of `V_0` does not see a crossing change: it takes the same value at the classes
of the two resolutions of a singular string link with one double point. -/
theorem apply_eq_of_mem_vassilievStringLinkInvariants_zero {f : StringLinkClass p → R}
    (hf : f ∈ vassilievStringLinkInvariants R p 0) (K : SingularStringLink p 1)
    (T : (Fin 1 → Bool) → TangleB k 0) (hK : K.height = 1) (hT : K.IsResolution T)
    (c : (Fin 1 → Bool) → StringLinkClass p)
    (hc : ∀ ε, ∃ hL hh, c ε = StringLinkClass.mk (T ε) hL hh) :
    f (c fun _ => true) = f (c fun _ => false) := by
  have h := (mem_vassilievStringLinkInvariants_iff f 0).1 hf 1 K T c one_pos hK hT hc
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool] at h
  have h1 : (Finset.univ.filter fun m : Fin 1 =>
      (Equiv.funUnique (Fin 1) Bool).symm true m = false).card = 0 := by decide
  have h2 : (Finset.univ.filter fun m : Fin 1 =>
      (Equiv.funUnique (Fin 1) Bool).symm false m = false).card = 1 := by decide
  rw [h1, h2, pow_zero, pow_one, one_smul, neg_smul, one_smul, ← sub_eq_add_neg,
    sub_eq_zero] at h
  exact h

/-- Without strings every function on the classes lies in every `V_n`. -/
theorem vassilievStringLinkInvariants_eq_top_of_no_strings (p : Fin 0 → ℝ) (n : ℕ) :
    vassilievStringLinkInvariants R p n = ⊤ :=
  eq_top_iff.2 fun _ _ => FiniteTypeSanity.isVassilievStringLinkInvariant_of_no_strings p 1 n _

/-! ### Invariants of every order -/

/-- The `d`-th power of the integer part of the linking number of two distinct strings lies in
`V_d`. -/
theorem linkingFloor_pow_mem {i j : Fin k} (hij : i ≠ j) (d : ℕ) {f : StringLinkClass p → R}
    (hf : ∀ L hL hh, f (StringLinkClass.mk L hL hh) = linkingFloor R i j L ^ d) :
    f ∈ vassilievStringLinkInvariants R p d := by
  rw [mem_vassilievStringLinkInvariants_iff]
  intro m K T c hm hK hT hc
  rw [← hT.sum_linkingFloor_pow_eq_zero R hij hm]
  refine Finset.sum_congr rfl fun ε _ => ?_
  obtain ⟨hL, hh, e⟩ := hc ε
  rw [e, hf]

/-- With values in a commutative ring of characteristic zero, the `(d + 1)`-st power of the
integer part of the linking number of the two strings does not lie in `V_d`: on a complete
resolution of the singular string link in which one strand winds `d + 1` times through the other
its alternating sum is `(d + 1)!`. -/
theorem linkingFloor_pow_succ_notMem [CharZero R] (d : ℕ)
    {f : StringLinkClass ![1 / 2, 3 / 4] → R}
    (hf : ∀ L hL hh, f (StringLinkClass.mk L hL hh) = linkingFloor R 0 1 L ^ (d + 1)) :
    f ∉ vassilievStringLinkInvariants R ![1 / 2, 3 / 4] d := by
  intro hmem
  obtain ⟨T, hT⟩ := (coilSingular (d + 1) 1 one_pos).exists_isResolution
  have hs := fun ε => SingularStringLink.IsResolution.isStringLink hT ε
  have hh : ∀ ε, (T ε).height = 1 := fun ε => (hs ε).2
  have h := (mem_vassilievStringLinkInvariants_iff f d).1 hmem (d + 1) _ T
    (fun ε => StringLinkClass.mk (T ε) (hs ε).1 (hh ε)) (Nat.lt_succ_self d) rfl hT
    fun ε => ⟨_, _, rfl⟩
  have h' := hT.sum_linkingFloor_pow_self R (by decide : (0 : Fin 2) ≠ 1)
    (fun m => Or.inr ⟨rfl, rfl⟩)
  refine Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (d + 1)) (h'.symm.trans (Eq.trans ?_ h))
  exact Finset.sum_congr rfl fun ε _ => by rw [hf (T ε) (hs ε).1 (hh ε)]

/-- **The modules `V_n` increase strictly.** For the string links on two strings and values in a
commutative ring of characteristic zero, `V_d` is a proper submodule of `V_{d + 1}`. -/
theorem vassilievStringLinkInvariants_lt_succ [CharZero R] (d : ℕ) :
    vassilievStringLinkInvariants R ![1 / 2, 3 / 4] d <
      vassilievStringLinkInvariants R ![1 / 2, 3 / 4] (d + 1) := by
  refine lt_of_le_of_ne (vassilievStringLinkInvariants_mono (Nat.le_succ d)) fun e => ?_
  obtain ⟨f, hf, -⟩ := existsUnique_apply_mk_eq (p := ![1 / 2, 3 / 4])
    (fun L : TangleB 2 0 => linkingFloor R 0 1 L ^ (d + 1))
    fun L L' hL hL' _ hiso => by
      rw [hL.linkingFloor_eq_of_fixedEndIsotopic R hL' hiso (by decide : (0 : Fin 2) ≠ 1)]
  have h1 := linkingFloor_pow_mem (R := R) (by decide : (0 : Fin 2) ≠ 1) (d + 1) hf
  rw [← e] at h1
  exact linkingFloor_pow_succ_notMem d hf h1

/-! ### The Vassiliev filtration -/

/-- **`V_n` is the annihilator of the `(n + 1)`-st term of the Vassiliev filtration.** In the
module of the formal linear combinations of classes of string links, the `(n + 1)`-st term of the
Vassiliev filtration is spanned by the alternating sums of the classes of the members of the
complete resolutions of the singular string links with `n + 1` double points. A function on the
classes lies in `V_n` exactly when its linear extension to the formal linear combinations
vanishes on this submodule. -/
theorem mem_vassilievStringLinkInvariants_iff_linearCombination_eq_zero
    (f : StringLinkClass p → R) (n : ℕ) :
    f ∈ vassilievStringLinkInvariants R p n ↔
      ∀ x ∈ Submodule.span R {x : StringLinkClass p →₀ R |
          ∃ (K : SingularStringLink p (n + 1)) (T : (Fin (n + 1) → Bool) → TangleB k 0)
            (c : (Fin (n + 1) → Bool) → StringLinkClass p),
            K.height = 1 ∧ K.IsResolution T ∧
            (∀ ε, ∃ hL hh, c ε = StringLinkClass.mk (T ε) hL hh) ∧
            x = ∑ ε : Fin (n + 1) → Bool,
              (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
                Finsupp.single (c ε) (1 : R)},
        Finsupp.linearCombination R f x = 0 := by
  have hval : ∀ c : (Fin (n + 1) → Bool) → StringLinkClass p,
      Finsupp.linearCombination R f (∑ ε : Fin (n + 1) → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
          Finsupp.single (c ε) (1 : R)) =
      ∑ ε : Fin (n + 1) → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card • f (c ε) := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [map_zsmul, Finsupp.linearCombination_single, one_smul]
  rw [mem_vassilievStringLinkInvariants_iff_succ]
  constructor
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨K, T, c, hK, hT, hc, rfl⟩ := hx
      rw [hval]
      exact h K T c hK hT hc
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  · intro h K T c hK hT hc
    rw [← hval]
    exact h _ (Submodule.subset_span ⟨K, T, c, hK, hT, hc, rfl⟩)

end Ring

/-- The source's case: the rational vector spaces `V_n` of the string links on two strings
increase strictly. -/
theorem rat_vassilievStringLinkInvariants_lt_succ (d : ℕ) :
    vassilievStringLinkInvariants ℚ ![1 / 2, 3 / 4] d <
      vassilievStringLinkInvariants ℚ ![1 / 2, 3 / 4] (d + 1) :=
  vassilievStringLinkInvariants_lt_succ d

/-- The integer part of the linking number of the two strings is a rational invariant in `V_1`
that is not in `V_0`. -/
theorem exists_mem_one_notMem_zero :
    ∃ f : StringLinkClass ![1 / 2, 3 / 4] → ℚ,
      (∀ L hL hh, f (StringLinkClass.mk L hL hh) = linkingFloor ℚ 0 1 L) ∧
      f ∈ vassilievStringLinkInvariants ℚ ![1 / 2, 3 / 4] 1 ∧
      f ∉ vassilievStringLinkInvariants ℚ ![1 / 2, 3 / 4] 0 := by
  obtain ⟨f, hf, -⟩ := existsUnique_apply_mk_eq (p := ![1 / 2, 3 / 4])
    (fun L : TangleB 2 0 => linkingFloor ℚ 0 1 L)
    fun L L' hL hL' _ hiso => by
      rw [hL.linkingFloor_eq_of_fixedEndIsotopic ℚ hL' hiso (by decide : (0 : Fin 2) ≠ 1)]
  exact ⟨f, hf,
    linkingFloor_pow_mem (by decide : (0 : Fin 2) ≠ 1) 1 fun L hL hh => by rw [hf, pow_one],
    linkingFloor_pow_succ_notMem 0 fun L hL hh => by rw [hf, zero_add, pow_one]⟩

/-! ### An invariant that is not of finite type -/

/-- **Not every rational invariant of string links is of finite type.** The power of `2` whose
exponent is the integer part of the linking number of the two strings lies in no `V_n`: on a
complete resolution of the singular string link in which one strand winds `n + 1` times through
the other its alternating sum is its value on the all-negative resolution, which is not zero. -/
theorem two_zpow_linkingFloor_notMem (n : ℕ) {f : StringLinkClass ![1 / 2, 3 / 4] → ℚ}
    (hf : ∀ L hL hh, f (StringLinkClass.mk L hL hh) = (2 : ℚ) ^ (linkingFloor ℤ 0 1 L)) :
    f ∉ vassilievStringLinkInvariants ℚ ![1 / 2, 3 / 4] n := by
  intro hmem
  obtain ⟨T, hT⟩ := (coilSingular (n + 1) 1 one_pos).exists_isResolution
  have hs := fun ε => SingularStringLink.IsResolution.isStringLink hT ε
  have hh : ∀ ε, (T ε).height = 1 := fun ε => (hs ε).2
  have h := (mem_vassilievStringLinkInvariants_iff f n).1 hmem (n + 1) _ T
    (fun ε => StringLinkClass.mk (T ε) (hs ε).1 (hh ε)) (Nat.lt_succ_self n) rfl hT
    fun ε => ⟨_, _, rfl⟩
  have h' := hT.sum_two_zpow_linkingFloor (by decide : (0 : Fin 2) ≠ 1)
    (fun m => Or.inr ⟨rfl, rfl⟩)
  refine zpow_ne_zero (linkingFloor ℤ 0 1 (T fun _ => false)) (by norm_num : (2 : ℚ) ≠ 0)
    (h'.symm.trans (Eq.trans ?_ h))
  exact Finset.sum_congr rfl fun ε _ => by rw [hf (T ε) (hs ε).1 (hh ε)]

/-- The union of the rational vector spaces `V_n` of the string links on two strings is not the
whole space of invariants. -/
theorem iSup_vassilievStringLinkInvariants_ne_top :
    ⨆ n, vassilievStringLinkInvariants ℚ ![1 / 2, 3 / 4] n ≠ ⊤ := by
  intro e
  obtain ⟨f, hf, -⟩ := existsUnique_apply_mk_eq (p := ![1 / 2, 3 / 4])
    (fun L : TangleB 2 0 => (2 : ℚ) ^ (linkingFloor ℤ 0 1 L))
    fun L L' hL hL' _ hiso => by
      rw [hL.linkingFloor_eq_of_fixedEndIsotopic ℤ hL' hiso (by decide : (0 : Fin 2) ≠ 1)]
  have hmem : f ∈ ⨆ n, vassilievStringLinkInvariants ℚ ![1 / 2, 3 / 4] n := by
    rw [e]
    exact Submodule.mem_top
  rw [Submodule.mem_iSup_of_directed _
    (Monotone.directed_le fun _ _ h => vassilievStringLinkInvariants_mono h)] at hmem
  obtain ⟨n, hn⟩ := hmem
  exact two_zpow_linkingFloor_notMem n hf hn

end TangleB.VassilievSpaceSanity
