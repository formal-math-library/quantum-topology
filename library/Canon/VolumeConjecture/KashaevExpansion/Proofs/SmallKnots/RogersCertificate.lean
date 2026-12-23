/-
A test that a combination of flattened Rogers values is a rational multiple of `π²`.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Rogers
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Rogers
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.LogRelation

/-!
# Certified identities between flattened Rogers values

The points are fractions in a number field with a chosen root.  A certificate adds to a given
combination of flattened Rogers values at the points multiples of reflections, inversions and
lifted five-term configurations, so that the total coefficient of the principal Rogers value at
every point vanishes and one tested relation between logarithms remains.

## Main definitions

* `VolumeConjecture.Expansion.RogersEntry`: a multiple of the value of a flattening at a point.
* `VolumeConjecture.Expansion.RogersCertificate`: the points and the identities to be added.
* `VolumeConjecture.Expansion.RogersCertificate.check`: the test.

## Main results

* `VolumeConjecture.Expansion.RogersCertificate.exists_sum_value`: a checked combination is a
  multiple of `π² / 6` modulo `π²`.
-/

noncomputable section

open Complex Finset
open scoped Real
open FlattenedBloch RogersSheets

namespace VolumeConjecture.Expansion

/-- The multiple `coeff` of the Rogers value of the flattening `(z; p, q)` at the point `z` of
index `point`. -/
structure RogersEntry (m : ℕ) where
  /-- The multiple. -/
  coeff : ℤ
  /-- The index of the point. -/
  point : Fin m
  /-- The first integer. -/
  p : ℤ
  /-- The second integer. -/
  q : ℤ

/-- A multiple of a lifted five-term configuration at five of the points. -/
structure FiveTermStep (m : ℕ) where
  /-- The multiple. -/
  coeff : ℤ
  /-- The indices of the five points. -/
  point : Fin 5 → Fin m
  /-- The first integers. -/
  p : Fin 5 → ℤ
  /-- The second integers. -/
  q : Fin 5 → ℤ

/-- The points, the identities to be added, and the multiple of `2 π I` that closes the relation
between the logarithms. -/
structure RogersCertificate (m : ℕ) where
  /-- The field. -/
  root : RootData
  /-- The points as fractions. -/
  point : Fin m → List ℤ × List ℤ
  /-- Multiples of reflections: the multiple and the points `z` and `1 - z`. -/
  reflection : List (ℤ × Fin m × Fin m)
  /-- Multiples of inversions: the multiple, the points `z` and `1 / z`, and the sign of the
  imaginary part of `z`. -/
  inversion : List (ℤ × Fin m × Fin m × ℤ)
  /-- Multiples of five-term configurations. -/
  fiveTerm : List (FiveTermStep m)
  /-- The multiple of `2 π I`. -/
  turns : ℤ

namespace RogersEntry

variable {m : ℕ} {z : Fin m → ℂ}

/-- The value of an entry at given points. -/
def value (z : Fin m → ℂ) (e : RogersEntry m) : ℂ :=
  e.coeff * (principal (z e.point) +
    π * I / 2 * (e.p * log (1 - z e.point) + e.q * log (z e.point)))

/-- The sum of a function of the entries over the entries at one point. -/
noncomputable def weight (f : RogersEntry m → ℤ) (l : List (RogersEntry m)) (i : Fin m) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun e _ r => Bool.rec (motive := fun _ => ℤ) r
    (intAdd (f e) r) (Nat.beq e.point.1 i.1)) l

/-- The sum with one more entry. -/
theorem weight_cons (f : RogersEntry m → ℤ) (e : RogersEntry m) (l : List (RogersEntry m))
    (i : Fin m) : weight f (e :: l) i = (if e.point = i then f e else 0) + weight f l i := by
  show Bool.rec (motive := fun _ => ℤ) (weight f l i) (intAdd (f e) (weight f l i))
    (Nat.beq e.point.1 i.1) = _
  split_ifs with h
  · rw [h, Nat.beq_refl, intAdd_eq]
  · cases h' : Nat.beq e.point.1 i.1
    · exact (zero_add _).symm
    · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h')) h

/-- An entry has the Rogers value of the flattening. -/
theorem value_eq {F : Flattening} {e : RogersEntry m} (hz : F.z.1 = z e.point) (hp : F.p = e.p)
    (hq : F.q = e.q) : e.value z = e.coeff * rogersTerm F := by
  simp only [value, rogersTerm, principal, hz, hp, hq]
  ring

/-- The sum of the values of a list, collected by points. -/
theorem sum_value_eq (l : List (RogersEntry m)) :
    (l.map (value z)).sum = ∑ i, (weight coeff l i : ℂ) * principal (z i) +
      π * I / 2 * (∑ i, (weight (fun e => e.coeff * e.q) l i : ℂ) * log (z i) +
        ∑ i, (weight (fun e => e.coeff * e.p) l i : ℂ) * log (1 - z i)) := by
  induction l with
  | nil => simp [weight]
  | cons e l ih =>
    simp only [weight_cons, List.map_cons, List.sum_cons, ih, Int.cast_add, add_mul,
      sum_add_distrib, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ,
      if_true, value]
    push_cast
    ring

end RogersEntry

namespace RogersCertificate

variable {m : ℕ} (C : RogersCertificate m)

/-- The point of an index is neither `0` nor `1`. -/
def pointTest (i : Fin m) : Bool :=
  (C.root.eltBall (C.point i).1).neZero && (C.root.eltBall (C.point i).2).neZero &&
    (C.root.eltBall (RootData.oneSub (C.point i)).1).neZero

/-- The test of a reflection. -/
def reflectionTest (r : ℤ × Fin m × Fin m) : Bool :=
  C.root.eqFrac (C.point r.2.2) (RootData.oneSub (C.point r.2.1)) &&
    ((C.root.fracBall (C.point r.2.1)).imPos || (C.root.fracBall (C.point r.2.1)).imNeg)

/-- The test of an inversion. -/
def inversionTest (r : ℤ × Fin m × Fin m × ℤ) : Bool :=
  C.root.eqFrac (C.root.mulFrac (C.point r.2.1) (C.point r.2.2.1)) ([1], [1]) &&
    ((decide (r.2.2.2 = 1) && (C.root.fracBall (C.point r.2.1)).imPos) ||
      (decide (r.2.2.2 = -1) && (C.root.fracBall (C.point r.2.1)).imNeg))

/-- The test of a lifted five-term configuration: the three equations of the points and the five
relations between the log-parameters. -/
def fiveTermTest (s : FiveTermStep m) : Bool :=
  let z := fun k => C.point (s.point k)
  let w := fun k => RootData.oneSub (z k)
  C.root.eqFrac (C.root.mulFrac (z 2) (z 0)) (z 1) &&
  C.root.eqFrac (z 3) (C.root.mulFrac (z 2) (z 4)) &&
  C.root.eqFrac (C.root.mulFrac (z 4) (w 1)) (w 0) &&
  C.root.logTest ![z 2, z 1, z 0] ![2, -2, 2] (s.p 2 - s.p 1 + s.p 0) &&
  C.root.logTest ![z 3, z 1, z 0, w 1, w 0] ![2, -2, 2, 2, -2]
    (s.p 3 - s.p 1 + s.p 0 - s.q 1 + s.q 0) &&
  C.root.logTest ![w 3, w 2, w 1] ![-2, 2, -2] (s.q 3 - s.q 2 + s.q 1) &&
  C.root.logTest ![z 4, w 1, w 0] ![2, 2, -2] (s.p 4 - s.q 1 + s.q 0) &&
  C.root.logTest ![w 4, w 2, w 1, z 0] ![-2, 2, -2, 2] (s.q 4 - s.q 2 + s.q 1 + s.p 0)

/-- The entries of all the added identities. -/
def addedEntries : List (RogersEntry m) :=
  (C.reflection.map fun r => [⟨r.1, r.2.1, 0, 0⟩, ⟨r.1, r.2.2, 0, 0⟩]).flatten ++
    (C.inversion.map fun r => [⟨r.1, r.2.1, 0, 0⟩, ⟨r.1, r.2.2.1, 0, r.2.2.2⟩]).flatten ++
    (C.fiveTerm.map fun s =>
      List.ofFn fun k : Fin 5 => ⟨(-1) ^ (k : ℕ) * s.coeff, s.point k, s.p k, s.q k⟩).flatten

/-- The value of the checked combination in units of `π² / 6`. -/
def sixths : ℤ :=
  3 * C.turns + (C.reflection.map Prod.fst).sum

/-- The test of a combination. -/
def check (l : List (RogersEntry m)) : Bool :=
  decide (∀ i, C.pointTest i = true) &&
  C.reflection.all C.reflectionTest && C.inversion.all C.inversionTest &&
  C.fiveTerm.all C.fiveTermTest &&
  decide (∀ i, RogersEntry.weight RogersEntry.coeff (l ++ C.addedEntries) i = 0) &&
  C.root.logTest (Fin.append C.point fun i => RootData.oneSub (C.point i))
    (Fin.append (fun i => 2 * RogersEntry.weight (fun e => e.coeff * e.q) (l ++ C.addedEntries) i)
      fun i => 2 * RogersEntry.weight (fun e => e.coeff * e.p) (l ++ C.addedEntries) i) C.turns

variable {C} {u : ℂ}

/-- The points of a certificate. -/
theorem point_ne (hu : C.root.IsRoot u) {i : Fin m} (h : C.pointTest i = true) :
    coeffValue u (C.point i).2 ≠ 0 ∧ fracValue u (C.point i) ≠ 0 ∧
      fracValue u (C.point i) ≠ 1 := by
  simp only [pointTest, Bool.and_eq_true] at h
  have hn := (hu.contains_eltBall _).ne_zero h.1.1
  have hd := (hu.contains_eltBall _).ne_zero h.1.2
  refine ⟨hd, div_ne_zero hn hd, fun e => (hu.contains_eltBall _).ne_zero h.2 ?_⟩
  rw [RootData.oneSub, RootData.coeffValue_subElt, (div_eq_one_iff_eq hd).1 e, sub_self]

/-- A tested reflection adds `-π²/6` times its multiple. -/
theorem sum_reflection (hu : C.root.IsRoot u) (hP : ∀ i, C.pointTest i = true)
    {r : ℤ × Fin m × Fin m} (h : C.reflectionTest r = true) :
    RogersEntry.value (fun i => fracValue u (C.point i)) ⟨r.1, r.2.1, 0, 0⟩ +
        RogersEntry.value (fun i => fracValue u (C.point i)) ⟨r.1, r.2.2, 0, 0⟩ =
      -(r.1 : ℂ) * ((π : ℂ) ^ 2 / 6) := by
  simp only [reflectionTest, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨he, him⟩ := h
  have hd := (point_ne hu (hP r.2.1)).1
  have e : fracValue u (C.point r.2.2) = 1 - fracValue u (C.point r.2.1) := by
    rw [← fracValue_oneSub hd]
    exact hu.fracValue_eq_of_eqFrac (point_ne hu (hP r.2.2)).1 hd he
  have hi : (fracValue u (C.point r.2.1)).im ≠ 0 := him.elim
    (fun h => ((hu.im_fracValue _).1 h).ne') fun h => ((hu.im_fracValue _).2 h).ne
  have hr := principal_add_principal_one_sub (mem_slitPlane_iff.2 (.inr hi))
    (mem_slitPlane_iff.2 (.inr (by simpa using hi)))
  simp only [RogersEntry.value, e, Int.cast_zero, zero_mul, add_zero, mul_zero]
  linear_combination (r.1 : ℂ) * hr

/-- A tested inversion adds zero. -/
theorem sum_inversion (hu : C.root.IsRoot u) (hP : ∀ i, C.pointTest i = true)
    {r : ℤ × Fin m × Fin m × ℤ} (h : C.inversionTest r = true) :
    RogersEntry.value (fun i => fracValue u (C.point i)) ⟨r.1, r.2.1, 0, 0⟩ +
      RogersEntry.value (fun i => fracValue u (C.point i)) ⟨r.1, r.2.2.1, 0, r.2.2.2⟩ = 0 := by
  simp only [inversionTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, hs⟩ := h
  obtain ⟨hd, hz0, -⟩ := point_ne hu (hP r.2.1)
  have e1 := hu.fracValue_eq_of_eqFrac (y := ([1], [1]))
    (by
      rw [RootData.mulFrac, hu.coeffValue_mulElt]
      exact mul_ne_zero hd (point_ne hu (hP r.2.2.1)).1)
    (by simp) he
  rw [hu.fracValue_mulFrac] at e1
  have e : fracValue u (C.point r.2.2.1) = (fracValue u (C.point r.2.1))⁻¹ :=
    eq_inv_of_mul_eq_one_right (e1.trans (by simp [fracValue]))
  simp only [RogersEntry.value, e, Int.cast_zero, zero_mul, add_zero, mul_zero, zero_add]
  rcases hs with ⟨hs, hi⟩ | ⟨hs, hi⟩
  · have hi' := (hu.im_fracValue _).1 hi
    rw [hs, principal_inv_of_im_pos hi',
      log_inv _ (slitPlane_arg_ne_pi (mem_slitPlane_iff.2 (.inr hi'.ne')))]
    push_cast
    ring
  · have hi' := (hu.im_fracValue _).2 hi
    rw [hs, principal_inv hi',
      log_inv _ (slitPlane_arg_ne_pi (mem_slitPlane_iff.2 (.inr hi'.ne)))]
    push_cast
    ring

/-- A tested five-term configuration adds a multiple of `π²`. -/
theorem sum_fiveTerm (hu : C.root.IsRoot u) (hP : ∀ i, C.pointTest i = true)
    {s : FiveTermStep m} (h : C.fiveTermTest s = true) :
    ∑ k : Fin 5, RogersEntry.value (fun i => fracValue u (C.point i))
        ⟨(-1) ^ (k : ℕ) * s.coeff, s.point k, s.p k, s.q k⟩ ∈
      AddSubgroup.zmultiples ((π : ℂ) ^ 2) := by
  simp only [fiveTermTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨e2, e3⟩, e4⟩, l2⟩, l3⟩, m3⟩, l4⟩, m4⟩ := h
  have hd := fun k => (point_ne hu (hP (s.point k))).1
  have hne := fun k => (point_ne hu (hP (s.point k))).2
  let F : Fin 5 → Flattening := fun k =>
    ⟨⟨fracValue u (C.point (s.point k)), hne k⟩, s.p k, s.q k⟩
  have hw : ∀ k, fracValue u (RootData.oneSub (C.point (s.point k))) = 1 - (F k).z.1 :=
    fun k => fracValue_oneSub (hd k)
  have hz : ∀ k, fracValue u (C.point (s.point k)) = (F k).z.1 := fun k => rfl
  have hmul : ∀ x y : List ℤ × List ℤ, coeffValue u x.2 ≠ 0 → coeffValue u y.2 ≠ 0 →
      coeffValue u (C.root.mulFrac x y).2 ≠ 0 := fun x y hx hy => by
    rw [RootData.mulFrac, hu.coeffValue_mulElt]
    exact mul_ne_zero hx hy
  have f2 := hu.fracValue_eq_of_eqFrac (hmul _ _ (hd 2) (hd 0)) (hd 1) e2
  have f3 := hu.fracValue_eq_of_eqFrac (hd 3) (hmul _ _ (hd 2) (hd 4)) e3
  have f4 := hu.fracValue_eq_of_eqFrac (x := C.root.mulFrac (C.point (s.point 4))
    (RootData.oneSub (C.point (s.point 1)))) (y := RootData.oneSub (C.point (s.point 0)))
    (hmul _ _ (hd 4) (hd 1)) (hd 0) e4
  simp only [hu.fracValue_mulFrac, hw, hz] at f2 f3 f4
  have h00 : (F 0).z.1 ≠ 0 := (hne 0).1
  have h10 : (F 1).z.1 ≠ 0 := (hne 1).1
  have h11 : 1 - (F 1).z.1 ≠ 0 := sub_ne_zero.2 (hne 1).2.symm
  have g2 : (F 2).z.1 = (F 1).z.1 / (F 0).z.1 := by
    rw [eq_div_iff h00]; exact f2
  have g4 : (F 4).z.1 = (1 - (F 0).z.1) / (1 - (F 1).z.1) := by
    rw [eq_div_iff h11]; exact f4
  have r2 := hu.sum_log_eq_zero l2
  have r3 := hu.sum_log_eq_zero l3
  have k3 := hu.sum_log_eq_zero m3
  have r4 := hu.sum_log_eq_zero l4
  have k4 := hu.sum_log_eq_zero m4
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hz, hw] at r2 r3 k3 r4 k4
  push_cast at r2 r3 k3 r4 k4
  simp only [F] at r2 r3 k3 r4 k4
  have hF : IsLiftedFiveTerm F := by
    refine ⟨⟨(F 0).z.1, (F 1).z.1, h00, (hne 0).2, h10, (hne 1).2, fun e => ?_, fun i => ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (hne 2).2 (g2.trans (by rw [← e, div_self h00]))
    · fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact g2
      · have e : ∀ t : ℂ, t ≠ 0 → 1 - t⁻¹ = -((1 - t) / t) := fun t ht => by
          field_simp
          ring
        rw [f3, g2, g4, e _ h00, e _ h10, neg_div_neg_eq]
        field_simp
      · exact g4
    all_goals simp only [Flattening.logParam, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, F]
    · linear_combination r2 / 2
    · linear_combination r3 / 2
    · linear_combination k3 / 2
    · linear_combination r4 / 2
    · linear_combination k4 / 2
  have h5 := sum_rogersTerm_fiveTerm hF
  simp only [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum,
    QuotientAddGroup.eq_zero_iff] at h5
  convert AddSubgroup.zsmul_mem _ h5 s.coeff using 1
  rw [smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [RogersEntry.value_eq (F := F k) rfl rfl rfl]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- **A checked combination** is `C.sixths * π² / 6` modulo `π²`. -/
theorem exists_sum_value (hu : C.root.IsRoot u) {l : List (RogersEntry m)}
    (h : C.check l = true) :
    ∃ n : ℤ, (l.map (RogersEntry.value fun i => fracValue u (C.point i))).sum =
      (C.sixths : ℂ) * ((π : ℂ) ^ 2 / 6) + n * (π : ℂ) ^ 2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hP, hR⟩, hI⟩, hT⟩, hA⟩, hL⟩ := h
  set z := fun i => fracValue u (C.point i)
  set v := RogersEntry.value z
  -- the added identities
  have hr : ((C.reflection.map fun r : ℤ × Fin m × Fin m =>
      ([⟨r.1, r.2.1, 0, 0⟩, ⟨r.1, r.2.2, 0, 0⟩] : List (RogersEntry m))).flatten.map v).sum =
      -((C.reflection.map Prod.fst).sum : ℂ) * ((π : ℂ) ^ 2 / 6) := by
    revert hR
    induction C.reflection with
    | nil => simp
    | cons r L ih =>
      intro hR
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih fun x hx => hR x (.tail _ hx),
        sum_reflection hu hP (hR r (.head _)), v, z]
      push_cast
      ring
  have hi : ((C.inversion.map fun r : ℤ × Fin m × Fin m × ℤ =>
      ([⟨r.1, r.2.1, 0, 0⟩, ⟨r.1, r.2.2.1, 0, r.2.2.2⟩] : List (RogersEntry m))).flatten.map
        v).sum = 0 := by
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    simpa [v, z] using sum_inversion hu hP (hI r hr)
  obtain ⟨n, hn⟩ : ((C.fiveTerm.map fun s : FiveTermStep m => List.ofFn fun k : Fin 5 =>
      (⟨(-1) ^ (k : ℕ) * s.coeff, s.point k, s.p k, s.q k⟩ : RogersEntry m)).flatten.map v).sum ∈
      AddSubgroup.zmultiples ((π : ℂ) ^ 2) := by
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    refine AddSubgroup.list_sum_mem _ fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    simp only [Function.comp_apply, List.map_ofFn, List.sum_ofFn]
    exact sum_fiveTerm hu hP (hT s hs)
  -- what remains is the relation between the logarithms
  have hsum := RogersEntry.sum_value_eq (z := z) (l ++ C.addedEntries)
  have hlog := hu.sum_log_eq_zero hL
  have hd := fun i => (point_ne hu (hP i)).1
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hlog
  simp only [fun i => fracValue_oneSub (hd i), Int.cast_mul, Int.cast_ofNat, mul_assoc (2 : ℂ),
    ← mul_sum] at hlog
  simp only [hA, Int.cast_zero, zero_mul, sum_const_zero, zero_add] at hsum
  rw [addedEntries, List.map_append, List.map_append, List.map_append, List.sum_append,
    List.sum_append, List.sum_append] at hsum
  simp only [zsmul_eq_mul] at hn
  refine ⟨-n, ?_⟩
  simp only [sixths, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
  simp only [addedEntries, z, v] at hsum hr hi hn hlog ⊢
  linear_combination hsum - hr - hi + hn + (π * I / 4 : ℂ) * hlog -
    (C.turns * (π : ℂ) ^ 2 / 2) * I_sq

end RogersCertificate

end VolumeConjecture.Expansion

end
