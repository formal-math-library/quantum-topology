import Canon.Skein.Spider.Linear
import Canon.Models.TensorWords
import Canon.Models.ChargeCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Star.Free
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace LinearSpiderSanity

open LinearSpiderData

/-- One-dimensional linear data on the A1 strand set over `ℚ`: every web space `ℚ`, `β = b`,
`u ✶ v = k·uv`, `ρ = r•`, `σ = c•`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).

Catalogue: qt-def-additive-and-linear-spiders. -/
noncomputable abbrev lineData (k b r c : ℚ) : LinearSpiderData (FreeMonoid Unit) ℚ where
  W _ := ModuleCat.of ℚ ℚ
  bare _ := b
  join _ _ := k • LinearMap.mul ℚ ℚ
  rotate _ _ := r • LinearMap.id
  stitch _ _ := c • LinearMap.id

/-- One-dimensional additive data on the A1 strand set: every web space the abelian group `ℤ`,
`β = 1`, join the product (biadditive), `ρ = σ = id`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).

Catalogue: qt-def-additive-and-linear-spiders. -/
abbrev lineDataZ : LinearSpiderData (FreeMonoid Unit) ℤ where
  W _ := ModuleCat.of ℤ ℤ
  bare _ := 1
  join _ _ := LinearMap.mul ℤ ℤ
  rotate _ _ := LinearMap.id
  stitch _ _ := LinearMap.id

/-- A linear spider over `ℚ`: `β = 1/2`, join `2uv`, `ρ = σ = id` satisfies all twelve axioms; the join normalisation `2` and the bare strand `1/2` are
tied by axiom 5 and the zig-zag axiom 11.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem lineData_isSpider : (lineData 2 (1 / 2) 1 1).IsSpider := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;>
    (try apply heq_of_eq) <;> (try simp only [SpiderData.midStitch, cast_eq, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.mul_apply', smul_eq_mul]) <;> ring

/-- A near-miss: linear data (linear rotation and stitch, bilinear join) whose stitch `2•` breaks
the zig-zag axiom 11 is not a linear pre-spider: linearity of the operations alone does not make a
linear spider.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, axiom 11.
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem lineData_not_isPreSpider : ¬ (lineData 1 1 1 2).IsPreSpider := by
  intro h
  have := h.midStitch_bare_join 1 1 (1 : ℚ)
  simp only [SpiderData.midStitch, cast_eq, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.mul_apply', smul_eq_mul] at this
  norm_num at this

/-- The same near-miss is not a linear spider.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, axiom 11.
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem lineData_not_isSpider : ¬ (lineData 1 1 1 2).IsSpider :=
  fun h => lineData_not_isPreSpider h.toIsPreSpider

/-- The new predicate is not vacuous on the standing carrier: some linear spider data over `ℚ` is
not a linear spider, and some is.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem exists_isSpider_and_not_isSpider :
    (∃ D : LinearSpiderData.{0, 0, 0} (FreeMonoid Unit) ℚ, D.IsSpider) ∧
      ∃ D : LinearSpiderData.{0, 0, 0} (FreeMonoid Unit) ℚ, ¬ D.IsSpider :=
  ⟨⟨_, lineData_isSpider⟩, ⟨_, lineData_not_isSpider⟩⟩

/-- Tie to the standing declarations: the linear spider `lineData 2 (1/2) 1 1`, read through the
forgetful map `toSpiderData`, is a spider of sets, and its stitch of the bare strand (the closed
loop `σ_{x,∅}(β_x)`) has value `1/2` in `W(∅)`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem lineData_toSpiderData_isSpider_loop :
    (lineData 2 (1 / 2) 1 1).toSpiderData.IsSpider ∧
      (lineData 2 (1 / 2) 1 1).toSpiderData.stitch (FreeMonoid.of ()) 1
        (cast (congrArg (lineData 2 (1 / 2) 1 1).toSpiderData.W (mul_one _).symm)
          ((lineData 2 (1 / 2) 1 1).bare (FreeMonoid.of ()))) = (1 / 2 : ℚ) :=
  ⟨(isSpider_iff _).1 lineData_isSpider, by
    simp only [cast_eq, LinearMap.id_apply, one_smul]⟩

/-- An additive spider: the data `lineDataZ` over `ℤ` (web spaces the abelian group `ℤ`) satisfies
all twelve axioms.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem lineDataZ_isSpider : lineDataZ.IsSpider := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;>
    (try apply heq_of_eq) <;> (try simp only [SpiderData.midStitch, cast_eq,
    LinearMap.id_apply, LinearMap.mul_apply']) <;> ring

/-- In an additive spider (`R = ℤ`) join is additive in each argument separately (the biadditive
reading of ⸤join is additive⸥), and rotation is additive.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem join_add_left_right {S : Type} [Monoid S] [StarMul S] (D : LinearSpiderData S ℤ)
    (a b : S) (x x' : D.W a) (y y' : D.W b) (u u' : D.W (a * b)) :
    D.join a b (x + x') y = D.join a b x y + D.join a b x' y ∧
      D.join a b x (y + y') = D.join a b x y + D.join a b x y' ∧
      D.rotate a b (u + u') = D.rotate a b u + D.rotate a b u' :=
  ⟨by rw [map_add, LinearMap.add_apply], map_add _ _ _, map_add _ _ _⟩

/-- The other reading of ⸤join is additive⸥, additivity on the product group `W(a) × W(b)`, fails
for the additive spider `lineDataZ`: `(1 + 1) ✶ (1 + 1) = 4`, while `1 ✶ 1 + 1 ✶ 1 = 2`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem lineDataZ_join_not_additive_on_product :
    lineDataZ.IsSpider ∧ ¬ ∀ x x' y y' : ℤ, lineDataZ.join 1 1 (x + x') (y + y') =
      lineDataZ.join 1 1 x y + lineDataZ.join 1 1 x' y' := by
  refine ⟨lineDataZ_isSpider, fun h => ?_⟩
  have := h 1 1 1 1
  simp only [LinearMap.mul_apply'] at this
  norm_num at this

open TensorWords

/-- Coordinates of `(ℚ²)^{⊗|s|}`: functions on the basis words of length `|s|`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (`W(V) = Inv(V)`).

Catalogue: qt-def-additive-and-linear-spiders. -/
abbrev Tens (s : FreeMonoid Unit) : Type := ∀ w : List (Fin 2), w.length = s.length → ℚ

/-- The operations of the tensor spider of `ℚ²` with its standard symmetric form, as spider data of
sets: `W(s) = (ℚ²)^{⊗|s|}`, join the tensor product, rotation the cyclic shift of tensor factors,
bare strand the nested copairing `∑ e_x ⊗ e_{x^rev}`, stitch the contraction of the first `2|a|`
factors by nested pairings.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (the spider of a spherical
category).
Catalogue: qt-def-additive-and-linear-spiders. -/
abbrev tensData : SpiderData.{0, 0} (FreeMonoid Unit) where
  W := Tens
  bare a w _ := if w.drop a.length = (w.take a.length).reverse then 1 else 0
  join {a b} u v w hw := u (w.take a.length) (by simp [hw]) *
    v (w.drop a.length) (by simp [hw])
  rotate a b u w hw := u (w.drop b.length ++ w.take b.length) (by simp [hw])
  stitch a b u w hw := ∑ x : List.Vector (Fin 2) a.length,
    u (x.toList ++ x.toList.reverse ++ w) (by simp [hw, len_star]; omega)

/-- Two webs of the tensor spider agree when all their coordinates agree.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (`W(V) = Inv(V)`).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem tensData_ext {s : FreeMonoid Unit} {u v : tensData.W s} (h : ∀ w hw, u w hw = v w hw) :
    u = v := funext fun w => funext (h w)

/-- Webs of the tensor spider over equal words are `HEq` exactly when their coordinates agree.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (`W(V) = Inv(V)`).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem tensData_heq_iff {s t : FreeMonoid Unit} (h : s = t) (u : tensData.W s)
    (v : tensData.W t) : HEq u v ↔ ∀ w hw, u w hw = v w (hw.trans (congrArg _ h)) := by
  subst h; exact heq_iff_eq.trans ⟨fun e => e ▸ fun _ _ => rfl, tensData_ext⟩

/-- The middle stitch of the tensor spider, coordinate by coordinate.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem tensData_midStitch_apply (b a c : FreeMonoid Unit)
    (x : tensData.W (b * (a * star a * c))) (w : List (Fin 2)) (hw) :
    tensData.midStitch b a c x w hw = ∑ r : List.Vector (Fin 2) a.length,
      x (w.take b.length ++ (r.toList ++ (r.toList.reverse ++ w.drop b.length)))
        (by simp at hw; simp [hw, len_star]; omega) := by
  obtain ⟨p, q, rfl, hp, hq⟩ :=
    split_len (w := w) (m := b.length) (n := c.length) (by simpa using hw)
  simp only [SpiderData.midStitch]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cast_apply' _ _ _ _ (by simp [len_star]; omega)]
  simp [List.take_left', List.drop_left', hp, hq, len_star, tk2, dr2, Nat.add_assoc]

/-- Simplify a coordinate of a composite of tensor spider operations.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
macro "tens_simp" : tactic => `(tactic| simp [*, TensorWords.len_star, TensorWords.tk2,
  TensorWords.dr2, TensorWords.tk0, TensorWords.dr0, List.take_left', List.drop_left',
  Nat.add_assoc, FreeMonoid.length_mul, FreeMonoid.length_one, TensorWords.cast_apply',
  LinearSpiderSanity.tensData_midStitch_apply])

open SpiderData in
/-- The tensor spider of `ℚ²` satisfies all twelve spider axioms.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, axioms 1–12.
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem tensData_isSpider : IsSpider tensData where
  rotate_one_right a u := (tensData_heq_iff (by simp) _ _).2 fun w hw => by tens_simp
  rotate_one_left a u := (tensData_heq_iff (by simp) _ _).2 fun w hw => by tens_simp
  rotate_rotate_rotate a b c u := (tensData_heq_iff (mul_assoc b c a) _ _).2 fun w hw => by
    obtain ⟨p, w', rfl, hp, hw'⟩ :=
      split_len (w := w) (m := b.length) (n := c.length + a.length) (by simp at hw; omega)
    obtain ⟨q, r, rfl, hq, hr⟩ := split_len (m := c.length) (n := a.length) hw'
    tens_simp
  rotate_bare a := (tensData_heq_iff (by simp) _ _).2 fun w hw => by
    obtain ⟨p, q, rfl, hp, hq⟩ :=
      split_len (w := w) (m := a.length) (n := a.length) (by simp [len_star] at hw; omega)
    tens_simp
    simp only [eq_rev_comm (p := p)]
  join_assoc {a b c} u v x := (tensData_heq_iff (mul_assoc a b c) _ _).2 fun w hw => by
    obtain ⟨p, w', rfl, hp, hw'⟩ :=
      split_len (w := w) (m := a.length) (n := b.length + c.length) (by simp at hw; omega)
    obtain ⟨q, r, rfl, hq, hr⟩ := split_len (m := b.length) (n := c.length) hw'
    tens_simp
    ring
  join_bare_one u := (tensData_heq_iff (by simp) _ _).2 fun w hw => by tens_simp
  rotate_join_one a b u v := (tensData_heq_iff (by simp) _ _).2 fun w hw => by tens_simp
  bare_mul a b := (tensData_heq_iff (by simp [mul_assoc]) _ _).2 fun w hw => by
    obtain ⟨p, w', rfl, hp, hw'⟩ := split_len (w := w) (m := a.length)
      (n := b.length + (b.length + a.length)) (by simp [len_star] at hw; omega)
    obtain ⟨q, w'', rfl, hq, hw''⟩ := split_len (w := w') (m := b.length)
      (n := b.length + a.length) hw'
    obtain ⟨r, t, rfl, hr, ht⟩ := split_len (w := w'') (m := b.length) (n := a.length) hw''
    tens_simp
    simp only [app_eq_iff (by simp [hr, hq] : r.length = q.reverse.length),
      eq_rev_comm (p := p), ite_and]
  stitch_one a u := funext fun w => funext fun hw => by
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    refine Fintype.sum_equiv (revEquiv (len_star a).symm) _ _ fun x => ?_
    rw [cast_apply' _ _ _ _ (by simp [len_star])]
    dsimp only
    rw [cast_apply' _ _ _ _ (by simp)]
    tens_simp
  midStitch_bare_join a b u := funext fun w => funext fun hw => by
    tens_simp
    rw [Finset.sum_eq_single_of_mem (vec (w.take a.length).reverse (n := (star a).length) (by
      simp [len_star] at hw ⊢; omega)) (Finset.mem_univ _)]
    · simp
    · intro r _ hr
      exact if_neg fun h => hr (List.Vector.toList_injective (by simpa using h))
  midStitch_join a b c u v := funext fun w => funext fun hw => by
    obtain ⟨p, q, rfl, hp, hq⟩ := split_len (w := w) (m := b.length) (n := c.length)
      (by simpa using hw)
    tens_simp
    refine Fintype.sum_equiv (revEquiv (len_star a).symm) _ _ fun x => ?_
    tens_simp
    ring
  rotate_join u v := funext fun w => funext fun hw => by
    tens_simp
    ring
  stitch_midStitch a b c d x := funext fun w => funext fun hw => by
    obtain ⟨p, q, rfl, hp, hq⟩ := split_len (w := w) (m := b.length) (n := d.length)
      (by simpa using hw)
    tens_simp
    rw [Finset.sum_comm]

/-- The tensor spider of `ℚ²` as linear spider data over `ℚ`: web spaces the `ℚ`-vector spaces
`(ℚ²)^{⊗|s|}` (dimension `2^|s|`), join the tensor product (bilinear), rotation the cyclic shift
and stitch the contraction (linear).
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered), and p. 11 (the
spider of a spherical category).
Catalogue: qt-def-additive-and-linear-spiders. -/
noncomputable def tensLin : LinearSpiderData.{0, 0, 0} (FreeMonoid Unit) ℚ where
  W s := ModuleCat.of ℚ (Tens s)
  bare a := tensData.bare a
  join a b := LinearMap.mk₂ ℚ (fun u v => tensData.join (a := a) (b := b) u v)
    (fun _ _ _ => funext fun _ => funext fun _ => add_mul _ _ _)
    (fun _ _ _ => funext fun _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => funext fun _ => mul_add _ _ _)
    (fun _ _ _ => funext fun _ => funext fun _ => mul_left_comm _ _ _)
  rotate a b :=
    { toFun := tensData.rotate a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  stitch a b :=
    { toFun := tensData.stitch a b
      map_add' := fun _ _ => funext fun _ => funext fun _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => funext fun _ => funext fun _ => (Finset.mul_sum _ _ _).symm }

/-- The tensor spider of `ℚ²` is a linear spider over `ℚ`: a non-degenerate example, with web
spaces of dimension `2^|s|` (not proved here) and a closed loop of value `2` (`tensLin_loop`).
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem tensLin_isSpider : tensLin.IsSpider := tensData_isSpider

/-- Non-degeneracy of the linear tensor spider: a closed loop `σ_{x,∅}(β_x)` has value
`dim ℚ² = 2` (not `0`, not `1`).
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem tensLin_loop :
    (show Tens 1 from tensLin.stitch (FreeMonoid.of ()) 1 (tensLin.bare (FreeMonoid.of ())))
      [] rfl = 2 := by
  show tensData.stitch (FreeMonoid.of ()) 1 (tensData.bare (FreeMonoid.of ())) [] rfl = 2
  simp
  show ((Finset.univ : Finset (List.Vector (Fin 2) 1)).card : ℚ) = 2
  rw [Finset.card_univ, card_vector]
  norm_num

open ChargeCharacter

/-- The operations of the pointed category `Vec_ℤ` with the non-spherical pivotal structure given
by the character `χ(a) = 2^a`, as spider data of sets: `W(s) = ℚ` if the total charge of `s` is
`0` and `W(s) = 0` otherwise, `β_a = χ(a)`, join the product, `ρ_{a,b} = χ(a)^{-2}•`,
`σ_{a,b} = χ(a)•`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10–11, prose (pivotal, not spherical).
Catalogue: qt-def-additive-and-linear-spiders. -/
noncomputable abbrev pivotalData : SpiderData.{0, 0} Charge where
  W s := {q : ℚ // s ≠ 1 → q = 0}
  bare a := ⟨a.chi, fun h => (h (mul_inv_cancel a)).elim⟩
  join {a b} u v := ⟨u.1 * v.1, fun h => by
    by_cases ha : a = 1
    · rw [v.2 (by rintro rfl; exact h (by rw [ha, mul_one])), mul_zero]
    · rw [u.2 ha, zero_mul]⟩
  rotate a b u := ⟨a.chi⁻¹ ^ 2 * u.1, fun h => by
    rw [u.2 (by rwa [mul_comm] at h), mul_zero]⟩
  stitch a b u := ⟨a.chi * u.1, fun h => by
    rw [u.2 (by rwa [show a * star a * b = b from by
      rw [show star a = a⁻¹ from rfl, mul_inv_cancel, one_mul]]), mul_zero]⟩

/-- Webs of `pivotalData` over equal words are `HEq` exactly when their values agree.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem pivotalData_heq_iff {s t : Charge} (h : s = t) (u : pivotalData.W s)
    (v : pivotalData.W t) : HEq u v ↔ u.1 = v.1 := by
  subst h; exact heq_iff_eq.trans Subtype.ext_iff

/-- Extensionality in a web space of `pivotalData`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem pivotalData_ext {s : Charge} {u v : pivotalData.W s} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

/-- A web of `pivotalData` of nonzero total charge has value `0`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem pivotalData_zero_of_ne {s : Charge} (u : pivotalData.W s) (h : s ≠ 1) : u.1 = 0 := u.2 h

/-- Unfold `pivotalData` to values once the casts between its web spaces are removed.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
macro "pivotal_vals" : tactic => `(tactic| ((try simp only [SpiderData.midStitch])
  <;> (try dsimp only) <;> (try simp only [ChargeCharacter.chargeW_cast]) <;> (try dsimp only)
  <;> (try simp only [ChargeCharacter.Charge.chi_mul, ChargeCharacter.Charge.chi_star,
    ChargeCharacter.Charge.chi_one, inv_inv])))

/-- `pivotalData` satisfies every pre-spider axiom, printed axiom 8
included.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, axioms 1–5, 7, 8, 9, 11, 12.
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem pivotalData_isPreSpider : pivotalData.IsPreSpider where
  rotate_one_right a u := (pivotalData_heq_iff (by simp) _ _).2 <| by
    obtain rfl | h := eq_or_ne a 1
    · pivotal_vals; simp
    · pivotal_vals; simp [pivotalData_zero_of_ne u (by simpa using h)]
  rotate_one_left a u := (pivotalData_heq_iff (by simp) _ _).2 <| by pivotal_vals; simp
  rotate_rotate_rotate a b c u := (pivotalData_heq_iff (mul_assoc b c a) _ _).2 <| by
    obtain h | h := eq_or_ne (b * (c * a)) 1
    · have ha : a.chi = (b.chi * c.chi)⁻¹ := by
        rw [← Charge.chi_mul, ← Charge.chi_star]
        exact Charge.chi_congr (by have := congrArg Charge.toInt h; simp at this ⊢; omega)
      have := b.chi_ne_zero; have := c.chi_ne_zero
      pivotal_vals; rw [ha]; field_simp
    · pivotal_vals; simp [pivotalData_zero_of_ne u h]
  rotate_bare a := (pivotalData_heq_iff (by simp) _ _).2 <| by
    have := a.chi_ne_zero
    pivotal_vals; field_simp
  join_assoc u v x := (pivotalData_heq_iff (mul_assoc _ _ _) _ _).2 <| by pivotal_vals; ring
  join_bare_one u := (pivotalData_heq_iff (by simp) _ _).2 <| by pivotal_vals; simp
  rotate_join {a b} u v := pivotalData_ext <| by
    obtain rfl | h := eq_or_ne a 1
    · pivotal_vals; ring
    · pivotal_vals; simp [pivotalData_zero_of_ne u h]
  bare_mul a b := (pivotalData_heq_iff (by simp only [star_mul, mul_assoc]) _ _).2 <| by
    have := a.chi_ne_zero
    pivotal_vals; field_simp
  stitch_midStitch a b c d x := pivotalData_ext <| by
    have := a.chi_ne_zero
    pivotal_vals; field_simp
  midStitch_bare_join a b u := pivotalData_ext <| by
    obtain h | h := eq_or_ne (a * b) 1
    · have hb : b.chi = a.chi⁻¹ := by
        rw [← Charge.chi_star]
        exact Charge.chi_congr (by have := congrArg Charge.toInt h; simp at this ⊢; omega)
      have := a.chi_ne_zero
      pivotal_vals; rw [hb]; field_simp
    · pivotal_vals; simp [pivotalData_zero_of_ne u h]
  midStitch_join a b c u v := pivotalData_ext <| by
    obtain h | h := eq_or_ne (b * a) 1
    · obtain h' | h' := eq_or_ne (star a * c) 1
      · have hb : b.chi = a.chi⁻¹ := by
          rw [← Charge.chi_star]
          exact Charge.chi_congr (by have := congrArg Charge.toInt h; simp at this ⊢; omega)
        have hc : c.chi = a.chi := Charge.chi_congr (by
          have := congrArg Charge.toInt h'; simp at this ⊢; omega)
        have := a.chi_ne_zero
        pivotal_vals; rw [hb, hc]; field_simp
      · pivotal_vals; simp [pivotalData_zero_of_ne v h']
    · pivotal_vals; simp [pivotalData_zero_of_ne u h]

/-- `pivotalData` is not a spider: closing the web of value `1` of `W(a a*)`, `a` of charge `1`,
on the left gives `χ(1) = 2`, on the right `χ(-1) χ(1)^{-2} = 1/8`
(sphericality, printed axiom 10, fails).
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, axiom 10.
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem pivotalData_not_isSpider : ¬ pivotalData.IsSpider := by
  intro h
  have := congrArg Subtype.val
    (h.stitch_one (Charge.ofInt 1) ⟨1, fun h => (h (mul_inv_cancel _)).elim⟩)
  revert this
  pivotal_vals
  rw [show (Charge.ofInt 1).chi = 2 from zpow_one 2]
  norm_num

/-- The non-spherical pivotal `Vec_ℤ` as linear spider data over `ℚ`: web spaces the lines
`zeroIf (s ≠ 1)` of `ℚ`, join the product (bilinear), rotation and stitch scalar (linear).
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
Catalogue: qt-def-additive-and-linear-spiders. -/
noncomputable def pivotalLin : LinearSpiderData.{0, 0, 0} Charge ℚ where
  W s := ModuleCat.of ℚ (zeroIf (s ≠ 1))
  bare a := pivotalData.bare a
  join a b := LinearMap.mk₂ ℚ (fun u v => pivotalData.join (a := a) (b := b) u v)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (mul_left_comm _ _ _))
  rotate a b :=
    { toFun := pivotalData.rotate a b
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (mul_left_comm _ _ _) }
  stitch a b :=
    { toFun := pivotalData.stitch a b
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (mul_left_comm _ _ _) }

/-- A linear pre-spider that is not a linear spider: the non-spherical pivotal `Vec_ℤ` over `ℚ`
satisfies the pre-spider axioms and fails sphericality. This tells `LinearSpiderData.IsSpider` from
`LinearSpiderData.IsPreSpider`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered), axiom 10.
Catalogue: qt-def-additive-and-linear-spiders. -/
theorem pivotalLin_isPreSpider_not_isSpider : pivotalLin.IsPreSpider ∧ ¬ pivotalLin.IsSpider :=
  ⟨pivotalData_isPreSpider, pivotalData_not_isSpider⟩

end LinearSpiderSanity
