/-
Tests of the dual of a shaded planar algebra.
-/
import Canon.PlanarAlgebra.Shaded.Dual
import Canon.PlanarAlgebra.Shaded.Subfactor
import Canon.PlanarAlgebra.Shaded.TemperleyLieb
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Basis
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Subfactor
import Canon.PlanarAlgebra.Shaded.Dual.Witnesses.ShadingWeight

/-!
# Tests of the dual of a shaded planar algebra

The shading at the distinguished interval is exchanged, in the colours and in the tangles; the
Temperley–Lieb algebra is its own dual, arcs keeping their order; the dual of a planar ∗-algebra
is a planar ∗-algebra.  The exchanged colour is the one met by moving the distinguished interval
over one marked point, and an algebra whose loops weigh the two shadings differently is not its own
dual.
-/

namespace ShadedPlanar.DualSanity

/-- Numbers that remember the shading: a tangle gives `1` when its distinguished interval is
shaded and `0` when it is not; the involution negates on shaded colours. -/
def shadeDetector : Operations fun _ : Colour => ℤ where
  act {_ _ Y} _ _ := if Y.1 then 1 else 0
  star {c} v := if c.1 then -v else v

theorem empty_swapped :
    shadeDetector.dual.empty false = 1 ∧ shadeDetector.dual.empty true = 0 :=
  ⟨rfl, rfl⟩

theorem star_swapped (v : ℤ) :
    shadeDetector.dual.star (c := (false, 2)) v = -v ∧
      shadeDetector.dual.star (c := (true, 2)) v = v :=
  ⟨rfl, rfl⟩

theorem unit_swapped : shadeDetector.dual.unit false 3 = 1 :=
  rfl

/-- The dual has the same number of marked points in every colour. -/
theorem flip_colour (s : Bool) (k : ℕ) : Colour.flip (s, k) = (!s, k) :=
  rfl

/-- Every region of a box of the colour `c.flip` has the shading opposite to the one it has for
`c`, and there are as many marked points. -/
theorem shade_flip (c : Colour) (p : ℕ) :
    shade c.flip.1 p = !shade c.1 p ∧ c.flip.2 = c.2 :=
  ⟨shade_not c.1 p, rfl⟩

/-- No colour is its own dual. -/
theorem flip_ne (c : Colour) : c.flip ≠ c := fun h => by
  have h1 : (!c.1) = c.1 := congrArg Prod.fst h
  simp at h1

theorem flip_flip (c : Colour) : c.flip.flip = c := by
  obtain ⟨s, k⟩ := c
  simp [Colour.flip]

/-- The exchange is the only map of colours which keeps the number of marked points and fixes no
colour. -/
theorem flip_unique (f : Colour → Colour) (hk : ∀ c, (f c).2 = c.2) (hne : ∀ c, f c ≠ c) :
    f = Colour.flip := by
  funext c
  refine Prod.ext ?_ ((hk c).trans (shade_flip c 0).2.symm)
  have h1 : (f c).1 ≠ c.1 := fun h => hne c (Prod.ext h (hk c))
  have h2 : c.flip.1 ≠ c.1 := fun h => flip_ne c (Prod.ext h (shade_flip c 0).2)
  revert h1 h2
  cases (f c).1 <;> cases c.1 <;> cases c.flip.1 <;> simp

/-- The space of colour `c` of the dual is the original space of the exchanged colour: a tangle
of output colour `c` in the dual takes its value in `P c.flip`. -/
theorem dual_space {P : Colour → Type} (O : Operations P) (c : Colour) (v : P c.flip) :
    O.dual.star (c := c) v = O.star (c := c.flip) v :=
  rfl

theorem flipShading_word {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y) :
    T.flipShading.word = T.word :=
  rfl

/-- The three arcs `(0 3)(1 2)(4 5)`, drawn from the outside inwards. -/
def nestedThenArc : Picture (Empty.elim : Empty → Colour) ((true, 3) : Colour) :=
  ⟨[Slice.min 0, Slice.min 0, Slice.min 1], by decide, List.nodup_nil, nofun⟩

/-- The pairing `(0 3)(1 2)(4 5)`. -/
def keptOrder : TemperleyLiebB.Diagram 0 6 :=
  ⟨Sum.map _root_.id ![3, 2, 1, 0, 5, 4], by decide⟩

/-- In the dual of the Temperley–Lieb algebra these arcs keep their left-to-right order: the
exchange of the shadings is no reflection. -/
theorem temperleyLieb_dual_arcs (δ : ℝ) :
    (temperleyLieb δ).dual.act nestedThenArc nofun =
      Finsupp.single keptOrder 1 := by
  show (temperleyLieb δ).act nestedThenArc.flipShading _ = _
  refine Eq.trans ?_ ((temperleyLieb_act_single_eq δ nestedThenArc.flipShading (fun i => i.elim)
    (D := keptOrder) (k := 0) ?_).trans (by rw [pow_zero]; rfl))
  · exact congrArg _ (funext fun i => i.elim)
  decide +kernel

variable {ι : Type} {X : ι → Colour} {Y : Colour}

/-- The slices of a tangle are as wide with the shading exchanged. -/
theorem out_flip (g : Slice ι) : g.out (fun i => (X i).flip) = g.out X := by
  cases g <;> rfl

/-- The moves of isotopy see only the numbers of marked points. -/
theorem step_flip_eq : Step (fun i => (X i).flip) = Step X := by
  funext w w'
  simp only [Step, Exchange, Turn, out_flip]
  rfl

/-- Exchanging the shading commutes with reflection. -/
theorem mirror_flipShading (T : Picture X Y) : T.flipShading.mirror = T.mirror.flipShading := by
  have key : ∀ (a : ℕ) (w : List (Slice ι)),
      mirrorWord (fun i => (X i).flip) a w = mirrorWord X a w := by
    intro a w
    induction w generalizing a with
    | nil => rfl
    | cons g w ih => simp only [mirrorWord, out_flip, ih]
  simp only [Picture.mirror, Picture.flipShading, key]

/-- The dual of a planar ∗-algebra is one, with the same involution. -/
theorem dual_isPlanarStarAlgebra {P : Colour → Type} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} (h : IsPlanarStarAlgebra O) :
    IsPlanarStarAlgebra (P := fun c => P (!c.1, c.2)) O.dual :=
  { multilinear := fun T => h.multilinear T.flipShading
    isotopic := fun hT x => h.isotopic
      (Quot.eqvGen_exact (congrArg
        (Quot.map Picture.flipShading fun _ _ hs => by rwa [step_flip_eq])
        (Quot.eqvGen_sound hT))) x
    act_one := fun {c} x => h.act_one (c := c.flip) x
    act_relabel := fun T e x => h.act_relabel T.flipShading e x
    act_glue := fun T S x => h.act_glue T.flipShading (fun j => (S j).flipShading) x
    star_star := fun x => h.star_star x
    star_add := fun x y => h.star_add x y
    star_smul := fun a x => h.star_smul a x
    act_mirror := fun T x => by
      show O.act T.mirror.flipShading _ = _
      rw [← mirror_flipShading]
      exact h.act_mirror T.flipShading x }

variable {P : Colour → Type*} (O : Operations P)

/-- The dual of the dual has the units, the empty diagram and the involution of the original. -/
theorem dual_dual (n : ℕ) :
    O.dual.dual.empty false = O.empty false ∧ O.dual.dual.empty true = O.empty true ∧
      O.dual.dual.unit false n = O.unit false n ∧ O.dual.dual.unit true n = O.unit true n ∧
      O.dual.dual.star (c := (false, n)) = O.star (c := (false, n)) ∧
      O.dual.dual.star (c := (true, n)) = O.star (c := (true, n)) := by
  have key : ∀ (X X' : Empty → Colour) (Y : Colour) (T : Picture X Y) (T' : Picture X' Y)
      (x : ∀ e, P (X e)) (x' : ∀ e, P (X' e)), T.word = T'.word → O.act T x = O.act T' x' := by
    intro X X' Y T T' x x' hw
    obtain rfl : X = X' := funext fun e => e.elim
    obtain rfl : x = x' := funext fun e => e.elim
    obtain ⟨w, _, _, _⟩ := T
    obtain ⟨w', _, _, _⟩ := T'
    obtain rfl : w = w' := hw
    rfl
  exact ⟨key _ _ _ _ _ _ _ rfl, key _ _ _ _ _ _ _ rfl, key _ _ _ _ _ _ _ rfl,
    key _ _ _ _ _ _ _ rfl, rfl, rfl⟩

/-- The dual evaluates a tangle on the given elements as the original algebra evaluates the
tangle with the other shading. -/
theorem dual_unit (s : Bool) (n : ℕ) :
    O.dual.act (Picture.one (s, n)) = fun x => O.act (Picture.one (s, n)).flipShading x :=
  rfl

/-- The Temperley–Lieb planar algebra does not see the shading, so it is its own dual: the empty
diagram and the unit are the same. -/
theorem temperleyLieb_dual_unit (δ : ℝ) :
    (temperleyLieb δ).dual.empty false = (temperleyLieb δ).empty true ∧
      (temperleyLieb δ).dual.empty true = (temperleyLieb δ).empty false :=
  ⟨rfl, rfl⟩

/-- The Temperley–Lieb planar algebra is its own dual: every tangle acts in the dual as it acts in
the original, the spaces of the two shadings being the same. -/
theorem temperleyLieb_self_dual (δ : ℝ) {ι : Type} {X : ι → Colour} {Y : Colour}
    (T : Picture X Y) (x : ∀ i, TemperleyLiebSpace (X i)) :
    (temperleyLieb δ).dual.act T x = (temperleyLieb δ).act T x :=
  TemperleyLiebB.boxEmb_injective (2 * Y.2)
    ((boxEmb_stackWord (X := fun i => (X i).flip) δ x T.word T.flipShading.valid _).trans
      ((eval_shading δ _ _ _ _ _ _ _).trans (boxEmb_stackWord δ x T.word T.valid _).symm))

/-- For each number of pairs of marked points there are exactly two colours, a colour and its
exchange. -/
theorem eq_or_eq_flip (c d : Colour) : d.2 = c.2 ↔ d = c ∨ d = c.flip := by
  constructor
  · intro h
    obtain ⟨s, k⟩ := c
    obtain ⟨t, l⟩ := d
    obtain rfl : l = k := h
    cases s <;> cases t <;> simp [Colour.flip]
  · rintro (rfl | rfl)
    · rfl
    · exact (shade_flip c 0).2

/-- In a tangle of output colour `c` the distinguished interval is moved over one marked point: one
strand goes round the left of the disc.  The disc must then have the exchanged colour, and with
that colour it is such a tangle. -/
theorem oneClick_valid_iff (c d : Colour) :
    Valid (fun _ : Unit => d) c.1 0 [Slice.min 0, Slice.disc 1 (), Slice.max 0] (2 * c.2) ↔
      d = c.flip := by
  obtain ⟨s, k⟩ := c
  obtain ⟨t, l⟩ := d
  cases s <;> cases t <;>
    simp [Valid, Slice.Fits, shade, Slice.inp, Slice.out, Colour.flip]

/-- The region to the right of the first strand has the shading of the exchanged colour. -/
theorem shade_one (c : Colour) : shade c.1 1 = c.flip.1 := by
  obtain ⟨_ | _, k⟩ := c <;> rfl

/-- Tangles with the same slices act alike on equal arguments. -/
theorem act_heq {P : Colour → Type} (O : Operations P) {ι : Type} {X X' : ι → Colour}
    {Y Y' : Colour} (T : Picture X Y) (T' : Picture X' Y') (x : ∀ i, P (X i))
    (x' : ∀ i, P (X' i)) (hX : X' = X) (hY : Y' = Y) (hw : T'.word = T.word)
    (hx : ∀ i, x' i ≍ x i) : O.act T' x' ≍ O.act T x := by
  subst hX hY
  obtain rfl : x' = x := funext fun i => eq_of_heq (hx i)
  obtain ⟨w, _, _, _⟩ := T
  obtain ⟨w', _, _, _⟩ := T'
  obtain rfl : w' = w := hw
  rfl

/-- The dual of the dual is the original algebra: every tangle acts on corresponding elements to
give corresponding values. -/
theorem dual_dual_act {P : Colour → Type} (O : Operations P) {ι : Type} {X : ι → Colour}
    {Y : Colour} (T : Picture X Y) (x : ∀ i, P (X i)) (x' : ∀ i, P (X i).flip.flip)
    (hx : ∀ i, x' i ≍ x i) :
    O.dual.dual.act T x' ≍ O.act T x :=
  act_heq O T T.flipShading.flipShading x x' (funext fun i => flip_flip (X i)) (flip_flip Y) rfl hx

open FurtherTheory

/-- The closed string in a region of shading `s`. -/
def closedString (s : Bool) : Picture (Empty.elim : Empty → Colour) (s, 0) :=
  ⟨[Slice.min 0, Slice.max 0], by cases s <;> decide, List.nodup_nil, nofun⟩

/-- A closed string around a shaded region is worth `r ^ 2` and one around an unshaded region
`r ^ (-2)`; in the dual the two values are exchanged. -/
theorem dual_closedString (r : ℝ) :
    (weightedScalar r).act (closedString false) nofun = (r : ℂ) ^ (2 : ℤ) ∧
      (weightedScalar r).act (closedString true) nofun = (r : ℂ) ^ (-2 : ℤ) ∧
      (weightedScalar r).dual.act (closedString false) nofun = (r : ℂ) ^ (-2 : ℤ) ∧
      (weightedScalar r).dual.act (closedString true) nofun = (r : ℂ) ^ (2 : ℤ) :=
  ⟨mul_one _, mul_one _, mul_one _, mul_one _⟩

/-- The dual of the algebra of weight `r` is the algebra of weight `r⁻¹`. -/
theorem dual_weightedScalar (r : ℝ) {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
    (x : ι → ℂ) : (weightedScalar r).dual.act T x = (weightedScalar r⁻¹).act T x := by
  show (r : ℂ) ^ shadingWeight (!Y.1) T.word * _ = ((r⁻¹ : ℝ) : ℂ) ^ shadingWeight Y.1 T.word * _
  rw [shadingWeight_not, Complex.ofReal_inv, inv_zpow, zpow_neg]
  rfl

/-- With weight two this is a planar ∗-algebra which is not isomorphic to its dual: there is no
homomorphism to the dual at all, as it would have to exchange the two loop values. -/
theorem weightedScalar_not_self_dual :
    IsPlanarStarAlgebra (weightedScalar 2) ∧
      ¬ ∃ Φ : Colour → (ℂ →ₗ[ℂ] ℂ), IsStarHom (weightedScalar 2) (weightedScalar 2).dual Φ := by
  refine ⟨weightedScalar_isPlanarStarAlgebra two_ne_zero, ?_⟩
  rintro ⟨Φ, h, -⟩
  have he := h (Picture.empty false) nofun
  have hl := h (closedString false) nofun
  have e1 : (weightedScalar 2).act (Picture.empty false) nofun = 1 := mul_one _
  have e2 : ∀ x : Empty → ℂ, (weightedScalar 2).dual.act (Picture.empty false) x = 1 :=
    fun _ => mul_one _
  have l2 : ∀ x : Empty → ℂ, (weightedScalar 2).dual.act (closedString false) x =
      ((2 : ℝ) : ℂ) ^ (-2 : ℤ) := fun _ => mul_one _
  rw [e1, e2] at he
  rw [(dual_closedString 2).1, l2] at hl
  have := (Φ (false, 0)).map_smul (((2 : ℝ) : ℂ) ^ (2 : ℤ)) 1
  rw [smul_eq_mul, mul_one, hl, he] at this
  norm_num at this

end ShadedPlanar.DualSanity
