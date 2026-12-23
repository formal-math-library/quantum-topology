/-
Tests of the Temperley–Lieb planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Basis
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.JonesWenzlThree
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Subfactor
import Canon.Lemmas.TemperleyLieb.Count
import Canon.PlanarAlgebra.Shaded.Subfactor
import Canon.PlanarAlgebra.Shaded.TemperleyLieb

/-!
# Tests of the Temperley–Lieb planar algebra

At every loop value the action satisfies the laws of a planar ∗-algebra: it depends on a tangle
only up to isotopy and is compatible with gluing.  The dimensions are the Catalan numbers, the
Jones–Wenzl elements on two and three strands are idempotents of trace `δ ^ 2 - 1` and
`δ ^ 3 - 2δ`, and the trace form is positive for `δ ≥ 2` but not at `δ = 2 cos (π / 4)`.
-/

namespace ShadedPlanar.TemperleyLiebSanity

open TemperleyLiebB
open scoped ComplexConjugate

/-- The pairing (0 3)(1 2). -/
def nested : Diagram 0 4 :=
  ⟨Sum.map _root_.id Fin.rev, by decide⟩

/-- The pairing (0 1)(2 3). -/
def besides : Diagram 0 4 :=
  ⟨Sum.map _root_.id ![1, 0, 3, 2], by decide⟩

/-- The pairing (0 1)(2 5)(3 4). -/
def lopsided : Diagram 0 6 :=
  ⟨Sum.map _root_.id ![1, 0, 5, 4, 3, 2], by decide⟩

/-- The pairing (0 3)(1 2)(4 5), the reflection of `lopsided`. -/
def lopsidedMirror : Diagram 0 6 :=
  ⟨Sum.map _root_.id ![3, 2, 1, 0, 5, 4], by decide⟩

variable (δ : ℝ)

theorem dim_three : Fintype.card (Diagram 0 6) = 5 := by decide +kernel

theorem dim_two : Fintype.card (Diagram 0 4) = 2 := by decide +kernel

/-- Value. The space of colour `(s, 2)` is a plane, spanned by the two pairings of four points. -/
theorem finrank_two (s : Bool) : Module.finrank ℂ (TemperleyLiebSpace (s, 2)) = 2 := by
  rw [Module.finrank_finsupp_self]
  exact dim_two

/-- The dimensions of the spaces are the Catalan numbers, and the shading plays no role. -/
theorem finrank_three (s : Bool) : Module.finrank ℂ (TemperleyLiebSpace (s, 3)) = 5 := by
  rw [Module.finrank_finsupp_self]
  exact dim_three

theorem finrank_zero_one (s : Bool) :
    Module.finrank ℂ (TemperleyLiebSpace (s, 0)) = 1 ∧
      Module.finrank ℂ (TemperleyLiebSpace (s, 1)) = 1 := by
  constructor <;> rw [Module.finrank_finsupp_self] <;>
    first | exact (show Fintype.card (Diagram 0 0) = 1 by decide +kernel) | exact (show Fintype.card (Diagram 0 2) = 1 by decide +kernel)

theorem empty_eq (s : Bool) :
    (temperleyLieb δ).empty s = Finsupp.single (Diagram.id 0) 1 :=
  rfl

theorem unit_two (s : Bool) : (temperleyLieb δ).unit s 2 = Finsupp.single nested 1 := by
  refine (temperleyLieb_act_nofun_eq δ (Y := (s, 2)) _ _ (D := nested) (k := 0) ?_).trans (by rw [pow_zero])
  cases s <;> decide +kernel

theorem capCup_zero :
    (temperleyLieb δ).act (Picture.capCup false 0) nofun = Finsupp.single besides 1 := by
  refine (temperleyLieb_act_nofun_eq δ (Y := (false, 2)) _ _ (D := besides) (k := 0) ?_).trans (by rw [pow_zero])
  decide +kernel

/-- A closed loop is worth the parameter, in a region of either shading. -/
theorem loop (s : Bool) :
    (temperleyLieb δ).act (⟨[Slice.min 0, Slice.max 0], by cases s <;> decide, List.nodup_nil,
      nofun⟩ : Picture (Empty.elim : Empty → Colour) (s, 0)) nofun =
      Finsupp.single (Diagram.id 0) (δ : ℂ) := by
  refine (temperleyLieb_act_nofun_eq δ (Y := (s, 0)) _ _ (D := Diagram.id 0) (k := 1) ?_).trans (by rw [pow_one])
  cases s <;> decide +kernel

/-- A loop next to a through strand, on the other shading. -/
theorem loop_beside :
    (temperleyLieb δ).act (⟨[Slice.min 0, Slice.min 1, Slice.max 1], by decide, List.nodup_nil,
      nofun⟩ : Picture (Empty.elim : Empty → Colour) (false, 1)) nofun =
      Finsupp.single Diagram.arcUp (δ : ℂ) := by
  refine (temperleyLieb_act_nofun_eq δ (Y := (false, 1)) _ _ (D := Diagram.arcUp) (k := 1) ?_).trans (by rw [pow_one])
  decide +kernel

/-- Two loops are worth the square of the parameter. -/
theorem two_loops :
    (temperleyLieb δ).act (⟨[Slice.min 0, Slice.min 1, Slice.max 1, Slice.max 0], by decide,
      List.nodup_nil, nofun⟩ : Picture (Empty.elim : Empty → Colour) (false, 0)) nofun =
      Finsupp.single (Diagram.id 0) ((δ : ℂ) ^ 2) := by
  refine temperleyLieb_act_nofun_eq δ (Y := (false, 0)) _ _ (D := Diagram.id 0) (k := 2) ?_
  decide +kernel

/-- Positions are counted from the left. -/
theorem position :
    (temperleyLieb δ).act (⟨[Slice.min 0, Slice.min 0, Slice.min 1], by decide, List.nodup_nil,
      nofun⟩ : Picture (Empty.elim : Empty → Colour) (false, 3)) nofun =
      Finsupp.single lopsidedMirror 1 := by
  refine (temperleyLieb_act_nofun_eq δ (Y := (false, 3)) _ _ (D := lopsidedMirror) (k := 0) ?_).trans
    (by rw [pow_zero])
  decide +kernel

/-- A disc standing to the right of an arc puts its pairing there. -/
theorem disc_position :
    (temperleyLieb δ).act (⟨[Slice.min 0, Slice.disc 2 ()], by decide, by decide, fun i => by
      cases i; decide⟩ : Picture (fun _ : Unit => ((false, 2) : Colour)) (false, 3))
        (fun _ => Finsupp.single nested 1) = Finsupp.single lopsided 1 := by
  refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 2) : Colour)) (Y := (false, 3)) δ _
      (fun _ => nested) (D := lopsided) (k := 0) ?_).trans
    (by rw [pow_zero])
  decide +kernel

/-- The identity tangle gives a basis element back. -/
theorem act_one_lopsided :
    (temperleyLieb δ).act (Picture.one (true, 3)) (fun _ => Finsupp.single lopsided 1) =
      Finsupp.single lopsided 1 := by
  refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((true, 3) : Colour)) (Y := (true, 3)) δ _
      (fun _ => lopsided) (D := lopsided) (k := 0) ?_).trans
    (by rw [pow_zero])
  decide +kernel

/-- The square of the diagram with a cap and a cup is the loop value times itself. -/
theorem mul_besides :
    (temperleyLieb δ).mul (s := false) (n := 2) (Finsupp.single besides 1)
      (Finsupp.single besides 1) = Finsupp.single besides (δ : ℂ) := by
  have hb : (fun b : Bool => bif b then (Finsupp.single besides (1 : ℂ)) else
      Finsupp.single besides 1) = fun _ => Finsupp.single besides 1 :=
    funext fun b => by cases b <;> rfl
  show (temperleyLieb δ).act (Picture.mul false 2) _ = _
  rw [hb]
  refine (temperleyLieb_act_single_eq (X := fun _ : Bool => ((false, 2) : Colour)) (Y := (false, 2)) δ _
      (fun _ => besides) (D := besides) (k := 1) ?_).trans
    (by rw [pow_one])
  decide +kernel

/-- The closure of the diagram with a cap and a cup is one loop, and that of the unit two. -/
theorem closeRight_values :
    (temperleyLieb δ).act (Picture.closeRight false 2) (fun _ => Finsupp.single besides 1) =
        Finsupp.single (Diagram.id 0) (δ : ℂ) ∧
      (temperleyLieb δ).act (Picture.closeRight false 2) (fun _ => Finsupp.single nested 1) =
        Finsupp.single (Diagram.id 0) ((δ : ℂ) ^ 2) := by
  constructor
  · refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 2) : Colour)) (Y := (false, 0)) δ _
      (fun _ => besides) (D := Diagram.id 0)
      (k := 1) ?_).trans (by rw [pow_one])
    decide +kernel
  · refine temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 2) : Colour)) (Y := (false, 0)) δ _
      (fun _ => nested) (D := Diagram.id 0) (k := 2) ?_
    decide +kernel

/-- The closure around the left of the diagram with a cap and a cup is one loop as well. -/
theorem closeLeft_value :
    (temperleyLieb δ).act (Picture.closeLeft false 2) (fun _ => Finsupp.single besides 1) =
      Finsupp.single (Diagram.id 0) (δ : ℂ) := by
  refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 2) : Colour)) (Y := (false, 0)) δ _
      (fun _ => besides) (D := Diagram.id 0)
    (k := 1) ?_).trans (by rw [pow_one])
  decide +kernel

/-- Property. The dimension of the space of colour `(s, n)` is the `n`-th Catalan number. -/
theorem finrank_eq_catalan (s : Bool) (n : ℕ) :
    Module.finrank ℂ (TemperleyLiebSpace (s, n)) = catalan n := by
  rw [Module.finrank_finsupp_self, card_diagram, if_pos ⟨n, by omega⟩]
  congr 1
  omega

/-- Property. No colour has the zero space: for either shading the `2 n` marked points have at least
one crossingless pairing. -/
theorem nontrivial_space (c : Colour) : Nontrivial (TemperleyLiebSpace c) := by
  have h : 0 < Module.finrank ℂ (TemperleyLiebSpace (c.1, c.2)) := by
    rw [finrank_eq_catalan]
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h1 := succ_mul_catalan_eq_centralBinom c.2
    rw [h0, mul_zero] at h1
    exact (Nat.centralBinom_pos _).ne h1
  exact Module.nontrivial_of_finrank_pos h

/-- Property. For every loop value this is a planar ∗-algebra: the operation of a tangle does not
depend on the word that presents its isotopy class and is compatible with gluing, and a closed
string may be removed at the cost of `δ`. -/
theorem isPlanarStarAlgebra_hasLoopValue :
    IsPlanarStarAlgebra (temperleyLieb δ) ∧ HasLoopValue (temperleyLieb δ) (δ : ℂ) :=
  (starCalculus δ).isPlanarStarAlgebra (temperleyLieb δ) (fun c => boxEmb (2 * c.2))
    (fun _ => boxEmb_injective _) (fun _ => boxEmb_mem)
    (fun T z => boxEmb_stackWord δ z T.word T.valid _) fun _ => boxEmb_star δ

/-- Property. Gluing is composition of the operations, at every loop value. -/
theorem act_glue {J : Type} {I : J → Type} {X : ∀ j, I j → Colour} {Y : J → Colour} {Z : Colour}
    (T : Picture Y Z) (S : ∀ j, Picture (X j) (Y j))
    (x : ∀ q : Σ j, I j, TemperleyLiebSpace (X q.1 q.2)) :
    (temperleyLieb δ).act (T.glue S) x =
      (temperleyLieb δ).act T fun j => (temperleyLieb δ).act (S j) fun i => x ⟨j, i⟩ :=
  (isPlanarStarAlgebra_hasLoopValue δ).1.act_glue T S x

/-- Property. Isotopic words have the same value, at every loop value. -/
theorem act_isotopic {ι : Type} {X : ι → Colour} {Y : Colour} {T T' : Picture X Y}
    (h : Isotopic T T') (x : ∀ i, TemperleyLiebSpace (X i)) :
    (temperleyLieb δ).act T x = (temperleyLieb δ).act T' x :=
  (isPlanarStarAlgebra_hasLoopValue δ).1.isotopic h x

/-- Value. A strand with a bend and the straight strand have the same value. -/
theorem bend_straightens :
    (temperleyLieb δ).act (⟨[Slice.min 0, Slice.min 0, Slice.max 1], by decide, List.nodup_nil,
      nofun⟩ : Picture (Empty.elim : Empty → Colour) (false, 1)) nofun =
      (temperleyLieb δ).act (⟨[Slice.min 0], by decide, List.nodup_nil,
      nofun⟩ : Picture (Empty.elim : Empty → Colour) (false, 1)) nofun :=
  (temperleyLieb_act_nofun_eq δ (Y := (false, 1)) _ _ (D := Diagram.arcUp) (k := 0)
    (by decide +kernel)).trans
    (temperleyLieb_act_nofun_eq δ (Y := (false, 1)) _ _ (D := Diagram.arcUp) (k := 0)
    (by decide +kernel)).symm

theorem mul_linear (x y z : TemperleyLiebSpace (false, 2)) (a : ℂ) :
    (temperleyLieb δ).mul (s := false) (n := 2) (x - a • y) z =
        (temperleyLieb δ).mul (s := false) (n := 2) x z -
          a • (temperleyLieb δ).mul (s := false) (n := 2) y z ∧
      (temperleyLieb δ).mul (s := false) (n := 2) z (x - a • y) =
        (temperleyLieb δ).mul (s := false) (n := 2) z x -
          a • (temperleyLieb δ).mul (s := false) (n := 2) z y := by
  obtain ⟨f, hf⟩ := (isPlanarStarAlgebra_hasLoopValue δ).1.multilinear (Picture.mul false 2)
  have hm : ∀ u v : TemperleyLiebSpace (false, 2),
      (temperleyLieb δ).mul (s := false) (n := 2) u v = f (fun b => bif b then v else u) :=
    fun u v => (hf _).symm
  have e : ∀ u v : TemperleyLiebSpace (false, 2),
      (temperleyLieb δ).mul (s := false) (n := 2) u v =
        f (Function.update (fun _ => v) false u) := fun u v => by
    rw [hm]
    exact congrArg f (funext fun b => by cases b <;> simp)
  have e' : ∀ u v : TemperleyLiebSpace (false, 2),
      (temperleyLieb δ).mul (s := false) (n := 2) u v =
        f (Function.update (fun _ => u) true v) := fun u v => by
    rw [hm]
    exact congrArg f (funext fun b => by cases b <;> simp)
  exact ⟨by simp only [e, f.map_update_sub, f.map_update_smul],
    by simp only [e', f.map_update_sub, f.map_update_smul]⟩

theorem mul_single (d d' D : Diagram 0 4) (k : ℕ)
    (h : stackDiagrams (X := fun _ : Bool => ((false, 2) : Colour)) (fun b => bif b then d' else d) 0
      (Picture.mul false 2).word _ (Picture.mul false 2).valid (Diagram.id 0, 0) = (D, k)) :
    (temperleyLieb δ).mul (s := false) (n := 2) (Finsupp.single d 1) (Finsupp.single d' 1) =
      Finsupp.single D ((δ : ℂ) ^ k) := by
  have e : (fun b : Bool => bif b then (Finsupp.single d' (1 : ℂ)) else Finsupp.single d 1) =
      fun b => Finsupp.single (bif b then d' else d) 1 := funext fun b => by cases b <;> rfl
  show (temperleyLieb δ).act (Picture.mul false 2) _ = _
  rw [e]
  exact temperleyLieb_act_single_eq (X := fun _ : Bool => ((false, 2) : Colour)) (Y := (false, 2)) δ
    _ (fun b => bif b then d' else d) h

/-- The Jones–Wenzl element on two strands: the identity less `δ⁻¹` times cap and cup. -/
noncomputable def jonesWenzlTwo : TemperleyLiebSpace (false, 2) :=
  Finsupp.single nested 1 - (δ : ℂ)⁻¹ • Finsupp.single besides 1

/-- Value. The Jones–Wenzl element on two strands is an idempotent killed by cap and cup, and its
closure is worth `δ ^ 2 - 1`. -/
theorem jonesWenzl_two (hδ : δ ≠ 0) :
    (temperleyLieb δ).mul (s := false) (n := 2) (jonesWenzlTwo δ) (jonesWenzlTwo δ) =
        jonesWenzlTwo δ ∧
      (temperleyLieb δ).mul (s := false) (n := 2) (jonesWenzlTwo δ) (Finsupp.single besides 1) = 0 ∧
      (temperleyLieb δ).act (Picture.closeRight false 2) (fun _ => jonesWenzlTwo δ) =
        Finsupp.single (Diagram.id 0) ((δ : ℂ) ^ 2 - 1) := by
  have h11 := mul_single δ nested nested nested 0 (by decide +kernel)
  have h12 := mul_single δ nested besides besides 0 (by decide +kernel)
  have h21 := mul_single δ besides nested besides 0 (by decide +kernel)
  have h22 := mul_single δ besides besides besides 1 (by decide +kernel)
  have hd : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
  have h2 : (temperleyLieb δ).mul (s := false) (n := 2) (jonesWenzlTwo δ)
      (Finsupp.single besides 1) = 0 := by
    rw [jonesWenzlTwo, (mul_linear δ _ _ _ _).1, h12, h22, pow_zero, pow_one,
      Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hd, sub_self]
  refine ⟨?_, h2, ?_⟩
  · have h1 : (temperleyLieb δ).mul (s := false) (n := 2) (jonesWenzlTwo δ)
        (Finsupp.single nested 1) = jonesWenzlTwo δ := by
      rw [jonesWenzlTwo, (mul_linear δ _ _ _ _).1, h11, h21, pow_zero]
    exact (mul_linear δ (Finsupp.single nested 1) (Finsupp.single besides 1) (jonesWenzlTwo δ)
      (δ : ℂ)⁻¹).2.trans (by rw [h1, h2, smul_zero, sub_zero])
  · obtain ⟨f, hf⟩ :=
      (isPlanarStarAlgebra_hasLoopValue δ).1.multilinear (Picture.closeRight false 2)
    have e : ∀ u : TemperleyLiebSpace (false, 2),
        (temperleyLieb δ).act (Picture.closeRight false 2) (fun _ => u) =
          f (Function.update (fun _ => u) () u) := fun u =>
      (hf _).symm.trans (congrArg f (funext fun _ => by simp))
    have hc := closeRight_values δ
    have eu : ∀ u w : TemperleyLiebSpace (false, 2),
        f (Function.update (fun _ => w) () u) =
          (temperleyLieb δ).act (Picture.closeRight false 2) (fun _ => u) := fun u w =>
      (congrArg f (funext fun _ => by simp)).trans (hf _)
    rw [e, jonesWenzlTwo, f.map_update_sub, f.map_update_smul, eu, eu, hc.1, hc.2,
      Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hd, ← Finsupp.single_sub]

/-- Property. For a loop value at least two the form `(x, y) ↦ tr (y* x)` is positive. -/
theorem trace_form_pos (hδ : 2 ≤ δ) (s : Bool) (n : ℕ) (x : TemperleyLiebSpace (s, n))
    (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (temperleyLieb δ).rightTrace ((temperleyLieb δ).mul ((temperleyLieb δ).star x) x) =
        (r : ℂ) :=
  rightTrace_star_mul_self_pos hδ s n x hx

/-- The involution reflects and conjugates. -/
theorem star_lopsided (z : ℂ) :
    (temperleyLieb δ).star (c := (false, 3)) (Finsupp.single lopsided z) =
      Finsupp.single lopsidedMirror (conj z) := by
  have h : lopsided.mirrorCast rfl rfl = lopsidedMirror := by decide +kernel
  show Finsupp.mapRange conj (map_zero _) (mirrorLin rfl rfl (Finsupp.single lopsided z)) = _
  rw [mirrorLin_single, Finsupp.mapRange_single, h]

theorem star_star (c : Colour) (v : TemperleyLiebSpace c) :
    (temperleyLieb δ).star ((temperleyLieb δ).star v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [temperleyLieb]
  | add a b ha hb =>
    have hadd : ∀ x y : TemperleyLiebSpace c, (temperleyLieb δ).star (x + y) =
        (temperleyLieb δ).star x + (temperleyLieb δ).star y := fun x y => by
      show Finsupp.mapRange conj (map_zero _) (mirrorLin rfl rfl (x + y)) = _
      rw [map_add, Finsupp.mapRange_add (by simp)]
      rfl
    rw [hadd, hadd, ha, hb]
  | single d r =>
    simp [temperleyLieb, mirrorLin_single, Finsupp.mapRange_single, Diagram.mirrorCast_mirrorCast]

/-- The Jones–Wenzl element on three strands is an idempotent killed by both cup-caps, of trace
`δ ^ 3 - 2δ`. -/
theorem jonesWenzlThree_values (hδ : δ ^ 2 ≠ 1) :
    (temperleyLieb δ).mul (s := false) (n := 3) (jonesWenzlThree δ) (jonesWenzlThree δ) =
        jonesWenzlThree δ ∧
      (temperleyLieb δ).mul (s := false) (n := 3) (jonesWenzlThree δ)
          (Finsupp.single cupCapFirst 1) = 0 ∧
      (temperleyLieb δ).mul (s := false) (n := 3) (jonesWenzlThree δ)
          (Finsupp.single cupCapLast 1) = 0 ∧
      (temperleyLieb δ).rightTrace (jonesWenzlThree δ) = (δ : ℂ) ^ 3 - 2 * δ :=
  ⟨jonesWenzlThree_mul_self hδ, (jonesWenzlThree_mul_cupCap hδ).1,
    (jonesWenzlThree_mul_cupCap hδ).2, rightTrace_jonesWenzlThree hδ⟩

/-- At `δ = 2 cos (π / 4)` the trace form has a kernel. -/
theorem exists_traceForm_kernel_cos :
    ∃ x : TemperleyLiebSpace (false, 3), x ≠ 0 ∧
      (temperleyLieb (2 * Real.cos (Real.pi / 4))).rightTrace
        ((temperleyLieb (2 * Real.cos (Real.pi / 4))).mul
          ((temperleyLieb (2 * Real.cos (Real.pi / 4))).star x) x) = 0 :=
  exists_traceForm_kernel (by
    rw [Real.cos_pi_div_four, mul_pow, div_pow, Real.sq_sqrt zero_le_two]
    norm_num)

end ShadedPlanar.TemperleyLiebSanity
