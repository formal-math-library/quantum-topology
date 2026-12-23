/-
Tests for longitudes in the Wirtinger presentation and for the group after surgery.
-/
import Canon.Lemmas.Links3.Knot.Longitude
import Canon.Published3.Knot.SurgeryGroup
import Canon.Published3.Knot.Wirtinger.Sanity
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Published3.Wirtinger.framedLongitude` and `Published3.Wirtinger.SurgeryGroup`

A longitude commutes with its meridian, has the framing as linking number with its component, and
does not depend on the place where it begins, up to conjugation.  The longitudes of the trefoil, of
the figure-eight knot and of the Hopf link are computed.

Surgery on the unknot gives the cyclic groups of the lens spaces, and surgery on the right-handed
trefoil the groups `⟨a, b | (a b)² = b³ = a ^ (6 - n)⟩`, among them that of the Poincaré sphere.
Surgery on one component of the Hopf link leaves the complement of the other one, a solid torus.
-/

namespace Published3.Wirtinger.SurgeryTest

open Diagram Diagram.Example Multiplicative

variable {D : PD} (o : D.Orientation)

/-! ### Longitudes -/

/-- A longitude commutes with the meridian at the place where it begins: both lie on one torus. -/
theorem meridian_mul_framedLongitude (n : ℤ) (x : D.Dart ⊕ Fin D.loops) :
    meridian o (Sum.elim arcOf loopArc x) * framedLongitude o n x =
      framedLongitude o n x * meridian o (Sum.elim arcOf loopArc x) :=
  commute_meridian_framedLongitude o n x

/-- Linking numbers with a component `b` are a homomorphism to the integers.  A longitude with
framing `n` has the linking number `n` with its own component, and with every other component the
linking number of the two components. -/
theorem exists_linkingHom (b : D.Component) : ∃ φ : LinkGroup D o →* Multiplicative ℤ,
    ∀ x : D.Dart ⊕ Fin D.loops, φ (meridian o (Sum.elim arcOf loopArc x)) =
        ofAdd (if Sum.elim D.componentOf D.loopComponent x = b then 1 else 0) ∧
      ∀ n : ℤ, φ (framedLongitude o n x) =
        ofAdd (if Sum.elim D.componentOf D.loopComponent x = b then n
          else D.linking o b (Sum.elim D.componentOf D.loopComponent x)) := by
  have hx : IsLabelling o fun a : Arc D => ofAdd (if component a = b then (1 : ℤ) else 0) := by
    intro d _ _
    have h : component (arcOf (D.opp d)) = component (arcOf d) := D.componentOf_opp d
    beta_reduce
    rw [h, mul_comm]
  have h : ∀ x : D.Dart ⊕ Fin D.loops, homOf hx (meridian o (Sum.elim arcOf loopArc x)) =
      ofAdd (if Sum.elim D.componentOf D.loopComponent x = b then 1 else 0) := fun x => by
    rw [homOf_meridian hx]
    rcases x with d | k <;> rfl
  exact ⟨homOf hx, fun x => ⟨h x, fun n => map_framedLongitude o b _ h n x⟩⟩

/-- Longitudes of one component that begin at different places are conjugate, together with the
meridians there. -/
theorem exists_conj {x y : D.Dart ⊕ Fin D.loops}
    (h : Sum.elim D.componentOf D.loopComponent x = Sum.elim D.componentOf D.loopComponent y) :
    ∃ u : LinkGroup D o,
      u * meridian o (Sum.elim arcOf loopArc x) * u⁻¹ = meridian o (Sum.elim arcOf loopArc y) ∧
        ∀ n, u * framedLongitude o n x * u⁻¹ = framedLongitude o n y := by
  obtain ⟨u, h1, h2⟩ := exists_semiconjBy o h
  exact ⟨u, mul_inv_eq_of_eq_mul h1, fun n => mul_inv_eq_of_eq_mul (h2 n)⟩

/-- An end of a strand in the diagram of the right-handed trefoil. -/
def trefoilDart (c : Fin 3) (i : ZMod 4) : trefoilRight.Dart := (c, i)

/-- The meridian `m i` of the arc that passes over at the crossing `i` of the right-handed trefoil.
The Wirtinger relations are `m 1 * m 0 = m 0 * m 2 = m 2 * m 1`. -/
def m (i : Fin 3) : LinkGroup trefoilRight trefoilRightOrientation :=
  meridian _ (arcOf (trefoilDart i 0))

/-- The right-handed trefoil has the longitudes `m 2 * m 0 * m 1 * m 0 ^ (n - 3)`. -/
theorem framedLongitude_trefoil (n : ℤ) :
    framedLongitude trefoilRightOrientation n (Sum.inl (trefoilDart 0 0)) =
      m 2 * m 0 * m 1 * m 0 ^ (n - 3) := by
  have h1 : (passages trefoilRight [if trefoilRightOrientation.out (trefoilDart 0 0) then
      trefoilDart 0 0 else trefoilRight.edge (trefoilDart 0 0)]).filter
        (fun a => !trefoilRight.isOver a) =
          [trefoilDart 2 1, trefoilDart 0 1, trefoilDart 1 1] := by
    decide
  have h2 : trefoilRight.linking trefoilRightOrientation
      (trefoilRight.componentOf (trefoilDart 0 0))
        (trefoilRight.componentOf (trefoilDart 0 0)) = 3 := by
    decide
  unfold framedLongitude
  rw [Sum.elim_inl, h1, h2]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sign_trefoilRight,
    zpow_one, mul_one, ← mul_assoc]
  rw [arcOf_trefoil (trefoilRight.rot (trefoilDart 2 1)),
    arcOf_trefoil (trefoilRight.rot (trefoilDart 0 1)),
    arcOf_trefoil (trefoilRight.rot (trefoilDart 1 1))]
  rfl

/-- An end of a strand in the diagram of the figure-eight knot. -/
def figureEightDart (c : Fin 4) (i : ZMod 4) : figureEight.Dart := (c, i)

/-- The figure-eight knot with the meridians `g₁, g₂, g₃, g₄` of its four arcs has the longitudes
`g₄ g₁⁻¹ g₂ g₃⁻¹ g₁ ^ n`, from the first arc on.  For `n = 0` the inverse, which runs against the
direction of the knot, is `g₃ g₂⁻¹ g₁ g₄⁻¹`. -/
theorem framedLongitude_figureEight {G : Type*} [Group G] {g : Fin 4 → G}
    (h : IsLabelling figureEightOrientation (figureEightLabel g)) (n : ℤ) :
    homOf h (framedLongitude figureEightOrientation n (Sum.inl (figureEightDart 3 1))) =
      g 3 * (g 0)⁻¹ * g 1 * (g 2)⁻¹ * g 0 ^ n := by
  have h1 : (passages figureEight [if figureEightOrientation.out (figureEightDart 3 1) then
      figureEightDart 3 1 else figureEight.edge (figureEightDart 3 1)]).filter
        (fun a => !figureEight.isOver a) = [figureEightDart 1 0, figureEightDart 3 0,
          figureEightDart 0 0, figureEightDart 2 0] := by
    decide
  have h2 : figureEight.linking figureEightOrientation
      (figureEight.componentOf (figureEightDart 3 1))
        (figureEight.componentOf (figureEightDart 3 1)) = 0 := by
    decide
  have h3 : figureEight.sign figureEightOrientation (figureEightDart 0 0).1 = 1 ∧
      figureEight.sign figureEightOrientation (figureEightDart 1 0).1 = 1 ∧
        figureEight.sign figureEightOrientation (figureEightDart 2 0).1 = -1 ∧
          figureEight.sign figureEightOrientation (figureEightDart 3 0).1 = -1 := by
    decide
  unfold framedLongitude
  rw [Sum.elim_inl, h1, h2, sub_zero]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_mul, map_inv, map_zpow,
    mul_one, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, zpow_one, zpow_neg_one, homOf_meridian, ← mul_assoc]
  rfl

/-- An end of a strand in the diagram of the Hopf link. -/
def hopfDart (c : Fin 2) (i : ZMod 4) : hopf.Dart := (c, i)

/-- A longitude of a component of the Hopf link is the meridian of the other component times a power
of its own meridian. -/
theorem framedLongitude_hopf (n : ℤ) :
    framedLongitude hopfOrientation n (Sum.inl (hopfDart 0 1)) =
      meridian _ (arcOf (hopfDart 1 1)) * meridian _ (arcOf (hopfDart 0 1)) ^ n := by
  have h1 : (passages hopf [if hopfOrientation.out (hopfDart 0 1) then hopfDart 0 1 else
      hopf.edge (hopfDart 0 1)]).filter (fun a => !hopf.isOver a) = [hopfDart 1 2] := by
    decide
  have h2 : hopf.linking hopfOrientation (hopf.componentOf (hopfDart 0 1))
      (hopf.componentOf (hopfDart 0 1)) = 0 := by
    decide
  have h3 : hopf.sign hopfOrientation (hopfDart 1 2).1 = 1 := by decide
  have h4 : arcOf (hopf.rot (hopfDart 1 2)) = arcOf (hopfDart 1 1) :=
    arcOf_opp (D := hopf) (d := hopfDart 1 1) rfl
  unfold framedLongitude
  rw [Sum.elim_inl, h1, h2, List.map_cons, List.map_nil, List.prod_singleton, h3, h4, zpow_one,
    sub_zero]

/-! ### The group after surgery -/

/-- The surgery curves are trivial in the group after surgery. -/
theorem toSurgeryGroup_surgeryCurve {s : Set D.Component} (p q : D.Component → ℤ)
    {c : D.Component} (hc : c ∈ s) {x : D.Dart ⊕ Fin D.loops}
    (hx : Sum.elim D.componentOf D.loopComponent x = c) :
    toSurgeryGroup o s p q
      (meridian o (Sum.elim arcOf loopArc x) ^ p c * framedLongitude o 0 x ^ q c) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨c, hc, x, hx, rfl⟩)

/-- A homomorphism from the link group factors through the group after surgery, in one way, as soon
as it kills one surgery curve on each component in `s`. -/
theorem existsUnique_comp_eq {G : Type*} [Group G] {s : Set D.Component} {p q : D.Component → ℤ}
    (f : LinkGroup D o →* G) (h : ∀ c ∈ s, ∃ x, Sum.elim D.componentOf D.loopComponent x = c ∧
      f (meridian o (Sum.elim arcOf loopArc x)) ^ p c * f (framedLongitude o 0 x) ^ q c = 1) :
    ∃! g : SurgeryGroup o s p q →* G, g.comp (toSurgeryGroup o s p q) = f := by
  obtain ⟨g, hg⟩ := exists_surgeryHom o f h
  exact ⟨g, MonoidHom.ext hg, fun g' hg' => QuotientGroup.monoidHom_ext _
    (hg'.trans (MonoidHom.ext hg).symm)⟩

/-- The group with two generators `a`, `b` and the relations `(a b)² = b³ = a ^ k`. -/
abbrev PolyhedralGroup (k : ℤ) : Type :=
  PresentedGroup {(FreeGroup.of false * FreeGroup.of true) ^ 2 * (FreeGroup.of true ^ 3)⁻¹,
    FreeGroup.of true ^ 3 * (FreeGroup.of false ^ k)⁻¹}

/-- In the group `⟨a, b | (a b)² = b³ = a ^ (6 - n)⟩` the elements `a`, `a⁻¹ b`, `b a⁻¹` satisfy the
relations of the trefoil group and of surgery with the framing `n`. -/
theorem trefoil_relations {G : Type*} [Group G] {a b : G} {n : ℤ} (h1 : (a * b) ^ 2 = b ^ 3)
    (h2 : b ^ 3 = a ^ (6 - n)) :
    a * (a⁻¹ * b) = a⁻¹ * b * (b * a⁻¹) ∧
      a ^ n * (a⁻¹ * b * a * (b * a⁻¹) * a ^ (-3 : ℤ)) = 1 := by
  have h3 : a * b * a = b * b := mul_right_cancel (b := b) (by
    rw [pow_two, ← mul_assoc] at h1
    rw [h1, pow_succ, pow_two])
  have h4 : b * a * b = a⁻¹ * a ^ (6 - n) := by
    rw [← h2, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, h3, pow_succ, pow_two]
  constructor
  · rw [mul_inv_cancel_left, mul_assoc, ← mul_assoc b b, ← h3]
    group
  · have h5 : a⁻¹ * b * a * (b * a⁻¹) = a⁻¹ * (b * a * b) * a⁻¹ := by group
    rw [h5, h4]
    group

/-- In the group of the trefoil after surgery with the framing `n` the elements `x` and `x y`
satisfy the relations `(a b)² = b³ = a ^ (6 - n)`. -/
theorem polyhedral_relations {G : Type*} [Group G] {x y z : G} {n : ℤ} (h1 : z * x = x * y)
    (h2 : x * y = y * z) (h3 : x ^ n * (y * x * z * x ^ (-3 : ℤ)) = 1) :
    (x * (x * y)) ^ 2 = (x * y) ^ 3 ∧ (x * y) ^ 3 = x ^ (6 - n) := by
  obtain rfl : z = x * y * x⁻¹ := eq_mul_inv_of_mul_eq h1
  have h4 : x * y * x = y * x * y := by
    have h := congrArg (· * x) h2
    simpa [mul_assoc] using h
  have h5 : y * x * (x * y) = x ^ (4 - n) := by
    have h : y * x * (x * y) =
        x ^ (-n) * (x ^ n * (y * x * (x * y * x⁻¹) * x ^ (-3 : ℤ))) * x ^ (4 : ℤ) := by group
    rw [h, h3]
    group
  constructor
  · calc (x * (x * y)) ^ 2 = x * (x * y * x) * x * y := by rw [pow_two]; group
      _ = (x * y) ^ 3 := by rw [h4, pow_succ, pow_two]; group
  · calc (x * y) ^ 3 = x * (y * x * y) * x * y := by rw [pow_succ, pow_two]; group
      _ = x ^ 2 * (y * x * (x * y)) := by rw [← h4, pow_two]; simp only [mul_assoc]
      _ = x ^ (6 - n) := by rw [h5]; group

/-- **Surgery on the trefoil.**  Surgery with the framing `n` on the right-handed trefoil gives a
manifold with the fundamental group `⟨a, b | (a b)² = b³ = a ^ (6 - n)⟩`.  For `n = 1` this is the
Poincaré sphere, with `a⁵`, and for `n = -1` the Brieskorn sphere with `a⁷`. -/
theorem exists_trefoil_equiv (n : ℤ) :
    Nonempty (SurgeryGroup trefoilRightOrientation Set.univ (fun _ => n) (fun _ => 1) ≃*
      PolyhedralGroup (6 - n)) := by
  let a : PolyhedralGroup (6 - n) := PresentedGroup.of false
  let b : PolyhedralGroup (6 - n) := PresentedGroup.of true
  have h3 := trefoil_relations (a := a) (b := b) (n := n)
    (mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Or.inl rfl)))
    (mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Or.inr rfl)))
  have hx : IsLabelling trefoilRightOrientation (trefoilLabel a (a⁻¹ * b) (b * a⁻¹)) :=
    (isLabelling_trefoil _ _ _).2 ⟨by group, h3.1⟩
  have hc : ∀ c, trefoilRight.componentOf (trefoilDart 0 0) = c := by
    have h : Subsingleton trefoilRight.Component :=
      Fintype.card_le_one_iff_subsingleton.1 (by rw [PD.card_component]; decide)
    exact fun c => Subsingleton.elim _ _
  obtain ⟨g, hg⟩ := exists_surgeryHom trefoilRightOrientation (s := Set.univ) (p := fun _ => n)
    (q := fun _ => 1) (homOf hx) fun c _ => ⟨Sum.inl (trefoilDart 0 0), hc c, by
      rw [zpow_one, framedLongitude_trefoil]
      simp only [map_mul, map_zpow]
      exact h3.2⟩
  let q : LinkGroup trefoilRight trefoilRightOrientation →*
      SurgeryGroup trefoilRightOrientation Set.univ (fun _ => n) (fun _ => 1) :=
    toSurgeryGroup _ _ _ _
  have hm : ∀ f : Arc trefoilRight → SurgeryGroup trefoilRightOrientation Set.univ (fun _ => n)
      (fun _ => 1), f = trefoilLabel (f (arcOf (trefoilDart 0 0))) (f (arcOf (trefoilDart 2 0)))
        (f (arcOf (trefoilDart 1 0))) := eq_trefoilLabel
  have h4 := isLabelling_meridian trefoilRightOrientation
  rw [eq_trefoilLabel (meridian trefoilRightOrientation), isLabelling_trefoil] at h4
  have h5 : q (m 0) ^ n * (q (m 2) * q (m 0) * q (m 1) * q (m 0) ^ (-3 : ℤ)) = 1 := by
    have h := toSurgeryGroup_surgeryCurve trefoilRightOrientation (fun _ => n) (fun _ => 1)
      (Set.mem_univ (trefoilRight.componentOf (trefoilDart 0 0)))
      (x := Sum.inl (trefoilDart 0 0)) rfl
    rw [zpow_one, framedLongitude_trefoil] at h
    exact h
  have h6 := polyhedral_relations (x := q (m 0)) (y := q (m 2)) (z := q (m 1))
    (congrArg q h4.1) (congrArg q h4.2) h5
  let f : PolyhedralGroup (6 - n) →*
      SurgeryGroup trefoilRightOrientation Set.univ (fun _ => n) (fun _ => 1) :=
    PresentedGroup.toGroup (f := fun t => cond t (q (m 0) * q (m 2)) (q (m 0))) (by
      rintro _ (rfl | rfl)
      · simpa [mul_inv_eq_one] using h6.1
      · simpa [mul_inv_eq_one] using h6.2)
  have fa : f a = q (m 0) := PresentedGroup.toGroup.of _
  have fb : f b = q (m 0) * q (m 2) := PresentedGroup.toGroup.of _
  refine ⟨MonoidHom.toMulEquiv g f (QuotientGroup.monoidHom_ext _ (hom_ext fun c => ?_))
    (PresentedGroup.ext fun t => ?_)⟩
  · show f (g (q (meridian _ c))) = q (meridian _ c)
    have h7 : ∀ c, f (g (q (meridian _ c))) = f (trefoilLabel a (a⁻¹ * b) (b * a⁻¹) c) :=
      fun c => congrArg f ((hg _).trans (homOf_meridian hx c))
    have h8 : f (a⁻¹ * b) = q (m 2) := by rw [map_mul, map_inv, fa, fb, inv_mul_cancel_left]
    have h9 : f (b * a⁻¹) = q (m 1) := by
      rw [map_mul, map_inv, fa, fb]
      exact mul_inv_eq_of_eq_mul (congrArg q h4.1).symm
    refine (congrFun (hm fun c => f (g (q (meridian _ c)))) c).trans
      (Eq.trans ?_ (congrFun (hm fun c => q (meridian _ c)) c).symm)
    rw [h7, h7, h7]
    show trefoilLabel (f a) (f (a⁻¹ * b)) (f (b * a⁻¹)) c = _
    rw [fa, h8, h9]
    rfl
  · show g (f (PresentedGroup.of t)) = PresentedGroup.of t
    have h7 : g (q (m 0)) = a := hg _
    have h8 : g (q (m 2)) = a⁻¹ * b := hg _
    cases t
    · exact (congrArg g fa).trans h7
    · refine (congrArg g fb).trans ?_
      rw [map_mul, h7, h8, mul_inv_cancel_left]

/-- Without surgery the link group remains. -/
theorem exists_equiv_of_empty (p q : D.Component → ℤ) :
    ∃ e : SurgeryGroup o ∅ p q ≃* LinkGroup D o, ∀ a, e (toSurgeryGroup o ∅ p q a) = a := by
  obtain ⟨g, hg⟩ := exists_surgeryHom o (s := ∅) (p := p) (q := q) (MonoidHom.id _) fun c hc =>
    absurd hc (Set.notMem_empty c)
  exact ⟨MonoidHom.toMulEquiv g (toSurgeryGroup o ∅ p q) (QuotientGroup.monoidHom_ext _
    (MonoidHom.ext fun a => congrArg _ (hg a))) (MonoidHom.ext hg), hg⟩

/-- Surgery with the coefficient `1 / 0` on all components gives the 3-sphere back: its fundamental
group is trivial. -/
theorem subsingleton_of_trivial_surgery :
    Subsingleton (SurgeryGroup o Set.univ (fun _ => 1) (fun _ => 0)) := by
  let q := toSurgeryGroup o Set.univ (fun _ => 1) (fun _ => 0)
  have h1 : ∀ x : D.Dart ⊕ Fin D.loops, q (meridian o (Sum.elim arcOf loopArc x)) = 1 := fun x => by
    have h := toSurgeryGroup_surgeryCurve o (fun _ => 1) (fun _ => 0)
      (Set.mem_univ (Sum.elim D.componentOf D.loopComponent x)) (x := x) rfl
    rwa [zpow_one, zpow_zero, mul_one] at h
  have h : q = 1 := hom_ext (arc_cases (fun d => h1 (Sum.inl d)) fun k => h1 (Sum.inr k))
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  exact (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm

/-- **Lens spaces.**  Surgery on the unknot with the coefficient `p / q` gives a manifold with a
cyclic fundamental group of order `|p|`, infinite for `p = 0`. -/
theorem exists_unknot_equiv (o : (unlink 1).Orientation) (p q : ℤ) :
    Nonempty (SurgeryGroup o Set.univ (fun _ => p) (fun _ => q) ≃*
      Multiplicative (ZMod p.natAbs)) := by
  have : IsEmpty (unlink 1).Dart := ⟨fun d => d.1.elim0⟩
  have hx : IsLabelling o fun _ => ofAdd (1 : ZMod p.natAbs) := isEmptyElim
  have hp : ofAdd (1 : ZMod p.natAbs) ^ p = 1 := by
    rw [← ofAdd_zsmul, zsmul_one,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd.2 dvd_rfl)]
    rfl
  let k : Fin (unlink 1).loops := (0 : Fin 1)
  have hk : ∀ c, (unlink 1).loopComponent k = c := by
    have h : Subsingleton (unlink 1).Component :=
      Fintype.card_le_one_iff_subsingleton.1 (by rw [PD.card_component]; decide)
    exact fun c => Subsingleton.elim _ _
  have h0 : framedLongitude o 0 (Sum.inr k) = 1 := zpow_zero _
  obtain ⟨g, hg⟩ := exists_surgeryHom o (s := Set.univ) (p := fun _ => p) (q := fun _ => q)
    (homOf hx) fun c _ => ⟨Sum.inr k, hk c, by
      have h1 : homOf hx (framedLongitude o 0 (Sum.inr k)) ^ q = 1 := by
        simp only [h0, map_one, one_zpow]
      exact (congrArg _ h1).trans ((mul_one _).trans
        ((congrArg (· ^ p) (homOf_meridian hx (loopArc k))).trans hp))⟩
  let x : SurgeryGroup o Set.univ (fun _ => p) (fun _ => q) :=
    toSurgeryGroup _ _ _ _ (meridian o (loopArc k))
  have hxp : x ^ p = 1 := by
    have h := toSurgeryGroup_surgeryCurve o (fun _ => p) (fun _ => q)
      (Set.mem_univ ((unlink 1).loopComponent k)) (x := Sum.inr k) rfl
    rwa [h0, one_zpow, mul_one] at h
  let f : Multiplicative (ZMod p.natAbs) →* SurgeryGroup o Set.univ (fun _ => p) (fun _ => q) :=
    AddMonoidHom.toMultiplicativeLeft (ZMod.lift p.natAbs ⟨zmultiplesHom _ (Additive.ofMul x), by
      refine congrArg Additive.ofMul (?_ : x ^ (p.natAbs : ℤ) = 1)
      rcases Int.natAbs_eq p with h | h
      · rw [← h, hxp]
      · rw [← neg_neg (p.natAbs : ℤ), ← h, zpow_neg, hxp, inv_one]⟩)
  have hf : ∀ i : ℤ, f (ofAdd (i : ZMod p.natAbs)) = x ^ i := fun i =>
    congrArg Additive.toMul (ZMod.lift_coe p.natAbs _ i)
  have hgx : g x = ofAdd 1 := (hg _).trans (homOf_meridian hx _)
  refine ⟨MonoidHom.toMulEquiv g f (QuotientGroup.monoidHom_ext _ (hom_ext (arc_cases isEmptyElim
    fun i => ?_))) (MonoidHom.ext fun y => ?_)⟩
  · have h1 := hf 1
    rw [Int.cast_one, zpow_one] at h1
    obtain rfl : i = k := Subsingleton.elim (α := Fin 1) i k
    exact (congrArg f hgx).trans h1
  · obtain ⟨i, hi⟩ := ZMod.intCast_surjective (toAdd y)
    have h1 := hf i
    rw [hi] at h1
    refine (congrArg g h1).trans ?_
    rw [map_zpow, hgx, ← ofAdd_zsmul, zsmul_one, hi]
    rfl

/-- **Surgery on one component of the Hopf link.**  After surgery with the framing `n` on one
component the complement of the other one is a solid torus: its fundamental group is infinite
cyclic, generated by the meridian of the first component, and the meridian of the second one is its
power `-n`. -/
theorem exists_hopf_equiv (n : ℤ) :
    ∃ e : SurgeryGroup hopfOrientation {hopf.componentOf (hopfDart 0 1)} (fun _ => n)
        (fun _ => 1) ≃* Multiplicative ℤ,
      e (toSurgeryGroup _ _ _ _ (meridian _ (arcOf (hopfDart 0 1)))) = ofAdd 1 ∧
        e (toSurgeryGroup _ _ _ _ (meridian _ (arcOf (hopfDart 1 1)))) = ofAdd (-n) := by
  have hx : IsLabelling hopfOrientation (hopfLabel (ofAdd (1 : ℤ)) (ofAdd (-n))) :=
    (isLabelling_hopf _ _).2 (mul_comm _ _)
  have h0 : homOf hx (meridian _ (arcOf (hopfDart 0 1))) = ofAdd 1 := homOf_meridian hx _
  have h1 : homOf hx (meridian _ (arcOf (hopfDart 1 1))) = ofAdd (-n) := homOf_meridian hx _
  obtain ⟨g, hg⟩ := exists_surgeryHom hopfOrientation (s := {hopf.componentOf (hopfDart 0 1)})
    (p := fun _ => n) (q := fun _ => 1) (homOf hx) fun c hc => ⟨Sum.inl (hopfDart 0 1), hc.symm, by
      rw [framedLongitude_hopf, zpow_zero, mul_one, zpow_one, h1, Sum.elim_inl, h0, ← ofAdd_zsmul,
        ← ofAdd_add, smul_eq_mul, mul_one, add_neg_cancel, ofAdd_zero]⟩
  let q : LinkGroup hopf hopfOrientation →* SurgeryGroup hopfOrientation
    {hopf.componentOf (hopfDart 0 1)} (fun _ => n) (fun _ => 1) := toSurgeryGroup _ _ _ _
  let x := q (meridian _ (arcOf (hopfDart 0 1)))
  let y := q (meridian _ (arcOf (hopfDart 1 1)))
  have hy : y = x ^ (-n) := by
    have h := toSurgeryGroup_surgeryCurve hopfOrientation (fun _ => n) (fun _ => 1)
      (Set.mem_singleton (hopf.componentOf (hopfDart 0 1))) (x := Sum.inl (hopfDart 0 1)) rfl
    rw [framedLongitude_hopf, zpow_zero, mul_one, zpow_one] at h
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right h
  have hgx : g x = ofAdd 1 := (hg _).trans h0
  have hgy : g y = ofAdd (-n) := (hg _).trans h1
  have hz : ∀ k : ℤ, zpowersHom _ x (ofAdd k) = x ^ k := fun k => zpowersHom_apply _ _ _
  refine ⟨MonoidHom.toMulEquiv g (zpowersHom _ x) (QuotientGroup.monoidHom_ext _ (hom_ext
    (arc_cases (fun d => ?_) fun k => k.elim0))) (MonoidHom.ext_mint ?_), hgx, hgy⟩
  · show zpowersHom _ x (g (q (meridian _ (arcOf d)))) = q (meridian _ (arcOf d))
    have h3 : arcOf (hopfDart 0 3) = arcOf (hopfDart 0 1) := arcOf_opp (d := hopfDart 0 1) rfl
    have h4 : arcOf (hopfDart 1 3) = arcOf (hopfDart 1 1) := arcOf_opp (d := hopfDart 1 1) rfl
    have hd : arcOf d = arcOf (hopfDart 0 1) ∨ arcOf d = arcOf (hopfDart 1 1) := by
      fin_cases d
      exacts [Or.inr ((arcOf_edge (hopfDart 1 3)).trans h4), Or.inl rfl,
        Or.inr (arcOf_edge (hopfDart 1 1)), Or.inl h3,
        Or.inl ((arcOf_edge (hopfDart 0 3)).trans h3), Or.inr rfl,
        Or.inl (arcOf_edge (hopfDart 0 1)), Or.inr h4]
    rcases hd with hd | hd <;> rw [hd]
    · exact (congrArg _ hgx).trans ((hz 1).trans (zpow_one x))
    · exact (congrArg _ hgy).trans ((hz (-n)).trans hy.symm)
  · exact (congrArg g ((hz 1).trans (zpow_one x))).trans hgx

end Published3.Wirtinger.SurgeryTest
