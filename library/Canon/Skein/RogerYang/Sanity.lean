/-
Tests of the skein module of arcs and links.
-/
import Canon.Skein.RogerYang
import Canon.Skein.RogerYang.Simple
import Canon.Skein.RogerYang.Witnesses.Monogon
import Canon.Skein.RogerYang.Witnesses.Plane
import Canon.Skein.RogerYang.Witnesses.PuncturedBall
import Canon.Lemmas.Skein.RogerYang.Stack.Relators
import Canon.Lemmas.Skein.RibbonLinkingFunctional
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.RogerYang.CrossingArcs
import Canon.Lemmas.Skein.RogerYang.FramedKnot
import Canon.Lemmas.Skein.RogerYang.PunctureLoopExists
import Canon.Lemmas.Skein.RogerYang.PunctureRings
import Canon.Manifold.Orientation.Sphere
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Tests of the skein module of arcs and links

* The empty link has no points and no component; it is the only identity for stacking, the only
  link where all points are punctures, and no trivial knot; a stack has the points of both links
  over the surface, the first link at positive and the second at negative heights; stacking with
  the empty link changes nothing up to isotopy.
* The four relations as equations between classes, and the universal property of the module.
* The source's coefficients: power series in `h` with Laurent monomials in the punctures, where
  `q ^ (1/2) = exp (h / 8)`, so `q = exp (h / 4)`; a homomorphism of coefficients changes the base.
* Stacking induces an associative bilinear product on the module, with the empty link as unit;
  on either side a small loop around a puncture multiplies by `q + q⁻¹`.
* The sphere with any finite set of punctures has loops around them with that value, and its
  module does not vanish.
* The source's completed module: the quotient of the completed free module by the closure of the
  relations is the `h`-adic completion of the module.
* The empty link is a reduced multicurve with generalized trace `1`.
* A kink of framing changes a class by the factor `-q³`, as in the Kauffman bracket skein algebra.
* A strand that returns to its puncture, with a trivial loop and a puncture loop as resolutions,
  has the value `v⁻¹ (q ^ (1/2) - q ^ (5/2))`; a monogon in the once punctured plane is one.
  The empty link has no crossing.
* Instances of all four local configurations in planes with punctures; the resolution with
  coefficient `q ^ (1/2)` turns left from the higher strand, and a ball that reverses the
  orientation of the surface is no puncture ball.
* Punctures count: the loop around the puncture of a plane is no trivial loop, and the curl with a
  puncture between the arcs of its smoothings is no crossing triple.
* Two arcs that cross obey the crossing relation.
* A ring around two punctures is no small loop around either of them, and a ring around a puncture
  and around another ring is none.  A puncture relation changes nothing over the other punctures.
* At `q ^ (1/2) = 2`, `v = 9` in `ℤ/13` every link has a nonzero class, so the relations do not
  kill the module; with another value of `v` the puncture relation kills the empty link.
* Without punctures the module is the Kauffman bracket skein module of the thickened surface,
  with `A = q`; at a primitive twelfth root of unity it tells `q` from `q⁻¹`.
-/

namespace Skein.RogerYang.ModuleSanity

open Set
open scoped Manifold ContDiff

noncomputable section

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-! ### The empty link and stacking -/

/-- The empty link has no points. -/
theorem empty_points : (Link.empty V).1 = ∅ :=
  rfl

/-- A stack lies over the union of the two links. -/
theorem stack_projection (L₁ L₂ : Link V) :
    Prod.fst '' (L₁.stack L₂).1 = Prod.fst '' L₁.1 ∪ Prod.fst '' L₂.1 := by
  show Prod.fst '' (_ ∪ _) = _
  rw [image_union, image_image, image_image]
  rfl

/-- In a stack the first link is above the second: it has the positive heights. -/
theorem stack_above (L₁ L₂ : Link V) {p : Sbar × ℝ} (hp : p ∈ (L₁.stack L₂).1) :
    p.2 ≠ 0 ∧ (0 < p.2 → p.1 ∈ Prod.fst '' L₁.1) ∧ (p.2 < 0 → p.1 ∈ Prod.fst '' L₂.1) := by
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have h : (0 : ℝ) < (Prod.map id Height.up q).2 := Real.exp_pos _
    exact ⟨h.ne', fun _ => ⟨q, hq, rfl⟩, fun h' => absurd h' h.not_gt⟩
  · have h : (Prod.map id Height.down q).2 < (0 : ℝ) := neg_lt_zero.2 (Real.exp_pos _)
    exact ⟨h.ne, fun h' => absurd h' h.not_gt, fun _ => ⟨q, hq, rfl⟩⟩

/-- A link over the empty link is at positive heights. -/
theorem stack_empty_pos (L : Link V) {p : Sbar × ℝ} (hp : p ∈ (L.stack (Link.empty V)).1) :
    0 < p.2 := by
  obtain ⟨h0, -, h2⟩ := stack_above L _ hp
  refine h0.lt_or_gt.resolve_left fun h => ?_
  obtain ⟨q, hq, -⟩ := h2 h
  exact hq

/-- The empty link is a unit for stacking of classes. -/
theorem stack_empty_class (L : Link V) :
    LinkClass.mk (L.stack (Link.empty V)) = LinkClass.mk L ∧
      LinkClass.mk ((Link.empty V).stack L) = LinkClass.mk L :=
  ⟨Quot.sound (Link.stack_empty_isotopicB L), Quot.sound (Link.empty_stack_isotopicB L)⟩

/-- The empty link is alone in its class. -/
theorem mk_eq_mk_empty_iff (L : Link V) :
    LinkClass.mk L = LinkClass.mk (Link.empty V) ↔ L = Link.empty V :=
  Link.mk_eq_mk_empty_iff L

/-- The empty link is no knot: the ring around the puncture of the plane has another class. -/
theorem exists_knot_ne_empty :
    ∃ L : Link ({Plane.point 0 0} : Set (EuclideanSpace ℝ (Fin 2))),
      L.1 = bandSet (fun _ : Fin 1 => Plane.ringBand fun _ => 2) ∧
        LinkClass.mk L ≠ LinkClass.mk (Link.empty _) := by
  obtain ⟨L, h1, -, h2⟩ := Plane.exists_knot
  exact ⟨L, h1, h2⟩

/-- A link is empty exactly when it has no component: no knot and no arc, in whichever way its
bands are parametrised. -/
theorem eq_empty_iff_no_component (L : Link V) :
    L = Link.empty V ↔ ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam V c a → L.1 = bandSystemSet c a →
        n = 0 ∧ m = 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl n m c a - hL
    exact bandSystemSet_eq_empty_iff.1 (hL.symm.trans empty_points)
  · obtain ⟨n, m, c, a, hP, hL⟩ := L.2
    exact Subtype.ext ((hL.trans (bandSystemSet_eq_empty_iff.2 (h n m c a hP hL))).trans
      empty_points.symm)

/-- A stack is empty only when both links are: no link but the empty one can be cancelled. -/
theorem stack_eq_empty_iff (L₁ L₂ : Link V) :
    L₁.stack L₂ = Link.empty V ↔ L₁ = Link.empty V ∧ L₂ = Link.empty V := by
  have e : ∀ L : Link V, L = Link.empty V ↔ L.1 = ∅ := fun L =>
    ⟨fun h => h ▸ empty_points, fun h => Subtype.ext (h.trans empty_points.symm)⟩
  rw [e, e, e]
  exact union_empty_iff.trans (and_congr image_eq_empty image_eq_empty)

/-- The empty link is the identity for stacking, and it is the only link that is: being an
identity on either side alone already makes a link empty. -/
theorem stack_identity_iff (E : Link V) :
    ((∀ L, LinkClass.mk (E.stack L) = LinkClass.mk L) ↔ E = Link.empty V) ∧
      ((∀ L, LinkClass.mk (L.stack E) = LinkClass.mk L) ↔ E = Link.empty V) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · exact ((stack_eq_empty_iff _ _).1 ((mk_eq_mk_empty_iff _).1 (h (Link.empty V)))).1
  · rintro rfl L
    exact (stack_empty_class L).2
  · exact ((stack_eq_empty_iff _ _).1 ((mk_eq_mk_empty_iff _).1 (h (Link.empty V)))).2
  · rintro rfl L
    exact (stack_empty_class L).1

/-- Where every point is a puncture there is no room for a component: the empty link is the only
link. -/
theorem eq_empty_of_univ (L : Link (univ : Set Sbar)) : L = Link.empty univ := by
  refine (eq_empty_iff_no_component L).2 fun n m c a hP _ => ⟨?_, ?_⟩
  · exact Nat.eq_zero_of_not_pos fun hn =>
      hP.2.1 (c ⟨0, hn⟩ (0, 0)) ⟨_, 0, 0, by simp, rfl⟩ (mem_univ _)
  · refine Nat.eq_zero_of_not_pos fun hm => ?_
    have := (hP.2.2.2.2.2.1 ⟨0, hm⟩ (1 / 2, 0) (by norm_num [bandRect])).1 (mem_univ _)
    norm_num at this

/-- The trivial framed knot of the loop relation is not the empty link. -/
theorem exists_trivialKnot_ne_empty :
    ∃ O : Link (∅ : Set (EuclideanSpace ℝ (Fin 2))),
      IsTrivialLoopUnion (Manifold.Orientation.euclidean 2) (Link.empty _) O ∧
        LinkClass.mk O ≠ LinkClass.mk (Link.empty _) := by
  obtain ⟨O, h, hO⟩ := Plane.exists_isTrivialLoopUnion
  refine ⟨O, h, fun e => ?_⟩
  have hm : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardAnnulus := by
    refine ⟨rfl, ?_, ?_⟩ <;> simp
  rw [(mk_eq_mk_empty_iff O).1 e, empty_points] at hO
  exact (hO.symm.subset (mem_image_of_mem _ hm) : _ ∈ (∅ : Set _))

/-- Of two arcs that share a puncture the first of a stack ends there at a positive height and
the second at a negative one, and the two stacks in both orders are different links. -/
theorem exists_stack_ne_swap :
    ∃ A B : Link Plane.threePunctures,
      (∃ h > 0, (Plane.point 0 0, h) ∈ (A.stack B).1) ∧
        (∃ h < 0, (Plane.point 0 0, h) ∈ (A.stack B).1) ∧ A.stack B ≠ B.stack A := by
  obtain ⟨A, hA⟩ := Plane.exists_link_segment 0 (a := -5) (b := 0) (.inl ⟨rfl, rfl⟩)
  obtain ⟨B, hB⟩ := Plane.exists_link_segment 0 (a := 0) (b := 5) (.inr ⟨rfl, rfl⟩)
  have hA0 : (Plane.point 0 0, (0 : ℝ)) ∈ A.1 := by
    rw [hA, Plane.mem_image_graphBand (by norm_num)]
    norm_num [Plane.point]
  have hB0 : (Plane.point 0 0, (0 : ℝ)) ∈ B.1 := by
    rw [hB, Plane.mem_image_graphBand (by norm_num)]
    norm_num [Plane.point]
  have hA5 : (Plane.point (-5) 0, (0 : ℝ)) ∈ A.1 := by
    rw [hA, Plane.mem_image_graphBand (by norm_num)]
    norm_num [Plane.point]
  refine ⟨A, B, ⟨Height.up 0, Real.exp_pos _, .inl ⟨_, hA0, rfl⟩⟩,
    ⟨Height.down 0, neg_lt_zero.2 (Real.exp_pos _), .inr ⟨_, hB0, rfl⟩⟩, fun h => ?_⟩
  have hm : (Plane.point (-5) 0, Height.up 0) ∈ (A.stack B).1 := .inl ⟨_, hA5, rfl⟩
  rw [h] at hm
  obtain ⟨q, hq, e⟩ := (stack_above B A hm).2.1 (Real.exp_pos _)
  rw [hB, Plane.mem_image_graphBand (by norm_num), e] at hq
  norm_num [Plane.point] at hq

/-- Over an arc that misses `(-5, 0)` an arc ending there has its end at a positive height. -/
theorem exists_stack_first_above :
    ∃ A B : Link Plane.threePunctures, (∀ q ∈ B.1, q.1 ≠ Plane.point (-5) 0) ∧
      ∃ h > 0, (Plane.point (-5) 0, h) ∈ (A.stack B).1 := by
  obtain ⟨A, hA⟩ := Plane.exists_link_segment 0 (a := -5) (b := 0) (.inl ⟨rfl, rfl⟩)
  refine ⟨A, Link.empty _, fun q hq => hq.elim, Height.up 0, Real.exp_pos _,
    .inl ⟨(Plane.point (-5) 0, 0), ?_, rfl⟩⟩
  rw [hA, Plane.mem_image_graphBand (by norm_num)]
  norm_num [Plane.point]

/-! ### The relations and the universal property -/

variable (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ)

/-- The Kauffman bracket relation in the module. -/
theorem mk_crossing {Lp LA LB : Link V} (h : IsCrossingTriple o Lp LA LB) :
    SkeinModule.mk o R s u Lp = (s : R) ^ 2 • SkeinModule.mk o R s u LA +
      ((s⁻¹ : Rˣ) : R) ^ 2 • SkeinModule.mk o R s u LB := by
  have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R s u))).2
    (Submodule.subset_span (.inl (.inl (.inl ⟨Lp, LA, LB, h, rfl⟩))))
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val] at h0
  exact h0

/-- The puncture-skein relation in the module. -/
theorem mk_puncture (v : V) {Lp Ll Lr : Link V} (h : IsPunctureTriple o v.1 Lp Ll Lr) :
    (u v : R) • SkeinModule.mk o R s u Lp = (s : R) • SkeinModule.mk o R s u Ll +
      ((s⁻¹ : Rˣ) : R) • SkeinModule.mk o R s u Lr := by
  have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R s u))).2
    (Submodule.subset_span (.inl (.inl (.inr ⟨v, Lp, Ll, Lr, h, rfl⟩))))
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero] at h0
  exact h0

/-- The framing relation in the module. -/
theorem mk_trivialLoop {L L' : Link V} (h : IsTrivialLoopUnion o L L') :
    SkeinModule.mk o R s u L' =
      -(((s : R) ^ 4 + ((s⁻¹ : Rˣ) : R) ^ 4) • SkeinModule.mk o R s u L) := by
  have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R s u))).2
    (Submodule.subset_span (.inl (.inr ⟨L, L', h, rfl⟩)))
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, add_eq_zero_iff_eq_neg,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h0
  exact h0

/-- The puncture relation in the module. -/
theorem mk_punctureLoop (v : V) {L L' : Link V} (h : IsPunctureLoopUnion o v.1 L L') :
    SkeinModule.mk o R s u L' =
      ((s : R) ^ 2 + ((s⁻¹ : Rˣ) : R) ^ 2) • SkeinModule.mk o R s u L := by
  have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R s u))).2
    (Submodule.subset_span (.inr ⟨v, L, L', h, rfl⟩))
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h0
  exact h0

/-- The classes generate: a linear map is determined by its values on them. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M]
    {g g' : SkeinModule o R s u →ₗ[R] M}
    (h : ∀ L, g (SkeinModule.mk o R s u L) = g' (SkeinModule.mk o R s u L)) : g = g' :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun c => by
    refine LinearMap.ext_ring ?_
    induction c using Quot.ind with
    | mk L => exact h L)

/-- A linear map out of the module is an isotopy invariant satisfying the four relations. -/
theorem exists_linearMap_iff {M : Type*} [AddCommGroup M] [Module R M] (f : Link V → M) :
    (∃ g : SkeinModule o R s u →ₗ[R] M, ∀ L, g (SkeinModule.mk o R s u L) = f L) ↔
      (∀ L L' : Link V, L.IsotopicB L' → f L = f L') ∧
      (∀ Lp LA LB : Link V, IsCrossingTriple o Lp LA LB →
        f Lp = (s : R) ^ 2 • f LA + ((s⁻¹ : Rˣ) : R) ^ 2 • f LB) ∧
      (∀ (v : V) (Lp Ll Lr : Link V), IsPunctureTriple o v.1 Lp Ll Lr →
        (u v : R) • f Lp = (s : R) • f Ll + ((s⁻¹ : Rˣ) : R) • f Lr) ∧
      (∀ L L' : Link V, IsTrivialLoopUnion o L L' →
        f L' = -(((s : R) ^ 4 + ((s⁻¹ : Rˣ) : R) ^ 4) • f L)) ∧
      ∀ (v : V) (L L' : Link V), IsPunctureLoopUnion o v.1 L L' →
        f L' = ((s : R) ^ 2 + ((s⁻¹ : Rˣ) : R) ^ 2) • f L := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun L L' h => ?_, fun Lp LA LB h => ?_, fun v Lp Ll Lr h => ?_, fun L L' h => ?_,
      fun v L L' h => ?_⟩
    · rw [← hg, ← hg, SkeinModule.mk, SkeinModule.mk,
        show LinkClass.mk L = LinkClass.mk L' from Quot.sound h]
    · rw [← hg, mk_crossing o R s u h, map_add, map_smul, map_smul, hg, hg]
    · rw [← hg Lp, ← map_smul, mk_puncture o R s u v h, map_add, map_smul, map_smul, hg, hg]
    · rw [← hg, mk_trivialLoop o R s u h, map_neg, map_smul, hg]
    · rw [← hg, mk_punctureLoop o R s u v h, map_smul, hg]
  · rintro ⟨hi, hc, hp, ht, hl⟩
    let F : (LinkClass V →₀ R) →ₗ[R] M := Finsupp.linearCombination R (Quot.lift f hi)
    have hF : ∀ L, F (Finsupp.single (LinkClass.mk L) 1) = f L := fun L =>
      (Finsupp.linearCombination_single R 1 _).trans (one_smul _ _)
    refine ⟨Submodule.liftQ _ F (Submodule.span_le.2 ?_),
      fun L => (Submodule.liftQ_apply _ F _).trans (hF L)⟩
    rintro x (((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
      ⟨v, L, L', h, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub, map_smul, hF,
        Units.val_pow_eq_pow_val]
    · rw [hc _ _ _ h]
      abel
    · rw [hp v _ _ _ h]
      abel
    · rw [ht _ _ h, neg_add_cancel]
    · rw [hl v _ _ h, sub_self]

/-- Stacking induces exactly one bilinear product on the module; it is associative, and the
class of the empty link is its unit. -/
theorem exists_stack_product :
    ∃ mul : SkeinModule o R s u →ₗ[R] SkeinModule o R s u →ₗ[R] SkeinModule o R s u,
      (∀ α β, mul (SkeinModule.mk o R s u α) (SkeinModule.mk o R s u β) =
        SkeinModule.mk o R s u (α.stack β)) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      ∀ x, mul (SkeinModule.mk o R s u (Link.empty V)) x = x ∧
        mul x (SkeinModule.mk o R s u (Link.empty V)) = x := by
  let S := Submodule.span R (relators o R s u)
  let _ : Monoid (LinkClass V) := LinkClass.monoid
  let left : LinkClass V → SkeinModule o R s u →ₗ[R] SkeinModule o R s u := fun q =>
    S.mapQ S (Finsupp.lmapDomain R R (q * ·)) fun x hx =>
      mapDomain_mul_left_mem_span o R s u q x hx
  have hleft : ∀ α β, left (LinkClass.mk α) (SkeinModule.mk o R s u β) =
      SkeinModule.mk o R s u (α.stack β) := fun α β =>
    (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk Finsupp.mapDomain_single)
  let G := Finsupp.linearCombination R left
  have hker : S ≤ LinearMap.ker G := fun y hy => by
    rw [LinearMap.mem_ker]
    refine linearMap_ext o R s u fun β => ?_
    let B : (LinkClass V →₀ R) →ₗ[R] SkeinModule o R s u :=
      S.mkQ.comp (Finsupp.lmapDomain R R (· * LinkClass.mk β))
    have key : G.flip (SkeinModule.mk o R s u β) = B :=
      Finsupp.lhom_ext' fun q => LinearMap.ext_ring (by
        induction q using Quot.ind with
        | mk α =>
          show G (Finsupp.single (LinkClass.mk α) 1) _ =
            Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.single (LinkClass.mk α) 1))
          rw [Finsupp.linearCombination_single, one_smul, Finsupp.mapDomain_single]
          exact hleft α β)
    exact (LinearMap.congr_fun key y).trans ((Submodule.Quotient.mk_eq_zero S).2
      (mapDomain_mul_right_mem_span o R s u _ y hy))
  let mul : SkeinModule o R s u →ₗ[R] SkeinModule o R s u →ₗ[R] SkeinModule o R s u :=
    S.liftQ G hker
  have hmul : ∀ α β, mul (SkeinModule.mk o R s u α) (SkeinModule.mk o R s u β) =
      SkeinModule.mk o R s u (α.stack β) := fun α β => by
    show G (Finsupp.single (LinkClass.mk α) 1) _ = _
    rw [Finsupp.linearCombination_single, one_smul]
    exact hleft α β
  have hclass : ∀ {L L' : Link V}, LinkClass.mk L = LinkClass.mk L' →
      SkeinModule.mk o R s u L = SkeinModule.mk o R s u L' := fun h => by
    rw [SkeinModule.mk, SkeinModule.mk, h]
  refine ⟨mul, hmul, fun x y z => ?_, fun x => ⟨?_, ?_⟩⟩
  · have h₁ : ∀ α β, mul (SkeinModule.mk o R s u (α.stack β)) =
        (mul (SkeinModule.mk o R s u α)).comp (mul (SkeinModule.mk o R s u β)) := fun α β =>
      linearMap_ext o R s u fun γ => by
        rw [LinearMap.comp_apply, hmul, hmul, hmul]
        exact hclass (Quot.sound (Link.stack_assoc_isotopicB α β γ))
    have h₂ : ∀ α, (mul.flip z).comp (mul (SkeinModule.mk o R s u α)) =
        (mul (SkeinModule.mk o R s u α)).comp (mul.flip z) := fun α =>
      linearMap_ext o R s u fun β => by
        simp [LinearMap.flip_apply, hmul, h₁]
    have h₃ : (mul.flip z).comp (mul.flip y) = mul.flip (mul y z) :=
      linearMap_ext o R s u fun α => by
        simpa using LinearMap.congr_fun (h₂ α) y
    simpa using LinearMap.congr_fun h₃ x
  · have h : mul (SkeinModule.mk o R s u (Link.empty V)) = LinearMap.id :=
      linearMap_ext o R s u fun β => by
        rw [hmul, LinearMap.id_apply]
        exact hclass (Quot.sound (Link.empty_stack_isotopicB β))
    rw [h, LinearMap.id_apply]
  · have h : mul.flip (SkeinModule.mk o R s u (Link.empty V)) = LinearMap.id :=
      linearMap_ext o R s u fun β => by
        rw [LinearMap.flip_apply, hmul, LinearMap.id_apply]
        exact hclass (Quot.sound (Link.stack_empty_isotopicB β))
    exact LinearMap.congr_fun h x

/-- In every product given by stacking, a loop around a puncture over or under a link multiplies
its class by `q + q⁻¹`. -/
theorem exists_stack_product_punctureLoop (v : V) {P : Link V}
    (h : IsPunctureLoopUnion o v.1 (Link.empty V) P) (α : Link V) :
    SkeinModule.mk o R s u (α.stack P) =
        ((s : R) ^ 2 + ((s⁻¹ : Rˣ) : R) ^ 2) • SkeinModule.mk o R s u α ∧
      SkeinModule.mk o R s u (P.stack α) =
        ((s : R) ^ 2 + ((s⁻¹ : Rˣ) : R) ^ 2) • SkeinModule.mk o R s u α := by
  obtain ⟨mul, hmul, -, hone⟩ := exists_stack_product o R s u
  constructor
  · rw [← hmul, mk_punctureLoop o R s u v h, map_smul, (hone _).2]
  · rw [← hmul, mk_punctureLoop o R s u v h, map_smul, LinearMap.smul_apply, (hone _).1]

/-- The empty link is a reduced multicurve, and it is crossingless. -/
theorem empty_reduced :
    (Link.empty V).IsCrossingless (n := 0) (m := 0) Fin.elim0 Fin.elim0 ∧
      IsEssentialParam (Link.empty V) (n := 0) (m := 0) Fin.elim0 Fin.elim0 := by
  have h : (Link.empty V).IsCrossingless (n := 0) (m := 0) Fin.elim0 Fin.elim0 := by
    refine ⟨?_, ?_, fun i => i.elim0, fun j => j.elim0, ?_⟩
    · exact isLinkParam_empty
    · rw [empty_points]
      simp [bandSystemSet, bandSet, arcBandSet]
    · rintro x (hx | hx) <;> simp at hx
  refine ⟨h, h, ?_, fun i => i.elim0⟩
  rintro x (hx | hx) <;> simp at hx

/-- The generalized trace of the empty link is `1`, the unit of functions: no loop, in particular
no trivial one, and no arc occurs in it. -/
theorem empty_classicalValue {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
    (x : Teichmuller.DecoratedSpace ι) :
    ∃ (c : Fin 0 → ℝ × ℝ → Sbar × ℝ) (a : Fin 0 → ℝ × ℝ → Sbar × ℝ),
      IsEssentialParam (Link.empty V) c a ∧ classicalValue x c a = 1 :=
  ⟨_, _, empty_reduced.2, by simp [classicalValue]⟩

/-- A strand that leaves a puncture and returns to it, whose resolutions are isotopic to a
trivial loop and to a puncture loop added to `L`, has the value `v⁻¹ (q ^ (1/2) - q ^ (5/2))`
times `L`. -/
theorem mk_returning_strand (v : V) {L Lp Ll Lr T P : Link V}
    (h : IsPunctureTriple o v.1 Lp Ll Lr) (hl : Ll.IsotopicB T) (hr : Lr.IsotopicB P)
    (hT : IsTrivialLoopUnion o L T) (hP : IsPunctureLoopUnion o v.1 L P) :
    SkeinModule.mk o R s u Lp =
      (((u v)⁻¹ : Rˣ) : R) • ((s : R) - (s : R) ^ 5) • SkeinModule.mk o R s u L := by
  have hc : ∀ {A B : Link V}, A.IsotopicB B →
      SkeinModule.mk o R s u A = SkeinModule.mk o R s u B := fun h => by
    rw [SkeinModule.mk, SkeinModule.mk, show LinkClass.mk _ = LinkClass.mk _ from Quot.sound h]
  have h0 := congrArg (fun x => (((u v)⁻¹ : Rˣ) : R) • x) (mk_puncture o R s u v h)
  simp only [smul_smul, Units.inv_mul, one_smul] at h0
  rw [h0, hc hl, hc hr, mk_trivialLoop o R s u hT, mk_punctureLoop o R s u v hP]
  simp only [smul_smul, ← neg_smul, ← add_smul]
  congr 1
  have e : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := by simp
  linear_combination
    (-(((u v)⁻¹ : Rˣ) : R) * ((s⁻¹ : Rˣ) : R) ^ 3 + (((u v)⁻¹ : Rˣ) : R) * (s : R)) * e

/-- The monogon at the puncture of the once punctured plane, over the unit circle around `(0, 1)`
with its higher end in the west, has the value `v⁻¹ (q ^ (1/2) - q ^ (5/2))` times the empty
link. -/
theorem exists_returning_strand_value :
    ∃ L : Link ({Plane.point 0 0} : Set (EuclideanSpace ℝ (Fin 2))),
      (Plane.point (-1) 1, (1 : ℝ)) ∈ L.1 ∧ (Plane.point 1 1, (-1 : ℝ)) ∈ L.1 ∧
      (∀ q ∈ L.1, q.1 0 ^ 2 + (q.1 1 - 1) ^ 2 = 1) ∧
      ∀ (R : Type) [CommRing R] (s : Rˣ) (u : _ → Rˣ),
        SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u L =
          (((u ⟨_, rfl⟩)⁻¹ : Rˣ) : R) • ((s : R) - (s : R) ^ 5) •
            SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u (Link.empty _) := by
  obtain ⟨Lp, Ll, Lr, T, P, h, hl, hr, hT, hP, hwest, heast, hcirc⟩ :=
    Monogon.exists_returning_strand
  exact ⟨Lp, hwest, heast, hcirc, fun R _ s u => mk_returning_strand _ R s u ⟨_, rfl⟩ h hl hr hT hP⟩

/-- The empty link is crossingless: its projection has no double point and meets no puncture. -/
theorem empty_crossingless :
    InjOn Prod.fst (Link.empty V).1 ∧ ∀ p ∈ (Link.empty V).1, p.1 ∉ V := by
  simp [empty_points]

/-! ### The source's coefficients -/

/-- The series `exp (a h)`. -/
def expSeries (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale a (PowerSeries.exp ℂ)

/-- `exp (a h) * exp (b h) = exp ((a + b) h)`. -/
theorem expSeries_mul (a b : ℂ) : expSeries a * expSeries b = expSeries (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- Over the power series in `h` with the punctures as free invertible variables there are units
`q ^ (1/2) = exp (h / 8)` and `v`, distinct punctures giving distinct variables, none a scalar. -/
theorem exists_source_units (W : Set Sbar) :
    ∃ (s : (AddMonoidAlgebra (PowerSeries ℂ) (W →₀ ℤ))ˣ)
      (u : W → (AddMonoidAlgebra (PowerSeries ℂ) (W →₀ ℤ))ˣ),
      s.val = AddMonoidAlgebra.single 0 (expSeries (1 / 8)) ∧
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) ∧
      Function.Injective u ∧ ∀ v c, (u v).val ≠ AddMonoidAlgebra.single 0 c := by
  have h1 : ∀ a : ℂ, (AddMonoidAlgebra.single 0 (expSeries a) :
      AddMonoidAlgebra (PowerSeries ℂ) (W →₀ ℤ)) * AddMonoidAlgebra.single 0 (expSeries (-a)) =
      1 := fun a => by
    rw [AddMonoidAlgebra.single_mul_single, expSeries_mul, add_neg_cancel, add_zero, expSeries,
      PowerSeries.rescale_zero_apply]
    simp [AddMonoidAlgebra.one_def]
  have h2 : ∀ (v : W) (z : ℤ), (AddMonoidAlgebra.single (Finsupp.single v z) 1 :
      AddMonoidAlgebra (PowerSeries ℂ) (W →₀ ℤ)) *
        AddMonoidAlgebra.single (Finsupp.single v (-z)) 1 = 1 := fun v z => by
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, add_neg_cancel,
      Finsupp.single_zero, one_mul, AddMonoidAlgebra.one_def]
  refine ⟨⟨_, _, h1 _, by rw [mul_comm]; exact h1 _⟩,
    fun v => ⟨_, _, h2 v 1, by rw [mul_comm]; exact h2 v 1⟩, rfl, fun v => rfl,
    fun v w h => ?_, fun v c h => ?_⟩
  · exact (Finsupp.single_left_inj one_ne_zero).1
      (AddMonoidAlgebra.single_left_inj one_ne_zero |>.1 (congrArg Units.val h))
  · have h' := congrArg (fun x : AddMonoidAlgebra (PowerSeries ℂ) (W →₀ ℤ) =>
      x.coeff (Finsupp.single v 1)) h
    simp [Finsupp.single_eq_zero] at h'

/-- With `q ^ (1/2) = exp (h / 8)` the crossing relation has the coefficients `exp (± h / 4)`. -/
theorem mk_crossing_powerSeries (s : (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ)
    (hs : s.val = AddMonoidAlgebra.single 0 (expSeries (1 / 8)))
    (u : V → (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ) {Lp LA LB : Link V}
    (h : IsCrossingTriple o Lp LA LB) :
    SkeinModule.mk o _ s u Lp =
      (AddMonoidAlgebra.single 0 (expSeries (1 / 4)) :
          AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ)) • SkeinModule.mk o _ s u LA +
        (AddMonoidAlgebra.single 0 (expSeries (-(1 / 4))) :
          AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ)) • SkeinModule.mk o _ s u LB := by
  have hi : (s⁻¹).val = AddMonoidAlgebra.single 0 (expSeries (-(1 / 8))) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hs, AddMonoidAlgebra.single_mul_single, expSeries_mul, add_neg_cancel, add_zero,
      expSeries, PowerSeries.rescale_zero_apply]
    simp [AddMonoidAlgebra.one_def]
  rw [mk_crossing o _ s u h, hs, hi, sq, sq, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, expSeries_mul, expSeries_mul]
  norm_num

/-- **Change of coefficients**: a ring homomorphism sends the module to the one over its target
with the images of the units. -/
theorem exists_baseChange {R' : Type*} [CommRing R'] (f : R →+* R') :
    ∃ g : SkeinModule o R s u →+
        SkeinModule o R' (Units.map (f : R →* R') s) (fun v => Units.map (f : R →* R') (u v)),
      (∀ L, g (SkeinModule.mk o R s u L) =
        SkeinModule.mk o R' (Units.map (f : R →* R') s)
          (fun v => Units.map (f : R →* R') (u v)) L) ∧
      ∀ r x, g (r • x) = f r • g x := by
  let s' := Units.map (f : R →* R') s
  let u' := fun v => Units.map (f : R →* R') (u v)
  let : Module R (SkeinModule o R' s' u') := Module.compHom _ f
  have hsmul : ∀ (r : R) (x : SkeinModule o R' s' u'), r • x = f r • x := fun _ _ => rfl
  obtain ⟨g, hg⟩ := (exists_linearMap_iff o R s u
    (fun L => SkeinModule.mk o R' s' u' L)).2 ⟨fun L L' h => by
      rw [SkeinModule.mk, SkeinModule.mk,
        show LinkClass.mk L = LinkClass.mk L' from Quot.sound h],
    fun Lp LA LB h => by
      simp only [hsmul, map_pow]
      simpa [s'] using mk_crossing o R' s' u' h,
    fun v Lp Ll Lr h => by
      simp only [hsmul]
      simpa [s', u'] using mk_puncture o R' s' u' v h,
    fun L L' h => by
      simp only [hsmul, map_add, map_pow]
      simpa [s'] using mk_trivialLoop o R' s' u' h,
    fun v L L' h => by
      simp only [hsmul, map_add, map_pow]
      simpa [s'] using mk_punctureLoop o R' s' u' v h⟩
  exact ⟨g.toAddMonoidHom, hg, fun r x => (g.map_smul r x).trans (hsmul r _)⟩

/-! ### The source's completion -/

section Completion

/-- **The completed free module**: for a sequence of elements there is exactly one element of the
`I`-adic completion whose truncations are the partial sums of `∑ h ^ i • a i`, `I` generated by
`h`; and every element is such a series. -/
theorem series_in_completion {F : Type*} [AddCommGroup F] [Module R F] (h : R) :
    (∀ a : ℕ → F, ∃! x : AdicCompletion (Ideal.span {h}) F, ∀ n, x.val n =
      Submodule.Quotient.mk (∑ i ∈ Finset.range n, h ^ i • a i)) ∧
    ∀ x : AdicCompletion (Ideal.span {h}) F, ∃ a : ℕ → F, ∀ n, x.val n =
      Submodule.Quotient.mk (∑ i ∈ Finset.range n, h ^ i • a i) := by
  have hmem : ∀ (n : ℕ) (y : F),
      y ∈ (Ideal.span {h} ^ n • ⊤ : Submodule R F) ↔ ∃ z, h ^ n • z = y := fun n y => by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp
  constructor
  · intro a
    let f : AdicCompletion.AdicCauchySequence (Ideal.span {h}) F :=
      AdicCompletion.AdicCauchySequence.mk _ _ (fun n => ∑ i ∈ Finset.range n, h ^ i • a i)
        fun n => by
          rw [SModEq.sub_mem, hmem]
          exact ⟨-a n, by rw [Finset.sum_range_succ, smul_neg]; abel⟩
    exact ⟨AdicCompletion.mk _ _ f, fun n => rfl,
      fun y hy => AdicCompletion.ext fun n => hy n⟩
  · intro x
    induction x using AdicCompletion.induction_on with
    | _ f =>
      have hstep : ∀ n, ∃ z, h ^ n • z = f (n + 1) - f n := fun n =>
        (hmem n _).1 (SModEq.sub_mem.1 (f.2 (Nat.le_succ n)).symm)
      choose z hz using hstep
      refine ⟨fun i => if i = 0 then f 1 else z i, fun n => ?_⟩
      show Submodule.Quotient.mk (f n) = _
      cases n with
      | zero => rw [Submodule.Quotient.eq, hmem]; exact ⟨f 0, by simp⟩
      | succ n =>
        congr 1
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih]
          simp only [Nat.succ_ne_zero, if_false]
          rw [hz]
          abel

/-- **The source's skein module.**  For any `h`, in particular the series variable over
`ℂ⟦h⟧[v^±]`, the completion of the module is the quotient of the completed free module on the
isotopy classes by the closure of the relations: the elements that agree with a combination of
relations modulo every power of `h`. -/
theorem completion_eq_quotient_closure (h : R) :
    ∃ g : AdicCompletion (Ideal.span {h}) (LinkClass V →₀ R) →ₗ[AdicCompletion (Ideal.span {h}) R]
        AdicCompletion (Ideal.span {h}) (SkeinModule o R s u),
      (∀ L, g (AdicCompletion.of _ _ (Finsupp.single (LinkClass.mk L) 1)) =
        AdicCompletion.of _ _ (SkeinModule.mk o R s u L)) ∧
      Function.Surjective g ∧ ∀ x, g x = 0 ↔
        ∀ n, ∃ y ∈ Submodule.span R (relators o R s u), x.val n = Submodule.Quotient.mk y := by
  let π : (LinkClass V →₀ R) →ₗ[R] SkeinModule o R s u :=
    (Submodule.span R (relators o R s u)).mkQ
  have hπ : Function.Surjective π := Submodule.Quotient.mk_surjective _
  refine ⟨AdicCompletion.map _ π, fun L => AdicCompletion.map_of _ _ _,
    AdicCompletion.map_surjective _ hπ, fun x => ?_⟩
  induction x using AdicCompletion.induction_on with
  | _ f =>
    rw [AdicCompletion.map_mk, AdicCompletion.ext_iff]
    refine forall_congr' fun n => ?_
    show Submodule.Quotient.mk (π (f n)) = (0 : _) ↔ ∃ y ∈ _, Submodule.Quotient.mk (f n) = _
    rw [Submodule.Quotient.mk_eq_zero, ← LinearMap.range_eq_top.2 hπ, ← Submodule.map_top,
      ← Submodule.map_smul'', Submodule.mem_map]
    constructor
    · rintro ⟨d, hd, e⟩
      refine ⟨f n - d, (Submodule.Quotient.mk_eq_zero _).1 ?_, ?_⟩
      · show π (f n - d) = 0
        rw [map_sub, e, sub_self]
      · rw [Submodule.Quotient.eq, sub_sub_cancel]
        exact hd
    · rintro ⟨y, hy, e⟩
      refine ⟨f n - y, (Submodule.Quotient.eq _).1 e, ?_⟩
      have h0 : π y = 0 := (Submodule.Quotient.mk_eq_zero _).2 hy
      rw [map_sub, h0, sub_zero]

end Completion

/-! ### The local configurations -/

/-- Three punctures carry the puncture-skein relation, in which the coefficient `q ^ (1/2)` goes
with the resolution that turns left from the higher strand coming from `(-5, 0)`. -/
theorem exists_puncture_relation :
    ∃ (v : Plane.threePunctures) (Lp Ll Lr : Link Plane.threePunctures),
      IsPunctureTriple (Manifold.Orientation.euclidean 2) v.1 Lp Ll Lr ∧
      v.1 = Plane.point 0 0 ∧ (Plane.point 0 0, (1 : ℝ)) ∈ Lp.1 ∧
      (Plane.point 0 1, (0 : ℝ)) ∈ Ll.1 ∧ (Plane.point 0 (-1), (0 : ℝ)) ∈ Lr.1 ∧
      (Plane.point 0 1, (0 : ℝ)) ∉ Lr.1 ∧
      ∀ (R : Type) [CommRing R] (s : Rˣ) (u : Plane.threePunctures → Rˣ),
        (u v : R) • SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u Lp =
          (s : R) • SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u Ll +
            ((s⁻¹ : Rˣ) : R) • SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u Lr := by
  obtain ⟨Lp, Ll, Lr, h, h1, -, h3, h4, h5⟩ := Plane.exists_isPunctureTriple
  exact ⟨⟨_, Plane.mem_threePunctures.2 ⟨rfl, .inl rfl⟩⟩, Lp, Ll, Lr, h, rfl, h1, h3, h4, h5,
    fun R _ s u => mk_puncture _ R s u _ h⟩

/-- The resolution on the side `1` lies over the positive second axis. -/
theorem punctureResolution_side :
    (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ punctureResolution 1 ∧
      (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∉ punctureResolution (-1) := by
  have h0 : hill 0 = 1 := by simp [hill, Real.smoothTransition.one]
  have h2 := Plane.slope_zero
  rw [Plane.slope] at h2
  constructor
  · show (1 : ℝ) = 1 * hill 0 ∧ |(0 : ℝ) - (1 - 2 * Real.smoothTransition ((0 + 1) / 2))| ≤ 1 / 4
    rw [h0, h2]
    norm_num
  · rintro ⟨h, -⟩
    simp [h0] at h
    norm_num at h

/-- The upper standard strand is over the negative first axis, at height `1`, the lower one over
the positive first axis, at height `-1`. -/
theorem punctureStrands_points :
    (!₂[-1, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ punctureStrands ∧
      (!₂[1, 0, -1] : EuclideanSpace ℝ (Fin 3)) ∈ punctureStrands ∧
      (!₂[1, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∉ punctureStrands ∧
      (!₂[-1, 0, -1] : EuclideanSpace ℝ (Fin 3)) ∉ punctureStrands := by
  simp [punctureStrands]
  norm_num

/-- Both resolutions follow the upper strand before the puncture and no point far above it. -/
theorem punctureResolution_ends (e : ℝ) :
    (!₂[-1, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ punctureResolution e ∧
      (!₂[-1, 0, 2] : EuclideanSpace ℝ (Fin 3)) ∉ punctureResolution e := by
  simp [punctureResolution, hill]
  norm_num

/-- The two strands of a puncture triple end over the puncture, at two heights, and both resolutions
leave these points. -/
theorem isPunctureTriple_ends {v : Sbar} {Lp Ll Lr : Link V} (h : IsPunctureTriple o v Lp Ll Lr) :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ ∀ t ∈ ({t₁, t₂} : Set ℝ),
      (v, t) ∈ Lp.1 ∧ (v, t) ∉ Ll.1 ∧ (v, t) ∉ Lr.1 := by
  obtain ⟨φ, ⟨⟨-, -, hφ⟩, ψ, f, hf, hψ, hφf, -⟩, h1, h2, h3, -⟩ := h
  have key (e : ℝ) (he : |e| = 1) (hs : !₂[0, 0, e] ∈ punctureStrands) :
      (v, f e) ∈ Lp.1 ∧ (v, f e) ∉ Ll.1 ∧ (v, f e) ∉ Lr.1 := by
    have hx : φ !₂[0, 0, e] = (v, f e) := by simp [hφf, hψ]
    have hb : !₂[0, 0, e] ∈ standardBall := fun k => by fin_cases k <;> simp [he]
    have hr (L : Link V) (c : ℝ) (hc : c ≠ 0) (h : L.1 ∩ φ '' standardBall =
        φ '' (punctureResolution c ∩ standardBall)) : φ !₂[0, 0, e] ∉ L.1 := fun hL => by
      obtain ⟨y, ⟨hy, hyb⟩, e'⟩ := h.subset ⟨hL, _, hb, rfl⟩
      rw [hφ hyb hb e'] at hy
      exact hc (Eq.symm (by simpa [hill] using hy.1))
    rw [← hx]
    exact ⟨(h1.superset ⟨_, ⟨hs, hb⟩, rfl⟩).1, hr _ 1 one_ne_zero h2, hr _ (-1) (by norm_num) h3⟩
  refine ⟨f (-1), f 1, hf (by norm_num), ?_⟩
  rintro t (rfl | rfl)
  · exact key _ (by simp) (.inr ⟨rfl, le_rfl, by simp⟩)
  · exact key _ (by simp) (.inl ⟨rfl, le_rfl, by simp⟩)

/-- The two resolutions of a puncture triple can be different sets. -/
theorem exists_resolutions_ne :
    ∃ Lp Ll Lr : Link Plane.threePunctures,
      IsPunctureTriple (Manifold.Orientation.euclidean 2) (Plane.point 0 0) Lp Ll Lr ∧
        Ll.1 ≠ Lr.1 := by
  obtain ⟨Lp, Ll, Lr, h, -, -, h3, -, h5⟩ := Plane.exists_isPunctureTriple
  exact ⟨Lp, Ll, Lr, h, fun e => h5 (e ▸ h3)⟩

/-- The split of space into plane and height is a puncture ball around the origin. -/
theorem isPunctureBall_split_origin :
    IsPunctureBall (Manifold.Orientation.euclidean 2)
      ({Plane.point 0 0} : Set (EuclideanSpace ℝ (Fin 2))) (Plane.point 0 0) RibbonCurl.split :=
  Plane.isPunctureBall_split rfl fun _ h _ _ => h

/-- The generators of the relations at the four configurations of the planes with punctures. -/
theorem exists_mem_relators (R : Type) [CommRing R] (s : Rˣ) :
    (∃ Lp LA LB : Link (∅ : Set (EuclideanSpace ℝ (Fin 2))),
      Finsupp.single (LinkClass.mk Lp) 1 -
          ((s ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk LA) 1 -
          ((s⁻¹ ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk LB) 1 ∈
        relators (Manifold.Orientation.euclidean 2) R s fun _ => 1) ∧
    (∃ Lp Ll Lr : Link Plane.threePunctures,
      (Plane.point 0 1, (0 : ℝ)) ∈ Ll.1 ∧
      (1 : R) • Finsupp.single (LinkClass.mk Lp) 1 -
          (s : R) • Finsupp.single (LinkClass.mk Ll) 1 -
          ((s⁻¹ : Rˣ) : R) • Finsupp.single (LinkClass.mk Lr) 1 ∈
        relators (Manifold.Orientation.euclidean 2) R s fun _ => 1) ∧
    (∃ O : Link (∅ : Set (EuclideanSpace ℝ (Fin 2))),
      Finsupp.single (LinkClass.mk O) 1 + (((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R)) •
          Finsupp.single (LinkClass.mk (Link.empty _)) 1 ∈
        relators (Manifold.Orientation.euclidean 2) R s fun _ => 1) ∧
    ∃ P : Link ({Plane.point 0 0} : Set (EuclideanSpace ℝ (Fin 2))),
      Finsupp.single (LinkClass.mk P) 1 - (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) •
          Finsupp.single (LinkClass.mk (Link.empty _)) 1 ∈
        relators (Manifold.Orientation.euclidean 2) R s fun _ => 1 := by
  obtain ⟨Lp, LA, LB, hc, -⟩ := Plane.exists_isCrossingTriple
  obtain ⟨Mp, Ml, Mr, hp, -, -, h3, -⟩ := Plane.exists_isPunctureTriple
  obtain ⟨O, ho, -⟩ := Plane.exists_isTrivialLoopUnion
  obtain ⟨P, hl, -⟩ := Plane.exists_isPunctureLoopUnion
  refine ⟨⟨Lp, LA, LB, .inl (.inl (.inl ⟨Lp, LA, LB, hc, rfl⟩))⟩,
    ⟨Mp, Ml, Mr, h3, .inl (.inl (.inr
      ⟨⟨_, Plane.mem_threePunctures.2 ⟨rfl, .inl rfl⟩⟩, Mp, Ml, Mr, hp, ?_⟩))⟩,
    ⟨O, .inl (.inr ⟨_, O, ho, rfl⟩)⟩, ⟨P, .inr ⟨⟨_, rfl⟩, _, P, hl, rfl⟩⟩⟩
  simp

/-- A ball that reverses the orientation of the plane is no puncture ball. -/
theorem not_isPunctureBall_reflect :
    ¬ IsPunctureBall (Manifold.Orientation.euclidean 2)
      ({Plane.point 0 0} : Set (EuclideanSpace ℝ (Fin 2))) (Plane.point 0 0)
      (fun p => (Plane.point (p 0) (-p 1), p 2)) := by
  rintro ⟨h, -⟩
  have h2 := h.comp contMDiff_joinEuclidean injective_joinEuclidean preserves_joinEuclidean
  have h3 := h2.det3_pos 0
  have hlin : (joinEuclidean ∘ fun p : EuclideanSpace ℝ (Fin 3) =>
      (Plane.point (p 0) (-p 1), p 2)) = fun p => !₂[p 0, -p 1, p 2] := by
    funext p
    ext i
    fin_cases i <;> simp [joinEuclidean, Plane.point]
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p 0, -p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a p => by ext i; fin_cases i <;> simp }
  rw [hlin] at h3
  rw [show (fun p : EuclideanSpace ℝ (Fin 3) => (!₂[p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)))
      = ⇑L.toContinuousLinearMap from rfl,
    det3_fderiv_cubeMap L.toContinuousLinearMap.contDiff, ContinuousLinearMap.fderiv,
    ← det3_coords3_eq_det] at h3
  simp [GaussLinking.det3, L, Knot.coords3_apply, ofCoords3_apply] at h3
  linarith

/-- A loop around the only puncture has the value `q + q⁻¹`. -/
theorem exists_punctureLoop_value :
    ∃ P : Link ({Plane.point 0 0} : Set (EuclideanSpace ℝ (Fin 2))),
      P.1 = RibbonCurl.split '' standardAnnulus ∧
      ∀ (R : Type) [CommRing R] (s : Rˣ) (u : _ → Rˣ),
        SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u P =
          ((s : R) ^ 2 + ((s⁻¹ : Rˣ) : R) ^ 2) •
            SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u (Link.empty _) := by
  obtain ⟨P, h, hP⟩ := Plane.exists_isPunctureLoopUnion
  exact ⟨P, hP, fun R _ s u => mk_punctureLoop _ R s u ⟨_, rfl⟩ h⟩

/-- The upright curl satisfies the crossing relation, and a trivial knot in the plane has the
value `-q² - q⁻²`. -/
theorem exists_crossing_and_trivialLoop :
    ∃ Lp LA LB O : Link (∅ : Set (EuclideanSpace ℝ (Fin 2))),
      Lp.1 = RibbonCurl.curlLink ∧ LA.1 = RibbonCurl.zeroLink ∧ LB.1 = RibbonCurl.inftyLink ∧
      IsCrossingTriple (Manifold.Orientation.euclidean 2) Lp LA LB ∧
      O.1 = RibbonCurl.split '' standardAnnulus ∧
      ∀ (R : Type) [CommRing R] (s : Rˣ) (u : _ → Rˣ),
        SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u Lp =
            (s : R) ^ 2 • SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u LA +
              ((s⁻¹ : Rˣ) : R) ^ 2 • SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u LB ∧
        SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u O =
          -(((s : R) ^ 4 + ((s⁻¹ : Rˣ) : R) ^ 4) •
            SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u (Link.empty _)) := by
  obtain ⟨Lp, LA, LB, h, h1, h2, h3⟩ := Plane.exists_isCrossingTriple
  obtain ⟨O, ho, hO⟩ := Plane.exists_isTrivialLoopUnion
  exact ⟨Lp, LA, LB, O, h1, h2, h3, h, hO, fun R _ s u =>
    ⟨mk_crossing _ R s u h, mk_trivialLoop _ R s u ho⟩⟩

/-- The loop around the only puncture of the plane is no trivial loop: it lies in no ball that
misses the line over the puncture. -/
theorem exists_punctureLoop_not_trivialLoop :
    ∃ P : Link ({Plane.point 0 0} : Set (EuclideanSpace ℝ (Fin 2))),
      IsPunctureLoopUnion (Manifold.Orientation.euclidean 2) (Plane.point 0 0) (Link.empty _) P ∧
        ¬ IsTrivialLoopUnion (Manifold.Orientation.euclidean 2) (Link.empty _) P := by
  obtain ⟨P, h, hP⟩ := Plane.exists_isPunctureLoopUnion
  refine ⟨P, h, ?_⟩
  rintro ⟨φ, hφ, hV, -, e⟩
  let c : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun t => RibbonCurl.split !₂[Real.cos t, Real.sin t, 0]
  refine PuncturedBall.not_hasSqrtOn_of_loop (PuncturedBall.continuous_offset (Plane.point 0 0))
    (c := c) (k := 1) (RibbonCurl.contMDiff_split.continuous.comp (by fun_prop)) (fun t => ?_)
    (by simp [c]) (fun t => ?_) (PuncturedBall.hasSqrtOn_ball hφ.1.continuous hφ.2.2 hV)
  · have : c t ∈ P.1 := hP ▸ ⟨_, ⟨rfl, by simp [← sq]⟩, rfl⟩
    rw [e] at this
    exact image_mono standardAnnulus_subset_standardBall (this.resolve_left id)
  · have : PuncturedBall.offset (Plane.point 0 0) (c t) = Complex.exp (t * Complex.I) := by
      simp [PuncturedBall.offset, c, RibbonCurl.split, Plane.point, Complex.exp_mul_I]
    rw [this, one_mul, ← Complex.exp_add]
    simp

/-- With a puncture between the arcs of its smoothings, the upright curl is no crossing triple:
each ball outside which the smoothings agree meets the line over the puncture. -/
theorem exists_curl_not_isCrossingTriple :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (Lp LA LB : Link ({v} : Set (EuclideanSpace ℝ (Fin 2)))),
      Lp.1 = RibbonCurl.curlLink ∧ LA.1 = RibbonCurl.zeroLink ∧ LB.1 = RibbonCurl.inftyLink ∧
      (∀ x ∈ Lp.1, x.1 ≠ v) ∧
      ¬ IsCrossingTriple (Manifold.Orientation.euclidean 2) Lp LA LB := by
  obtain ⟨hp, hA, hB⟩ := PuncturedBall.links_miss_middle
  obtain ⟨Lp, ep⟩ := Plane.exists_link_framed (V := {PuncturedBall.middle}) _ hp
  obtain ⟨LA, eA⟩ := Plane.exists_link_framed (V := {PuncturedBall.middle}) _ hA
  obtain ⟨LB, eB⟩ := Plane.exists_link_framed (V := {PuncturedBall.middle}) _ hB
  refine ⟨PuncturedBall.middle, Lp, LA, LB, ep, eA, eB, ep ▸ hp, ?_⟩
  rintro ⟨φ, hφ, hV, -, -, -, -, h4, h5⟩
  have hcl := (isCompact_standardBall.image hφ.1.continuous).isClosed
  exact PuncturedBall.not_hasSqrtOn_of_loop (PuncturedBall.continuous_offset _)
    PuncturedBall.continuous_planeCover_loop
    (PuncturedBall.planeCover_loop_mem hcl (eA ▸ eB ▸ h4.symm.trans h5))
    (by simp [PuncturedBall.loop]) PuncturedBall.loop_turns
    (PuncturedBall.hasSqrtOn_ball hφ.1.continuous hφ.2.2 hV)

/-- Arcs obey the crossing relation as knots do: two arcs that join opposite ones of the punctures
`(± 4, ± 4)` and cross over the origin are the first link of a crossing triple. -/
theorem exists_arcs_isCrossingTriple :
    ∃ Lp LA LB : Link {x : EuclideanSpace ℝ (Fin 2) | |x 0| = 4 ∧ |x 1| = 4},
      IsCrossingTriple (Manifold.Orientation.euclidean 2) Lp LA LB ∧
      Lp.1 = Plane.graphBand id hill (-4) 4 '' bandRect ∪
        Plane.graphBand Neg.neg (fun x => -hill x) (-4) 4 '' bandRect :=
  Plane.exists_arcs_isCrossingTriple

/-- A flat ring around two punctures is no small loop around either of them. -/
theorem exists_ring_around_two_punctures :
    ∃ P : Link ({Plane.point 0 0, Plane.point (1 / 2) 0} : Set (EuclideanSpace ℝ (Fin 2))),
      P.1 = RibbonCurl.split '' standardAnnulus ∧
      ∀ v, ¬ IsPunctureLoopUnion (Manifold.Orientation.euclidean 2) v (Link.empty _) P :=
  Plane.exists_ring_around_two_punctures

/-- A flat ring around a puncture and around another flat ring at its height is no small loop. -/
theorem exists_ring_around_ring :
    ∃ L L' : Link ({Plane.point 0 0} : Set (EuclideanSpace ℝ (Fin 2))),
      L.1 = RibbonCurl.split '' standardAnnulus ∧
      L'.1 = L.1 ∪ RibbonCurl.split '' Kink.flatAnnulus 5 10 ∧
      ¬ IsPunctureLoopUnion (Manifold.Orientation.euclidean 2) (Plane.point 0 0) L L' :=
  Plane.exists_ring_around_ring

/-- The three links of a puncture triple agree over every other puncture. -/
theorem isPunctureTriple_fibre {v w : Sbar} {Lp Ll Lr : Link V}
    (h : IsPunctureTriple o v Lp Ll Lr) (hw : w ∈ V) (hwv : w ≠ v) :
    Lp.1 ∩ Prod.fst ⁻¹' {w} = Ll.1 ∩ Prod.fst ⁻¹' {w} ∧
      Lp.1 ∩ Prod.fst ⁻¹' {w} = Lr.1 ∩ Prod.fst ⁻¹' {w} :=
  h.inter_fibre_eq hw hwv

/-- Example on a closed surface.  On the sphere with any finite set of punctures each puncture
has a loop around it, which is not the empty link and has the value `q + q⁻¹`. -/
theorem exists_punctureLoop_sphere
    {V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hV : V.Finite) (v : V) :
    ∃ P : Link V, P ≠ Link.empty V ∧ ∀ (R : Type) [CommRing R] (s : Rˣ) (u : V → Rˣ),
      SkeinModule.mk (Manifold.sphereOrientation 2) R s u P =
        ((s : R) ^ 2 + ((s⁻¹ : Rˣ) : R) ^ 2) •
          SkeinModule.mk (Manifold.sphereOrientation 2) R s u (Link.empty V) := by
  obtain ⟨P, h, hP⟩ := exists_isPunctureLoopUnion_empty (Manifold.sphereOrientation 2) hV v.2
  exact ⟨P, hP, fun R _ s u => mk_punctureLoop _ R s u v h⟩

/-! ### Values in `ℤ/13` -/

/-- The unit `2` of `ℤ/13`. -/
def two : (ZMod 13)ˣ :=
  ⟨2, 7, rfl, rfl⟩

/-- The unit `9 = 2 + 2⁻¹` of `ℤ/13`. -/
def nine : (ZMod 13)ˣ :=
  ⟨9, 3, rfl, rfl⟩

/-- At `q ^ (1/2) = 2` and `v = 9` in `ℤ/13` the constant `1` satisfies the relations, so no
class of a link is `0`, whatever the surface and the punctures. -/
theorem mk_ne_zero_mod13 (L : Link V) :
    SkeinModule.mk o (ZMod 13) two (fun _ => nine) L ≠ 0 := by
  obtain ⟨g, hg⟩ := (exists_linearMap_iff o (ZMod 13) two (fun _ : V => nine)
    (fun _ => (1 : ZMod 13))).2 ⟨fun _ _ _ => rfl, fun _ _ _ _ => by decide,
      fun _ _ _ _ _ => by decide, fun _ _ _ => by decide, fun _ _ _ _ => by decide⟩
  intro h
  have := hg L
  rw [h, map_zero] at this
  exact absurd this (by decide)

/-- At `2` and `9` one linear form takes the value `1` on every link of the plane. -/
theorem exists_linearMap_const_mod13 :
    ∃ g : SkeinModule (Manifold.Orientation.euclidean 2) (ZMod 13) two
        (fun _ : (∅ : Set (EuclideanSpace ℝ (Fin 2))) => nine) →ₗ[ZMod 13] ZMod 13,
      ∀ L, g (SkeinModule.mk _ (ZMod 13) two _ L) = 1 :=
  (exists_linearMap_iff _ (ZMod 13) two _ (fun _ => (1 : ZMod 13))).2
    ⟨fun _ _ _ => rfl, fun _ _ _ _ => by decide, fun v => v.2.elim, fun _ _ _ => by decide,
      fun v => v.2.elim⟩

/-- At `2` and `9` one linear form takes the value `1` on every link with three punctures. -/
theorem exists_linearMap_const_punctures :
    ∃ g : SkeinModule (Manifold.Orientation.euclidean 2) (ZMod 13) two
        (fun _ : Plane.threePunctures => nine) →ₗ[ZMod 13] ZMod 13,
      ∀ L, g (SkeinModule.mk _ (ZMod 13) two _ L) = 1 :=
  (exists_linearMap_iff _ (ZMod 13) two _ (fun _ => (1 : ZMod 13))).2
    ⟨fun _ _ _ => rfl, fun _ _ _ _ => by decide, fun _ _ _ _ _ => by decide,
      fun _ _ _ => by decide, fun _ _ _ _ => by decide⟩

/-- With `v = 1` instead, the constant `1` breaks the puncture-skein relation only. -/
theorem not_exists_constant_mod13 :
    ¬ ∃ g : SkeinModule (Manifold.Orientation.euclidean 2) (ZMod 13) two
        (fun _ : Plane.threePunctures => 1) →ₗ[ZMod 13] ZMod 13,
      ∀ L, g (SkeinModule.mk _ (ZMod 13) two _ L) = 1 := by
  intro h
  obtain ⟨v, Lp, Ll, Lr, hT, -⟩ := exists_puncture_relation
  have := ((exists_linearMap_iff (Manifold.Orientation.euclidean 2) (ZMod 13) two
    (fun _ : Plane.threePunctures => (1 : (ZMod 13)ˣ)) (fun _ => (1 : ZMod 13))).1 h).2.2.1
      v Lp Ll Lr hT
  exact absurd this (by decide)

/-- On the sphere with any finite set of punctures every class at `2` and `9` is nonzero, and
the product has the class of the empty link as a nonzero unit. -/
theorem sphere_classes_ne_zero
    (W : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (L : Link (W : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    SkeinModule.mk (Manifold.sphereOrientation 2) (ZMod 13) two (fun _ => nine) L ≠ 0 ∧
      SkeinModule.mk (Manifold.sphereOrientation 2) (ZMod 13) two
        (fun _ : (W : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) => nine)
        (Link.empty _) ≠ 0 :=
  ⟨mk_ne_zero_mod13 _ L, mk_ne_zero_mod13 _ _⟩

/-! ### Without punctures: the Kauffman bracket skein module -/

section NoPunctures

/-- A link without punctures as a tangle without ends. -/
def toTangle (L : Link (∅ : Set Sbar)) : StatedTangle (𝓡 2) (∅ : Set Sbar) Unit :=
  ⟨(L.1, fun _ => ∅), by
    obtain ⟨n, m, c, a, h, hL⟩ := L.2
    obtain rfl : m = 0 := by
      by_contra hm
      exact (h.2.2.2.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ (0, 0) (by simp [bandRect])).2 (.inl rfl)
    exact ⟨n, 0, c, a, fun j => j.elim0, isTangleParam_of_isBandFamily h.1 a, hL,
      funext fun l => (bandEnds_fin_zero a _ l).symm⟩⟩

/-- A tangle without end locus as a link without punctures. -/
def ofTangle (T : StatedTangle (𝓡 2) (∅ : Set Sbar) Unit) : Link (∅ : Set Sbar) :=
  ⟨T.1.1, by
    obtain ⟨n, m, c, a, σ, h, hT, -⟩ := T.2
    obtain rfl : m = 0 := by
      by_contra hm
      exact (h.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (.inl rfl) 0 (by simp)).1
    exact ⟨n, 0, c, a, ⟨h.1.1, fun _ _ => id, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      h.1.2.2.2.2.2⟩, hT⟩⟩

/-- The two translations are inverse to each other. -/
theorem ofTangle_toTangle (T : StatedTangle (𝓡 2) (∅ : Set Sbar) Unit) :
    toTangle (ofTangle T) = T := by
  obtain ⟨n, m, c, a, σ, h, hT, he⟩ := T.2
  obtain rfl : m = 0 := by
    by_contra hm
    exact (h.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (.inl rfl) 0 (by simp)).1
  exact Subtype.ext (Prod.ext rfl (funext fun l => by
    rw [he, bandEnds_fin_zero]
    rfl))

/-- Isotopic links give isotopic tangles. -/
theorem isotopicB_toTangle {L L' : Link (∅ : Set Sbar)} (h : L.IsotopicB L') :
    (toTangle L).IsotopicB (toTangle L') := by
  obtain ⟨n, m, c, a, hd, hP, h0, h1⟩ := h
  obtain rfl : m = 0 := by
    by_contra hm
    exact ((hP 0 (by simp)).2.2.2.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ (0, 0)
      (by simp [bandRect])).2 (.inl rfl)
  exact ⟨n, 0, c, a, fun j => j.elim0, hd, fun t ht => isTangleParam_of_isBandFamily (hP t ht).1 _,
    Prod.ext h0 (funext fun l => (bandEnds_fin_zero _ _ l).symm),
    Prod.ext h1 (funext fun l => (bandEnds_fin_zero _ _ l).symm)⟩

/-- Isotopic tangles give isotopic links. -/
theorem isotopicB_ofTangle {T T' : StatedTangle (𝓡 2) (∅ : Set Sbar) Unit}
    (h : T.IsotopicB T') : (ofTangle T).IsotopicB (ofTangle T') := by
  obtain ⟨n, m, c, a, σ, hd, hP, h0, h1⟩ := h
  obtain rfl : m = 0 := by
    by_contra hm
    exact ((hP 0 (by simp)).2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (.inl rfl) 0 (by simp)).1
  exact ⟨n, 0, c, a, hd, fun t ht => ⟨(hP t ht).1.1, fun _ _ => id, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    (hP t ht).1.2.2.2.2.2⟩, congrArg Prod.fst h0, congrArg Prod.fst h1⟩

/-- Crossings of links are the skein triples of tangles. -/
theorem isCrossingTriple_iff (o : Manifold.Orientation (𝓡 2) Sbar)
    (Lp LA LB : Link (∅ : Set Sbar)) :
    IsCrossingTriple o Lp LA LB ↔
      StatedTangle.IsSkeinTriple o (toTangle Lp) (toTangle LA) (toTangle LB) := by
  constructor
  · rintro ⟨φ, hφ, -, ⟨n, m, c, a, hP, e, ho, hu⟩, h1, h2, h3, h4, h5⟩
    obtain rfl : m = 0 := by
      by_contra hm
      exact (hP.2.2.2.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ (0, 0) (by simp [bandRect])).2 (.inl rfl)
    exact ⟨φ, hφ, ⟨n, 0, c, a, isTangleParam_of_isBandFamily hP.1 a, e, ho, hu⟩, h1, h2, h3, h4,
      h5, rfl, rfl⟩
  · rintro ⟨φ, hφ, ⟨n, m, c, a, hP, e, ho, hu⟩, h1, h2, h3, h4, h5, -⟩
    obtain rfl : m = 0 := by
      by_contra hm
      exact (hP.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (.inl rfl) 0 (by simp)).1
    exact ⟨φ, hφ, fun _ _ => id, ⟨n, 0, c, a, ⟨hP.1.1, fun _ _ => id, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      hP.1.2.2.2.2.2⟩, e, ho, hu⟩, h1, h2, h3, h4, h5⟩

/-- Trivial loops of links are those of tangles. -/
theorem isTrivialLoopUnion_iff (o : Manifold.Orientation (𝓡 2) Sbar)
    (L L' : Link (∅ : Set Sbar)) :
    IsTrivialLoopUnion o L L' ↔
      StatedTangle.IsTrivialLoopUnion o (toTangle L) (toTangle L') :=
  ⟨fun ⟨φ, hφ, _, hd, e⟩ => ⟨φ, hφ, hd, e, rfl⟩,
    fun ⟨φ, hφ, hd, e, _⟩ => ⟨φ, hφ, fun _ _ => id, hd, e⟩⟩

/-- Without punctures the module is the Kauffman bracket skein module with `A = q`. -/
theorem exists_linearEquiv_tangleSkein (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*)
    [CommRing R] (s : Rˣ) (u : (∅ : Set Sbar) → Rˣ) :
    ∃ e : SkeinModule o R s u ≃ₗ[R] TangleSkein o (∅ : Set Sbar) Unit R (s ^ 2),
      ∀ L, e (SkeinModule.mk o R s u L) = TangleSkein.mk o ∅ Unit R (s ^ 2) (toTangle L) := by
  let E : LinkClass (∅ : Set Sbar) ≃ StatedTangle.Class (𝓡 2) (∅ : Set Sbar) Unit :=
    { toFun := Quot.map toTangle fun _ _ => isotopicB_toTangle
      invFun := Quot.map ofTangle fun _ _ => isotopicB_ofTangle
      left_inv := fun c => by
        induction c using Quot.ind with
        | mk L => rfl
      right_inv := fun c => by
        induction c using Quot.ind with
        | mk T => exact congrArg (Quot.mk _) (ofTangle_toTangle T) }
  let P := Finsupp.domLCongr (R := R) (M := R) E
  have hP : ∀ L, P (Finsupp.single (LinkClass.mk L) 1) =
      Finsupp.single (Quot.mk _ (toTangle L)) 1 := fun L => Finsupp.domLCongr_single _ _ _
  have h4 : ((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R) = ((s ^ 2 : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) +
      (((s ^ 2)⁻¹ : Rˣ) : R) * (((s ^ 2)⁻¹ : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_mul, ← inv_pow, ← pow_add, ← pow_add]
  have hspan : (Submodule.span R (relators o R s u)).map (P : _ →ₗ[R] _) =
      TangleSkein.relSubmodule o ∅ Unit R (s ^ 2) := by
    rw [Submodule.map_span, TangleSkein.relSubmodule]
    congr 1
    ext x
    constructor
    · rintro ⟨y, (((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, -⟩) | ⟨L, L', h, rfl⟩) | ⟨v, -⟩), rfl⟩
      · refine .inl ⟨_, _, _, (isCrossingTriple_iff o Lp LA LB).1 h, ?_⟩
        simp only [LinearEquiv.coe_coe, map_sub, map_smul, hP, inv_pow]
        rfl
      · exact v.2.elim
      · refine .inr ⟨_, _, (isTrivialLoopUnion_iff o L L').1 h, ?_⟩
        simp only [LinearEquiv.coe_coe, map_add, map_smul, hP, h4]
        rfl
      · exact v.2.elim
    · rintro (⟨Tp, TA, TB, h, rfl⟩ | ⟨T, T', h, rfl⟩)
      · rw [← ofTangle_toTangle Tp, ← ofTangle_toTangle TA, ← ofTangle_toTangle TB] at h ⊢
        refine ⟨_, .inl (.inl (.inl ⟨_, _, _, (isCrossingTriple_iff o _ _ _).2 h, rfl⟩)), ?_⟩
        simp only [LinearEquiv.coe_coe, map_sub, map_smul, hP, inv_pow]
        rfl
      · rw [← ofTangle_toTangle T, ← ofTangle_toTangle T'] at h ⊢
        refine ⟨_, .inl (.inr ⟨_, _, (isTrivialLoopUnion_iff o _ _).2 h, rfl⟩), ?_⟩
        simp only [LinearEquiv.coe_coe, map_add, map_smul, hP, h4]
        rfl
  exact ⟨Submodule.Quotient.equiv _ _ P hspan, fun L =>
    (Submodule.Quotient.equiv_apply _ _ P hspan _).trans
      ((Submodule.mapQ_apply _ _ _ _).trans (congrArg _ (hP L)))⟩

/-- At a primitive twelfth root of unity `q` the crossing relation fails with `q` and `q⁻¹`
exchanged: the smoothing with coefficient `q` is the `A`-smoothing. -/
theorem mk_ne_swapped (R : Type*) [CommRing R] (s : Rˣ)
    (u : (∅ : Set (EuclideanSpace ℝ (Fin 2))) → Rˣ)
    (hs : (s : R) ^ 8 - (s : R) ^ 4 + 1 = 0) (h12 : (s : R) ^ 12 ≠ 1)
    {Lp LA LB : Link (∅ : Set (EuclideanSpace ℝ (Fin 2)))}
    (h : IsCrossingTriple (Manifold.Orientation.euclidean 2) Lp LA LB) :
    SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u Lp ≠
      ((s⁻¹ : Rˣ) : R) ^ 2 • SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u LA +
        (s : R) ^ 2 • SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u LB := by
  have hA : ((s ^ 2 : Rˣ) : R) ^ 4 - ((s ^ 2 : Rˣ) : R) ^ 2 + 1 = 0 := by
    simpa [← pow_mul] using hs
  have h6 : ((s ^ 2 : Rˣ) : R) ^ 6 ≠ 1 := by
    simpa [← pow_mul] using h12
  obtain ⟨g, -, -, hcross, hloop⟩ :=
    RibbonLinking.exists_linearMap (∅ : Set (EuclideanSpace ℝ (Fin 2))) Unit (s ^ 2) hA h6
  obtain ⟨e, he⟩ := exists_linearEquiv_tangleSkein (Manifold.Orientation.euclidean 2) R s u
  have hker : TangleSkein.relSubmodule (Manifold.Orientation.euclidean 2)
      (∅ : Set (EuclideanSpace ℝ (Fin 2))) Unit R (s ^ 2) ≤ LinearMap.ker g := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨Tp, TA, TB, ht, rfl⟩ | ⟨T, T', ht, rfl⟩)
    · exact (hcross Tp TA TB ht).1
    · exact hloop T T' ht
  intro h0
  refine (hcross _ _ _ ((isCrossingTriple_iff _ _ _ _).1 h)).2 ?_
  have h1 := congrArg e h0
  rw [map_add, map_smul, map_smul, he, he, he] at h1
  rw [sub_sub]
  simpa [inv_pow] using LinearMap.mem_ker.1 (hker ((Submodule.Quotient.eq _).1 h1))

/-- Value of a kink.  A vertical band along a circle with one right-handed full turn of its
framing has `-q³` times the class of the flat circle. -/
theorem exists_curl_value :
    ∃ K O : Link (∅ : Set (EuclideanSpace ℝ (Fin 2))),
      (∃ w : ℝ, 0 < w ∧ K.1 = RibbonCurl.split '' Kink.twistRibbon w) ∧
      O.1 = RibbonCurl.split '' standardAnnulus ∧
      ∀ (R : Type) [CommRing R] (s : Rˣ) (u : _ → Rˣ),
        SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u K =
          -((s : R) ^ 6 • SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u O) := by
  obtain ⟨ε, hε, H⟩ := RibbonCurl.exists_twist_relation.{0, 0}
    (∅ : Set (EuclideanSpace ℝ (Fin 2))) Unit
  obtain ⟨K, O, hK, hO, -, -, hrel⟩ := H ε hε le_rfl
  refine ⟨ofTangle K, ofTangle O, ⟨ε, hε, hK⟩, hO, fun R _ s u => ?_⟩
  let f : StatedTangle.Class (𝓡 2) (∅ : Set (EuclideanSpace ℝ (Fin 2))) Unit →
      SkeinModule (Manifold.Orientation.euclidean 2) R s u :=
    Quot.lift (fun T => SkeinModule.mk _ R s u (ofTangle T)) fun T T' h => by
      rw [SkeinModule.mk, SkeinModule.mk, show LinkClass.mk (ofTangle T) =
        LinkClass.mk (ofTangle T') from Quot.sound (isotopicB_ofTangle h)]
  have h := hrel (s ^ 2) f
    (fun Tp T0 Ti ht => by
      have ht' : StatedTangle.IsSkeinTriple (Manifold.Orientation.euclidean 2)
        (toTangle (ofTangle Tp)) (toTangle (ofTangle T0)) (toTangle (ofTangle Ti)) := by
        rw [ofTangle_toTangle, ofTangle_toTangle, ofTangle_toTangle]
        exact ht
      refine (mk_crossing _ R s u ((isCrossingTriple_iff _ _ _ _).2 ht')).trans ?_
      simp [f])
    (fun T T' ht => by
      have ht' : StatedTangle.IsTrivialLoopUnion (Manifold.Orientation.euclidean 2)
        (toTangle (ofTangle T)) (toTangle (ofTangle T')) := by
        rw [ofTangle_toTangle, ofTangle_toTangle]
        exact ht
      refine (mk_trivialLoop _ R s u ((isTrivialLoopUnion_iff _ _ _).2 ht')).trans ?_
      have e : (s : R) ^ 4 + ((s⁻¹ : Rˣ) : R) ^ 4 = ((s ^ 2 : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) +
          (((s ^ 2)⁻¹ : Rˣ) : R) * (((s ^ 2)⁻¹ : Rˣ) : R) := by
        rw [← inv_pow]
        simp only [Units.val_pow_eq_pow_val, ← pow_add]
      rw [e])
  simpa [f, ← pow_mul] using h

/-- The condition has a solution in `ℤ/73`: the curl then distinguishes `q` from `q⁻¹`. -/
theorem exists_root_mod73 : ∃ s : (ZMod 73)ˣ,
    (s : ZMod 73) ^ 8 - (s : ZMod 73) ^ 4 + 1 = 0 ∧ (s : ZMod 73) ^ 12 ≠ 1 :=
  ⟨⟨52, 66, rfl, rfl⟩, rfl, by decide⟩

end NoPunctures

end

end Skein.RogerYang.ModuleSanity
