/-
Tests for the Borel construction `P ×_G F` and for the change of structure group `P ×_G K`.
-/
import Canon.Topology.FiberBundle.Associated
import Canon.Lemmas.Bordism.FlatFrames
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.Algebra.Module.PUnit
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for the Borel construction and the change of structure group

For the Borel construction `P ×_G F` of a principal `G`-bundle `P` and a left action of `G`
on `F`: the classes of `(p · g, f)` and `(p, g • f)` agree, two pairs have one class exactly
when a group element carries one to the other, the projection is continuous, every fibre is a
copy of `F`, and the charts of `P` give charts with fibre `F`.  Examples: a trivial action gives
`B × F`, the trivial bundle gives `B × F`, and the real line over the circle with the integers
acting on `ℝ` through the sign gives the Möbius band, which no homeomorphism onto the product
of the circle with the line carries, zero section to zero section.

For the change of structure group along `ρ : G → K`: the classes of `(p · h, k)` and
`(p, ρ h * k)` agree, `K` acts freely on the right through the second entry, the charts of `P`
give charts that carry this action to right multiplication, the identity homomorphism gives
back `P`, and the real line over the circle with the sign `ℤ → {1, -1}` gives the connected
cover of the circle with two sheets.  For the oriented frames of the flat plane and the inclusion
of `SO₂` in `O₂` the change of group gives all orthonormal frames of the plane: the standard
frame at `(1, 2)`, its quarter turn, and the reflected frame, which no oriented frame gives.
-/

namespace PrincipalBundle.AssociatedSanity

open Bundle MulOpposite Set Topology

universe u

section LeftTranslation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation by `g` sends `x` to `g * x`. -/
theorem mulLeftHom_apply_apply (g x : G) : Homeomorph.mulLeftHom G g x = g * x :=
  rfl

/-- The left translation action of a group on itself is faithful. -/
theorem mulLeftHom_injective : Function.Injective (Homeomorph.mulLeftHom G) := fun a b h => by
  have h1 := congrArg (fun f : G ≃ₜ G => f 1) h
  change a * 1 = b * 1 at h1
  simpa using h1

end LeftTranslation

section Associated

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  {F : Type*} [MulAction G F]

/-- The pairs `(p · g, g⁻¹ • f)` and `(p, f)` have one class in `P ×_G F`. -/
theorem mk_smul (P : PrincipalBundle.{u} G B) (p : P.E) (f : F) (g : G) :
    Associated.mk P (op g • p, g⁻¹ • f) = Associated.mk P (p, f) :=
  (Quot.sound ⟨g, rfl⟩).symm

/-- The pairs `(p · g, f)` and `(p, g • f)` have one class in `P ×_G F`: a group element moves
from the first entry to the second. -/
theorem mk_smul_eq (P : PrincipalBundle.{u} G B) (p : P.E) (g : G) (f : F) :
    Associated.mk P (op g • p, f) = Associated.mk P (p, g • f) := by
  simpa using mk_smul P p (g • f) g

/-- Two pairs have one class in `P ×_G F` exactly when a group element carries one to the
other: the identifications `(p, f) ∼ (p · g, g⁻¹ • f)` already form an equivalence relation. -/
theorem mk_eq_mk_iff (P : PrincipalBundle.{u} G B) (p p' : P.E) (f f' : F) :
    Associated.mk P (p, f) = Associated.mk P (p', f') ↔
      ∃ g : G, p' = op g • p ∧ f' = g⁻¹ • f := by
  constructor
  · intro h
    have key : ∀ x y : P.E × F, Relation.EqvGen (P.AssociatedRel F) x y →
        ∃ g : G, y.1 = op g • x.1 ∧ y.2 = g⁻¹ • x.2 := by
      intro x y hxy
      induction hxy with
      | rel x y h =>
        obtain ⟨g, rfl⟩ := h
        exact ⟨g, rfl, rfl⟩
      | refl x => exact ⟨1, by simp, by simp⟩
      | symm x y _ ih =>
        obtain ⟨g, h1, h2⟩ := ih
        refine ⟨g⁻¹, ?_, ?_⟩
        · rw [h1, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
        · rw [h2, inv_inv, smul_inv_smul]
      | trans x y z _ _ ih1 ih2 =>
        obtain ⟨g, h1, h2⟩ := ih1
        obtain ⟨g', h1', h2'⟩ := ih2
        refine ⟨g * g', ?_, ?_⟩
        · rw [h1', h1, smul_smul, ← op_mul]
        · rw [h2', h2, smul_smul, mul_inv_rev]
    exact key _ _ (Quot.eqvGen_exact h)
  · rintro ⟨g, rfl, rfl⟩
    exact (mk_smul P p f g).symm

/-- The projection `P ×_G F → B` sends the class of `(p, f)` to the image of `p` in the base. -/
theorem proj_mk (P : PrincipalBundle.{u} G B) (p : P.E) (f : F) :
    Associated.proj (Associated.mk P (p, f)) = P.proj p :=
  rfl

/-- Every point of `P ×_G F` over the image of `p` in the base is the class of `(p, f)` for
some `f`. -/
theorem exists_mk_eq (P : PrincipalBundle.{u} G B) (p : P.E) (z : P.Associated F)
    (h : Associated.proj z = P.proj p) : ∃ f : F, Associated.mk P (p, f) = z := by
  obtain ⟨⟨q, f⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨g, rfl⟩ := P.exists_smul_eq (show P.proj p = P.proj q from h.symm)
  exact ⟨g • f, (mk_smul_eq P p g f).symm⟩

/-- The classes of `(p, f)` and `(p, f')` differ when `f` and `f'` do: with `exists_mk_eq`,
the fibre of `P ×_G F` over a point of the base is a copy of `F`. -/
theorem mk_injective_right (P : PrincipalBundle.{u} G B) (p : P.E) :
    Function.Injective fun f : F => Associated.mk P (p, f) := by
  intro f f' h
  obtain ⟨g, hg, rfl⟩ := (mk_eq_mk_iff P p p f f').mp h
  obtain rfl : g = 1 := P.eq_one_of_smul_eq hg.symm
  simp

variable [TopologicalSpace F]

/-- The space `P ×_G F` carries the quotient topology of `P × F`. -/
theorem isQuotientMap_mk (P : PrincipalBundle.{u} G B) :
    IsQuotientMap (Associated.mk P : P.E × F → P.Associated F) :=
  isQuotientMap_quot_mk

/-- The projection `P ×_G F → B` is continuous. -/
theorem continuous_proj (P : PrincipalBundle.{u} G B) :
    Continuous (Associated.proj : P.Associated F → B) :=
  continuous_quot_lift _ (P.continuous_proj.comp continuous_fst)

/-- If `G` acts trivially on `F`, then `P ×_G F` is the product `B × F`, the class of `(p, f)`
corresponding to the image of `p` in the base together with `f`. -/
theorem exists_homeomorph_prod_of_smul_eq (P : PrincipalBundle.{u} G B)
    (hF : ∀ (g : G) (f : F), g • f = f) :
    ∃ e : P.Associated F ≃ₜ B × F, ∀ p f, e (Associated.mk P (p, f)) = (P.proj p, f) := by
  let φ : P.Associated F → B × F := Quot.lift (fun x => (P.proj x.1, x.2)) (by
    rintro ⟨p, f⟩ _ ⟨g, rfl⟩
    simp [P.proj_smul, hF])
  have hφc : Continuous φ :=
    continuous_quot_lift _ ((P.continuous_proj.comp continuous_fst).prodMk continuous_snd)
  have hinj : Function.Injective φ := by
    rintro ⟨⟨p, f⟩⟩ ⟨⟨p', f'⟩⟩ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    obtain ⟨g, rfl⟩ := P.exists_smul_eq h1
    have h2 : Associated.mk P (op g • p, f) = Associated.mk P (p, f) := by
      rw [mk_smul_eq, hF]
    exact h2.symm
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨p, hp⟩ := P.surjective_proj y.1
    exact ⟨Associated.mk P (p, y.2), Prod.ext hp rfl⟩
  have hopen : IsOpenMap φ := by
    intro U hU
    have : φ '' U = Prod.map P.proj id '' (Quot.mk _ ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ := Quot.exists_rep z
        exact ⟨x, hz, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, rfl⟩
    rw [this]
    exact P.isOpenMap_proj.prodMap IsOpenMap.id _ (hU.preimage continuous_quot_mk)
  exact ⟨(Equiv.ofBijective φ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hφc hopen,
    fun _ _ => rfl⟩

/-- For the fibre with one point, `P ×_G F` is the base, through the projection. -/
theorem exists_homeomorph_punit (P : PrincipalBundle.{u} G B) :
    ∃ e : P.Associated PUnit ≃ₜ B, ∀ z, e z = Associated.proj z := by
  obtain ⟨e, he⟩ := exists_homeomorph_prod_of_smul_eq (F := PUnit) P fun _ _ => rfl
  refine ⟨e.trans (Homeomorph.prodPUnit B), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := Quot.exists_rep z
  exact congrArg Prod.fst (he x.1 x.2)

variable [ContinuousSMul G F]

/-- The chart of `P ×_G F` made from a chart `e` of `P` lies over the same open set of the
base. -/
theorem trivialization_baseSet {P : PrincipalBundle.{u} G B} (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) :
    (Associated.trivialization (F := F) e he).baseSet = e.baseSet :=
  rfl

/-- The chart of `P ×_G F` made from a chart `e` of `P` sends the class of `(p, f)` to the
image of `p` in the base together with `g • f`, where `g` is the coordinate of `p` in `e`. -/
theorem trivialization_apply_mk {P : PrincipalBundle.{u} G B} (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) (p : P.E) (f : F)
    (hp : P.proj p ∈ e.baseSet) :
    Associated.trivialization e he (Associated.mk P (p, f)) = (P.proj p, (e p).2 • f) := by
  classical
  exact if_pos hp

/-- The chart of `P ×_G F` made from a chart `e` of `P` has as inverse the map that sends
`(b, f)` to the class of `(p, f)`, where `p` has the coordinates `(b, 1)` in `e`. -/
theorem trivialization_symm_apply {P : PrincipalBundle.{u} G B} (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) (b : B) (f : F) :
    (Associated.trivialization e he).toOpenPartialHomeomorph.symm (b, f) =
      Associated.mk P (e.toOpenPartialHomeomorph.symm (b, 1), f) :=
  rfl

/-- For the fibre `G` with left multiplication, the class of `(p, g)` stands for the point
`p · g` of `P`, and the chart of `P ×_G G` made from a chart `e` of `P` is `e` read through this
identification: it gives the class the two coordinates of `p · g`. -/
theorem trivialization_self {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B : Type*} [TopologicalSpace B] {P : PrincipalBundle.{u} G B}
    (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) (p : P.E) (g : G)
    (hp : P.proj p ∈ e.baseSet) :
    Associated.trivialization (F := G) e he (Associated.mk P (p, g)) = e (op g • p) := by
  have h : op g • p ∈ e.source := e.mem_source.2 (by rwa [P.proj_smul])
  rw [trivialization_apply_mk e he p g hp, ← e.mk_proj_snd h, he p (e.mem_source.2 hp),
    P.proj_smul, smul_eq_mul]

/-- The transition functions of `P ×_G F` are those of `P`, acting on `F`: if a point `p` over
the overlap of two charts `e`, `e'` of `P` has the coordinates `a`, `a'`, then the fibre
coordinates of every class over the base point of `p` differ by the element `a' a⁻¹`. -/
theorem trivialization_transition {P : PrincipalBundle.{u} G B}
    (e e' : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g)
    (he' : ∀ p ∈ e'.source, ∀ g : G, (e' (op g • p)).2 = (e' p).2 * g) (p : P.E)
    (hp : P.proj p ∈ e.baseSet) (hp' : P.proj p ∈ e'.baseSet) (z : P.Associated F)
    (hz : Associated.proj z = P.proj p) :
    (Associated.trivialization e' he' z).2 =
      ((e' p).2 * (e p).2⁻¹) • (Associated.trivialization e he z).2 := by
  obtain ⟨f, rfl⟩ := exists_mk_eq P p z hz
  rw [trivialization_apply_mk e' he' p f hp', trivialization_apply_mk e he p f hp, mul_smul,
    inv_smul_smul]

/-- The fibre formula and the inverse determine each other: a function on the pairs over the domain
of `e` that respects `(p · g, f) ∼ (p, g • f)` and gives the points `(p, f)` with coordinate `1`
the fibre point `f` is `(p, f) ↦ g • f`, `g` the coordinate of `p`.  So `g⁻¹ • f`, `f` alone or
any other formula is either not well defined or disagrees with the inverse chart. -/
theorem trivialization_unique {P : PrincipalBundle.{u} G B} (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) (φ : P.E → F → F)
    (h : ∀ p ∈ e.source, ∀ (g : G) f, φ (op g • p) f = φ p (g • f))
    (h₁ : ∀ p ∈ e.source, (e p).2 = 1 → ∀ f, φ p f = f) (p : P.E) (f : F)
    (hp : P.proj p ∈ e.baseSet) :
    φ p f = (Associated.trivialization e he (Associated.mk P (p, f))).2 := by
  have hs := e.mem_source.2 hp
  have hs' : op (e p).2⁻¹ • p ∈ e.source := e.mem_source.2 (by rwa [P.proj_smul])
  rw [trivialization_apply_mk e he p f hp]
  have h' := h _ hs' (e p).2 f
  rw [smul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul] at h'
  exact h'.trans (h₁ _ hs' (by rw [he p hs, mul_inv_cancel]) _)

/-- The projection `P ×_G F → B` is locally trivial with fibre `F`: it is the fibre bundle
associated to `P` with fibre `F`. -/
theorem exists_trivialization (P : PrincipalBundle.{u} G B) (b : B) :
    ∃ e : Trivialization F (Associated.proj : P.Associated F → B), b ∈ e.baseSet := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization b
  exact ⟨Associated.trivialization e he, hb⟩

/-- For the trivial bundle `B × G`, the space `(B × G) ×_G F` is the product `B × F`, the
class of `((b, g), f)` corresponding to `(b, g • f)`. -/
theorem exists_homeomorph_trivial (B G : Type u) [TopologicalSpace B] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (F : Type*) [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] :
    ∃ h : (PrincipalBundle.trivial B G).Associated F ≃ₜ B × F,
      ∀ (b : B) (g : G) (f : F), h (Associated.mk _ ((b, g), f)) = (b, g • f) := by
  let e : Trivialization G (PrincipalBundle.trivial B G).proj :=
    { toOpenPartialHomeomorph := (Homeomorph.refl (B × G)).toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := by simp
      proj_toFun := fun _ _ => rfl }
  have he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g := fun _ _ _ => rfl
  refine ⟨(Associated.trivialization (F := F) e he).toOpenPartialHomeomorph
    |>.toHomeomorphOfSourceEqUnivTargetEqUniv rfl ?_, fun b g f => ?_⟩
  · rw [(Associated.trivialization (F := F) e he).target_eq, trivialization_baseSet]
    exact univ_prod_univ
  · exact trivialization_apply_mk e he (b, g) f (mem_univ _)

/-- Over a point, the Borel construction of the group `{1, -1}` with itself as fibre, acted on
by left multiplication, has two points: each class `[x, f]` has one pair with `x` the unit, so
the classes are as many as the elements of the fibre. -/
theorem associated_card_units :
    Nat.card ((PrincipalBundle.trivial PUnit.{1} ℤˣ).Associated ℤˣ) = 2 := by
  obtain ⟨h, -⟩ := exists_homeomorph_trivial PUnit.{1} ℤˣ ℤˣ
  rw [Nat.card_congr h.toEquiv, Nat.card_prod, Nat.card_unique, one_mul,
    Nat.card_eq_fintype_card]
  rfl

/-- Over a point, the Borel construction of a group `G` with itself as fibre, acted on by left
multiplication, has as many points as `G`: each class `[x, f]` has one pair with `x` the unit.
For a group that is not commutative this tells the rule `(x g, g⁻¹ f)` from the rule
`(x g, g f)` without the inverse, under which the classes `[1, f]` and `[1, c f]` would agree
for every commutator `c`. -/
theorem associated_card_self (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Nat.card ((PrincipalBundle.trivial PUnit.{1} G).Associated G) = Nat.card G := by
  obtain ⟨h, -⟩ := exists_homeomorph_trivial PUnit.{1} G G
  rw [Nat.card_congr h.toEquiv, Nat.card_prod, Nat.card_unique, one_mul]

/-- Over a point, for the group `{1, -1}` acting on itself, the chart made from the identity
chart of `PUnit × {1, -1}` gives the class of `((∗, -1), 1)` the coordinate `-1` and the class
of `((∗, 1), 1)` the coordinate `1`. -/
theorem trivialization_point_units :
    let P := PrincipalBundle.trivial PUnit.{1} ℤˣ
    ∀ (e : Trivialization ℤˣ P.proj) (he : ∀ p ∈ e.source, ∀ g : ℤˣ,
      (e (op g • p)).2 = (e p).2 * g), e.baseSet = univ → (∀ p : PUnit × ℤˣ, (e p).2 = p.2) →
      (Associated.trivialization (F := ℤˣ) e he
          (Associated.mk P (((PUnit.unit, -1) : P.E), 1))).2 = -1 ∧
        (Associated.trivialization (F := ℤˣ) e he
          (Associated.mk P (((PUnit.unit, 1) : P.E), 1))).2 = 1 := by
  intro P e he hb hid
  have hp : ∀ p : P.E, P.proj p ∈ e.baseSet := fun p => hb ▸ mem_univ _
  constructor
  · refine (congrArg Prod.snd (trivialization_apply_mk e he _ 1 (hp _))).trans ?_
    exact (congrArg (· * (1 : ℤˣ)) (hid (PUnit.unit, -1))).trans (mul_one _)
  · refine (congrArg Prod.snd (trivialization_apply_mk e he _ 1 (hp _))).trans ?_
    exact (congrArg (· * (1 : ℤˣ)) (hid (PUnit.unit, 1))).trans (mul_one _)

end Associated

section Moebius

attribute [local instance] signAction continuousSMul_signAction

/-- In the Möbius band `ℝ ×_ℤ ℝ`, the associated bundle of the real line over the circle for
the sign action on the fibre `ℝ`, the pairs `(t + 1, x)` and `(t, -x)` have one class: the two
ends of the strip `[0, 1] × ℝ` are glued by the flip of the fibre. -/
theorem moebius_mk_add_one (t x : ℝ) :
    Associated.mk realLine ((t + 1 : ℝ), x) = Associated.mk realLine ((t : ℝ), -x) := by
  have h := mk_smul_eq realLine (show realLine.E from t) (Multiplicative.ofAdd (1 : ℤ)) x
  have h1 : op (Multiplicative.ofAdd (1 : ℤ)) • (show realLine.E from t) =
      (show realLine.E from t + 1) := by
    change t + ((1 : ℤ) : ℝ) = t + 1
    norm_num
  have h2 : Multiplicative.ofAdd (1 : ℤ) • x = -x := by
    rw [signAction_smul]
    norm_num
  rw [h1, h2] at h
  exact h

/-- Two pairs have one class in the Möbius band exactly when an integer translation of the
first entry, with its sign on the second, carries one to the other. -/
theorem moebius_mk_eq_mk_iff (t x t' x' : ℝ) :
    Associated.mk realLine ((t : ℝ), x) = Associated.mk realLine ((t' : ℝ), x') ↔
      ∃ n : ℤ, t' = t + n ∧ x' = (-1 : ℝ) ^ n * x := by
  refine (mk_eq_mk_iff realLine _ _ x x').trans ?_
  have hinv : ∀ n : ℤ, ((-1 : ℝ) ^ n)⁻¹ = (-1 : ℝ) ^ n := fun n =>
    inv_eq_of_mul_eq_one_left (by rw [← mul_zpow]; norm_num)
  constructor
  · rintro ⟨g, h1, h2⟩
    refine ⟨Multiplicative.toAdd g, h1, ?_⟩
    rw [h2, ← ofAdd_toAdd g⁻¹, signAction_smul, toAdd_inv, zpow_neg, hinv]
  · rintro ⟨n, h1, h2⟩
    refine ⟨Multiplicative.ofAdd n, h1, ?_⟩
    rw [h2, ← ofAdd_neg, signAction_smul, zpow_neg, hinv]

/-- The Möbius band is not the trivial line bundle over the circle: no homeomorphism onto the
product of the circle with the line carries the zero section onto the zero section, because
the complement of the zero section of the Möbius band is connected. -/
theorem moebius_not_exists_homeomorph_prod :
    ¬ ∃ h : realLine.Associated ℝ ≃ₜ UnitAddCircle × ℝ,
      ∀ z, (h z).2 = 0 ↔ ∃ t : ℝ, z = Associated.mk realLine ((t : ℝ), (0 : ℝ)) := by
  rintro ⟨h, hz⟩
  let A : Set (realLine.Associated ℝ) :=
    Associated.mk realLine '' ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ))
  have hS : IsPreconnected ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) :=
    isPreconnected_univ.prod isPreconnected_Ioi
  have hA : IsPreconnected A :=
    IsPreconnected.image (s := ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ) : Set (realLine.E × ℝ))) hS _
      (isQuotientMap_mk realLine).continuous.continuousOn
  have h0 : ∀ z ∈ A, (h z).2 ≠ 0 := by
    rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩ hzero
    obtain ⟨t', ht'⟩ := (hz _).mp hzero
    obtain ⟨n, -, hn⟩ := (moebius_mk_eq_mk_iff t x t' 0).mp ht'
    rcases mul_eq_zero.mp hn.symm with h' | h'
    · exact zpow_ne_zero n (by norm_num) h'
    · exact (ne_of_gt hx) h'
  have hmem : ∀ z, (h z).2 ≠ 0 → z ∈ A := by
    intro z hz0
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
    have hx : x ≠ 0 := fun hx => hz0 ((hz _).mpr ⟨t, by rw [hx]; rfl⟩)
    rcases hx.lt_or_gt with hneg | hpos
    · refine ⟨(((show ℝ from t) + 1 : ℝ), -x), ⟨mem_univ _, neg_pos.mpr hneg⟩, ?_⟩
      exact (moebius_mk_add_one t (-x)).trans (by rw [neg_neg]; rfl)
    · exact ⟨(t, x), ⟨mem_univ _, hpos⟩, rfl⟩
  have h1 : h.symm (0, 1) ∈ A := hmem _ (by simp)
  have h2 : h.symm (0, -1) ∈ A := hmem _ (by simp)
  have himg : IsPreconnected ((fun z => (h z).2) '' A) :=
    hA.image _ (continuous_snd.comp h.continuous).continuousOn
  obtain ⟨z, hzA, hz0⟩ : (0 : ℝ) ∈ (fun z => (h z).2) '' A :=
    himg.Icc_subset (a := -1) (b := 1) ⟨_, h2, by simp⟩ ⟨_, h1, by simp⟩
      ⟨by norm_num, by norm_num⟩
  exact h0 z hzA hz0

/-- The Möbius band is locally trivial over the circle with fibre the real line. -/
theorem moebius_exists_trivialization (b : UnitAddCircle) :
    ∃ e : Trivialization ℝ (Associated.proj : realLine.Associated ℝ → UnitAddCircle),
      b ∈ e.baseSet :=
  exists_trivialization realLine b

end Moebius

section ExtendGroup

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Type*} [Group K] [TopologicalSpace K]
  {B : Type*} [TopologicalSpace B]

/-- The mixing relation is an equivalence relation on `P × K`. -/
theorem mixingRel_equivalence (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) :
    Equivalence (MixingRel ρ P) where
  refl x := ⟨1, by simp⟩
  symm := by
    rintro x _ ⟨h, rfl⟩
    exact ⟨h⁻¹, Prod.ext
      (by simp only [inv_inv, smul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul])
      (by simp only [map_inv, inv_mul_cancel_left])⟩
  trans := by
    rintro x _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
    exact ⟨h' * h, Prod.ext (by simp only [mul_inv_rev, op_mul, mul_smul])
      (by simp only [map_mul, mul_assoc])⟩

/-- The rule `[p · h, k] = [p, ρ h * k]`: the mixing relation holds between the pairs
`(p · h, k)` and `(p, ρ h * k)`. -/
theorem mixingRel_smul (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (p : P.E) (h : G) (k : K) :
    MixingRel ρ P (op h • p, k) (p, ρ h * k) :=
  ⟨h, by rw [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]⟩

/-- Over a point, for the identity homomorphism of a group `H`, the pairs `(a, b)` and `(c, d)`
are related exactly when `a * b = c * d`: the class of a pair is its product. -/
theorem mixingRel_trivial_iff (H : Type u) [Group H] [TopologicalSpace H] [ContinuousMul H]
    (a b c d : H) :
    MixingRel (ContinuousMonoidHom.id H) (PrincipalBundle.trivial PUnit.{u + 1} H)
      ((PUnit.unit, a), b) ((PUnit.unit, c), d) ↔ a * b = c * d := by
  constructor
  · rintro ⟨h, hh⟩
    have h1 : c = a * h⁻¹ := congrArg (fun x : (PUnit.{u + 1} × H) × H => x.1.2) hh
    have h2 : d = h * b := congrArg (fun x : (PUnit.{u + 1} × H) × H => x.2) hh
    rw [h1, h2]
    group
  · intro h
    refine ⟨c⁻¹ * a, ?_⟩
    have h1 : a * (c⁻¹ * a)⁻¹ = c := by group
    have h2 : c⁻¹ * a * b = d := by rw [mul_assoc, h]; group
    exact Prod.ext (Prod.ext rfl h1.symm) h2.symm

/-- The pairs `(p, k)` and `(p · h⁻¹, ρ h * k)` have one class in `P ×_G K`. -/
theorem extendGroup_mk_inv_smul (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (p : P.E) (h : G)
    (k : K) : extendGroup.mk ρ (p, k) = extendGroup.mk ρ (op h⁻¹ • p, ρ h * k) :=
  Quot.sound ⟨h, rfl⟩

/-- The pairs `(p · h, k)` and `(p, ρ h * k)` have one class in `P ×_G K`: a group element
moves from the first entry to the second through `ρ`. -/
theorem extendGroup_mk_smul_eq (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (p : P.E) (h : G)
    (k : K) : extendGroup.mk ρ (op h • p, k) = extendGroup.mk ρ (p, ρ h * k) := by
  have h1 := extendGroup_mk_inv_smul ρ P (op h • p) h k
  rwa [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul] at h1

/-- Two pairs have one class in `P ×_G K` exactly when a group element carries one to the
other. -/
theorem extendGroup_mk_eq_mk_iff (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (p p' : P.E)
    (k k' : K) :
    extendGroup.mk ρ (p, k) = extendGroup.mk ρ (p', k') ↔
      ∃ h : G, p' = op h⁻¹ • p ∧ k' = ρ h * k := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (mixingRel_equivalence ρ P).eqvGen_iff.mp (Quot.eqvGen_exact h)
    exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
  · rintro ⟨h, rfl, rfl⟩
    exact extendGroup_mk_inv_smul ρ P p h k

/-- The space `P ×_G K` carries the quotient topology of `P × K`. -/
theorem extendGroup_isQuotientMap_mk (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) :
    IsQuotientMap (extendGroup.mk (P := P) ρ) :=
  isQuotientMap_quot_mk

/-- The projection `P ×_G K → B` sends the class of `(p, k)` to the image of `p` in the
base. -/
theorem extendGroup_proj_mk (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (p : P.E) (k : K) :
    extendGroup.proj (extendGroup.mk ρ (p, k)) = P.proj p :=
  rfl

/-- The projection `P ×_G K → B` is continuous. -/
theorem extendGroup_continuous_proj (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) :
    Continuous (extendGroup.proj : P.extendGroup ρ → B) :=
  continuous_quot_lift _ (P.continuous_proj.comp continuous_fst)

/-- The fibres of `P ×_G K → B` are the orbits of `K`: two classes lie over one point of the base
exactly when the right action of an element of `K` carries the first to the second. -/
theorem extendGroup_proj_eq_proj_iff (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B)
    (z z' : P.extendGroup ρ) :
    extendGroup.proj z = extendGroup.proj z' ↔ ∃ a : K, z.smul a = z' := by
  obtain ⟨⟨p, k⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨⟨q, l⟩, rfl⟩ := Quot.exists_rep z'
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := P.exists_smul_eq (show P.proj p = P.proj q from h)
    exact ⟨k⁻¹ * ρ g * l, by
      change extendGroup.mk ρ (p, k * (k⁻¹ * ρ g * l)) = extendGroup.mk ρ (op g • p, l)
      rw [extendGroup_mk_smul_eq, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]⟩
  · rintro ⟨a, h⟩
    exact (congrArg extendGroup.proj h.symm).symm

/-- The group `K` acts on `P ×_G K` on the right through the second entry. -/
theorem extendGroup_smul_mk (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (p : P.E) (k a : K) :
    (extendGroup.mk ρ (p, k)).smul a = extendGroup.mk ρ (p, k * a) :=
  rfl

/-- The action of `K` on `P ×_G K` is a right action. -/
theorem extendGroup_smul_smul (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B)
    (z : P.extendGroup ρ) (a b : K) : (z.smul a).smul b = z.smul (a * b) := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep z
  exact congrArg (extendGroup.mk ρ) (Prod.ext rfl (mul_assoc x.2 a b))

/-- The action of `K` on `P ×_G K` is free. -/
theorem extendGroup_smul_eq_self_iff (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B)
    (z : P.extendGroup ρ) (a : K) : z.smul a = z ↔ a = 1 := by
  obtain ⟨⟨p, k⟩, rfl⟩ := Quot.exists_rep z
  constructor
  · intro h
    obtain ⟨g, hg, hk⟩ := (extendGroup_mk_eq_mk_iff ρ P p p (k * a) k).mp h
    have hg1 : g = 1 := by
      have := P.eq_one_of_smul_eq hg.symm
      simpa using this
    rw [hg1, map_one, one_mul] at hk
    exact mul_eq_left.mp hk.symm
  · rintro rfl
    exact congrArg (extendGroup.mk ρ) (Prod.ext rfl (mul_one k))

/-- As an action of the opposite group, `op a` sends the class of `(p, k)` to that of
`(p, k * a)`. -/
theorem extendGroup_op_smul_mk (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (p : P.E) (k a : K) :
    op a • extendGroup.mk ρ (p, k) = extendGroup.mk ρ (p, k * a) :=
  rfl

/-- The space `P ×_G K` is the Borel construction with fibre `K`, on which `G` acts by left
multiplication through `ρ`. -/
theorem extendGroup_homeomorphAssociated_mk (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B)
    (p : P.E) (k : K) :
    letI := MulAction.compHom K ρ.toMonoidHom
    extendGroup.homeomorphAssociated ρ P (extendGroup.mk ρ (p, k)) = Associated.mk P (p, k) :=
  rfl

/-- Changing the structure group along the identity of `G` gives back `P`: the class of
`(p, g)` corresponds to `p · g`. -/
theorem extendGroup_exists_homeomorph_id [IsTopologicalGroup G] (P : PrincipalBundle.{u} G B) :
    ∃ e : P.extendGroup (ContinuousMonoidHom.id G) ≃ₜ P.E,
      ∀ p g, e (extendGroup.mk _ (p, g)) = op g • p := by
  have hr : ∀ x y : P.E × G, MixingRel (ContinuousMonoidHom.id G) P x y →
      op x.2 • x.1 = op y.2 • y.1 := by
    rintro ⟨p, g⟩ _ ⟨h, rfl⟩
    change op g • p = op (h * g) • op h⁻¹ • p
    rw [smul_smul, ← op_mul, inv_mul_cancel_left]
  exact ⟨{ toFun := Quot.lift (fun x => op x.2 • x.1) hr
           invFun := fun p => extendGroup.mk _ (p, 1)
           left_inv := by
             rintro ⟨p, g⟩
             exact Quot.sound ⟨g, by
               change (p, g) = (op g⁻¹ • op g • p, g * 1)
               rw [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul, mul_one]⟩
           right_inv := fun p => by
             change op (1 : G) • p = p
             simp
           continuous_toFun := continuous_quot_lift hr
             ((continuous_op.comp continuous_snd).smul continuous_fst)
           continuous_invFun := continuous_quot_mk.comp (continuous_id.prodMk continuous_const) },
    fun _ _ => rfl⟩

/-- Over a point, the group `{1, -1}` extended along its identity homomorphism has two points:
the classes `[p, g]` are as many as the elements of the bundle. -/
theorem extendGroup_card_units :
    Nat.card ((PrincipalBundle.trivial PUnit.{1} ℤˣ).extendGroup (ContinuousMonoidHom.id ℤˣ)) =
      2 := by
  obtain ⟨e, -⟩ := extendGroup_exists_homeomorph_id (PrincipalBundle.trivial PUnit.{1} ℤˣ)
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (PUnit.{1} × ℤˣ) = 2
  rw [Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card]
  rfl

variable [IsTopologicalGroup K]

/-- The chart of `P ×_G K` made from a chart `e` of `P` lies over the same open set of the
base. -/
theorem extendGroup_trivialization_baseSet {ρ : G →ₜ* K} {P : PrincipalBundle.{u} G B}
    (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) :
    (extendGroup.trivialization (ρ := ρ) e he).baseSet = e.baseSet :=
  rfl

/-- The chart of `P ×_G K` made from a chart `e` of `P` sends the class of `(p, k)` to the
image of `p` in the base together with `ρ g * k`, where `g` is the coordinate of `p` in `e`. -/
theorem extendGroup_trivialization_apply_mk {ρ : G →ₜ* K} {P : PrincipalBundle.{u} G B}
    (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) (p : P.E) (k : K)
    (hp : P.proj p ∈ e.baseSet) :
    extendGroup.trivialization e he (extendGroup.mk ρ (p, k)) = (P.proj p, ρ (e p).2 * k) := by
  classical
  exact if_pos hp

/-- The chart of `P ×_G K` made from a chart of `P` carries the action of `K` to right
multiplication on the second factor: it is a chart of a principal `K`-bundle. -/
theorem extendGroup_trivialization_smul {ρ : G →ₜ* K} {P : PrincipalBundle.{u} G B}
    (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) (z : P.extendGroup ρ)
    (hz : extendGroup.proj z ∈ e.baseSet) (a : K) :
    (extendGroup.trivialization e he (op a • z)).2 =
      (extendGroup.trivialization e he z).2 * a := by
  obtain ⟨⟨p, k⟩, rfl⟩ := Quot.exists_rep z
  have h1 := extendGroup_trivialization_apply_mk (ρ := ρ) e he p (k * a) hz
  have h2 := extendGroup_trivialization_apply_mk (ρ := ρ) e he p k hz
  change (extendGroup.trivialization e he (extendGroup.mk ρ (p, k * a))).2 =
    (extendGroup.trivialization e he (extendGroup.mk ρ (p, k))).2 * a
  rw [h1, h2, mul_assoc]

/-- The principal `K`-bundle `P ×_G K` has the projection that sends the class of `(p, k)` to
the image of `p` in the base. -/
theorem extendGroupBundle_proj_mk (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (p : P.E)
    (k : K) : (extendGroupBundle ρ P).proj (extendGroup.mk ρ (p, k)) = P.proj p :=
  rfl

/-- For a principal bundle for the orthogonal group `O(n)`, changing the structure group along
the identity of `O(n)` gives back the bundle. -/
theorem extendGroup_exists_homeomorph_id_orthogonalGroup (n : ℕ)
    (P : PrincipalBundle.{u} (Matrix.orthogonalGroup (Fin n) ℝ) B) :
    ∃ e : P.extendGroup (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) ≃ₜ P.E,
      ∀ p g, e (extendGroup.mk _ (p, g)) = op g • p :=
  extendGroup_exists_homeomorph_id P

end ExtendGroup

section DoubleCover

/-- The sign of an integer, as a continuous homomorphism from the discrete group of the
integers to the group `{1, -1}`, the orthogonal group of the line. -/
def signHom : Multiplicative ℤ →ₜ* ℤˣ :=
  ⟨zpowersHom ℤˣ (-1), continuous_of_discreteTopology⟩

/-- The sign of the integer `n` is `(-1) ^ n`. -/
theorem signHom_apply (n : ℤ) : signHom (Multiplicative.ofAdd n) = (-1 : ℤˣ) ^ n :=
  rfl

/-- In the bundle obtained from the real line over the circle by changing the structure group
along the sign, the pairs `(t + 1, k)` and `(t, -k)` have one class. -/
theorem doubleCover_mk_add_one (t : ℝ) (k : ℤˣ) :
    extendGroup.mk signHom ((t + 1 : ℝ), k) =
      extendGroup.mk (P := realLine) signHom ((t : ℝ), -k) := by
  have h := extendGroup_mk_smul_eq signHom realLine (show realLine.E from t)
    (Multiplicative.ofAdd (1 : ℤ)) k
  have h1 : op (Multiplicative.ofAdd (1 : ℤ)) • (show realLine.E from t) =
      (show realLine.E from t + 1) := by
    change t + ((1 : ℤ) : ℝ) = t + 1
    norm_num
  have h2 : signHom (Multiplicative.ofAdd (1 : ℤ)) * k = -k := by
    rw [signHom_apply, zpow_one, neg_one_mul]
  rw [h1, h2] at h
  exact h

/-- The bundle obtained from the real line over the circle by changing the structure group
along the sign is connected: it is the cover of the circle with two sheets that is not the
product of the circle with `{1, -1}`. -/
theorem doubleCover_preconnectedSpace : PreconnectedSpace (realLine.extendGroup signHom) := by
  have hrange : range (fun t : ℝ => extendGroup.mk (P := realLine) signHom ((t : ℝ), 1)) =
      univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨⟨t, k⟩, rfl⟩ := Quot.exists_rep z
    rcases Int.units_eq_one_or k with rfl | rfl
    · exact ⟨t, rfl⟩
    · exact ⟨(show ℝ from t) + 1, doubleCover_mk_add_one t 1⟩
  have hcont : Continuous fun t : ℝ => extendGroup.mk (P := realLine) signHom ((t : ℝ), 1) :=
    (extendGroup_isQuotientMap_mk signHom realLine).continuous.comp
      (Continuous.prodMk continuous_id continuous_const)
  refine ⟨?_⟩
  rw [← hrange]
  exact isPreconnected_range hcont

end DoubleCover

section FlatPlane

open FlatFrame

/-- The point `(1, 2)` of the plane. -/
def planePoint : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]

/-- The oriented orthonormal frames of the flat plane, a principal `SO₂`-bundle over the plane:
the pair `(x, A)` is the frame at `x` whose vectors are the columns of `A`. -/
abbrev orientedFrames :
    PrincipalBundle.{0} (Matrix.specialOrthogonalGroup (Fin 2) ℝ) (EuclideanSpace ℝ (Fin 2)) :=
  trivial (EuclideanSpace ℝ (Fin 2)) (Matrix.specialOrthogonalGroup (Fin 2) ℝ)

/-- The quarter turn as an element of `SO₂`. -/
def quarterTurnSO : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨quarterTurn, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨quarterTurn.2, det_quarterTurn⟩⟩

/-- The source's instance: for the oriented frames of the flat plane and the inclusion of `SO₂`
in `O₂`, the class `[((1, 2), 1), 1]` is the standard frame `(e₁, e₂)` at the point `(1, 2)`,
the point of `ℝ² × O₂` with the identity matrix. -/
theorem flatPlane_mk_standardFrame :
    trivialExtendGroupHomeomorph (specialOrthogonalInclusion 2)
        (extendGroup.mk (specialOrthogonalInclusion 2)
          (((planePoint, 1) : orientedFrames.E), 1)) = (planePoint, 1) := by
  rw [trivialExtendGroupHomeomorph_mk, map_one, one_mul]

/-- The projection sends the standard frame at `(1, 2)` to the point `(1, 2)`. -/
theorem flatPlane_proj_standardFrame :
    extendGroup.proj (extendGroup.mk (P := orientedFrames) (specialOrthogonalInclusion 2)
      ((planePoint, 1), 1)) = planePoint :=
  rfl

/-- The projection sends the reflected frame `(e₁, -e₂)` at a point `x` to `x`, although that
frame is the class of no pair whose second entry is the unit. -/
theorem flatPlane_proj_reflectedFrame (x : EuclideanSpace ℝ (Fin 2)) :
    extendGroup.proj (extendGroup.mk (P := orientedFrames) (specialOrthogonalInclusion 2)
      ((x, 1), axisReflection)) = x :=
  rfl

/-- The group `O₂` acts on the frames through the second entry: the quarter turn sends the
standard frame at `(1, 2)` to the frame `(e₂, -e₁)` at `(1, 2)`, the point with the matrix of the
quarter turn. -/
theorem flatPlane_smul_quarterTurn :
    trivialExtendGroupHomeomorph (specialOrthogonalInclusion 2)
        ((extendGroup.mk (specialOrthogonalInclusion 2)
          (((planePoint, 1) : orientedFrames.E), 1)).smul quarterTurn) =
      (planePoint, quarterTurn) := by
  rw [trivialExtendGroupHomeomorph_smul, flatPlane_mk_standardFrame, one_mul]

/-- The chart of the oriented frames of the flat plane over the whole plane: the identity of
`ℝ² × SO₂`. -/
def orientedFramesChart :
    Trivialization (Matrix.specialOrthogonalGroup (Fin 2) ℝ) orientedFrames.proj where
  toOpenPartialHomeomorph := (Homeomorph.refl orientedFrames.E).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun := fun _ _ => rfl

/-- The chart of the oriented frames of the flat plane commutes with the right action of
`SO₂`. -/
theorem orientedFramesChart_smul (p : orientedFrames.E) (_ : p ∈ orientedFramesChart.source)
    (g : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (orientedFramesChart (op g • p)).2 = (orientedFramesChart p).2 * g :=
  rfl

/-- The chart of all the orthonormal frames of the flat plane made from the chart of the
oriented frames sends the class `[(x, A), k]` to the point `(x, A k)` of `ℝ² × O₂`: on every
class it agrees with the homeomorphism used in the tests of the flat plane above. -/
theorem flatPlane_trivialization_eq
    (z : orientedFrames.extendGroup (specialOrthogonalInclusion 2)) :
    extendGroup.trivialization orientedFramesChart orientedFramesChart_smul z =
      trivialExtendGroupHomeomorph (specialOrthogonalInclusion 2) z := by
  obtain ⟨⟨p, k⟩, rfl⟩ := Quot.exists_rep z
  exact extendGroup_trivialization_apply_mk orientedFramesChart orientedFramesChart_smul p k
    (mem_univ _)

/-- The source's instance through the chart: it sends the standard frame `(e₁, e₂)` at `(1, 2)`
to the point with the identity matrix, and the frame moved by the quarter turn to the point with
the matrix of the quarter turn. -/
theorem flatPlane_trivialization_standardFrame :
    extendGroup.trivialization orientedFramesChart orientedFramesChart_smul
        (extendGroup.mk (specialOrthogonalInclusion 2)
          (((planePoint, 1) : orientedFrames.E), 1)) = (planePoint, 1) ∧
      extendGroup.trivialization orientedFramesChart orientedFramesChart_smul
        ((extendGroup.mk (specialOrthogonalInclusion 2)
          (((planePoint, 1) : orientedFrames.E), 1)).smul quarterTurn) =
        (planePoint, quarterTurn) :=
  ⟨(flatPlane_trivialization_eq _).trans flatPlane_mk_standardFrame,
    (flatPlane_trivialization_eq _).trans flatPlane_smul_quarterTurn⟩

/-- The rule `[p · h, g] = [p, ρ h * g]` on the frames at `(1, 2)`: the oriented frame
`(e₂, -e₁)` with the identity of `O₂` and the standard frame with the quarter turn are related
by the mixing relation. -/
theorem flatPlane_mixingRel_quarterTurn :
    MixingRel (specialOrthogonalInclusion 2) orientedFrames
      ((planePoint, quarterTurnSO), 1) ((planePoint, 1), quarterTurn) :=
  ⟨quarterTurnSO, Prod.ext (Prod.ext rfl (mul_inv_cancel quarterTurnSO).symm)
    (mul_one quarterTurn).symm⟩

/-- The two pairs of `flatPlane_mixingRel_quarterTurn` have one class. -/
theorem flatPlane_mk_quarterTurn :
    extendGroup.mk (P := orientedFrames) (specialOrthogonalInclusion 2)
        ((planePoint, quarterTurnSO), 1) =
      extendGroup.mk (P := orientedFrames) (specialOrthogonalInclusion 2)
        ((planePoint, 1), quarterTurn) :=
  Quot.sound flatPlane_mixingRel_quarterTurn

/-- The frame `(e₁, -e₂)` at `(1, 2)`, a point of the bundle of all orthonormal frames, is the
class of no pair `(p, 1)` with `p` an oriented frame: the change of group adds the frames of the
other orientation. -/
theorem flatPlane_mk_ne_axisReflection (x : EuclideanSpace ℝ (Fin 2))
    (g : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    trivialExtendGroupHomeomorph (specialOrthogonalInclusion 2)
        (extendGroup.mk (specialOrthogonalInclusion 2) (((x, g) : orientedFrames.E), 1)) ≠
      (planePoint, axisReflection) := by
  rw [trivialExtendGroupHomeomorph_mk, mul_one]
  intro h
  have h1 : (axisReflection : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
    (mem_range_specialOrthogonalInclusion axisReflection).1 ⟨g, congrArg Prod.snd h⟩
  rw [det_axisReflection] at h1
  norm_num at h1

end FlatPlane

end PrincipalBundle.AssociatedSanity
