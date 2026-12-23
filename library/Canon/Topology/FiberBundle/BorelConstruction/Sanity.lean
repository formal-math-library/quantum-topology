import Canon.Topology.FiberBundle.BorelConstruction
import Canon.Topology.FiberBundle.Associated.Sanity

/-!
# Tests for the Borel construction and the associated bundle

For the Borel construction `P ×_G F` of a principal `G`-bundle `P` over `B` and a left action
of `G` on `F`: the classes of `(x · g, f)` and `(x, g • f)` agree, two pairs have one class
exactly when a group element carries one to the other, every fibre of the associated bundle
`P ×_G F → B` is a copy of `F`, the space has the quotient topology of `P × F`, and each chart
of `P` gives a chart with fibre `F` over the same open set, so that the associated bundle is a
fibre bundle with the transition functions of `P`.

Values: a trivial action gives `B × F`, a fibre with one point gives `B`, the group acting on
itself by left translations gives `P` back, and the trivial bundle gives `B × F`.  The real
line over the circle with the integers acting on `ℝ` through the sign gives the Möbius band:
no homeomorphism onto the product of the circle with the line carries zero section to zero
section.

The construction agrees with `PrincipalBundle.Associated` and its projection.
-/

namespace PrincipalBundle.BorelConstructionSanity

open Bundle MulOpposite Set Topology

universe u

section General

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  {F : Type*} [MulAction G F]

/-- The pairs `(x · g, f)` and `(x, g • f)` have one class in `P ×_G F`: a group element moves
from the first entry to the second. -/
theorem mk_smul_eq (P : PrincipalBundle.{u} G B) (x : P.E) (g : G) (f : F) :
    BorelConstruction.mk P (op g • x, f) = BorelConstruction.mk P (x, g • f) :=
  AssociatedSanity.mk_smul_eq P x g f

/-- Two pairs have one class in `P ×_G F` exactly when a group element carries one to the
other: the identifications `(x, f) ∼ (x · g, g⁻¹ • f)` already form an equivalence relation. -/
theorem mk_eq_mk_iff (P : PrincipalBundle.{u} G B) (x x' : P.E) (f f' : F) :
    BorelConstruction.mk P (x, f) = BorelConstruction.mk P (x', f') ↔
      ∃ g : G, x' = op g • x ∧ f' = g⁻¹ • f :=
  AssociatedSanity.mk_eq_mk_iff P x x' f f'

/-- Every point of `P ×_G F` is the class of a pair. -/
theorem surjective_mk (P : PrincipalBundle.{u} G B) :
    Function.Surjective (BorelConstruction.mk P : P.E × F → P.BorelConstruction F) :=
  Quot.mk_surjective

variable [TopologicalSpace F]

/-- The associated bundle sends the class of `(x, f)` to the image of `x` in the base. -/
theorem associatedBundle_mk (P : PrincipalBundle.{u} G B) (x : P.E) (f : F) :
    P.associatedBundle F (BorelConstruction.mk P (x, f)) = P.proj x :=
  rfl

/-- The associated bundle is onto the base. -/
theorem surjective_associatedBundle [Nonempty F] (P : PrincipalBundle.{u} G B) :
    Function.Surjective (P.associatedBundle F) := fun b => by
  obtain ⟨x, rfl⟩ := P.surjective_proj b
  exact ⟨BorelConstruction.mk P (x, Classical.arbitrary F), rfl⟩

/-- The fibre of the associated bundle over the image of `x` in the base is a copy of `F`: the
map `f ↦ [x, f]` is a bijection of `F` onto it. -/
theorem bijOn_mk_right (P : PrincipalBundle.{u} G B) (x : P.E) :
    BijOn (fun f : F => BorelConstruction.mk P (x, f)) univ
      (P.associatedBundle F ⁻¹' {P.proj x}) :=
  ⟨fun _ _ => rfl, (AssociatedSanity.mk_injective_right P x).injOn, fun z hz => by
    obtain ⟨f, hf⟩ := AssociatedSanity.exists_mk_eq P x z hz
    exact ⟨f, mem_univ f, hf⟩⟩

/-- The space `P ×_G F` carries the quotient topology of `P × F`. -/
theorem isQuotientMap_mk (P : PrincipalBundle.{u} G B) :
    IsQuotientMap (BorelConstruction.mk P : P.E × F → P.BorelConstruction F) :=
  AssociatedSanity.isQuotientMap_mk P

/-- If `G` acts trivially on `F`, then `P ×_G F` is the product `B × F`, the class of `(x, f)`
corresponding to the image of `x` in the base together with `f`, and the associated bundle is
the first projection. -/
theorem exists_homeomorph_prod_of_smul_eq (P : PrincipalBundle.{u} G B)
    (hF : ∀ (g : G) (f : F), g • f = f) :
    ∃ e : P.BorelConstruction F ≃ₜ B × F,
      (∀ x f, e (BorelConstruction.mk P (x, f)) = (P.proj x, f)) ∧
        ∀ z, (e z).1 = P.associatedBundle F z := by
  obtain ⟨e, he⟩ := AssociatedSanity.exists_homeomorph_prod_of_smul_eq P hF
  refine ⟨e, he, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep z
  exact congrArg Prod.fst (he a.1 a.2)

/-- For the fibre with one point, the associated bundle is a homeomorphism of `P ×_G F` onto
the base. -/
theorem exists_homeomorph_punit (P : PrincipalBundle.{u} G B) :
    ∃ e : P.BorelConstruction PUnit ≃ₜ B, ∀ z, e z = P.associatedBundle PUnit z :=
  AssociatedSanity.exists_homeomorph_punit P

/-- For the group acting on itself by left translations, `P ×_G G` is the total space of `P`:
the class of `(x, g)` corresponds to `x · g`, and the associated bundle to the projection of
`P`. -/
theorem exists_homeomorph_self (P : PrincipalBundle.{u} G B) :
    ∃ e : P.BorelConstruction G ≃ₜ P.E,
      (∀ x g, e (BorelConstruction.mk P (x, g)) = op g • x) ∧
        ∀ z, P.proj (e z) = P.associatedBundle G z := by
  have hr : ∀ a b : P.E × G, (∃ g : G, b = (op g • a.1, g⁻¹ • a.2)) →
      op a.2 • a.1 = op b.2 • b.1 := by
    rintro ⟨x, k⟩ _ ⟨g, rfl⟩
    change op k • x = op (g⁻¹ * k) • op g • x
    rw [smul_smul, ← op_mul, mul_inv_cancel_left]
  refine ⟨{ toFun := Quot.lift (fun a => op a.2 • a.1) hr
            invFun := fun x => BorelConstruction.mk P (x, 1)
            left_inv := by
              rintro ⟨x, k⟩
              exact (mk_smul_eq P x k 1).trans (by rw [smul_eq_mul, mul_one]; rfl)
            right_inv := fun x => by
              change op (1 : G) • x = x
              simp
            continuous_toFun := (isQuotientMap_mk P).continuous_iff.mpr
              ((continuous_op.comp continuous_snd).smul continuous_fst)
            continuous_invFun := (isQuotientMap_mk P).continuous.comp
              (continuous_id.prodMk continuous_const) },
    fun _ _ => rfl, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep z
  exact P.proj_smul _ _

/-- The Borel construction is the space `PrincipalBundle.Associated`, with the same classes,
and the associated bundle is the projection `PrincipalBundle.Associated.proj`. -/
theorem exists_homeomorph_associated (P : PrincipalBundle.{u} G B) :
    ∃ e : P.BorelConstruction F ≃ₜ P.Associated F,
      (∀ a, e (BorelConstruction.mk P a) = Associated.mk P a) ∧
        ∀ z, Associated.proj (e z) = P.associatedBundle F z :=
  ⟨Homeomorph.refl (P.Associated F), fun _ => rfl, fun _ => rfl⟩

variable [ContinuousSMul G F]

/-- A chart `e` of `P` gives a chart of the associated bundle with fibre `F` over the same open
set of the base, which sends the class of `(x, f)` to the image of `x` in the base together
with `g • f`, where `g` is the coordinate of `x` in `e`. -/
theorem exists_trivialization_apply_mk {P : PrincipalBundle.{u} G B}
    (e : Trivialization G P.proj)
    (he : ∀ x ∈ e.source, ∀ g : G, (e (op g • x)).2 = (e x).2 * g) :
    ∃ t : Trivialization F (P.associatedBundle F),
      t.baseSet = e.baseSet ∧ ∀ x f, P.proj x ∈ e.baseSet →
        t (BorelConstruction.mk P (x, f)) = (P.proj x, (e x).2 • f) :=
  ⟨Associated.trivialization e he, rfl,
    fun x f hx => AssociatedSanity.trivialization_apply_mk e he x f hx⟩

/-- The associated bundle is locally trivial with fibre `F`: it is a fibre bundle over `B` with
fibre `F`. -/
theorem exists_trivialization (P : PrincipalBundle.{u} G B) (b : B) :
    ∃ t : Trivialization F (P.associatedBundle F), b ∈ t.baseSet :=
  AssociatedSanity.exists_trivialization P b

/-- The associated bundle has the transition functions of `P`: two charts `e` and `e'` of `P`
give charts `t` and `t'` of the associated bundle over the same open sets, and over a point
`P.proj x` of both, `t'` after the inverse of `t` acts on the fibre `F` by the group element
that carries the coordinate of `x` in `e` to its coordinate in `e'`. -/
theorem exists_trivialization_coordChange {P : PrincipalBundle.{u} G B}
    (e e' : Trivialization G P.proj)
    (he : ∀ x ∈ e.source, ∀ g : G, (e (op g • x)).2 = (e x).2 * g)
    (he' : ∀ x ∈ e'.source, ∀ g : G, (e' (op g • x)).2 = (e' x).2 * g) :
    ∃ t t' : Trivialization F (P.associatedBundle F),
      t.baseSet = e.baseSet ∧ t'.baseSet = e'.baseSet ∧
        ∀ x f, P.proj x ∈ e.baseSet → P.proj x ∈ e'.baseSet →
          t' (t.toOpenPartialHomeomorph.symm (P.proj x, f)) =
            (P.proj x, ((e' x).2 * ((e x).2)⁻¹) • f) := by
  refine ⟨Associated.trivialization e he, Associated.trivialization e' he', rfl, rfl,
    fun x f hx hx' => ?_⟩
  have h0 : e.toOpenPartialHomeomorph.symm (P.proj x, 1) = op ((e x).2)⁻¹ • x := by
    have h1 : op (e x).2 • e.toOpenPartialHomeomorph.symm (P.proj x, 1) = x := by
      rw [← P.symm_mk_eq_smul he hx, e.mk_proj_snd (e.mem_source.mpr hx)]
      exact e.left_inv (e.mem_source.mpr hx)
    have h3 : op ((e x).2)⁻¹ • op (e x).2 • e.toOpenPartialHomeomorph.symm (P.proj x, 1) =
        e.toOpenPartialHomeomorph.symm (P.proj x, 1) := by
      rw [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
    exact h3.symm.trans (congrArg (fun y => op ((e x).2)⁻¹ • y) h1)
  have h2 : P.proj (op ((e x).2)⁻¹ • x) ∈ e'.baseSet := by rwa [P.proj_smul]
  refine (congrArg (Associated.trivialization e' he')
    ((AssociatedSanity.trivialization_symm_apply e he (P.proj x) f).trans
      (congrArg (fun y => Associated.mk P (y, f)) h0))).trans ?_
  rw [AssociatedSanity.trivialization_apply_mk e' he' _ f h2, P.proj_smul,
    he' x (e'.mem_source.mpr hx')]

/-- For the trivial bundle `B × G`, the space `(B × G) ×_G F` is the product `B × F`, the
class of `((b, g), f)` corresponding to `(b, g • f)`. -/
theorem exists_homeomorph_trivial (B G : Type u) [TopologicalSpace B] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (F : Type*) [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] :
    ∃ h : (PrincipalBundle.trivial B G).BorelConstruction F ≃ₜ B × F,
      ∀ (b : B) (g : G) (f : F), h (BorelConstruction.mk _ ((b, g), f)) = (b, g • f) :=
  AssociatedSanity.exists_homeomorph_trivial B G F

end General

section Moebius

attribute [local instance] signAction continuousSMul_signAction

/-- In the Möbius band `ℝ ×_ℤ ℝ`, the Borel construction of the real line over the circle for
the sign action on the fibre `ℝ`, the pairs `(t + 1, x)` and `(t, -x)` have one class: the two
ends of the strip `[0, 1] × ℝ` are glued by the flip of the fibre. -/
theorem moebius_mk_add_one (t x : ℝ) :
    BorelConstruction.mk realLine ((t + 1 : ℝ), x) = BorelConstruction.mk realLine ((t : ℝ), -x) :=
  AssociatedSanity.moebius_mk_add_one t x

/-- Two pairs have one class in the Möbius band exactly when an integer translation of the
first entry, with its sign on the second, carries one to the other. -/
theorem moebius_mk_eq_mk_iff (t x t' x' : ℝ) :
    BorelConstruction.mk realLine ((t : ℝ), x) = BorelConstruction.mk realLine ((t' : ℝ), x') ↔
      ∃ n : ℤ, t' = t + n ∧ x' = (-1 : ℝ) ^ n * x :=
  AssociatedSanity.moebius_mk_eq_mk_iff t x t' x'

/-- In the Möbius band the classes of `(0, 1)` and `(0, -1)` differ. -/
theorem moebius_mk_zero_one_ne :
    BorelConstruction.mk realLine ((0 : ℝ), (1 : ℝ)) ≠
      BorelConstruction.mk realLine ((0 : ℝ), (-1 : ℝ)) := by
  intro h
  obtain ⟨n, h1, h2⟩ := (moebius_mk_eq_mk_iff 0 1 0 (-1)).mp h
  have hn : n = 0 := by
    have : (n : ℝ) = 0 := by linarith
    exact_mod_cast this
  rw [hn] at h2
  norm_num at h2

/-- The Möbius band is not the trivial line bundle over the circle: no homeomorphism onto the
product of the circle with the line carries the zero section onto the zero section, because
the complement of the zero section of the Möbius band is connected. -/
theorem moebius_not_exists_homeomorph_prod :
    ¬ ∃ h : realLine.BorelConstruction ℝ ≃ₜ UnitAddCircle × ℝ,
      ∀ z, (h z).2 = 0 ↔ ∃ t : ℝ, z = BorelConstruction.mk realLine ((t : ℝ), (0 : ℝ)) :=
  AssociatedSanity.moebius_not_exists_homeomorph_prod

/-- The Möbius band is locally trivial over the circle with fibre the real line. -/
theorem moebius_exists_trivialization (b : UnitAddCircle) :
    ∃ t : Trivialization ℝ (realLine.associatedBundle ℝ), b ∈ t.baseSet :=
  exists_trivialization realLine b

end Moebius

end PrincipalBundle.BorelConstructionSanity
