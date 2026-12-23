import Canon.Topology.FiberBundle.Associated
import Canon.Topology.VectorBundle.Structure

universe u

namespace PrincipalBundle

open MulOpposite

variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] {B : Type*}
  [TopologicalSpace B]

namespace Reduction

/-- Davis–Kirk's map `r : Q ×_H G → E` and the map `Q → E` used in `Reduction` determine each
other. For `ρ : H → G`, a principal `H`-bundle `Q` and a principal `G`-bundle `P` over `B`,
restriction along `q ↦ [q, 1]` is a bijection from the continuous maps `r : Q ×_H G → P` over
`B` with `r([q, g]·g') = r([q, g])·g'` onto the continuous maps `t : Q → P` over `B` with
`t(q·h) = t(q)·ρ(h)` (the fields of `Reduction`), and its inverse is `t ↦ ([q, g] ↦ t(q)·g)`.
Here `Q ×_H G` is the quotient of `Q × G` by `(q, g) ∼ (q·h⁻¹, ρ(h) g)`. The same bijection
over `PrincipalBundle.extendGroupBundle ρ Q` is `exists_extendGroupBundleMap_equiv_equivariantMap`
below. Davis–Kirk state the definition in terms of such an equivariant map `r` over `B`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, Definition 4.9.
See more: Freed, Bordism: old and new, (9.9); Freed, Differential geometry, Definition 13.47; Michor,
Topics in Differential Geometry. -/
theorem exists_borelMap_equiv_equivariantMap (ρ : H →ₜ* G) (P : PrincipalBundle.{u} G B)
    (Q : PrincipalBundle.{u} H B) :
    ∃ e : {r : Quot (fun x y : Q.E × G => ∃ h : H, y = (op h⁻¹ • x.1, ρ h * x.2)) → P.E //
        Continuous r ∧ (∀ q g, P.proj (r (Quot.mk _ (q, g))) = Q.proj q) ∧
        ∀ q g g', r (Quot.mk _ (q, g * g')) = op g' • r (Quot.mk _ (q, g))} ≃
      {t : Q.E → P.E // Continuous t ∧ (∀ q, P.proj (t q) = Q.proj q) ∧
        ∀ q h, t (op h • q) = op (ρ h) • t q},
      (∀ r q, (e r).1 q = r.1 (Quot.mk _ (q, 1))) ∧
        ∀ t q g, (e.symm t).1 (Quot.mk _ (q, g)) = op g • t.1 q := by
  let R : Q.E × G → Q.E × G → Prop := fun x y => ∃ h : H, y = (op h⁻¹ • x.1, ρ h * x.2)
  have hmk : ∀ (q : Q.E) (h : H), Quot.mk R (op h • q, 1) = Quot.mk R (q, ρ h) :=
    fun q h => (Quot.sound ⟨h⁻¹, by simp⟩).symm
  have hresp : ∀ t : Q.E → P.E, (∀ q h, t (op h • q) = op (ρ h) • t q) →
      ∀ x y, R x y → op x.2 • t x.1 = op y.2 • t y.1 := by
    rintro t ht x _ ⟨h, rfl⟩
    change op x.2 • t x.1 = op (ρ h * x.2) • t (op h⁻¹ • x.1)
    rw [ht, smul_smul, ← op_mul, map_inv, inv_mul_cancel_left]
  refine ⟨{ toFun := fun r => ⟨fun q => r.1 (Quot.mk R (q, 1)), ?_, ?_, ?_⟩
            invFun := fun t => ⟨Quot.lift (fun x => op x.2 • t.1 x.1) (hresp t.1 t.2.2.2), ?_, ?_,
              ?_⟩
            left_inv := ?_
            right_inv := ?_ }, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · exact r.2.1.comp (continuous_quot_mk.comp (continuous_id.prodMk continuous_const))
  · exact fun q => r.2.2.1 q 1
  · intro q h
    change r.1 (Quot.mk R (op h • q, 1)) = op (ρ h) • r.1 (Quot.mk R (q, 1))
    rw [hmk, ← r.2.2.2 q 1 (ρ h), one_mul]
  · exact continuous_quot_lift _
      ((continuous_op.comp continuous_snd).smul (t.2.1.comp continuous_fst))
  · intro q g
    change P.proj (op g • t.1 q) = Q.proj q
    rw [P.proj_smul, t.2.2.1]
  · intro q g g'
    change op (g * g') • t.1 q = op g' • op g • t.1 q
    rw [op_mul, mul_smul]
  · rintro ⟨r, hr⟩
    refine Subtype.ext (funext fun z => Quot.inductionOn z fun x => ?_)
    change op x.2 • r (Quot.mk R (x.1, 1)) = r (Quot.mk R x)
    rw [← hr.2.2 x.1 1 x.2, one_mul]
  · rintro ⟨t, ht⟩
    refine Subtype.ext (funext fun q => ?_)
    change op (1 : G) • t q = t q
    rw [op_one, one_smul]

/-- Davis–Kirk's notion of reduction agrees with `Reduction`: the structure group of `P` can be
reduced along `ρ` in Davis–Kirk's sense (a principal `H`-bundle `Q → B`, in the universe of
`P`, with a continuous `G`-equivariant map `r : Q ×_H G → P` over `B`) exactly when
`P.Reduction ρ` is nonempty. Here `Q ×_H G` is the quotient of `Q × G` by
`(q, g) ∼ (q·h⁻¹, ρ(h) g)`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, Definition 4.9.
See more: Freed, Bordism: old and new, (9.9); Freed, Differential geometry, Definition 13.47; Michor,
Topics in Differential Geometry. -/
theorem nonempty_iff_exists_borelMap (ρ : H →ₜ* G) (P : PrincipalBundle.{u} G B) :
    Nonempty (P.Reduction ρ) ↔ ∃ Q : PrincipalBundle.{u} H B,
      ∃ r : Quot (fun x y : Q.E × G => ∃ h : H, y = (op h⁻¹ • x.1, ρ h * x.2)) → P.E,
        Continuous r ∧ (∀ q g, P.proj (r (Quot.mk _ (q, g))) = Q.proj q) ∧
        ∀ q g g', r (Quot.mk _ (q, g * g')) = op g' • r (Quot.mk _ (q, g)) := by
  constructor
  · rintro ⟨R⟩
    obtain ⟨e, -, -⟩ := exists_borelMap_equiv_equivariantMap ρ P R.Q
    exact ⟨R.Q, (e.symm ⟨R.toFun, R.continuous_toFun, R.proj_toFun, R.toFun_smul⟩).1,
      (e.symm _).2⟩
  · rintro ⟨Q, r, hr⟩
    obtain ⟨e, -, -⟩ := exists_borelMap_equiv_equivariantMap ρ P Q
    exact ⟨⟨Q, (e ⟨r, hr⟩).1, (e ⟨r, hr⟩).2.1, (e ⟨r, hr⟩).2.2.1, (e ⟨r, hr⟩).2.2.2⟩⟩

/-- The usual map `r : Q ×_H G → E` and the declaration's map `Q → E` determine each other,
with `Q ×_H G` the library's principal `G`-bundle `PrincipalBundle.extendGroupBundle ρ Q`, its own
topology, right action `[q, g]·g' = [q, g g']` and projection `[q, g] ↦ π(q)`. For `ρ : H → G`, a
principal `H`-bundle `Q` and a principal `G`-bundle `P` over `B`, restriction along `q ↦ [q, 1]`
is a bijection from the continuous `G`-equivariant maps `r : extendGroupBundle ρ Q → P` over `B`
onto the continuous maps `t : Q → P` over `B` with `t(q·h) = t(q)·ρ(h)` (the fields of
`Reduction`), and its inverse is `t ↦ ([q, g] ↦ t(q)·g)`. The topological group `G` is what
`extendGroupBundle` asks for; `exists_borelMap_equiv_equivariantMap` states the same bijection
over the quotient written out, without it. The usual definition is stated in terms of the map
`r` on `Q ×_H G`; this theorem relates that form to the library's form.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, Definition 4.9.
See more: Freed, Bordism: old and new, (9.9); Freed, Differential geometry, Definition 13.47; Michor,
Topics in Differential Geometry. -/
theorem exists_extendGroupBundleMap_equiv_equivariantMap [IsTopologicalGroup G] (ρ : H →ₜ* G)
    (P : PrincipalBundle.{u} G B) (Q : PrincipalBundle.{u} H B) :
    ∃ e : {r : (extendGroupBundle ρ Q).E → P.E // Continuous r ∧
        (∀ z, P.proj (r z) = (extendGroupBundle ρ Q).proj z) ∧
        ∀ (g : G) z, r (op g • z) = op g • r z} ≃
      {t : Q.E → P.E // Continuous t ∧ (∀ q, P.proj (t q) = Q.proj q) ∧
        ∀ q h, t (op h • q) = op (ρ h) • t q},
      (∀ r q, (e r).1 q = r.1 (extendGroup.mk ρ (q, 1))) ∧
        ∀ t q g, (e.symm t).1 (extendGroup.mk ρ (q, g)) = op g • t.1 q := by
  obtain ⟨e₀, h₁, h₂⟩ := exists_borelMap_equiv_equivariantMap ρ P Q
  refine ⟨(Equiv.subtypeEquivRight fun r => ?_).trans e₀, fun r q => h₁ _ q,
    fun t q g => h₂ t q g⟩
  refine and_congr Iff.rfl (and_congr ⟨fun h q g => h _, fun h z => ?_⟩
    ⟨fun h q g g' => h g' (extendGroup.mk ρ (q, g)), fun h g z => ?_⟩)
  · induction z using Quot.ind with
    | mk x => exact h x.1 x.2
  · induction z using Quot.ind with
    | mk x => exact h x.1 x.2 g

end Reduction

end PrincipalBundle
