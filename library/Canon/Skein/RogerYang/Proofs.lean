/-
The skein algebra of arcs and links is well defined: proof of the statement.
-/
import Canon.Skein.RogerYang.Statements
import Canon.Lemmas.Skein.RogerYang.Stack.Relators

/-!
# The product of the skein algebra of arcs and links

## Main results

* `Skein.RogerYang.existsUnique_stacking_product_proved`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.RogerYang

attribute [local instance] LinkClass.monoid

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **The skein algebra of arcs and links is well defined.**

Route: as in Roger–Yang's theorem on the skein algebra, stacking descends to isotopy classes
(`Skein.RogerYang.Link.stack_isotopicB_left`, `Skein.RogerYang.Link.stack_isotopicB_right`) and to
the quotient (`Skein.RogerYang.mapDomain_mul_left_mem_span`,
`Skein.RogerYang.mapDomain_mul_right_mem_span`). The source checks the Reidemeister moves, with a
reference to Przytycki for the moves II and III and for associativity away from the punctures.
Departures: links are smooth families of bands, so isotopy invariance needs no Reidemeister moves,
and neither it nor the relation for a loop around a puncture, which holds in a slab of heights,
needs a computation there; associativity, at the punctures too, is an isotopy of height layers
(`Skein.RogerYang.Link.stack_assoc_isotopicB`); freeness is not part of this statement. -/
theorem existsUnique_stacking_product_proved (o : Manifold.Orientation (𝓡 2) Sbar) {V : Set Sbar}
    (_hV : V.Finite) (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ) :
    ∃! mul : SkeinModule o R s u →ₗ[R] SkeinModule o R s u →ₗ[R] SkeinModule o R s u,
      (∀ α β : Link V,
        mul (SkeinModule.mk o R s u α) (SkeinModule.mk o R s u β) =
          SkeinModule.mk o R s u (α.stack β)) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x, mul (SkeinModule.mk o R s u (Link.empty V)) x = x ∧
        mul x (SkeinModule.mk o R s u (Link.empty V)) = x) ∧
      ∀ v : V,
        let e : Rˣ → SkeinModule o R s u := fun a => (a : R) • SkeinModule.mk o R s u (Link.empty V)
        (∀ x, mul (e (u v)) x = mul x (e (u v)) ∧ mul (e (u v)) x = (u v : R) • x) ∧
          mul (e (u v)) (e (u v)⁻¹) = SkeinModule.mk o R s u (Link.empty V) := by
  have hl := mapDomain_mul_left_mem_span o R s u
  have hr := mapDomain_mul_right_mem_span o R s u
  let N := Submodule.span R (relators o R s u)
  let M : SkeinModule o R s u →ₗ[R] SkeinModule o R s u →ₗ[R] SkeinModule o R s u :=
    RelatorAlgebra.mul N hl hr
  have hmk : ∀ α β : Link V, M (SkeinModule.mk o R s u α) (SkeinModule.mk o R s u β) =
      SkeinModule.mk o R s u (α.stack β) := fun α β =>
    (RelatorAlgebra.mul_mk_single N hl hr _ _ 1 1).trans (by rw [one_mul]; rfl)
  have hone : ∀ x, M (SkeinModule.mk o R s u (Link.empty V)) x = x ∧
      M x (SkeinModule.mk o R s u (Link.empty V)) = x := fun x =>
    ⟨RelatorAlgebra.mk_one_mul N hl hr x, RelatorAlgebra.mul_mk_one N hl hr x⟩
  refine ⟨M, ⟨hmk, RelatorAlgebra.mul_mul_eq N hl hr, hone, fun v => ?_⟩, fun M' hM' => ?_⟩
  · intro e
    have he : ∀ a x, M (e a) x = (a : R) • x ∧ M x (e a) = (a : R) • x := fun a x =>
      ⟨by rw [map_smul, LinearMap.smul_apply, (hone x).1], by rw [map_smul, (hone x).2]⟩
    refine ⟨fun x => ⟨(he _ x).1.trans (he _ x).2.symm, (he _ x).1⟩, ?_⟩
    rw [(he _ _).1, smul_smul, Units.mul_inv, one_smul]
  · refine LinearMap.ext_on (RelatorAlgebra.span_range_mk_single N) ?_
    rintro _ ⟨a, rfl⟩
    refine LinearMap.ext_on (RelatorAlgebra.span_range_mk_single N) ?_
    rintro _ ⟨b, rfl⟩
    induction a using Quot.ind with | _ A =>
    induction b using Quot.ind with | _ B =>
    exact (hM'.1 A B).trans (hmk A B).symm

end Skein.RogerYang
