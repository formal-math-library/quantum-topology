import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.Sanity

open Bundle MulOpposite CategoryTheory
open scoped commutatorElement
noncomputable section
namespace GLocalSystem.Sanity
variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type} [TopologicalSpace X]

/-- For any `p ∈ L`, the map `g P ↦ [p g]` is a bijection from `G ⧸ P` onto the fibre of
`GLocalSystem.quotientBundle L P` over the base point of `p` (a bijection of sets; no topology
is stated). Informally (not formalised): at the source's `P = B` (a Borel subgroup) and
`P = U := [B, B]` this is the fibre shape of the source's `L_B := L ×_G 𝓑` and `L_A := L/U`,
with `𝓑 = G/B` the flag variety (equation (1.1), p. 7).
No Borel subgroup is fixed: `P` is any subgroup; `G` and `X` are in `Type`.
See more: fock-goncharov-moduli-local-systems, equation (1.1), §2.
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem quotientBundle_fibre_equiv (L : GLocalSystem G X) (P : Subgroup G) (p : L.E) :
    ∃ e : G ⧸ P ≃ {z : L.quotientBundle P // quotientBundle.proj L P z = L.proj p},
      ∀ g : G, (e (QuotientGroup.mk g)).1 = Quotient.mk _ (op g • p) := by
  obtain ⟨t, ht, hequiv⟩ := L.exists_trivialization (L.proj p)
  have hp : p ∈ t.source := t.mem_source.2 ht
  have hsrc : ∀ x : G, op x • p ∈ t.source := fun x =>
    t.mem_source.2 (by rw [L.proj_smul]; exact ht)
  have hfree : ∀ x y : G, op x • p = op y • p → x = y := fun x y h =>
    mul_left_cancel ((hequiv p hp x).symm.trans ((congrArg (fun q => (t q).2) h).trans
      (hequiv p hp y)))
  have htrans : ∀ q : L.E, L.proj q = L.proj p → ∃ g : G, op g • p = q := by
    intro q hq
    have hq' : q ∈ t.source := t.mem_source.2 (hq ▸ ht)
    refine ⟨(t p).2⁻¹ * (t q).2, t.toOpenPartialHomeomorph.injOn (hsrc _) hq' ?_⟩
    refine Prod.ext ?_ ?_
    · change (t _).1 = (t q).1
      rw [t.coe_fst (hsrc _), t.coe_fst hq', L.proj_smul, hq]
    · change (t _).2 = (t q).2
      rw [hequiv p hp, mul_inv_cancel_left]
  have hmk : ∀ a b : G, op a • p = (op (b⁻¹ * a) * op b) • p := fun a b => by
    rw [← op_mul, mul_inv_cancel_left]
  let f : G → {z : L.quotientBundle P // quotientBundle.proj L P z = L.proj p} := fun g =>
    ⟨Quotient.mk _ (op g • p), L.proj_smul _ _⟩
  have hf : ∀ a b : G, QuotientGroup.leftRel P a b → f a = f b := by
    intro a b h
    rw [QuotientGroup.leftRel_apply] at h
    refine Subtype.ext (Quotient.sound ⟨⟨op (b⁻¹ * a), ?_⟩, ?_⟩)
    · simpa using P.inv_mem h
    · show (op (b⁻¹ * a) : Gᵐᵒᵖ) • op b • p = op a • p
      rw [← mul_smul]
      exact (hmk a b).symm
  let F : G ⧸ P → {z : L.quotientBundle P // quotientBundle.proj L P z = L.proj p} :=
    Quotient.lift (s := QuotientGroup.leftRel P) f hf
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      induction a using QuotientGroup.induction_on with | H a => ?_
      induction b using QuotientGroup.induction_on with | H b => ?_
      obtain ⟨m, hm⟩ := Quotient.exact (congrArg Subtype.val h)
      have hm' : op (b * (m : Gᵐᵒᵖ).unop) • p = op a • p := by
        rw [op_mul, op_unop, mul_smul]; exact hm
      have hab := hfree _ _ hm'
      rw [QuotientGroup.eq, ← hab, mul_inv_rev, inv_mul_cancel_right]
      exact P.inv_mem (Subgroup.mem_op.1 m.2)
    · rintro ⟨z, hz⟩
      induction z using Quotient.inductionOn with | h q => ?_
      obtain ⟨g, hg⟩ := htrans q hz
      exact ⟨QuotientGroup.mk g, Subtype.ext (congrArg (Quotient.mk _) hg)⟩
  exact ⟨Equiv.ofBijective F hF, fun _ => rfl⟩

end GLocalSystem.Sanity
end
