import Canon.Topology.Category.CompactlyGenerated.WeakHausdorff

universe u w

open CategoryTheory Topology TopologicalSpace

namespace CompactlyGenerated

/-- For a Hausdorff k-space `X`, the quotient map `X → wX` is an isomorphism in `kTop`: the
relation `E_min` is equality because the diagonal is closed in `X × X`, hence in `k(X × X)`.
Catalogue: ht-con-weak-hausdorffification. -/
theorem isIso_toWeakHausdorffification_app_of_t2 (X : CompactlyGenerated.{u, w}) [T2Space X] :
    IsIso (toWeakHausdorffification.{u, w}.app X) := by
  have hle : ∀ x y : X, weakHausdorffSetoid X x y → x = y := fun x y h =>
    Setoid.sInf_iff.1 h ⊥ (by
      show IsClosed[compactlyGenerated.{u} (X × X)] (Set.diagonal X)
      rw [compactlyGenerated, isClosed_coinduced, isClosed_sigma_iff]
      intro i
      exact isClosed_diagonal.preimage i.2.continuous)
  let inv : weakHausdorffification.{u, w}.obj X ⟶ X :=
    ConcreteCategory.ofHom (C := CompactlyGenerated.{u, w})
      ⟨Quotient.lift id hle, continuous_id.quotient_lift hle⟩
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · ext x
    rfl
  · ext x
    induction x using Quotient.inductionOn'
    rfl

/-- The weak Hausdorffification of the Sierpiński space `Prop` (open sets `∅`, `{True}`, `Prop`)
is a single point: `True` specialises to `False`, so every equivalence relation closed in
`Prop × Prop` (which is its own k-ification) relates them.
Catalogue: ht-con-weak-hausdorffification. -/
theorem subsingleton_weakHausdorffification_sierpinski :
    Subsingleton (weakHausdorffification.{u, 0}.obj (CompactlyGenerated.of.{u} Prop)) := by
  have hTF : weakHausdorffSetoid (CompactlyGenerated.of.{u} Prop) True False := by
    refine Setoid.sInf_iff.2 fun r hr => ?_
    have hr' : IsClosed {p : Prop × Prop | r p.1 p.2} := by
      rw [eq_compactlyGenerated.{u} (X := Prop × Prop)]
      exact hr
    have hsp : (True : Prop) ⤳ False := by
      rw [specializes_iff_nhds, nhds_false]
      exact le_top
    exact ((specializes_refl True).prod hsp).mem_closed hr' (r.refl' True)
  have hall : ∀ p : Prop, weakHausdorffSetoid (CompactlyGenerated.of.{u} Prop) p True := by
    intro p
    by_cases hp : p
    · rw [eq_true hp]
    · rw [eq_false hp]
      exact Setoid.symm' _ hTF
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn' with | h x => ?_
  induction b using Quotient.inductionOn' with | h y => ?_
  exact Quotient.sound' (Setoid.trans' _ (hall x) (Setoid.symm' _ (hall y)))

end CompactlyGenerated
