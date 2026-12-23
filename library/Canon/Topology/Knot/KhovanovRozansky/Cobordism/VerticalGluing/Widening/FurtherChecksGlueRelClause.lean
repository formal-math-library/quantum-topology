import Canon.Topology.Knot.KhovanovRozansky.Cobordism.VerticalGluing

open OneCobordism

namespace TwoCobordism

open Classical in
/-- `IsVerticalGluing`, with the relation of its second clause named: `f x = f y` exactly when `x`
and `y` are related by the equivalence closure of `GlueRel S T`. The other five clauses are the
definition's own. -/
theorem isVerticalGluing_iff_eqvGen_glueRel {M N : OrientedZeroManifold}
    {c c' c'' : OneCobordism M N} (S : TwoCobordism c c') (T : TwoCobordism c' c'')
    (U : TwoCobordism c c'') :
    S.IsVerticalGluing T U ↔
      ∃ f : S.Comp ⊕ T.Comp → U.Comp, Function.Surjective f ∧
        (∀ x y, f x = f y ↔ Relation.EqvGen (GlueRel S T) x y) ∧
        (∀ j, U.comp (.inl j) = f (.inl (S.comp (.inl j)))) ∧
        (∀ j, U.comp (.inr (.inl j)) = f (.inr (T.comp (.inr (.inl j))))) ∧
        (∀ t, U.comp (.inr (.inr (Quotient.mk _ t))) =
          f (.inl (S.comp (.inr (.inr (Quotient.mk _ t)))))) ∧
        ∀ K, U.euler K = (∑ᶠ x, if f x = K then Sum.elim S.euler T.euler x else 0) -
          Nat.card {t // f (.inl (S.comp (.inr (.inr (Quotient.mk _ t))))) = K} :=
  Iff.rfl

end TwoCobordism
