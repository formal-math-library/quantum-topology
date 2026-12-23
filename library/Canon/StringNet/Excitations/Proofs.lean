/-
Excitations of the Levin–Wen model and the extended Turaev–Viro space: the proof.
-/
import Canon.Lemmas.StringNet.ExtendedGroundStates
import Canon.Lemmas.TensorCat.TubeCenterEquivalence
import Canon.StringNet.Excitations.Statements

/-!
# Excitations of the Levin–Wen model and the extended Turaev–Viro space: proof

The proof of
`StringNet.nonempty_karoubi_mat_tubeCat_equivalence_and_extendedClosedSpace_linearEquiv`
follows Kirillov. The first part is `TensorCat.TubeCat.exists_karoubi_mat_equivalence`: the
functor from the nets on the annulus to the Drinfeld centre given by the induction is full and
faithful, and every object of the centre is a retract of an induced object. The second part is
`StringNet.nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace`, put together, as
on a closed surface, from the bijectivity of the map `π` from the state space of the extended
surface to the string-net space of the surface without the vertices
(`StringNet.bijective_extendedWeightedDualGraphMap`), the algebra of the operators `B_p`
(`StringNet.isIdempotentElem_extendedPlaquette`, `StringNet.commute_extendedPlaquette`,
`StringNet.bijective_mkQ_extendedCrossRelations_comp_subtype`) and the identification of the
cylinder operator with the product of the operators `B_p`
(`StringNet.extendedWeightedDualGraphMap_comp_cylinderOperator_eq_noncommProd`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

/-- **Excitations of the Levin–Wen model and the extended Turaev–Viro space** (Kirillov,
Theorems 6.4 and 7.3).

Route: Kirillov's proofs of Theorem 6.4 (Section 6, with Section 8) and of Theorem 7.3 (Section 7,
steps (1)–(3)). Theorem 6.4 is `TensorCat.TubeCat.exists_karoubi_mat_equivalence`. The functor `J`
of the source is `TensorCat.CutNetCat.toCenter`: on objects it is the induction `I` of Theorem 8.2
(`TensorCat.DrinfeldCenter.induction`) of the product of the colours, and a net on the annulus goes
to the morphism that corresponds, under the adjunction (8.2) of Theorem 8.2
(`CenterInduction.inductionHomLinearEquiv`, here `TensorCat.Tube.centerHomEquiv`), to the morphism
into the object under `I(W)` in which the strands across the radius are bent around the annulus
(`CenterInduction.tubeUnit`, `TensorCat.Tube.toUnit`); this does not depend on the net in its class
(`CenterInduction.tubeUnit_slide`) and respects identities and stacking
(`TensorCat.Tube.toCenter_id`, `TensorCat.Tube.toCenter_comp`, from `CenterInduction.tubeUnit_unit`
and `CenterInduction.tubeUnit_comp_adjHom`). Lemma 8.4 enters as the bijection `f₃` between the nets
and the morphisms into the object under `I(W)` (`TensorCat.Tube.toUnit_bijective`), which with the
adjunction makes `J` full and faithful (`TensorCat.Tube.toCenter_bijective`); the remark after Lemma
8.3, that every object of the centre is a direct summand of an induced object, is
`TensorCat.CutNetCat.exists_retract_toCenter`.

Theorem 7.3 is `StringNet.nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace`: step
(2), Lemma 5.3 with the vertex of a disc coloured as in Figure 22 (`StringNet.discAdjunct`), is
`StringNet.bijective_extendedWeightedDualGraphMap`; step (1) is
`StringNet.isIdempotentElem_extendedPlaquette`, `StringNet.commute_extendedPlaquette`,
`StringNet.range_noncommProd_extendedPlaquette` and
`StringNet.bijective_mkQ_extendedCrossRelations_comp_subtype`; step (3), Lemma 5.4, is
`StringNet.extendedWeightedDualGraphMap_comp_cylinderOperator_eq_noncommProd`, from
`StringNet.comp_cylinderOperator_eq_finsum_smul_extendedLoops_comp` and
`StringNet.noncommProd_extendedPlaquette`, and gives `StringNet.map_extendedTuraevViroSpace`.

Departures:
* the circle category is the category of the nets cut along the radius at the base point
  (`TensorCat.TubeCat`) and the completion is Mathlib's `Idempotents.Karoubi (Mat_ _)`, to which `J`
  extends by `TensorCat.matExtension` and
  `CategoryTheory.Idempotents.functorExtension_obj_isEquivalence`;
* the first step of the source's construction of `J`, which replaces the strands across the radius
  by one strand coloured by simple objects, is `TensorCat.CutNets.simplesEquiv`, used in
  `TensorCat.Tube.toUnit_injective`;
* `J` is defined on morphisms through the adjunction and not by the sum of Figure 15;
* the inverse functor `K`, the projector of Figure 16 and Lemma 8.3 are not constructed: the
  extension of `J` is an equivalence because `J` is full and faithful and every object of the centre
  is a retract of a value of `J`, the retract being the counit of the adjunction, which splits
  because every morphism of the centre is von Neumann regular
  (`TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_isFusion_of_charZero`, by Müger's averaging);
* of Theorem 8.1 only finite direct sums and split idempotents of the centre are used
  (`CenterBiproduct.hasFiniteBiproducts`, `CenterRetract.isIdempotentComplete`), and the bijection
  of the classes of simple objects is that of any equivalence
  (`TensorCat.SimpleClass.equivOfEquivalence`, `TensorCat.SimpleClass.nonempty_out_map_iso`);
* the string-net space with boundary values is the space (7.4) of the extended surface, for graphs
  dual to the decomposition (`StringNet.extendedClosedSpace`), so Theorem 7.2 is not used, and the
  space of the source's step (1) without the relation of Figure 18 is `StringNet.extendedSpace`;
* the details of step (1), which the source leaves to the reader, are carried out as for Theorem
  3.9: the loops around a vertex compose and decompose into loops coloured by simple objects
  (`StringNet.extendedLoops_comp`, `StringNet.extendedLoops_loopAt_decomposition`), a vector and its
  image under `B_p` have the same class
  (`StringNet.sub_extendedPlaquette_apply_mem_extendedCrossRelations`), and `B_p` kills the
  relations at `p`, also at a marked point, where the loop crosses the strand from the marked point
  by the half-braiding (`StringNet.extendedPlaquette_apply_extendedCrossRelation`, from
  `StringNet.extendedPlaquette_extendedLoopCoupon`);
* in step (3) the mate of a vertex colour carries the tube over a disc, which has the inverse
  half-braiding of the dual colour, to the loop that crosses the strand from the marked point
  (`StringNet.discAdjunct_discCornerVertex`), and the sum over the labels of the top edges is the
  completeness relation `StringNet.sum_prod_smul_discGraphClass_discProject`;
* the cell decomposition is fixed, so Lemma 5.2, with the moves between two decompositions, is not
  used;
* the square roots need not agree on dual objects, and the isomorphism does not use that the marked
  points are distinct. -/
theorem nonempty_karoubi_mat_tubeCat_equivalence_and_extendedClosedSpace_linearEquiv_proved
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSphericalFusion k C]
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : {o : D → Bool // ∀ x, o (M.flip x) = !o x})
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (DrinfeldCenter C))
    (_hY : ∀ f g, (Y f).isSome → (Y g).isSome → M.vert (base.1 f) = M.vert (base.1 g) → f = g) :
    (∃ e : Idempotents.Karoubi (Mat_ (TubeCat k C)) ≌ DrinfeldCenter C,
      ∃ b : SimpleClass (Idempotents.Karoubi (Mat_ (TubeCat k C))) ≃
          SimpleClass (DrinfeldCenter C),
        ∀ a, Nonempty (e.functor.obj a.out ≅ (b a).out)) ∧
    Nonempty (extendedClosedSpace k C M o base Y ≃ₗ[k]
      extendedTuraevViroSpace k M o base (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C))
        r) :=
  ⟨TubeCat.exists_karoubi_mat_equivalence k C,
    nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace k M o base Y r⟩

end StringNet
