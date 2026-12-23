/-
The Witten–Reshetikhin–Turaev representation of the skein algebra of a surface: proofs that it
is a homomorphism of algebras onto the endomorphisms.
-/
import Canon.Bridge.Proofs.BHMV.SplittingExistence
import Canon.Bridge.Proofs.BHMV.SplittingFamily
import Canon.Lemmas.WRT.SkeinOperatorFamily
import Canon.WRT.BHMVSpace.Statements

/-!
# The skein algebra and the endomorphisms of the space of a surface: proofs

The statement `WRT.exists_algHom_skeinOperator` is the case of the complex numbers and of the
unit `-exp(iπ/(2k))` of `WRT.HeegaardSplitting.exists_algHom_skeinOperator_family`, which holds
for every finite family of Heegaard splittings along the components of the surface, over every
ring of coefficients and at every unit; that the splittings exist is
`WRT.HeegaardSplitting.exists_components_nonempty`.

The statement `WRT.exists_surjective_algHom_skeinOperator`: for every such family the operators give
all endomorphisms of the tensor product, from the surjectivity of the operators on the state space
of the standard handlebody.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace WRT

-- The further imports offer second instances for the smooth line; keep those of the statements.
attribute [local instance 10000] ContMDiffAdd.toIsManifold chartedSpaceSelf

/-- The algebra morphism from the skein algebra of a closed oriented surface to the endomorphisms
of its Witten–Reshetikhin–Turaev space; proved.

Route: the source gives no proof and refers to Blanchet, Habegger, Masbaum and Vogel, where the
morphism comes from the functoriality of the topological quantum field theory under gluing a
cylinder.  Here the space is the skein quotient of the first handlebody of a Heegaard splitting,
and the argument is the classical skein-theoretic one.  The pairing of the skein modules of the
two handlebodies and the action of the skeins of the thickened surface through the collar are
the unique bilinear maps with their values on framed links
(`WRT.HeegaardSplitting.existsUnique_unionPairing`,
`WRT.HeegaardSplitting.existsUnique_collarAction`): they exist by functoriality of skein modules
under embeddings, once the link of the handlebody is pushed off the collar.  The action maps the
kernel of the pairing into itself, because a link of the collar can be moved across the Heegaard
surface into the second handlebody, which gives every operator an adjoint
(`WRT.IsSplittingCollar.isCollarAction_adjoint`,
`WRT.BHMVSpace.kernel_le_comap_collarAction`); so the operators of the definition are the maps
induced on the quotient (`WRT.HeegaardSplitting.skeinOperator_mk`).  The action is unital and
compatible with stacking (`WRT.HeegaardSplitting.collarAction_one`,
`WRT.HeegaardSplitting.collarAction_mul`, from `WRT.IsSplittingCollar.isCollarAction_empty` and
`WRT.IsSplittingCollar.isCollarAction_stack`), hence so are the induced operators.  All
isotopies are explicit deformations of bands along the collar direction.  Departures: nothing of
the topological quantum field theory is used, neither the finite dimension of the space nor its
Hermitian form, the value of the root of unity plays no role, and of the Heegaard splitting only
the two-sided collar and the fact that the two closed handlebodies cover the sphere are used
(`WRT.HeegaardSplitting.isSplittingCollar`), not that the two sides are handlebodies: the proof
is `WRT.HeegaardSplitting.exists_algHom_skeinOperator`, valid over every ring of coefficients
and at every unit.  For a surface with several components the space is the tensor product over
the components: a framed link is the union of its parts over the components, each skein relation
lives over one of them (`Skein.IsSkeinTriple.clopenPart_cases`,
`Skein.IsTrivialUnion.clopenPart_cases`) and parts commute with stacking
(`Skein.FramedLink.clopenPart_stack`), so the tensor product of the operators is again a
representation (`WRT.HeegaardSplitting.exists_algHom_skeinOperator_family`).  The splittings exist
(`WRT.HeegaardSplitting.exists_components_nonempty`): the components are open and finitely many,
by the classification of surfaces each is a standard surface of some genus, and that surface is
the middle level of a standard gradient-like flow on the sphere. -/
theorem exists_algHom_skeinOperator_proved
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
    (oF : Manifold.Orientation (𝓡 2) F) (k : ℕ) (_hk : 2 ≤ k) :
    (∃ (m : ℕ) (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ p : F, ∃! i, p ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
      ∀ i, Nonempty (HeegaardSplitting (oU i) (g i))) ∧
    ∀ {m : ℕ} (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ p : F, ∃! i, p ∈ U i) → (∀ i, (oU i).Preserves oF Subtype.val) →
      ∀ s : ∀ i, HeegaardSplitting (oU i) (g i),
      ∃ ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) ℂ
            (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
              (neg_ne_zero.mpr (Complex.exp_ne_zero _))) →ₐ[ℂ]
          Module.End ℂ (⨂[ℂ] i, BHMVSpace (s i) ℂ
            (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
              (neg_ne_zero.mpr (Complex.exp_ne_zero _)))),
        ∀ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
          ∃ Li : ∀ i, Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U i × ℝ),
            (∀ i, (Li i : Set (U i × ℝ)) = {q | ((q.1 : F), q.2) ∈ L}) ∧
            ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) ℂ _ L) =
              PiTensorProduct.map fun i => skeinOperator (s i) ℂ _
                (Skein.SkeinModule.mk (Skein.thickenedOrientation (oU i)) ℂ
                  (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
                    (neg_ne_zero.mpr (Complex.exp_ne_zero _))) (Li i)) := by
  refine ⟨HeegaardSplitting.exists_components_nonempty oF, fun {m} U oU g hU hoU s => ?_⟩
  obtain ⟨ρ, hρ⟩ := HeegaardSplitting.exists_algHom_skeinOperator_family hU hoU s ℂ
    (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
      (neg_ne_zero.mpr (Complex.exp_ne_zero _)))
  exact ⟨ρ, fun L => ⟨fun i => L.clopenPart hU i, fun _ => rfl, hρ L⟩⟩

/-- At a primitive root of unity of order `2p` the skein algebra of a closed oriented surface maps
onto the endomorphisms of its Witten–Reshetikhin–Turaev space; proved.

Route: the source gives no proof and refers to Blanchet, Habegger, Masbaum and Vogel.  The
surjectivity of the operators of the collar on the state space of the standard handlebody is
`Canon.BHMVPlanar.exists_surjective_algHom_isTQFTOperator`: they carry the vector of the empty link
onto every vector, a product of polynomials in the meridians projects onto the line of this vector,
and some operator moves each nonzero vector out of the kernel of the projection.  The state space
has finite dimension by `Canon.BHMVPlanar.finite_bhmvStateSpace`, and the use of the surgery axiom
of the invariant of closed manifolds is
`Canon.mem_pairingRadical_of_embedding`: a skein in the radical of the standard handlebody is in
the radical of every embedded copy.  The first handlebody of a splitting is an oriented copy of
the standard handlebody with the collar as a boundary collar
(`WRT.HeegaardSplitting.exists_sideDiffeomorph`, `WRT.HeegaardSplitting.exists_isBoundaryCollar`),
so its space is an image of the state space, compatibly with the operators
(`WRT.HeegaardSplitting.exists_stateSpace_surjection`,
`WRT.HeegaardSplitting.exists_surjective_algHom_of_homs`,
`WRT.HeegaardSplitting.exists_surjective_algHom_skeinOperator`).  With several components the
endomorphisms of the tensor product are spanned by tensor products
(`PiTensorProduct.span_range_map_eq_top`), which are products of operators of links of one
component (`WRT.HeegaardSplitting.surjective_of_surjective_parts`,
`WRT.HeegaardSplitting.exists_surjective_algHom_family`); the splittings exist
(`WRT.HeegaardSplitting.exists_components_nonempty`).  Departures: the Hermitian form and
the gluing axioms of the field theory are not used for the splitting, only its skein quotient;
links given by curves with vector fields are compared with links of bands by thickening
(`Skein.OtherBridge.exists_hom_of_triple`,
`Skein.OtherBridge.exists_isSkeinTriple_of_isKauffmanTriple`). -/
theorem exists_surjective_algHom_skeinOperator_proved
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
    (oF : Manifold.Orientation (𝓡 2) F) (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    (∃ (m : ℕ) (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ x : F, ∃! i, x ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
      ∀ i, Nonempty (HeegaardSplitting (oU i) (g i))) ∧
    ∀ {m : ℕ} (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ x : F, ∃! i, x ∈ U i) → (∀ i, (oU i).Preserves oF Subtype.val) →
      ∀ s : ∀ i, HeegaardSplitting (oU i) (g i),
      ∃ ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) ℂ A →ₐ[ℂ]
          Module.End ℂ (⨂[ℂ] i, BHMVSpace (s i) ℂ A),
        (∀ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
          ∃ Li : ∀ i, Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U i × ℝ),
            (∀ i, (Li i : Set (U i × ℝ)) = {q | ((q.1 : F), q.2) ∈ L}) ∧
            ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) ℂ A L) =
              PiTensorProduct.map fun i => skeinOperator (s i) ℂ A
                (Skein.SkeinModule.mk (Skein.thickenedOrientation (oU i)) ℂ A (Li i))) ∧
        Function.Surjective ρ ∧
        Nonempty ((Skein.SkeinModule (Skein.thickenedOrientation oF) ℂ A ⧸
            RingHom.ker (ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) ℂ A →+*
              Module.End ℂ (⨂[ℂ] i, BHMVSpace (s i) ℂ A))) ≃ₐ[ℂ]
          Module.End ℂ (⨂[ℂ] i, BHMVSpace (s i) ℂ A)) := by
  refine ⟨HeegaardSplitting.exists_components_nonempty oF, fun {m} U oU g hU hoU s => ?_⟩
  obtain ⟨ρ, hρ, hs⟩ := HeegaardSplitting.exists_surjective_algHom_family hU hoU s hp hA
  exact ⟨ρ, fun L => ⟨fun i => L.clopenPart hU i, fun _ => rfl, hρ L⟩, hs,
    ⟨Ideal.quotientKerAlgEquivOfSurjective hs⟩⟩

end WRT

end
