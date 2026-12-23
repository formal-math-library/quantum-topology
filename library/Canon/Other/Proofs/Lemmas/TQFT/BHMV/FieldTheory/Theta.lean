import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyKappa
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Theory
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue

/-!
# The field theory of the values of `θ_p`

Values of `θ_p` multiply under gluing and the empty manifold has value one, so for a family of
values that are unique and depend only on classes the universal construction is a field theory as
soon as its spaces are finite and side by side bordisms span.
-/

noncomputable section

open Set
open scoped Manifold ContDiff TensorProduct

namespace Canon

namespace LinkedBordism

/-- The empty manifold of weight zero has the value one. -/
theorem isThetaValue_cylinder_empty (p : ℕ) (a : ℂˣ) :
    (cylinder (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
      (isOrientationPreserving_id ExtendedSurface.empty.surface.orientation)).IsThetaValue p a 1 :=
    by
  have : IsEmpty (cylinder (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
      (isOrientationPreserving_id ExtendedSurface.empty.surface.orientation)).bordism.carrier :=
    ⟨fun q => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) q.1⟩
  refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, (iUnion_of_empty _).trans (eq_empty_of_isEmpty univ).symm,
    ?_, fun i => i.elim0, ?_⟩
  · exact (iUnion_of_empty _).trans (support_cylinder _ _).symm
  · show (1 : ℂ) = LinkDiagram.bhmvKappa p a ^ (0 : ℤ) * _
    simp

end LinkedBordism

namespace bhmvSpace

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- The values of `θ_p` give a field theory in which a bordism composes vectors, given that they
are unique, depend only on classes, and give finite spaces spanned by side by side bordisms on
disjoint unions. -/
theorem exists_fieldTheory_of_isThetaValue (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hunique : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) (x : ℂ),
      W.IsThetaValue p a x → x = θ W)
    (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W')
    (hfinite : ∀ S, Module.Finite ℂ (bhmvSpace θ S))
    (hspan : ∀ P Q : ExtendedSurface,
      Submodule.span ℂ (Set.range fun z :
          LinkedBordism ExtendedSurface.empty P × LinkedBordism ExtendedSurface.empty Q =>
        vector θ (z.1.join z.2)) = ⊤) :
    ∃ F : LinkedFieldTheory ℂ (bhmvSpace θ),
      (∀ {S T} (M : LinkedBordism S T) (x : LinkedBordism ExtendedSurface.empty S),
        F.map M (vector θ x) = vector θ (x.comp M)) ∧
      (∀ W, F.unit (vector θ W) = θ W) ∧
      (∀ {S} (x : LinkedBordism ExtendedSurface.empty S),
        F.map x (F.unit.symm 1) = vector θ x) ∧
      (∀ {S S'} (x : LinkedBordism ExtendedSurface.empty S)
        (y : LinkedBordism ExtendedSurface.empty S'),
        F.tensor S S' (vector θ x ⊗ₜ vector θ y) = vector θ (x.join y)) :=
  exists_fieldTheory hθ
    (fun W V => (hunique _ _ ((hval W).comp (LinkDiagram.bhmvKappa_ne_zero ha hp) (hval V))).symm)
    (hunique _ _ (LinkedBordism.isThetaValue_cylinder_empty p a)).symm hfinite hspan

/-- Raising the weight of a bordism by `k` multiplies its map by `κ ^ k`, where the values of
`θ_p` are unique and the maps compose vectors. -/
theorem map_add_weight (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hunique : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) (x : ℂ),
      W.IsThetaValue p a x → x = θ W)
    (F : LinkedFieldTheory ℂ (bhmvSpace θ))
    (hF : ∀ {S T} (M : LinkedBordism S T) (x : LinkedBordism ExtendedSurface.empty S),
      F.map M (vector θ x) = vector θ (x.comp M))
    {S T : ExtendedSurface} (M : LinkedBordism S T) (k : ℤ) :
    F.map { M with weight := M.weight + k } = LinkDiagram.bhmvKappa p a ^ k • F.map M := by
  refine LinearMap.ext_on_range (v := fun x : LinkedBordism ExtendedSurface.empty S =>
    vector θ x) universalSpace.span_vector fun x => ?_
  rw [LinearMap.smul_apply, hF, hF]
  refine universalSpace.ext_evaluate fun z => ?_
  refine (universalSpace.evaluate_vector z _).trans (Eq.trans ?_ (map_smul _ _ _).symm)
  refine Eq.trans ?_ (congrArg (LinkDiagram.bhmvKappa p a ^ k • ·)
    (universalSpace.evaluate_vector (Z := fun (y : LinkedBordism T ExtendedSurface.empty)
      (w : LinkedBordism ExtendedSurface.empty T) => θ (w.comp y)) z (x.comp M)).symm)
  show θ _ = LinkDiagram.bhmvKappa p a ^ k * θ _
  have e : ((x.comp { M with weight := M.weight + k }).comp z) =
      { (x.comp M).comp z with weight := ((x.comp M).comp z).weight + k } := by
    have : ((x.comp { M with weight := M.weight + k }).comp z).weight =
        ((x.comp M).comp z).weight + k := by
      show _ + (_ + k) - _ + _ - _ = _ + _ - _ + _ - _ + k
      rw [show (x.comp { M with weight := M.weight + k }).bordism = (x.comp M).bordism from rfl]
      ring
    show LinkedBordism.mk ⟨_, _⟩ _ _ = LinkedBordism.mk ⟨_, _⟩ _ _
    congr 1
    exact congrArg _ this
  rw [e]
  exact (hunique _ _ ((hval _).add_weight (LinkDiagram.bhmvKappa_ne_zero ha hp) k)).symm

end bhmvSpace

end Canon

end
