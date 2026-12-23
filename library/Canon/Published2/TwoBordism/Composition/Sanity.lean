/-
Tests of the composites of a bordism with corners with isomorphisms.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Published2.TwoBordism.Composition
import Canon.Published2.TwoBordism.Faces

/-!
# Tests of the composites with isomorphisms

The faces of the composites are as stated, the composites are vertical composites with mapping
cylinders, composing with a composite is composing twice, and exchanging two spheres changes the
source of a cylinder.
-/

namespace Published2.TwoBordism.CompositionSanity

open BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S S' S'' T T' T'' : BordismB M N}

/-- **Value.** The source of the composite with `φ` is the source of `W` read through `φ`, and the
target is that of `W`. -/
theorem horizontalInclusion_precomp (φ : Bordism.Iso S' S) (W : BordismB.TwoBordism S T)
    (p : S'.carrier) (q : T.carrier) :
    horizontalInclusion (precomp φ W) (Sum.inl p) =
        horizontalInclusion W (Sum.inl (CollarDiffeo.toDiffeomorph φ p)) ∧
      horizontalInclusion (precomp φ W) (Sum.inr q) = horizontalInclusion W (Sum.inr q) :=
  ⟨rfl, rfl⟩

/-- **Value.** The target of the composite with `ψ` is the target of `W`, the point `q` being read
as `ψ q`, and the source is that of `W`. -/
theorem horizontalInclusion_postcomp (W : BordismB.TwoBordism S T) (ψ : Bordism.Iso T T')
    (p : S.carrier) (q : T.carrier) :
    horizontalInclusion (postcomp W ψ) (Sum.inl p) = horizontalInclusion W (Sum.inl p) ∧
      horizontalInclusion (postcomp W ψ) (Sum.inr (CollarDiffeo.toDiffeomorph ψ q)) =
        horizontalInclusion W (Sum.inr q) :=
  ⟨rfl, congrArg (fun q => horizontalInclusion W (Sum.inr q))
    ((CollarDiffeo.toDiffeomorph ψ).symm_apply_apply q)⟩

/-- **Property.** The sides do not change. -/
theorem verticalInclusion_comp (φ : Bordism.Iso S' S) (W : BordismB.TwoBordism S T)
    (ψ : Bordism.Iso T T') :
    verticalInclusion (precomp φ W) = verticalInclusion W ∧
      verticalInclusion (postcomp W ψ) = verticalInclusion W :=
  ⟨rfl, rfl⟩

/-- **Property.** The composites are the vertical composites with the mapping cylinders of the
isomorphisms. -/
theorem mk_precomp (φ : Bordism.Iso S' S) (W : BordismB.TwoBordism S T) :
    BordismB.TwoBordism.Class.mk (precomp φ W) =
      (BordismB.TwoBordism.Class.ofDiffeo φ).vcomp (BordismB.TwoBordism.Class.mk W) :=
  BordismB.TwoBordism.Class.mk_relabelSource W φ

/-- **Property.** The composites are the vertical composites with the mapping cylinders of the
isomorphisms. -/
theorem mk_postcomp (W : BordismB.TwoBordism S T) (ψ : Bordism.Iso T T') :
    BordismB.TwoBordism.Class.mk (postcomp W ψ) =
      (BordismB.TwoBordism.Class.mk W).vcomp (BordismB.TwoBordism.Class.ofDiffeo ψ) :=
  BordismB.TwoBordism.Class.mk_relabelTarget W ψ

/-- **Property.** Composing with a composite of isomorphisms is composing twice. -/
theorem precomp_trans (φ' : Bordism.Iso S'' S') (φ : Bordism.Iso S' S)
    (W : BordismB.TwoBordism S T) :
    precomp (CollarDiffeo.trans φ' φ) W = precomp φ' (precomp φ W) :=
  rfl

/-- **Property.** Composing with a composite of isomorphisms is composing twice. -/
theorem postcomp_trans (W : BordismB.TwoBordism S T) (ψ : Bordism.Iso T T')
    (ψ' : Bordism.Iso T' T'') :
    postcomp W (CollarDiffeo.trans ψ ψ') = postcomp (postcomp W ψ) ψ' :=
  rfl

/-- **Property.** The isomorphism composed with the identity cylinder is its mapping cylinder. -/
theorem postcomp_cylinder (φ : Bordism.Iso S T) :
    postcomp (BordismB.TwoBordism.cylinder S) φ = BordismB.TwoBordism.mappingCylinder
      (CollarDiffeo.toDiffeomorph φ) (CollarDiffeo.preserves φ) (CollarDiffeo.inCollar φ)
      (CollarDiffeo.outCollar φ) :=
  rfl

/-- **Example.** The exchange of two spheres, composed on either side with the identity cylinder
over the two spheres, is not equivalent to the identity cylinder. -/
theorem exists_not_equiv_comp (m : ℕ) :
    ∃ φ : Bordism.Iso ((sphere m).sum (sphere m)) ((sphere m).sum (sphere m)),
      ¬ (precomp φ (BordismB.TwoBordism.cylinder ((sphere m).sum (sphere m)))).Equiv
        (BordismB.TwoBordism.cylinder ((sphere m).sum (sphere m))) ∧
      ¬ (postcomp (BordismB.TwoBordism.cylinder ((sphere m).sum (sphere m))) φ).Equiv
        (BordismB.TwoBordism.cylinder ((sphere m).sum (sphere m))) := by
  let X := (sphere m).sum (sphere m)
  have : IsEmpty ((ClosedOrientedManifold.empty m).sum (ClosedOrientedManifold.empty m)).carrier :=
    inferInstanceAs (IsEmpty (_ ⊕ _))
  let φ : Bordism.Iso X X := ⟨Diffeomorph.sumComm _ _ _ _, Manifold.Orientation.preserves_sumSwap _ _,
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩
  obtain ⟨x⟩ : Nonempty (sphere m).carrier := inferInstance
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  let f : X.carrier → Bool := Sum.elim (fun _ => true) fun _ => false
  have hf : Continuous f := continuous_const.sumElim continuous_const
  have key {g : Set.Icc (0 : ℝ) 1 × X.carrier → Set.Icc (0 : ℝ) 1 × X.carrier} (hg : Continuous g)
      (p : X.carrier) (s t : Set.Icc (0 : ℝ) 1) : f (g (s, p)).2 = f (g (t, p)).2 :=
    PreconnectedSpace.constant inferInstance
      (hf.comp (continuous_snd.comp (hg.comp (Continuous.prodMk_left p))))
  refine ⟨φ, ?_, ?_⟩
  · rintro ⟨ψ, -, ε, hε, hS, hT, -, -⟩
    have hs : ψ (cylinderInCollar X.carrier (Manifold.halfLineMk 0, Sum.inr x)) =
        cylinderInCollar X.carrier (Manifold.halfLineMk 0, Sum.inl x) :=
      hS (_, Sum.inl x) (h0.trans_lt hε)
    have ht : ψ (cylinderOutCollar X.carrier (Manifold.halfLineMk 0, Sum.inr x)) =
        cylinderOutCollar X.carrier (Manifold.halfLineMk 0, Sum.inr x) :=
      hT (_, Sum.inr x) (h0.trans_lt hε)
    exact Bool.noConfusion (((congrArg (fun z => f z.2) hs).symm.trans
      (key ψ.continuous (Sum.inr x) _ _)).trans (congrArg (fun z => f z.2) ht))
  · rintro ⟨ψ, -, ε, hε, hS, hT, -, -⟩
    have hs : ψ (cylinderInCollar X.carrier (Manifold.halfLineMk 0, Sum.inr x)) =
        cylinderInCollar X.carrier (Manifold.halfLineMk 0, Sum.inr x) :=
      hS (_, Sum.inr x) (h0.trans_lt hε)
    have ht : ψ (cylinderOutCollar X.carrier (Manifold.halfLineMk 0, Sum.inr x)) =
        cylinderOutCollar X.carrier (Manifold.halfLineMk 0, Sum.inl x) :=
      hT (_, Sum.inl x) (h0.trans_lt hε)
    exact Bool.noConfusion (((congrArg (fun z => f z.2) hs).symm.trans
      (key ψ.continuous (Sum.inr x) _ _)).trans (congrArg (fun z => f z.2) ht))

end Published2.TwoBordism.CompositionSanity
