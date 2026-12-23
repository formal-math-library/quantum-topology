import Canon.Other.Proofs.TQFT.Extended.Corresponds

/-!
# Rebracketed, exchanged and padded disjoint unions of 2-morphisms

Disjoint unions of 2-morphisms correspond to those with the summands rebracketed or exchanged, and
to those without an empty summand, along relabellings which move points in the same way.
-/

open Set CategoryTheory

noncomputable section

namespace Canon.TwoCell.Corresponds

open MooreBordism SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' X'' Y Y' Y'' : BordismPoints ε}
  {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'} {M'' N'' : MooreBordism X'' Y''}

/-- Rebracketed disjoint unions of 2-morphisms correspond along rebracketings. -/
theorem associator
    (φ : ((M.disjUnion M').disjUnion M'').Relabelling (M.disjUnion (M'.disjUnion M'')))
    (ψ : ((N.disjUnion N').disjUnion N'').Relabelling (N.disjUnion (N'.disjUnion N'')))
    (hφ : EqOn φ.toFun (Prod.map _root_.id pointTags.assocMap)
      ((M.disjUnion M').disjUnion M'').toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun (Prod.map _root_.id pointTags.assocMap)
      ((N.disjUnion N').disjUnion N'').toSubmanifold.carrier)
    (η : M ⟶ N) (η' : M' ⟶ N') (η'' : M'' ⟶ N'') :
    Corresponds φ ψ (TwoCell.disjUnion (TwoCell.disjUnion η η') η'')
      (TwoCell.disjUnion η (TwoCell.disjUnion η' η'')) := by
  obtain ⟨S, rfl⟩ := TwoCell.exists_rep η
  obtain ⟨S', rfl⟩ := TwoCell.exists_rep η'
  obtain ⟨S'', rfl⟩ := TwoCell.exists_rep η''
  exact ⟨_, _, rfl, rfl, (TwoBordism.isDiffeomorphicAlong_associator S S' S'').congr
    (fun _ hq => (hφ hq).symm) fun _ hq => (hψ hq).symm⟩

/-- Exchanged disjoint unions of 2-morphisms correspond along exchanges. -/
theorem braiding (φ : (M.disjUnion M').Relabelling (M'.disjUnion M))
    (ψ : (N.disjUnion N').Relabelling (N'.disjUnion N))
    (hφ : EqOn φ.toFun (Prod.map _root_.id pointTags.braidMap)
      (M.disjUnion M').toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun (Prod.map _root_.id pointTags.braidMap)
      (N.disjUnion N').toSubmanifold.carrier)
    (η : M ⟶ N) (η' : M' ⟶ N') :
    Corresponds φ ψ (TwoCell.disjUnion η η') (TwoCell.disjUnion η' η) := by
  obtain ⟨S, rfl⟩ := TwoCell.exists_rep η
  obtain ⟨S', rfl⟩ := TwoCell.exists_rep η'
  exact ⟨_, _, rfl, rfl, (TwoBordism.isDiffeomorphicAlong_braiding S S').congr
    (fun _ hq => (hφ hq).symm) fun _ hq => (hψ hq).symm⟩

/-- A disjoint union with the empty identity on the left corresponds to the other summand. -/
theorem leftUnitor
    (φ : ((MooreBordism.id BordismPoints.empty).disjUnion M).Relabelling M)
    (ψ : ((MooreBordism.id BordismPoints.empty).disjUnion N).Relabelling N)
    (hφ : EqOn φ.toFun (Prod.map _root_.id (pointTags.desc _root_.id _root_.id))
      ((MooreBordism.id BordismPoints.empty).disjUnion M).toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun (Prod.map _root_.id (pointTags.desc _root_.id _root_.id))
      ((MooreBordism.id BordismPoints.empty).disjUnion N).toSubmanifold.carrier)
    (η : M ⟶ N) :
    Corresponds φ ψ (TwoCell.disjUnion (𝟙 (MooreBordism.id BordismPoints.empty)) η) η := by
  obtain ⟨S, rfl⟩ := TwoCell.exists_rep η
  exact ⟨_, _, rfl, rfl, (TwoBordism.isDiffeomorphicAlong_leftUnitor S).congr
    (fun _ hq => (hφ hq).symm) fun _ hq => (hψ hq).symm⟩

/-- A 2-morphism corresponds to its disjoint union with the empty identity on the right. -/
theorem rightUnitor
    (φ : M.Relabelling (M.disjUnion (MooreBordism.id BordismPoints.empty)))
    (ψ : N.Relabelling (N.disjUnion (MooreBordism.id BordismPoints.empty)))
    (hφ : EqOn φ.toFun (Prod.map _root_.id pointTags.left.toFun) M.toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun (Prod.map _root_.id pointTags.left.toFun) N.toSubmanifold.carrier)
    (η : M ⟶ N) :
    Corresponds φ ψ η (TwoCell.disjUnion η (𝟙 (MooreBordism.id BordismPoints.empty))) := by
  obtain ⟨S, rfl⟩ := TwoCell.exists_rep η
  exact ⟨_, _, rfl, rfl, (TwoBordism.isDiffeomorphicAlong_rightUnitor S).symm.congr
    (fun _ hq => (hφ hq).symm) fun _ hq => (hψ hq).symm⟩

end Canon.TwoCell.Corresponds
