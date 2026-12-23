import Canon.Other.Proofs.TQFT.Extended.DiffeoCell
import Canon.Other.Proofs.TQFT.Extended.Relabelling

/-!
# 2-morphisms corresponding along relabellings

Two 2-morphisms correspond along relabellings of their boundary bordisms if they have
representatives diffeomorphic along these. Each determines the other. Every relabelling fixing
the points of both ends is an isomorphism of the bordism bicategory, corresponding to an identity.

## Main definitions

* `TwoCell.Corresponds φ ψ η θ`: `η` and `θ` correspond along `φ` and `ψ`.
* `TwoCell.ofRelabelling`: the isomorphism of a relabelling which fixes both ends.
-/

open Set Filter Topology CategoryTheory

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X X' X'' Y Y' Y'' W W' Z Z' : BordismPoints ε}

open MooreBordism

namespace TwoCell

variable {M N P : MooreBordism X Y} {M' N' P' : MooreBordism X' Y'}
  {M'' N'' : MooreBordism X'' Y''}

/-- `η : M ⟶ N` and `θ : M' ⟶ N'` correspond along relabellings `φ : M → M'` and `ψ : N → N'` if
representatives of them are diffeomorphic along `φ` and `ψ`. -/
def Corresponds (φ : M.Relabelling M') (ψ : N.Relabelling N') (η : M ⟶ N) (θ : M' ⟶ N') : Prop :=
  ∃ S T, TwoCell.mk S = η ∧ TwoCell.mk T = θ ∧
    TwoBordism.IsDiffeomorphicAlong φ.toDiffeo ψ.toDiffeo S T

namespace Corresponds

variable {φ φ₁ : M.Relabelling M'} {ψ ψ₁ : N.Relabelling N'} {η : M ⟶ N} {θ : M' ⟶ N'}

/-- Only the maps of the relabellings matter. -/
theorem congr (h : Corresponds φ ψ η θ)
    (hφ : EqOn φ.toFun φ₁.toFun M.toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun ψ₁.toFun N.toSubmanifold.carrier) : Corresponds φ₁ ψ₁ η θ :=
  let ⟨S, T, hS, hT, hA⟩ := h
  ⟨S, T, hS, hT, hA.congr hφ hψ⟩

/-- A 2-morphism corresponds to itself along identities. -/
protected theorem refl (η : M ⟶ N) :
    Corresponds (Relabelling.refl M) (Relabelling.refl N) η η := by
  obtain ⟨S, rfl⟩ := exists_rep η
  exact ⟨S, S, rfl, rfl, (TwoBordism.IsDiffeomorphicAlong.refl S).congr (fun _ _ => rfl)
    fun _ _ => rfl⟩

/-- Correspondence is symmetric. -/
protected theorem symm (h : Corresponds φ ψ η θ) : Corresponds φ.symm ψ.symm θ η :=
  let ⟨S, T, hS, hT, hA⟩ := h
  ⟨T, S, hT, hS, hA.symm.congr (fun _ _ => rfl) fun _ _ => rfl⟩

/-- Correspondence is transitive. -/
protected theorem trans {φ' : M'.Relabelling M''} {ψ' : N'.Relabelling N''} {ζ : M'' ⟶ N''}
    (h : Corresponds φ ψ η θ) (h' : Corresponds φ' ψ' θ ζ) :
    Corresponds (φ.trans φ') (ψ.trans ψ') η ζ := by
  obtain ⟨S, T, hS, hT, hA⟩ := h
  obtain ⟨T', U, hT', hU, hB⟩ := h'
  have he := (TwoCell.mk_eq_mk_iff.1 (hT.trans hT'.symm)).isDiffeomorphicAlong
  exact ⟨S, U, hS, hU, ((hA.trans he).trans hB).congr (fun _ _ => rfl) fun _ _ => rfl⟩

/-- Identities correspond along any relabelling. -/
theorem id (φ : M.Relabelling M') : Corresponds φ φ (𝟙 M) (𝟙 M') :=
  ⟨TwoBordism.id M, TwoBordism.id M', rfl, rfl, TwoBordism.isDiffeomorphicAlong_id φ.toDiffeo⟩

/-- Composites of corresponding 2-morphisms correspond. -/
theorem comp {χ : P.Relabelling P'} {η' : N ⟶ P} {θ' : N' ⟶ P'}
    (h : Corresponds φ ψ η θ) (h' : Corresponds ψ χ η' θ') :
    Corresponds φ χ (η ≫ η') (θ ≫ θ') := by
  obtain ⟨S, T, rfl, rfl, hA⟩ := h
  obtain ⟨S', T', rfl, rfl, hB⟩ := h'
  obtain ⟨U, hU⟩ := TwoBordism.exists_isVertComp S S'
  obtain ⟨U', hU'⟩ := TwoBordism.exists_isVertComp T T'
  exact ⟨U, U', (TwoCell.vcomp_mk hU).symm, (TwoCell.vcomp_mk hU').symm, hA.vcomp hB hU hU'⟩

/-- A 2-morphism has one partner along given relabellings. -/
theorem eq_right {φ' : M.Relabelling M'} {ψ' : N.Relabelling N'} {θ' : M' ⟶ N'}
    (h : Corresponds φ ψ η θ) (h' : Corresponds φ' ψ' η θ')
    (hφ : EqOn φ.toFun φ'.toFun M.toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun ψ'.toFun N.toSubmanifold.carrier) : θ = θ' := by
  obtain ⟨T, T', rfl, rfl, hA⟩ := h.symm.trans h'
  refine TwoCell.mk_eq_mk_iff.2 (hA.isEquivalent (fun q hq => ?_) fun q hq => ?_)
  · show φ'.toFun (φ.invFun q) = q
    rw [← hφ (φ.isSignedMap_invFun.1 hq), φ.right_inv hq]
  · show ψ'.toFun (ψ.invFun q) = q
    rw [← hψ (ψ.isSignedMap_invFun.1 hq), ψ.right_inv hq]

/-- A 2-morphism is the one partner of its partner. -/
theorem eq_left {φ' : M.Relabelling M'} {ψ' : N.Relabelling N'} {η' : M ⟶ N}
    (h : Corresponds φ ψ η θ) (h' : Corresponds φ' ψ' η' θ)
    (hφ : EqOn φ.toFun φ'.toFun M.toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun ψ'.toFun N.toSubmanifold.carrier) : η = η' :=
  h.symm.eq_right h'.symm (Diffeo.eqOn_invFun (φ := φ.toDiffeo) (φ' := φ'.toDiffeo) hφ)
    (Diffeo.eqOn_invFun (φ := ψ.toDiffeo) (φ' := ψ'.toDiffeo) hψ)

/-- Cylinders between bordisms with the same curve correspond along relabellings with the same
map. -/
theorem ofShapeEq (φ : M.Relabelling M') (ψ : N.Relabelling N')
    (h : M.toSubmanifold = N.toSubmanifold) (h' : M'.toSubmanifold = N'.toSubmanifold)
    (he : EqOn φ.toFun ψ.toFun M.toSubmanifold.carrier) :
    Corresponds φ ψ (ofShapeEq h) (ofShapeEq h') := by
  refine ⟨_, _, rfl, rfl, Prod.map _root_.id φ.toFun, Prod.map _root_.id φ.invFun,
    φ.isSignedMap_toFun.cylinder, φ.isSignedMap_invFun.cylinder,
    fun _ hp => Prod.ext rfl (φ.left_inv hp.2), fun _ hp => Prod.ext rfl (φ.right_inv hp.2), ?_, ?_⟩
  · exact TwoBordism.IsDiffeomorphicAlong.hasBoundary_congr (S := (TwoBordism.id M).reshape rfl h)
      (TwoBordism.hasBoundary_map_id φ.shift_toFun) (fun _ _ => rfl) fun q hq => he (h ▸ hq)
  · refine TwoBordism.IsDiffeomorphicAlong.hasBoundary_congr
      (S := (TwoBordism.id M').reshape rfl h') (TwoBordism.hasBoundary_map_id φ.symm.shift_toFun)
      (fun _ _ => rfl) fun q hq => ?_
    rw [← h'] at hq
    show φ.invFun q = ψ.invFun q
    have hp := φ.isSignedMap_invFun.1 hq
    conv_rhs => rw [← φ.right_inv hq, he hp]
    rw [ψ.left_inv (h ▸ hp)]

/-- Identifications of bordisms correspond along relabellings with the same map. -/
theorem eqToHom (φ : M.Relabelling M') (ψ : N.Relabelling N') (h : M = N) (h' : M' = N')
    (he : EqOn φ.toFun ψ.toFun M.toSubmanifold.carrier) :
    Corresponds φ ψ (eqToHom h) (eqToHom h') := by
  rw [eqToHom_eq_ofShapeEq h, eqToHom_eq_ofShapeEq h']
  exact ofShapeEq φ ψ _ _ he

/-- Disjoint unions of corresponding 2-morphisms correspond. -/
theorem disjUnion {A B : MooreBordism W Z} {A' B' : MooreBordism W' Z'} {α : A.Relabelling A'}
    {β : B.Relabelling B'} {x : A ⟶ B} {y : A' ⟶ B'} (h : Corresponds φ ψ η θ)
    (h' : Corresponds α β x y) :
    Corresponds (φ.disjUnion α) (ψ.disjUnion β) (TwoCell.disjUnion η x)
      (TwoCell.disjUnion θ y) := by
  obtain ⟨S, T, rfl, rfl, hA⟩ := h
  obtain ⟨S', T', rfl, rfl, hB⟩ := h'
  exact ⟨_, _, (TwoCell.disjUnion_mk S S').symm, (TwoCell.disjUnion_mk T T').symm,
    (hA.disjUnion hB).congr (fun _ _ => rfl) fun _ _ => rfl⟩

end Corresponds

/-- A relabelling which fixes the points of both ends moves points in time alone far out. -/
theorem exists_fix (φ : M.Relabelling N)
    (hs : EqOn φ.source.toFun _root_.id X.toSubmanifold.carrier)
    (ht : EqOn φ.target.toFun _root_.id Y.toSubmanifold.carrier) :
    ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toDiffeo.toFun p).2 = p.2 := by
  obtain ⟨δ, hδ, h⟩ := φ.exists_collar
  refine ⟨M.length, fun p hp hR => ?_⟩
  rcases lt_abs.1 hR with h' | h'
  · show (φ.toFun p).2 = p.2
    rw [(h p hp).2 (by linarith)]
    exact ht ((M.mem_iff_of_length_le h'.le).1.1 hp).2
  · show (φ.toFun p).2 = p.2
    rw [(h p hp).1 (by linarith [M.length_nonneg])]
    exact hs ((M.mem_iff_of_neg (by linarith [M.length_nonneg])).1.1 hp).2

/-- The 2-morphism of a relabelling fixing both ends corresponds to the identity. -/
theorem corresponds_ofDiffeo (φ : M.Relabelling N)
    (h : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toDiffeo.toFun p).2 = p.2) :
    Corresponds (Relabelling.refl M) φ (𝟙 M) (ofDiffeo φ.toDiffeo h) := by
  obtain ⟨S, hS, hA⟩ := exists_rep_ofDiffeo φ.toDiffeo h
  exact ⟨TwoBordism.id M, S, rfl, hS, hA.congr (fun _ _ => rfl) fun _ _ => rfl⟩

/-- The 2-morphisms of a relabelling and of its inverse are inverse. -/
theorem Corresponds.comp_eq_id {φ : M.Relabelling N} {θ : M ⟶ N} {θ' : N ⟶ M}
    (h : Corresponds (Relabelling.refl M) φ (𝟙 M) θ)
    (h' : Corresponds (Relabelling.refl N) φ.symm (𝟙 N) θ') : θ ≫ θ' = 𝟙 M := by
  have h₂ : Corresponds φ (φ.trans φ.symm) (𝟙 M) θ' :=
    ((Corresponds.id φ).trans h').congr (fun _ _ => rfl) fun _ _ => rfl
  have e := h.comp h₂
  rw [Category.comp_id] at e
  exact e.eq_right (Corresponds.refl (𝟙 M)) (fun _ _ => rfl) fun p hp => φ.left_inv hp

/-- The inverse of a bijection fixing all points fixes all points. -/
theorem eqOn_invFun_id {X : BordismPoints ε} {e : X.DiffeoRep X}
    (h : EqOn e.toFun _root_.id X.toSubmanifold.carrier) :
    EqOn e.invFun _root_.id X.toSubmanifold.carrier := fun u hu => by
  show e.invFun u = u
  exact (congrArg e.invFun (h hu).symm).trans (e.left_inv hu)

/-- The 2-morphisms of a relabelling fixing the points of both ends and of its inverse are
inverse. -/
theorem ofDiffeo_comp_symm (φ : M.Relabelling N) (h h') :
    ofDiffeo φ.toDiffeo h ≫ ofDiffeo φ.symm.toDiffeo h' = 𝟙 M :=
  Corresponds.comp_eq_id (corresponds_ofDiffeo φ h) (corresponds_ofDiffeo φ.symm h')

/-- The isomorphism of a relabelling which fixes the points of both ends. -/
def ofRelabelling (φ : M.Relabelling N)
    (hs : EqOn φ.source.toFun _root_.id X.toSubmanifold.carrier)
    (ht : EqOn φ.target.toFun _root_.id Y.toSubmanifold.carrier) : M ≅ N where
  hom := ofDiffeo φ.toDiffeo (exists_fix φ hs ht)
  inv := ofDiffeo φ.symm.toDiffeo (exists_fix φ.symm (eqOn_invFun_id hs) (eqOn_invFun_id ht))
  hom_inv_id := ofDiffeo_comp_symm φ _ _
  inv_hom_id := ofDiffeo_comp_symm φ.symm _ _

/-- The 2-morphism of a relabelling corresponds to the identity. -/
theorem corresponds_ofRelabelling (φ : M.Relabelling N)
    (hs : EqOn φ.source.toFun _root_.id X.toSubmanifold.carrier)
    (ht : EqOn φ.target.toFun _root_.id Y.toSubmanifold.carrier) :
    Corresponds (Relabelling.refl M) φ (𝟙 M) (ofRelabelling φ hs ht).hom :=
  corresponds_ofDiffeo φ (exists_fix φ hs ht)

/-- The 2-morphisms of two relabellings correspond along relabellings conjugating one map to the
other. -/
theorem Corresponds.ofRelabelling {φ : M.Relabelling N} {φ' : M'.Relabelling N'}
    {a : M.Relabelling M'} {b : N.Relabelling N'}
    (hs : EqOn φ.source.toFun _root_.id X.toSubmanifold.carrier)
    (ht : EqOn φ.target.toFun _root_.id Y.toSubmanifold.carrier)
    (hs' : EqOn φ'.source.toFun _root_.id X'.toSubmanifold.carrier)
    (ht' : EqOn φ'.target.toFun _root_.id Y'.toSubmanifold.carrier)
    (he : EqOn (φ'.toFun ∘ a.toFun) (b.toFun ∘ φ.toFun) M.toSubmanifold.carrier) :
    Corresponds a b (TwoCell.ofRelabelling φ hs ht).hom (TwoCell.ofRelabelling φ' hs' ht').hom := by
  have h := ((corresponds_ofRelabelling φ hs ht).symm.trans (Corresponds.id a)).trans
    (corresponds_ofRelabelling φ' hs' ht')
  refine h.congr (fun _ _ => rfl) fun q hq => ?_
  show φ'.toFun (a.toFun (φ.invFun q)) = b.toFun q
  rw [← Function.comp_apply (f := φ'.toFun), he (φ.isSignedMap_invFun.1 hq)]
  simp [φ.right_inv hq]

end TwoCell

end Canon
