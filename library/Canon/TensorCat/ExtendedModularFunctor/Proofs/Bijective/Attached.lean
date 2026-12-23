/-
The spaces and maps of a surface with a sphere with two holes attached.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.PushedGluing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.CoglueLinear
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Pairing

/-!
# Simply labelled surfaces with a two-holed sphere beside

The space of a surface beside a sphere with two holes is zero unless the labels of the sphere are
dual, and then it is no larger than that of the surface.  So where the maps of gluing one hole to
a circle span, one of them does, and where the maps of cutting separate, one of them does.  A
gluing pushed by an isotopy which fixes the discs has the same maps.

## Main results

* `BordismPresentation.ModularFunctor.GraphTheory.subsingleton_space_attached`,
  `finrank_space_attached_le`.
* `BordismPresentation.ModularFunctor.GraphTheory.glueMap_pushed`.
-/

open scoped Manifold ContDiff unitInterval TensorProduct
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory TensorCat
open Set Function

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- A labelling of a disjoint union is made of those of the parts. -/
theorem eq_unionLab {β : Type*} {S T X : ParametrizedSurface} (P : Union S T X)
    (L : X.index → β) :
    L = unionLab P (fun i => L (P.indexEquiv.symm (.inl i)))
      fun j => L (P.indexEquiv.symm (.inr j)) :=
  funext fun i => by
    obtain ⟨y, rfl⟩ := P.indexEquiv.symm.surjective i
    rcases y with y | y <;> simp [unionLab]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]

omit [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RightRigidCategory C] in
/-- The two letters of the word of a sphere with two holes. -/
theorem ofFn_two_out {R : ParametrizedSurface} (Q : StandardSphere R 2)
    (l : R.index → SimpleClass C) :
    (List.ofFn fun k => (l (Q.order k)).out) =
      [(l (Q.order 0)).out, (l (Q.order 1)).out] := by
  simp [List.ofFn_succ]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Isotopic homeomorphisms which fix the discs represent the identity. -/
theorem isRepresentedBy_isotopyStage {T : ParametrizedSurface}
    (H : C(I × T.surface.carrier, T.surface.carrier)) (hH : ∀ s, Bijective fun y => H (s, y))
    (hH0 : ∀ y, H (0, y) = y)
    (hcap : ∀ s j z, z ∈ Metric.closedBall (0 : ℂ) 1 → H (s, T.disc j z) = T.disc j z) :
    (Morphism.id T).IsRepresentedBy (isotopyStage H hH 1) := by
  refine ⟨isDiscHomeo_isotopyStage H hH hH0 hcap, (Quot.sound ?_).symm⟩
  refine ⟨H, hH0, fun _ => rfl, fun t => ⟨⟨isotopyStage H hH t, ?_, fun j z hz => hcap t j z hz⟩,
    fun _ => rfl⟩⟩
  exact Surface.homeomorphPreserves_of_isotopy (F := isotopyStage H hH) H.continuous
    (Homeomorph.ext hH0) (fun _ _ _ => BoundarylessManifold.isInteriorPoint) t

namespace GraphTheory

variable (Th : GraphTheory C)

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A gluing pushed by an isotopy which fixes the discs has the same maps.** -/
theorem glueMap_pushed {S T : ParametrizedSurface} {a b : S.index} (G G' : Gluing S a b T)
    (hkeep : G'.keep = G.keep) (H : C(I × T.surface.carrier, T.surface.carrier))
    (hH : ∀ s, Bijective fun y => H (s, y)) (hH0 : ∀ y, H (0, y) = y)
    (hcap : ∀ s j z, z ∈ Metric.closedBall (0 : ℂ) 1 → H (s, T.disc j z) = T.disc j z)
    (htop : ∀ x ∈ S.body, G'.toFun x = H (1, G.toFun x)) (l : T.index → SimpleClass C)
    (p q : SimpleClass C) (c : q.out ⊗ p.out ⟶ 𝟙_ C)
    (hl : glueLab G p q l = glueLab G' p q l) (x : Th.space S (glueLab G p q l)) :
    Th.glueMap G' l p q c (congrLab (Th.space S) hl x) = Th.glueMap G l p q c x := by
  have h := Th.glueMap_natural (f := Morphism.id S) (g := Morphism.id T) G G'
    (hf := Homeomorph.refl _) (hg := isotopyStage H hH 1) ⟨isDiscHomeo_refl, rfl⟩
    (isRepresentedBy_isotopyStage H hH hH0 hcap) (fun y hy => (htop y hy).symm) rfl rfl
    (fun j => (congrFun hkeep j).symm) rfl l p q c hl x
  exact ((Th.spaceMap_id T l _).symm.trans h).trans
    (congrArg (Th.glueMap G' l p q c) (Th.spaceMap_id S _ _)) |>.symm

section Attached

variable [IsFusion ℂ C] {S R U : ParametrizedSurface} (P : Union S R U) (Q : StandardSphere R 2)
  (e : ∀ m : R.index → SimpleClass C,
    Th.space R m ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (m (Q.order k)).out)))

/-- The space of the sphere is that of a word of two letters. -/
def pairSpaceEquiv (m : R.index → SimpleClass C) :
    Th.space R m ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord [(m (Q.order 0)).out, (m (Q.order 1)).out]) :=
  (e m).trans (Linear.homCongr ℂ (Iso.refl _) (eqToIso (congrArg tensorWord (ofFn_two_out Q m))))

include e

omit [IsFusion ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The dimension of the space of the surface with the sphere. -/
theorem finrank_space_attached (L : U.index → SimpleClass C) :
    Module.finrank ℂ (Th.space U L) =
      Module.finrank ℂ (Th.space S fun i => L (P.indexEquiv.symm (.inl i))) *
        Module.finrank ℂ (𝟙_ C ⟶ tensorWord [(L (P.indexEquiv.symm (.inr (Q.order 0)))).out,
          (L (P.indexEquiv.symm (.inr (Q.order 1)))).out]) := by
  rw [((congrLab (Th.space U) (eq_unionLab P L)).trans (Th.unionIso P _ _)).finrank_eq,
    Module.finrank_tensorProduct, (Th.pairSpaceEquiv Q e _).finrank_eq]

/-- **The space is zero unless the labels of the sphere are dual.** -/
theorem subsingleton_space_attached {L : U.index → SimpleClass C}
    (h : L (P.indexEquiv.symm (.inr (Q.order 1))) ≠
      SimpleClass.dual ℂ (L (P.indexEquiv.symm (.inr (Q.order 0))))) :
    Subsingleton (Th.space U L) := by
  refine Module.finrank_zero_iff.1 ((Th.finrank_space_attached P Q e L).trans ?_)
  have : Subsingleton (𝟙_ C ⟶ tensorWord [(L (P.indexEquiv.symm (.inr (Q.order 0)))).out,
      (L (P.indexEquiv.symm (.inr (Q.order 1)))).out]) :=
    ⟨fun u v => (hom_pairWord_eq_zero h u).trans (hom_pairWord_eq_zero h v).symm⟩
  rw [Module.finrank_zero_of_subsingleton (R := ℂ) (M := 𝟙_ C ⟶ _), mul_zero]

/-- **The space is no larger than that of the surface.** -/
theorem finrank_space_attached_le (L : U.index → SimpleClass C) :
    Module.finrank ℂ (Th.space U L) ≤
      Module.finrank ℂ (Th.space S fun i => L (P.indexEquiv.symm (.inl i))) :=
  (Th.finrank_space_attached P Q e L).trans_le
    ((Nat.mul_le_mul_left _ (finrank_pairWord_le_one _ _)).trans_eq (mul_one _))

end Attached

end GraphTheory

end BordismPresentation.ModularFunctor

end
