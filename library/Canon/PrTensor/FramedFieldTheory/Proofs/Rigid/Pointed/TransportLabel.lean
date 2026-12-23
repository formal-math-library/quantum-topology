/-
Labels carried along invertible loops.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Forget
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Label

/-!
# Labels carried along invertible loops

A 1-morphism is isomorphic to one on any tensor category whose loop is identified with its own,
by an isomorphism that forgets to that identification.

* `BraidedDualizability.RigidField.exists_label_of_forgetIso`: the carried label.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.RigidField

open Reading LevelOne AdjointOne

attribute [local instance] brBraided

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {i j i' j' : (oneLabels P).Bicat C₀}

/-- A 1-morphism has a label on every tensor category identified with its own as a loop. -/
theorem exists_label_of_forgetIso {g : i ⟶ j} {f : i' ⟶ j'} (E : forgetObj f ≅ forgetObj g) :
    ∃ (g' : i ⟶ j) (θ : g' ≅ g) (e : forgetObj g' = forgetObj f),
      ((oneLabels P).label C₀ g').1.toTensCat = ((oneLabels P).label C₀ f).1.toTensCat ∧
        forgetMap θ.hom = eqToHom e ≫ E.hom := by
  let T := ((oneLabels P).label C₀ f).1.toTensCat
  obtain ⟨M, hM⟩ := exists_loopHom_eq (fun _ => trivial) E.inv
  obtain ⟨N, hN⟩ := exists_loopHom_eq (fun _ => trivial) E.hom
  obtain ⟨Q, ⟨p⟩⟩ := exists_bimodComposite M N
  obtain ⟨Q', ⟨p'⟩⟩ := exists_bimodComposite N M
  obtain ⟨u⟩ := (loopHom_eq_iff (fun _ => trivial) (fun _ => trivial) (f := forgetObj g)
    (g := forgetObj g) (BimodCatB.regular _) Q).1 (Eq.trans
      (by rw [hM, hN, E.inv_hom_id]; exact loopHom_regular _ _) (loopHom_composite _ p))
  obtain ⟨u'⟩ := (loopHom_eq_iff (fun _ => trivial) (fun _ => trivial) (f := forgetObj f)
    (g := forgetObj f) (BimodCatB.regular _) Q').1 (Eq.trans
      (by rw [hM, hN, E.hom_inv_id]; exact loopHom_regular _ _) (loopHom_composite _ p'))
  obtain ⟨c₁⟩ := nonempty_composite_of_equivalence p u
  obtain ⟨c₂⟩ := nonempty_composite_of_equivalence p' u'
  obtain ⟨d, a, ha⟩ := exists_centred_transport ((oneLabels P).label C₀ g).1 (T := T) M c₁ c₂
  let g' : i ⟶ j := (⟨algBack (Canon.CentralAlgebra.mk (tens T) d), trivial⟩ :
    (⊤ : SubBrTens k).One i.val j.val)
  let a' : (⊤ : SubBrTens k).Two ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ g') :=
    ⟨a, trivial⟩
  have h := isIso_twoClass_of_inverse P a' (N := N) (ha ▸ c₁) (ha ▸ c₂)
  have : IsIso (twoMor P C₀ (f := g) (g := g') a') := by
    obtain ⟨ψ, h₁, h₂⟩ := h.out
    exact ⟨(oneLabels P).cell C₀ ψ, (oneLabels P).cellHom_injective C₀ h₁,
      (oneLabels P).cellHom_injective C₀ h₂⟩
  refine ⟨g', (asIso (twoMor P C₀ (f := g) (g := g') a')).symm, rfl, rfl, ?_⟩
  have key : forgetMap (twoMor P C₀ (f := g) (g := g') a') = E.inv := by
    rw [forgetMap_twoMor, ← hM]
    exact congrArg _ ha
  have h' := forgetMap_comp (twoMor P C₀ (f := g) (g := g') a')
    (inv (twoMor P C₀ (f := g) (g := g') a'))
  rw [IsIso.hom_inv_id, forgetMap_id, key] at h'
  simpa using (Iso.inv_comp_eq E).1 h'.symm

end BraidedDualizability.RigidField

end
