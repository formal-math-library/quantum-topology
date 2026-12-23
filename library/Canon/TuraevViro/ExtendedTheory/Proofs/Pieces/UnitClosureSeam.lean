/-
The seam of two marks, compared with their composite.
-/
import Canon.Lemmas.Bordism.Oriented.LineMarks
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.CompanionSeam
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumHcomp

/-!
# The seam of two marks

Two bordisms carried to cylinders of diffeomorphisms by marks glue, with a cylinder at the seam,
to their composite.  Absorbing that cylinder is the squeeze of the two cylinders followed by the
inverse of the composite mark.

## Main results

* `ofDiffeo_seam_markComp`: **the seam of two marks is their composite.**
-/



open Function CategoryTheory Bicategory BordismB DefectTQFT TuraevViro TuraevViro.Excision
open Oriented.CobBicat
open scoped CategoryTheory.Bicategory

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

/-- The seam of two marks which are classes of isomorphisms is the squeeze of the two cylinders
followed by the inverse of the composite mark. -/
theorem ofDiffeo_seam_markComp {X Y Z : Oriented.CobBicat 1} {φ : Tight X Y} {ψ : Tight Y Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} {i : f ≅ companion φ} {j : g ≅ companion ψ}
    {p : CollarDiffeo (M := X.as) (N := Y.as) f (BordismB.ofDiffeo φ.1 φ.2)}
    {q : CollarDiffeo (M := Y.as) (N := Z.as) g (BordismB.ofDiffeo ψ.1 ψ.2)}
    (hp : i.hom = Class.ofDiffeo p) (hq : j.hom = Class.ofDiffeo q)
    (u : CollarDiffeo (BordismB.glue (M := X.as) (N := Y.as) f (BordismB.cylinder Y.as)) f)
    (hu : @Eq (f ≫ 𝟙 Y ⟶ f) (Class.ofDiffeo u) (ρ_ f).hom)
    (d : CollarDiffeo (M := X.as) (N := Z.as) (f ≫ g)
      (BordismB.ofDiffeo (φ.trans ψ).1 (φ.trans ψ).2))
    (hd : (markComp i j).hom = Class.ofDiffeo d) :
    Class.ofDiffeo ((glueDiffeo (glueDiffeo p.symm (CollarDiffeo.refl (BordismB.cylinder Y.as)))
        q.symm).trans (glueDiffeo u (CollarDiffeo.refl g))) =
      Class.ofDiffeo ((companionSeam φ ψ).trans d.symm) := by
  refine (ofDiffeo_seam_natural (f := companion φ) (f' := f) (g := companion ψ) (g' := g)
    (rightUnitDiffeo (BordismB.ofDiffeo φ.1 φ.2) 1 one_pos) rfl u hu p.symm q.symm).symm.trans ?_
  let w := (rightUnitDiffeo (BordismB.ofDiffeo φ.1 φ.2) 1 one_pos).relabelOut ψ
  have hr : (markComp i j).hom = Class.ofDiffeo ((glueDiffeo p q).trans w) := by
    refine Eq.trans ?_ (Class.vcomp_ofDiffeo _ _)
    simp only [markComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    rw [show (companionComp φ ψ).hom = Class.ofDiffeo w from companionComp_hom φ ψ,
      hp, hq]
    refine (Class.vcomp_assoc _ _ _).symm.trans ?_
    exact congrArg (fun c => Class.vcomp c (Class.ofDiffeo w))
      (ofDiffeo_glueDiffeo (f := f) (f' := companion φ) (g := g) (g' := companion ψ) p q).symm
  refine Eq.trans (congrArg Class.ofDiffeo (CollarDiffeo.ext fun z => ?_))
    ((Class.vcomp_ofDiffeo _ _).symm.trans ((congrArg (Class.vcomp _)
      ((inv_eq_ofDiffeo _ _ hr).symm.trans (inv_eq_ofDiffeo _ _ hd))).trans
        (Class.vcomp_ofDiffeo (companionSeam φ ψ) d.symm)))
  refine Eq.trans ?_ (congrArg ((glueDiffeo p q).trans w).symm
    (congrArg w (glueDiffeo_symm_apply_glueDiffeo p.symm q.symm
      (glueDiffeo (rightUnitDiffeo (BordismB.ofDiffeo φ.1 φ.2) 1 one_pos)
        (CollarDiffeo.refl (BordismB.ofDiffeo ψ.1 ψ.2)) z))))
  exact (((glueDiffeo p q).trans w).symm_apply_apply _).symm

end ShortProofs.TuraevViroExtended.Pieces

end
