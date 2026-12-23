import Canon.Topology.Knot.Khovanov.Invariance.Sanity


noncomputable section
open CategoryTheory Limits Khovanov
open scoped TensorProduct
universe u v
namespace Khovanov.InvarianceSanity

section Dictionary

variable {I : Type} [DecidableEq I] [Fintype I] {B : Type*} [Category B] [Preadditive B]
  [HasFiniteBiproducts B] (V : CommCube I B) (s : Finset I → I → ℤ)
  (hs : ∀ L a b, a ∉ L → b ∉ L → a ≠ b →
    s L a * s (insert a L) b + s L b * s (insert b L) a = 0) {a b : I}

omit [Fintype I] [HasFiniteBiproducts B] in
theorem twist_face_map (u v : Bool) (L : Finset {x // x ≠ a ∧ x ≠ b})
    (c : {x // x ≠ a ∧ x ≠ b}) (hc : c ∉ L) :
    ((Khovanov.signTwistCube V s hs).face a b u v).map L c hc =
      ((-1 : ℤ) ^ (u.toNat + v.toNat) * s ((CommCube.squareFace a b u v).obj L) c.1) •
        CommCube.structureMap (CommCube.squareFace a b u v ⋙ V) L c := by
  have key : ∀ {X L₁ L₂ : Finset I} (h : L₁ = L₂) (f : X ⟶ L₁) (g : X ⟶ L₂),
      V.map f ≫ eqToHom (congrArg V.obj h) = V.map g := by
    intro _ _ _ h f g; subst h; rw [Subsingleton.elim f g, eqToHom_refl, Category.comp_id]
  simp only [SkewCube.face, Khovanov.signTwistCube, Preadditive.zsmul_comp, smul_smul]
  exact congrArg _ (key (SkewCube.insert_squareFace_obj L c) _ _)

end Dictionary

end Khovanov.InvarianceSanity
end
