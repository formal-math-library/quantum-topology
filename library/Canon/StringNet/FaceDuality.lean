import Canon.Lemmas.StringNet.FaceDuality
import Canon.TensorCat.SphericalFusion

/-!
# The two orientations of a face have dual state spaces

The state space of a face with the opposite orientation is the dual of the state space of the
face, by the non-degenerate pairing of the words.

## Main definitions

* `StringNet.faceDuality`: the linear equivalence with the dual space.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o : Orientation M)

/-- The label seen along a dart is in duality with the label seen along the other dart of its
edge. -/
@[instance_reducible]
def legDuality (X : E → C) (d : D) : ExactPairing (leg M o X d) (leg M o X (M.flip d)) :=
  letI := signedDuality (o.1 d) (X (M.edge d))
  exactPairingCongrRight (X := leg M o X d) (Y' := signed (!o.1 d) (X (M.edge d)))
    (eqToIso (congrArg₂ signed (o.2 d) (congrArg X (M.edge_flip_eq d))))

/-- The word of a face and the word of the face with the opposite orientation are in duality by
nested pairings. -/
@[instance_reducible]
noncomputable def wordDuality (X : E → C) (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F) :
    ExactPairing (boundaryWord M o base.1 X f)
      (boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f) :=
  letI := listObjPairing (leg M o X) (fun d => leg M o X (M.flip d)) (legDuality M o X)
    (walk M (base.1 f))
  exactPairingCongrRight (X := boundaryWord M o base.1 X f)
    (Y' := listObj (fun d => leg M o X (M.flip d)) (walk M (base.1 f)).reverse)
    (eqToIso (boundaryWord_mirror M o X base f))

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]

/-- The identification `⟨Vₙ*, …, V₁*⟩ ≃ ⟨V₁, …, Vₙ⟩*` of the state space of a face with the
opposite orientation with the dual of the state space of the face: the labels on the other
darts, in the opposite order, are the duals of the labels along the face, and `φ` and `ψ` are
paired to the scalar of `(φ ⊗ ψ) ≫ ε`, for the nested evaluations `ε` of these pairs.

See more: kirillov-balsam-turaev-viro-extended-tqft p.3
Convention: a face is written in a combinatorial map with an orientation of its edges, its word ends with a factor `𝟙_ C`, and the opposite face starts at the other dart of the last side; the factor of the opposite face stands first, and the other order gives the same scalar in a spherical category (`signed_pairing_symm`). -/
noncomputable def faceDuality (X : E → C) (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F) :
    (𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f) ≃ₗ[k]
      Module.Dual k (𝟙_ C ⟶ boundaryWord M o base.1 X f) :=
  letI := wordDuality M o X base f
  (Classical.indefiniteDescription
    (fun e : (𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f) ≃ₗ[k]
        Module.Dual k (𝟙_ C ⟶ boundaryWord M o base.1 X f) =>
      ∀ φ ψ, (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ (wordDuality M o X base f).evaluation =
        e φ ψ • 𝟙 (𝟙_ C))
    (exists_linearEquiv_dual_unit_hom (k := k) (boundaryWord M o base.1 X f)
      (boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f))).1

/-- The value of the duality: the scalar of the nested pairing. -/
theorem faceDuality_spec (X : E → C) (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F)
    (φ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫
        (wordDuality M o X base f).evaluation =
      faceDuality M o k X base f φ ψ • 𝟙 (𝟙_ C) :=
  letI := wordDuality M o X base f
  Classical.choose_spec (exists_linearEquiv_dual_unit_hom (k := k) (boundaryWord M o base.1 X f)
    (boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)) φ ψ

end StringNet
