import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderLeft
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderRight
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.RightUnitNatural
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Sum

/-!
# Projections of bordisms made of cylinders

A projection of a bordism is a map to its source which is constant along the lines of both
collars, the identity on the incoming ones and the inverse of a diffeomorphism of the ends on the
outgoing ones. Bordisms built from cylinders have such projections and all the structural
diffeomorphisms between them preserve these.

## Main definitions

* `Canon.Bordism.Projection W f`, with `cylinder`, `comp`, `sum`, `precomp`, `postcomp`;
* `Canon.Bordism.Iso.Preserves θ P P'`;
* `Canon.Bordism.Iso.cylinderSum`, `cylinderPrecomp`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.Bordism

open Canon.Manifold CornerBordism

variable {d : ℕ} {X Y Z U X' Y' Z' X'' Y'' : ClosedOrientedManifold d}

/-- A map of a bordism onto its source which is constant along collar lines, over a
diffeomorphism of the ends. -/
structure Projection (W : Bordism X Y) (f : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier) where
  /-- The map to the source. -/
  toFun : W.carrier → X.carrier
  inCollar_apply : ∀ p, toFun (W.inCollar p) = p.1
  outCollar_apply : ∀ p, toFun (W.outCollar p) = f.symm p.1

namespace Projection

variable {W : Bordism X Y} {V : Bordism Y Z} {W' : Bordism X' Y'}
  {f : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier} {g : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier}
  {f' : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}

/-- The manifold coordinate of a cylinder. -/
def cylinder (f : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hf : IsOrientationPreserving X.orientation Y.orientation f) :
    Projection (Bordism.cylinder f hf) f where
  toFun := Prod.fst
  inCollar_apply _ := rfl
  outCollar_apply _ := rfl

/-- Projections of composable bordisms glue. -/
def comp (P : Projection W f) (Q : Projection V g) : Projection (W.comp V) (f.trans g) where
  toFun := (W.gluing V).desc P.toFun (f.symm ∘ Q.toFun) fun y ↦ by
    show P.toFun (W.outCollar (y, 0)) = f.symm (Q.toFun (V.inCollar (y, 0)))
    rw [P.outCollar_apply, Q.inCollar_apply]
  inCollar_apply := P.inCollar_apply
  outCollar_apply p := congrArg f.symm (Q.outCollar_apply p)

/-- The projection of a disjoint union. -/
def sum (P : Projection W f) (P' : Projection W' f') : Projection (W.sum W') (f.sumCongr f') where
  toFun := Sum.map P.toFun P'.toFun
  inCollar_apply := by
    rintro ⟨a | a, t⟩
    exacts [congrArg Sum.inl (P.inCollar_apply (a, t)), congrArg Sum.inr (P'.inCollar_apply (a, t))]
  outCollar_apply := by
    rintro ⟨a | a, t⟩
    exacts [congrArg Sum.inl (P.outCollar_apply (a, t)),
      congrArg Sum.inr (P'.outCollar_apply (a, t))]

/-- The projection after moving the source along a diffeomorphism. -/
def precomp {X₀ : ClosedOrientedManifold d} (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
    (hφ : IsOrientationPreserving X₀.orientation X.orientation φ) (P : Projection W f) :
    Projection (W.precomp φ hφ) (φ.trans f) where
  toFun := φ.symm ∘ P.toFun
  inCollar_apply p := (congrArg φ.symm (P.inCollar_apply (φ p.1, p.2))).trans
    (φ.symm_apply_apply p.1)
  outCollar_apply p := congrArg φ.symm (P.outCollar_apply p)

/-- The projection after moving the target along a diffeomorphism. -/
def postcomp {Y₁ : ClosedOrientedManifold d} (P : Projection W f)
    (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hψ : IsOrientationPreserving Y.orientation Y₁.orientation ψ) :
    Projection (W.postcomp ψ hψ) (f.trans ψ) where
  toFun := P.toFun
  inCollar_apply := P.inCollar_apply
  outCollar_apply p := P.outCollar_apply (ψ.symm p.1, p.2)

end Projection

namespace Iso

variable {W W₁ W₂ : Bordism X Y} {f f₁ f₂ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}

/-- A diffeomorphism relative to the boundary which carries one projection to another. -/
def Preserves (θ : Iso W W₁) (P : Projection W f) (P₁ : Projection W₁ f₁) : Prop :=
  ∀ w, P₁.toFun (θ.toDiffeomorph w) = P.toFun w

namespace Preserves

variable {θ : Iso W W₁} {P : Projection W f} {P₁ : Projection W₁ f₁} {P₂ : Projection W₂ f₂}

/-- The identity preserves projections. -/
theorem refl (P : Projection W f) : (Iso.refl W).Preserves P P :=
  fun _ ↦ rfl

/-- So does the inverse of a diffeomorphism that does. -/
theorem symm (h : θ.Preserves P P₁) : θ.symm.Preserves P₁ P := fun w ↦ by
  obtain ⟨v, rfl⟩ := θ.toDiffeomorph.surjective w
  exact (congrArg P.toFun (θ.toDiffeomorph.symm_apply_apply v)).trans (h v).symm

/-- So does a composite of diffeomorphisms that do. -/
theorem trans (h : θ.Preserves P P₁) {ψ : Iso W₁ W₂} (h' : ψ.Preserves P₁ P₂) :
    (θ.trans ψ).Preserves P P₂ :=
  fun w ↦ (h' (θ.toDiffeomorph w)).trans (h w)

/-- Projections related by a diffeomorphism relative to the boundary lie over the same map. -/
theorem symm_apply_eq (h : θ.Preserves P P₁) (y : Y.carrier) : f₁.symm y = f.symm y := by
  have he : θ.toDiffeomorph (W.outCollar (y, 0)) = W₁.outCollar (y, 0) :=
    (θ.outCollar_eq y).self_of_nhds
  have h' := h (W.outCollar (y, 0))
  rw [he, P₁.outCollar_apply, P.outCollar_apply] at h'
  exact h'

/-- Glued diffeomorphisms preserve glued projections. -/
theorem comp (h : θ.Preserves P P₁) {V V₁ : Bordism Y Z}
    {g g₁ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier} {ψ : Iso V V₁} {Q : Projection V g}
    {Q₁ : Projection V₁ g₁} (h' : ψ.Preserves Q Q₁) :
    (θ.comp ψ).Preserves (P.comp Q) (P₁.comp Q₁) := fun z ↦ by
  rcases (W.gluing V).exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨v, rfl⟩
  · exact h w
  · exact (congrArg f₁.symm (h' v)).trans (h.symm_apply_eq (Q.toFun v))

/-- Disjoint unions of diffeomorphisms preserve the sums of projections. -/
theorem sum (h : θ.Preserves P P₁) {V V₁ : Bordism X' Y'}
    {g g₁ : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier} {ψ : Iso V V₁} {Q : Projection V g}
    {Q₁ : Projection V₁ g₁} (h' : ψ.Preserves Q Q₁) :
    (θ.sum ψ).Preserves (P.sum Q) (P₁.sum Q₁) := by
  rintro (w | v)
  exacts [congrArg Sum.inl (h w), congrArg Sum.inr (h' v)]

end Preserves

/-- Reassociation preserves glued projections. -/
theorem preserves_assoc {V : Bordism Y Z} {T : Bordism Z U}
    {g : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier} {h : Z.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ U.carrier}
    (P : Projection W f) (Q : Projection V g) (R : Projection T h) :
    (assoc W V T).Preserves ((P.comp Q).comp R) (P.comp (Q.comp R)) := fun z ↦ by
  rcases ((W.comp V).gluing T).exists_inl_or_inr z with ⟨q, rfl⟩ | ⟨t, rfl⟩
  · rcases (W.gluing V).exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨v, rfl⟩ <;> rfl
  · rfl

/-- The left unit preserves projections. -/
theorem preserves_leftUnit (P : Projection W f) :
    (leftUnit W).Preserves ((Projection.cylinder _ (isOrientationPreserving_id _)).comp P) P :=
  fun z ↦ by
  rcases (inGluing W).exists_inl_or_inr z with ⟨⟨x, t⟩, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨r, hr⟩ := leftUnit_mem_line W (x := x) (z := (inGluing W).inl (x, t))
      (Or.inl ⟨t, rfl⟩)
    exact (congrArg P.toFun hr.symm).trans (P.inCollar_apply (x, r))
  · by_cases hw : w ∈ range W.inCollar
    · obtain ⟨⟨x, s⟩, rfl⟩ := hw
      obtain ⟨r, hr⟩ := leftUnit_mem_line W (x := x)
        (z := (inGluing W).inr (W.inCollar (x, s))) (Or.inr ⟨s, rfl⟩)
      exact ((congrArg P.toFun hr.symm).trans (P.inCollar_apply (x, r))).trans
        (P.inCollar_apply (x, s)).symm
    · exact congrArg P.toFun (leftUnit_inr W fun h ↦ hw (image_subset_range _ _ h))

/-- The right unit preserves projections. -/
theorem preserves_rightUnit (P : Projection W f) :
    (rightUnit W).Preserves (P.comp (Projection.cylinder _ (isOrientationPreserving_id _))) P :=
  fun z ↦ by
  rcases (outGluing W).exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨⟨y, t⟩, rfl⟩
  · by_cases hw : w ∈ range W.outCollar
    · obtain ⟨⟨y, s⟩, rfl⟩ := hw
      obtain ⟨r, hr⟩ := rightUnit_mem_line W (y := y)
        (z := (outGluing W).inl (W.outCollar (y, s))) (Or.inl ⟨s, rfl⟩)
      exact ((congrArg P.toFun hr.symm).trans (P.outCollar_apply (y, r))).trans
        (P.outCollar_apply (y, s)).symm
    · exact congrArg P.toFun (rightUnit_inl W fun h ↦ hw (image_subset_range _ _ h))
  · obtain ⟨r, hr⟩ := rightUnit_mem_line W (y := y) (z := (outGluing W).inr (y, t))
      (Or.inr ⟨t, rfl⟩)
    exact (congrArg P.toFun hr.symm).trans (P.outCollar_apply (y, r))

/-- Absorbing the cylinder of a diffeomorphism at the outgoing end preserves projections. -/
theorem preserves_compCylinder (P : Projection W f) (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
    (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ) :
    (compCylinder W ψ hψ).Preserves (P.comp (Projection.cylinder ψ hψ)) (P.postcomp ψ hψ) :=
  preserves_rightUnit P

section Source

variable {X₀ : ClosedOrientedManifold d} (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
  (hφ : IsOrientationPreserving X₀.orientation X.orientation φ) (P : Projection W f)

/-- Moving a diffeomorphism from the source onto the cylinder preserves projections. -/
theorem preserves_cylinderShift :
    (cylinderShift φ hφ W).Preserves
      ((Projection.cylinder _ (isOrientationPreserving_id _)).comp (P.precomp φ hφ))
      ((Projection.cylinder φ hφ).comp P) := fun z ↦ by
  rcases (X₀.idCylinder.gluing (W.precomp φ hφ)).exists_inl_or_inr z with ⟨q, rfl⟩ | ⟨w, rfl⟩ <;>
    rfl

/-- Absorbing the cylinder of a diffeomorphism at the incoming end preserves projections. -/
theorem preserves_cylinderComp :
    (cylinderComp φ hφ W).Preserves ((Projection.cylinder φ hφ).comp P) (P.precomp φ hφ) :=
  (preserves_cylinderShift φ hφ P).symm.trans (preserves_leftUnit (P.precomp φ hφ))

end Source

/-- The composition of two cylinders preserves projections. -/
theorem preserves_cylinderTrans (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
    (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ)
    (h : IsOrientationPreserving X.orientation Z.orientation (φ.trans ψ)) :
    (cylinderTrans φ hφ ψ hψ h).Preserves
      ((Projection.cylinder φ hφ).comp (Projection.cylinder ψ hψ))
      (Projection.cylinder (φ.trans ψ) h) :=
  preserves_compCylinder (Projection.cylinder φ hφ) ψ hψ

/-- Disjoint union commutes with composition, preserving projections. -/
theorem preserves_sumCompSum {V : Bordism Y Z} {W' : Bordism X' Y'} {V' : Bordism Y' Z'}
    {g : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier} {f' : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
    {g' : Y'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z'.carrier} (P : Projection W f) (Q : Projection V g)
    (P' : Projection W' f') (Q' : Projection V' g') :
    (sumCompSum W V W' V').Preserves ((P.comp Q).sum (P'.comp Q'))
      ((P.sum P').comp (Q.sum Q')) := by
  rintro (z | z)
  · rcases (W.gluing V).exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨v, rfl⟩ <;> rfl
  · rcases (W'.gluing V').exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨v, rfl⟩ <;> rfl

section Structural

variable {W' : Bordism X' Y'} {f' : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
  {W'' : Bordism X'' Y''} {f'' : X''.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y''.carrier}

/-- Reassociating disjoint unions preserves projections. -/
theorem preserves_sumAssoc (P : Projection W f) (P' : Projection W' f')
    (P'' : Projection W'' f'')
    (hα : IsOrientationPreserving ((X.disjointUnion X').disjointUnion X'').orientation
      (X.disjointUnion (X'.disjointUnion X'')).orientation
      (Diffeomorph.sumAssoc (𝓡 d) X.carrier ∞ X'.carrier X''.carrier))
    (hα' : IsOrientationPreserving ((Y.disjointUnion Y').disjointUnion Y'').orientation
      (Y.disjointUnion (Y'.disjointUnion Y'')).orientation
      (Diffeomorph.sumAssoc (𝓡 d) Y.carrier ∞ Y'.carrier Y''.carrier)) :
    (sumAssoc W W' W'' hα hα').Preserves (((P.sum P').sum P'').postcomp _ hα')
      ((P.sum (P'.sum P'')).precomp _ hα) := by
  rintro ((w | w) | w) <;> rfl

/-- Swapping a disjoint union preserves projections. -/
theorem preserves_sumComm (P : Projection W f) (P' : Projection W' f')
    (hβ : IsOrientationPreserving (X.disjointUnion X').orientation
      (X'.disjointUnion X).orientation (Diffeomorph.sumComm (𝓡 d) X.carrier ∞ X'.carrier))
    (hβ' : IsOrientationPreserving (Y.disjointUnion Y').orientation
      (Y'.disjointUnion Y).orientation (Diffeomorph.sumComm (𝓡 d) Y.carrier ∞ Y'.carrier)) :
    (sumComm W W' hβ hβ').Preserves ((P.sum P').postcomp _ hβ')
      ((P'.sum P).precomp _ hβ) := by
  rintro (w | w) <;> rfl

/-- Removing an empty summand preserves projections. -/
theorem preserves_sumEmpty [IsEmpty X'.carrier] [IsEmpty Y'.carrier] [IsEmpty W'.carrier]
    (P : Projection W f) (P' : Projection W' f')
    (hr : IsOrientationPreserving (X.disjointUnion X').orientation X.orientation
      (Diffeomorph.sumEmpty (𝓡 d) X.carrier (M' := X'.carrier) ∞))
    (hr' : IsOrientationPreserving (Y.disjointUnion Y').orientation Y.orientation
      (Diffeomorph.sumEmpty (𝓡 d) Y.carrier (M' := Y'.carrier) ∞)) :
    (sumEmpty W W' hr hr').Preserves ((P.sum P').postcomp _ hr') (P.precomp _ hr) := by
  rintro (w | w)
  exacts [rfl, isEmptyElim w]

end Structural

section Cylinders

variable (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
  (hφ : IsOrientationPreserving X.orientation Y.orientation φ)

/-- The cylinder of a disjoint union of diffeomorphisms is the disjoint union of the cylinders. -/
def cylinderSum (ψ : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier)
    (hψ : IsOrientationPreserving X'.orientation Y'.orientation ψ)
    (h : IsOrientationPreserving (X.disjointUnion X').orientation
      (Y.disjointUnion Y').orientation (φ.sumCongr ψ)) :
    Iso (Bordism.cylinder (φ.sumCongr ψ) h)
      ((Bordism.cylinder φ hφ).sum (Bordism.cylinder ψ hψ)) where
  toDiffeomorph := sumCylinder X X'
  isOrientationPreserving := isOrientationPreserving_sumCylinder X X'
  inCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)
  outCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)

/-- The cylinder of a disjoint union has the sum of the projections. -/
theorem preserves_cylinderSum (ψ : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier)
    (hψ : IsOrientationPreserving X'.orientation Y'.orientation ψ)
    (h : IsOrientationPreserving (X.disjointUnion X').orientation
      (Y.disjointUnion Y').orientation (φ.sumCongr ψ)) :
    (cylinderSum φ hφ ψ hψ h).Preserves
      (Projection.cylinder (X := X.disjointUnion X') (Y := Y.disjointUnion Y') (φ.sumCongr ψ) h)
      ((Projection.cylinder φ hφ).sum (Projection.cylinder ψ hψ)) := by
  rintro ⟨a | a, t⟩ <;> rfl

variable (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
  (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ)
  (h : IsOrientationPreserving X.orientation Z.orientation (φ.trans ψ))

/-- A cylinder with its source moved is the cylinder of the composite. -/
def cylinderPrecomp :
    Iso (Bordism.cylinder (φ.trans ψ) h) ((Bordism.cylinder ψ hψ).precomp φ hφ) where
  toDiffeomorph := φ.prodCongr (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞)
  isOrientationPreserving :=
    hφ.prodMap (isOrientationPreserving_id _) (φ.mdifferentiable (by simp)) mdifferentiable_id
  inCollar_eq _ := Eventually.of_forall fun _ ↦ rfl
  outCollar_eq _ := Eventually.of_forall fun p ↦
    Prod.ext (φ.apply_symm_apply (ψ.symm p.1)) rfl

/-- Moving the source of a cylinder keeps the projection. -/
theorem preserves_cylinderPrecomp :
    (cylinderPrecomp φ hφ ψ hψ h).Preserves (Projection.cylinder (φ.trans ψ) h)
      ((Projection.cylinder ψ hψ).precomp φ hφ) :=
  fun q ↦ φ.symm_apply_apply q.1

end Cylinders

end Iso

end Canon.Bordism
