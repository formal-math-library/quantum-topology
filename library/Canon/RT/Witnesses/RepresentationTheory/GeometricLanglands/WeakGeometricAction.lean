import Canon.RepresentationTheory.GeometricLanglands.WeakGeometricAction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.SumProd


noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.WeakGeometricAction

def pushPts {Z W : Type} (f : Z ⟶ W) : (Z → ModuleCat.{0} ℚ) ⥤ (W → ModuleCat.{0} ℚ) where
  obj B w := ModuleCat.of ℚ ((z : {z // f z = w}) → B z.1)
  map α w := ModuleCat.ofHom (LinearMap.pi fun z => (α z.1).hom ∘ₗ LinearMap.proj z)

def projPts {Z W : Type} (f : Z ⟶ W) (B : Z → ModuleCat.{0} ℚ) (z : Z) :
    (pushPts f).obj B (f z) ⟶ B z :=
  ModuleCat.ofHom (LinearMap.proj (R := ℚ) (φ := fun z' : {z' // f z' = f z} => B z'.1) ⟨z, rfl⟩)

@[simp]
lemma projPts_apply {Z W : Type} (f : Z ⟶ W) (B : Z → ModuleCat.{0} ℚ) (z : Z)
    (x : (pushPts f).obj B (f z)) : (projPts f B z).hom x = x ⟨z, rfl⟩ := rfl

def adjPts {Z W : Type} (f : Z ⟶ W) :
    Pi.comap (fun _ : W => ModuleCat.{0} ℚ) f ⊣ pushPts f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B =>
        { toFun := fun φ w => ModuleCat.ofHom (LinearMap.pi fun z =>
            (eqToHom (congrArg A z.2.symm) ≫ φ z.1).hom)
          invFun := fun ψ z => ψ (f z) ≫ projPts f B z
          left_inv := fun φ => by
            funext z
            exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
          right_inv := fun ψ => by
            funext w
            refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun ⟨z, hz⟩ => ?_)
            subst hz
            rfl }
      homEquiv_naturality_left_symm := fun _ _ => by
        funext z
        exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
      homEquiv_naturality_right := fun _ _ => by
        funext w
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun ⟨z, hz⟩ => ?_)
        subst hz
        rfl }

abbrev pullPts {Z W : Type} (f : Z ⟶ W) : (W → ModuleCat.{0} ℚ) ⥤ (Z → ModuleCat.{0} ℚ) :=
  Pi.comap (fun _ : W => ModuleCat.{0} ℚ) f

instance pullPtsMonoidal {Z W : Type} (f : Z ⟶ W) : (pullPts f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => by
        funext z
        exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
      μIso_hom_natural_right := fun _ _ => by
        funext z
        exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
      associativity := fun A B C => by
        funext z
        change 𝟙 (A (f z) ⊗ B (f z)) ▷ C (f z) ≫ 𝟙 _ ≫ (α_ (A (f z)) (B (f z)) (C (f z))).hom =
          (α_ (A (f z)) (B (f z)) (C (f z))).hom ≫ A (f z) ◁ 𝟙 (B (f z) ⊗ C (f z)) ≫ 𝟙 _
        simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      left_unitality := fun A => by
        funext z
        change (λ_ (A (f z))).hom =
          𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ▷ A (f z) ≫ 𝟙 _ ≫ (λ_ (A (f z))).hom
        simp only [id_whiskerRight, Category.id_comp]
      right_unitality := fun A => by
        funext z
        change (ρ_ (A (f z))).hom =
          A (f z) ◁ 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ≫ 𝟙 _ ≫ (ρ_ (A (f z))).hom
        simp only [whiskerLeft_id, Category.id_comp] }

instance pullPtsBraided {Z W : Type} (f : Z ⟶ W) : (pullPts f).Braided where
  braided _ _ := by
    funext z
    exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

def pullCompPts {Z W V : Type} {f : Z ⟶ W} {g : W ⟶ V} {h : Z ⟶ V} (w : f ≫ g = h) :
    pullPts h ≅ pullPts g ⋙ pullPts f := by
  subst w
  exact Iso.refl _

def qcohPts : SheafFormalism Type := by
  refine' { D := fun Z => Z → ModuleCat.{0} ℚ,
            cat := fun _ => inferInstance,
            pull := fun f => pullPts f,
            push := fun f => pushPts f,
            adj := fun f => adjPts f,
            pullComp := fun w => pullCompPts w, .. }
  all_goals
    (intros
     try subst_vars
     first
      | infer_instance
      | exact pullPtsMonoidal _
      | exact pullPtsBraided _
      | exact Iso.refl _
      | exact funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      | exact funext fun _ => ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
      | exact NatTrans.ext (funext fun _ => funext fun _ =>
          ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      | exact Iso.ext (NatTrans.ext (funext fun _ => funext fun _ =>
          ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
      | exact
          { unit := funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
            tensor := fun _ _ => funext fun _ =>
              ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl })

def toPt (X : Type) : X ⟶ PUnit.{1} := TypeCat.ofHom fun _ => PUnit.unit

lemma pullback_ext' {X Y Z : Type} {f : X ⟶ Z} {g : Y ⟶ Z} {q q' : pullback f g}
    (h₁ : pullback.fst f g q = pullback.fst f g q')
    (h₂ : pullback.snd f g q = pullback.snd f g q') : q = q' :=
  Types.ext_of_isPullback (IsPullback.of_hasPullback f g) h₁ h₂

lemma exists_pullback {X Y Z : Type} {f : X ⟶ Z} {g : Y ⟶ Z} (x : X) (y : Y) (h : f x = g y) :
    ∃ q : pullback f g, pullback.fst f g q = x ∧ pullback.snd f g q = y :=
  Types.exists_of_isPullback (IsPullback.of_hasPullback f g) x y h

instance {X Y Z : Type} [Finite X] [Finite Y] (f : X ⟶ Z) (g : Y ⟶ Z) : Finite (pullback f g) :=
  Finite.of_injective (fun q => (pullback.fst f g q, pullback.snd f g q))
    fun _ _ h => pullback_ext' (congrArg Prod.fst h) (congrArg Prod.snd h)

section
variable {X S : Type} (f : X ⟶ S) (t : pullback (pullback.snd f f) (pullback.fst f f))

abbrev pr₁₂ : pullback f f := pullback.fst (pullback.snd f f) (pullback.fst f f) t

abbrev pr₂₃ : pullback f f := pullback.snd (pullback.snd f f) (pullback.fst f f) t

lemma pr₁₃_fst :
    pullback.fst f f (SheafFormalism.pr₁₃ f t) = pullback.fst f f (pr₁₂ f t) := by
  change (SheafFormalism.pr₁₃ f ≫ pullback.fst f f) t = _
  rw [SheafFormalism.pr₁₃, pullback.lift_fst]
  rfl

lemma pr₁₃_snd :
    pullback.snd f f (SheafFormalism.pr₁₃ f t) = pullback.snd f f (pr₂₃ f t) := by
  change (SheafFormalism.pr₁₃ f ≫ pullback.snd f f) t = _
  rw [SheafFormalism.pr₁₃, pullback.lift_snd]
  rfl

lemma pr₂_eq_pr₂ : pullback.snd f f (pr₁₂ f t) = pullback.fst f f (pr₂₃ f t) := by
  change (pullback.fst (pullback.snd f f) (pullback.fst f f) ≫ pullback.snd f f) t =
    (pullback.snd (pullback.snd f f) (pullback.fst f f) ≫ pullback.fst f f) t
  rw [pullback.condition]

lemma diagonal_fst_apply (x : X) : pullback.fst f f (pullback.diagonal f x) = x := by
  change (pullback.diagonal f ≫ pullback.fst f f) x = x
  rw [pullback.diagonal_fst]
  rfl

lemma diagonal_snd_apply (x : X) : pullback.snd f f (pullback.diagonal f x) = x := by
  change (pullback.diagonal f ≫ pullback.snd f f) x = x
  rw [pullback.diagonal_snd]
  rfl

end

variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]

def Graph (γ : Γ) (p : pullback (toPt X) (toPt X)) : Type :=
  PLift (pullback.fst (toPt X) (toPt X) p = γ • pullback.snd (toPt X) (toPt X) p)

instance (γ : Γ) (p : pullback (toPt X) (toPt X)) : Subsingleton (Graph γ p) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

def graphKernel (γ : Γ) : qcohPts.D (pullback (toPt X) (toPt X)) :=
  fun p => ModuleCat.of ℚ (Graph γ p →₀ ℚ)

instance (p : pullback (toPt X) (toPt X)) :
    Subsingleton {x : X // pullback.diagonal (toPt X) x = p} :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext <| by
    have hx' := congrArg (pullback.fst (toPt X) (toPt X)) hx
    have hy' := congrArg (pullback.fst (toPt X) (toPt X)) hy
    rw [diagonal_fst_apply] at hx' hy'
    exact hx'.trans hy'.symm⟩

def graphOneEquiv (p : pullback (toPt X) (toPt X)) :
    Graph (1 : Γ) p ≃ {x : X // pullback.diagonal (toPt X) x = p} :=
  equivOfSubsingletonOfSubsingleton
    (fun ⟨h⟩ => ⟨pullback.fst (toPt X) (toPt X) p, pullback_ext' (diagonal_fst_apply _ _)
      (by rw [diagonal_snd_apply, h, one_smul])⟩)
    (fun ⟨x, hx⟩ => ⟨by subst hx; rw [diagonal_fst_apply, diagonal_snd_apply, one_smul]⟩)

def graphKernelOne : graphKernel (X := X) (1 : Γ) ≅ qcohPts.diagonalSheaf (toPt X) :=
  Pi.isoMk fun p => LinearEquiv.toModuleIso
    ((Finsupp.domLCongr (graphOneEquiv p)).trans (Finsupp.linearEquivFunOnFinite ℚ ℚ _))

abbrev GraphPair (γ γ' : Γ) (p : pullback (toPt X) (toPt X)) : Type :=
  Σ t : {t // SheafFormalism.pr₁₃ (toPt X) t = p},
    Graph γ (pr₁₂ (toPt X) t.1) × Graph γ' (pr₂₃ (toPt X) t.1)

instance (γ γ' : Γ) (p : pullback (toPt X) (toPt X)) : Subsingleton (GraphPair γ γ' p) :=
  ⟨fun ⟨⟨t, ht⟩, ⟨a⟩, ⟨b⟩⟩ ⟨⟨t', ht'⟩, ⟨a'⟩, ⟨b'⟩⟩ => by
    have h₁ := (pr₁₃_fst (toPt X) t).symm.trans ((congrArg _ ht).trans
      ((congrArg _ ht').symm.trans (pr₁₃_fst (toPt X) t')))
    have h₃ := (pr₁₃_snd (toPt X) t).symm.trans ((congrArg _ ht).trans
      ((congrArg _ ht').symm.trans (pr₁₃_snd (toPt X) t')))
    have h₂ : pullback.fst (toPt X) (toPt X) (pr₂₃ (toPt X) t) =
        pullback.fst (toPt X) (toPt X) (pr₂₃ (toPt X) t') := by rw [b, b', h₃]
    have h₂' : pullback.snd (toPt X) (toPt X) (pr₁₂ (toPt X) t) =
        pullback.snd (toPt X) (toPt X) (pr₁₂ (toPt X) t') := by
      rw [pr₂_eq_pr₂, pr₂_eq_pr₂, h₂]
    obtain rfl : t = t' := pullback_ext' (pullback_ext' h₁ h₂') (pullback_ext' h₂ h₃)
    rfl⟩

def graphMulEquiv (γ γ' : Γ) (p : pullback (toPt X) (toPt X)) :
    GraphPair γ γ' p ≃ Graph (γ * γ') p :=
  equivOfSubsingletonOfSubsingleton
    (fun ⟨⟨t, ht⟩, ⟨a⟩, ⟨b⟩⟩ => ⟨by
      subst ht
      rw [pr₁₃_fst, pr₁₃_snd, a, pr₂_eq_pr₂, b, mul_smul]⟩)
    (fun ⟨h⟩ =>
      let x := pullback.fst (toPt X) (toPt X) p
      let z := pullback.snd (toPt X) (toPt X) p
      let q₁ := (exists_pullback (f := toPt X) (g := toPt X) x (γ' • z) rfl)
      let q₂ := (exists_pullback (f := toPt X) (g := toPt X) (γ' • z) z rfl)
      have hq := q₁.choose_spec.2.trans q₂.choose_spec.1.symm
      let t := exists_pullback (f := pullback.snd (toPt X) (toPt X))
        (g := pullback.fst (toPt X) (toPt X)) q₁.choose q₂.choose hq
      have ht₁ : pr₁₂ (toPt X) t.choose = q₁.choose := t.choose_spec.1
      have ht₂ : pr₂₃ (toPt X) t.choose = q₂.choose := t.choose_spec.2
      ⟨⟨t.choose, pullback_ext' (by rw [pr₁₃_fst, ht₁, q₁.choose_spec.1])
          (by rw [pr₁₃_snd, ht₂, q₂.choose_spec.2])⟩,
        ⟨by rw [ht₁, q₁.choose_spec.1, q₁.choose_spec.2, ← mul_smul]; exact h⟩,
        ⟨by rw [ht₂, q₂.choose_spec.1, q₂.choose_spec.2]⟩⟩)

variable [Finite X]

def graphKernelMul (γ γ' : Γ) :
    graphKernel (X := X) (γ * γ') ≅
      ((qcohPts.convolution (toPt X)).obj (graphKernel γ)).obj (graphKernel γ') :=
  Pi.isoMk fun p =>
    letI := Fintype.ofFinite {t // SheafFormalism.pr₁₃ (toPt X) t = p}
    LinearEquiv.toModuleIso <|
      (Finsupp.domLCongr (graphMulEquiv γ γ' p).symm).trans <|
        (Finsupp.sigmaFinsuppLEquivPiFinsupp ℚ).trans <|
          LinearEquiv.piCongrRight fun t =>
            (finsuppTensorFinsupp' ℚ (Graph γ (pr₁₂ (toPt X) t.1))
              (Graph γ' (pr₂₃ (toPt X) t.1))).symm

def graphAction (Γ : Type) [Group Γ] (X : Type) [MulAction Γ X] [Finite X] :
    qcohPts.WeakGeometricAction Γ (toPt X) where
  kernel := graphKernel
  kernelOne := ⟨graphKernelOne⟩
  kernelMul γ γ' := ⟨graphKernelMul γ γ'⟩

def swapAction : qcohPts.WeakGeometricAction (Equiv.Perm Bool) (toPt Bool) :=
  graphAction (Equiv.Perm Bool) Bool

theorem swapAction_kernel_offDiagonal :
    ∃ p : pullback (toPt Bool) (toPt Bool),
      Nontrivial (swapAction.kernel (Equiv.swap true false) p) ∧
        Subsingleton (swapAction.kernel 1 p) := by
  obtain ⟨p, h₁, h₂⟩ := exists_pullback (f := toPt Bool) (g := toPt Bool) true false rfl
  have hs : Graph (Equiv.swap true false) p := ⟨by rw [h₁, h₂]; rfl⟩
  have ho : IsEmpty (Graph (1 : Equiv.Perm Bool) p) :=
    ⟨fun ⟨h⟩ => by rw [h₁, h₂] at h; exact Bool.noConfusion h⟩
  have : Nonempty (Graph (Equiv.swap true false) p) := ⟨hs⟩
  exact ⟨p, inferInstanceAs (Nontrivial (Graph (Equiv.swap true false) p →₀ ℚ)),
    inferInstanceAs (Subsingleton (Graph (1 : Equiv.Perm Bool) p →₀ ℚ))⟩


end RT.Witnesses.RepresentationTheory.GeometricLanglands.WeakGeometricAction
