import Canon.AlgebraicGeometry.Hitchin.Map
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.Hitchin.Map

section TrivialTorsor

variable (B : Scheme.{u}) (W : Type) [Group W] [Finite W]

/-- The trivial `W`-scheme `∐_W B → B`. -/
abbrev trivialTorsorV : Over B := Over.mk (Sigma.desc fun _ : W => 𝟙 B)

/-- `W` acting on `∐_W B` by left translation of the index. -/
def trivialTorsorρ : W →* End (trivialTorsorV B W) where
  toFun w := Over.homMk (Sigma.desc fun a => Sigma.ι (fun _ : W => B) (w * a))
    (Sigma.hom_ext _ _ fun a => by simp)
  map_one' := Over.OverMorphism.ext (Sigma.hom_ext _ _ fun a => by simp [End.one_def])
  map_mul' v w := Over.OverMorphism.ext (Sigma.hom_ext _ _ fun a => by
    simp [End.mul_def, mul_assoc])

/-- The trivial `W`-torsor `W × B = ∐_W B → B`, `W` acting by left translation. -/
abbrev trivialTorsor : Action (Over B) W where
  V := trivialTorsorV B W
  ρ := trivialTorsorρ B W

/-- The section `x ↦ (x, ι_a(π x))` of `(∐_W B) ×_B (∐_W B)`, the `a`-th sheet over the
second factor. -/
def trivialTorsorSheet (a : W) : (trivialTorsorV B W).left ⟶
    pullback (trivialTorsorV B W).hom (trivialTorsorV B W).hom :=
  pullback.lift (𝟙 _) ((trivialTorsorV B W).hom ≫ Sigma.ι (fun _ : W => B) a) (by simp)

omit [Group W] [Finite W] in
/-- Each summand of `∐_W B` is a section of `∐_W B → B`. -/
lemma ι_trivialTorsorV_hom (a : W) :
    Sigma.ι (fun _ : W => B) a ≫ (trivialTorsorV B W).hom = 𝟙 B := by simp

omit [Group W] [Finite W] in
lemma trivialTorsorSheet_fst (a : W) :
    trivialTorsorSheet B W a ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _

omit [Group W] [Finite W] in
lemma trivialTorsorSheet_snd (a : W) : trivialTorsorSheet B W a ≫ pullback.snd _ _ =
    (trivialTorsorV B W).hom ≫ Sigma.ι (fun _ : W => B) a := pullback.lift_snd _ _ _

omit [Group W] [Finite W] in
/-- The `a`-th sheet is the pull-back of the `a`-th summand along the second projection. -/
lemma isPullback_trivialTorsorSheet (a : W) :
    IsPullback (trivialTorsorSheet B W a) (trivialTorsorV B W).hom (pullback.snd _ _)
      (Sigma.ι (fun _ : W => B) a) := by
  have hι := ι_trivialTorsorV_hom B W a
  refine IsPullback.of_isLimit' ⟨trivialTorsorSheet_snd B W a⟩ (PullbackCone.IsLimit.mk _
    (fun t => t.fst ≫ pullback.fst _ _) (fun t => ?_) (fun t => ?_) (fun t k hk _ => ?_))
  · have ht := t.condition
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, trivialTorsorSheet_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, trivialTorsorSheet_snd, pullback.condition_assoc,
        reassoc_of% ht, reassoc_of% hι]
      exact ht.symm
  · have ht := t.condition
    rw [Category.assoc, pullback.condition, reassoc_of% ht, hι, Category.comp_id]
  · rw [← hk, Category.assoc, trivialTorsorSheet_fst, Category.comp_id]

/-- The trivial `W`-torsor `∐_W B → B` is a `W`-torsor: surjective, flat, locally of finite
presentation (the identity on each summand), and the shear map
`∐_W ∐_W B → (∐_W B) ×_B (∐_W B)`, `(w, x) ↦ (w · x, x)`, an isomorphism. -/
theorem isFiniteGroupTorsor_trivialTorsor : IsFiniteGroupTorsor (trivialTorsor B W) := by
  have hι := ι_trivialTorsorV_hom B W
  have hsec : Surjective (trivialTorsorV B W).hom :=
    ⟨fun x => ⟨(Sigma.ι (fun _ : W => B) 1).base x, by
      rw [← Scheme.Hom.comp_apply, hι 1]; rfl⟩⟩
  have := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := @LocallyOfFinitePresentation) (Q := @RingHom.FinitePresentation)
  refine ⟨hsec, inferInstanceAs (Flat (Sigma.desc fun _ : W => 𝟙 B)),
    IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance, ?_⟩
  obtain ⟨hc⟩ := FinitaryPreExtensive.isUniversal_finiteCoproducts
    (coproductIsCoproduct (fun _ : W => B)) (Cofan.mk _ (trivialTorsorSheet B W))
    (Discrete.natTrans fun _ => (trivialTorsorV B W).hom) (pullback.snd _ _)
    (by ext ⟨a⟩; exact (isPullback_trivialTorsorSheet B W a).w.symm)
    (NatTrans.Equifibered.of_discrete _) (fun ⟨a⟩ => isPullback_trivialTorsorSheet B W a)
  obtain ⟨inv, hfac⟩ : ∃ inv : pullback (trivialTorsorV B W).hom (trivialTorsorV B W).hom ⟶
      ∐ fun _ : W => (trivialTorsorV B W).left, ∀ a, trivialTorsorSheet B W a ≫ inv =
        Sigma.desc fun b => Sigma.ι (fun _ : W => B) a ≫
          Sigma.ι (fun _ : W => (trivialTorsorV B W).left) (b * a⁻¹) :=
    ⟨Cofan.IsColimit.desc hc _, fun a => Cofan.IsColimit.fac hc _ a⟩
  have hinv : ∀ a b, Sigma.ι (fun _ : W => B) b ≫ trivialTorsorSheet B W a ≫ inv =
      Sigma.ι (fun _ : W => B) a ≫
        Sigma.ι (fun _ : W => (trivialTorsorV B W).left) (b * a⁻¹) := fun a b => by
    rw [hfac, Sigma.ι_desc]
  have hsheet : ∀ a b, Sigma.ι (fun _ : W => B) b ≫ trivialTorsorSheet B W a =
      pullback.lift (Sigma.ι (fun _ : W => B) b) (Sigma.ι (fun _ : W => B) a)
        (by exact (hι _).trans (hι _).symm) := fun a b => by
    apply pullback.hom_ext
    · rw [Category.assoc, trivialTorsorSheet_fst, pullback.lift_fst]
      erw [Category.comp_id]
    · rw [Category.assoc, trivialTorsorSheet_snd, reassoc_of% (hι b), pullback.lift_snd]
  have hshear : ∀ w c, Sigma.ι (fun _ : W => B) c ≫
      Sigma.ι (fun _ : W => (trivialTorsorV B W).left) w ≫ shearMap (trivialTorsor B W) =
      pullback.lift (Sigma.ι (fun _ : W => B) (w * c)) (Sigma.ι (fun _ : W => B) c)
        (by exact (hι _).trans (hι _).symm) := fun w c => by
    apply pullback.hom_ext
    · rw [shearMap]
      simp only [Category.assoc]
      rw [Sigma.ι_desc_assoc, pullback.lift_fst, pullback.lift_fst]
      change Sigma.ι _ c ≫ Sigma.desc _ = _
      rw [Sigma.ι_desc]
    · rw [shearMap]
      simp only [Category.assoc]
      rw [Sigma.ι_desc_assoc, pullback.lift_snd, pullback.lift_snd]
      erw [Category.comp_id]
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply Sigma.hom_ext; intro w
    apply Sigma.hom_ext; intro c
    have h1 := congrArg (· ≫ inv) (hshear w c)
    simp only [Category.assoc] at h1
    rw [h1, ← hsheet c (w * c), Category.assoc, hinv, mul_inv_cancel_right]
    erw [Category.comp_id]
  · apply Cofan.IsColimit.hom_ext hc; intro a
    apply Sigma.hom_ext; intro b
    erw [Category.comp_id]
    rw [cofan_mk_inj]
    have h3 := congrArg (· ≫ shearMap (trivialTorsor B W)) (hinv a b)
    simp only [Category.assoc] at h3
    rw [h3, hshear, hsheet, inv_mul_cancel_right]

/-- A genuine `S₂`-torsor: the trivial torsor `S₂ × Spec ℚ = Spec ℚ ⊔ Spec ℚ → Spec ℚ`, `S₂`
permuting the two points (left translation of the index); surjective, flat, locally of finite
presentation, shear map an isomorphism. -/
theorem s2Torsor :
    IsFiniteGroupTorsor (trivialTorsor (Spec (CommRingCat.of ℚ)) (Equiv.Perm (Fin 2))) :=
  isFiniteGroupTorsor_trivialTorsor _ _

end TrivialTorsor

end RT.Witnesses.AlgebraicGeometry.Hitchin.Map
