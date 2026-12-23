/-
Tests for the duality between a braided tensor category and its braiding reverse.
-/
import Canon.Lemmas.BraidedDualizability.VectCenterUnique
import Canon.PrTensor.CentralStructure
import Canon.Published2.BraidedDual

/-!
# Tests for `Published2.BraidedDual`

* The evaluation and the coevaluation are the tensor category `A`, and on the objects `a ⊠ a'` their
  central functor is that of the identity 1-morphism of `A`.
* Each is the only central algebra with this property, up to isomorphism.
-/

namespace Published2.BraidedDual.Test

universe u

open CategoryTheory MonoidalCategory PrTensor

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k] {A P : BrTensCat k}

/-- The tensor category of the evaluation is `A`. -/
theorem evaluation_toTensCat (T : BrTensCat.Product A A.bop P) :
    (evaluation T).toTensCat = A.toTensCat :=
  rfl

/-- The tensor category of the coevaluation is `A`. -/
theorem coevaluation_toTensCat (T : BrTensCat.Product A.bop A P) :
    (coevaluation T).toTensCat = A.toTensCat :=
  rfl

section

variable {D : Type*} [Category D] [MonoidalCategory D]

private theorem left_nat {c c' r : D} (g : c ⟶ c') (e : r ⟶ 𝟙_ D) {j : r ⟶ r} (hj : j = 𝟙 r) :
    (g ⊗ₘ j) ≫ c' ◁ e ≫ (ρ_ c').hom = (c ◁ e ≫ (ρ_ c).hom) ≫ g := by
  subst hj
  rw [tensorHom_id, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

private theorem right_nat {c c' r : D} (g : c ⟶ c') (e : r ⟶ 𝟙_ D) {j : r ⟶ r} (hj : j = 𝟙 r) :
    (j ⊗ₘ g) ≫ e ▷ c' ≫ (λ_ c').hom = (e ▷ c ≫ (λ_ c).hom) ≫ g := by
  subst hj
  rw [id_tensorHom, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

private theorem left_one {c r : D} (u : 𝟙_ D ⟶ c) (v : 𝟙_ D ⟶ r) (e : r ⟶ 𝟙_ D)
    (hv : v ≫ e = 𝟙 _) {j : c ⟶ c} {p : r ⟶ r} (hj : j = 𝟙 c) (hp : p = 𝟙 r) :
    (((λ_ (𝟙_ D)).inv ≫ (u ⊗ₘ v)) ≫ (j ⊗ₘ p)) ≫ c ◁ e ≫ (ρ_ c).hom = u := by
  subst hj hp
  rw [id_tensorHom, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.assoc,
    tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hv,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, rightUnitor_naturality, ← unitors_equal,
    Iso.inv_hom_id_assoc]

private theorem right_one {c r : D} (u : 𝟙_ D ⟶ c) (v : 𝟙_ D ⟶ r) (e : r ⟶ 𝟙_ D)
    (hv : v ≫ e = 𝟙 _) {j : c ⟶ c} {p : r ⟶ r} (hj : j = 𝟙 c) (hp : p = 𝟙 r) :
    (((λ_ (𝟙_ D)).inv ≫ (v ⊗ₘ u)) ≫ (p ⊗ₘ j)) ≫ e ▷ c ≫ (λ_ c).hom = u := by
  subst hj hp
  rw [id_tensorHom, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.assoc,
    tensorHom_def', Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hv,
    MonoidalCategory.id_whiskerRight, Category.id_comp, leftUnitor_naturality,
    Iso.inv_hom_id_assoc]

private theorem counit {E : Type*} [Category E] [MonoidalCategory E] (F : E ⥤ D) [F.Monoidal]
    {q : 𝟙_ E ⊗ 𝟙_ E ⟶ 𝟙_ E} (hq : q = (λ_ (𝟙_ E)).hom) :
    Functor.LaxMonoidal.μ F (𝟙_ E) (𝟙_ E) ≫ F.map q ≫ Functor.OplaxMonoidal.η F =
      (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) ≫ (λ_ (𝟙_ D)).hom := by
  subst hq
  simp only [Functor.Monoidal.map_leftUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    tensorHom_def, leftUnitor_naturality]

variable [BraidedCategory D]

private theorem tensorμ_left (a b : D) :
    tensorμ a (𝟙_ D) b (𝟙_ D) ≫ (a ⊗ b) ◁ (λ_ (𝟙_ D)).hom ≫ (ρ_ (a ⊗ b)).hom =
      ((ρ_ a).hom ⊗ₘ (ρ_ b).hom) := by
  simp only [tensorμ, braiding_tensorUnit_left]
  monoidal

private theorem tensorμ_right (a b : D) :
    tensorμ (𝟙_ D) a (𝟙_ D) b ≫ (λ_ (𝟙_ D)).hom ▷ (a ⊗ b) ≫ (λ_ (a ⊗ b)).hom =
      ((λ_ a).hom ⊗ₘ (λ_ b).hom) := by
  simp only [tensorμ, braiding_tensorUnit_right]
  monoidal

private theorem left_mul {a b c r s : D} (m : a ⊗ b ⟶ c) (n : r ⊗ r ⟶ s) (e : r ⟶ 𝟙_ D)
    {j : c ⟶ c} {p : s ⟶ r} (hj : j = 𝟙 c) (hn : n ≫ p ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom) :
    ((tensorμ a r b r ≫ (m ⊗ₘ n)) ≫ (j ⊗ₘ p)) ≫ c ◁ e ≫ (ρ_ c).hom =
      ((a ◁ e ≫ (ρ_ a).hom) ⊗ₘ (b ◁ e ≫ (ρ_ b).hom)) ≫ m := by
  subst hj
  have i : (𝟙 a ⊗ₘ 𝟙 b) = 𝟙 (a ⊗ b) := by simp
  have h₁ : (m ⊗ₘ n) ≫ (𝟙 c ⊗ₘ p) ≫ c ◁ e ≫ (ρ_ c).hom =
      ((𝟙 a ⊗ₘ 𝟙 b) ⊗ₘ (e ⊗ₘ e)) ≫ (a ⊗ b) ◁ (λ_ (𝟙_ D)).hom ≫ (ρ_ (a ⊗ b)).hom ≫ m := by
    rw [← rightUnitor_naturality, i]
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id, hn]
  rw [Category.assoc, Category.assoc, h₁, ← tensorμ_natural_assoc,
    reassoc_of% (tensorμ_left a b)]
  simp only [id_tensorHom, tensorHom_comp_tensorHom_assoc]

private theorem right_mul {a b c r s : D} (m : a ⊗ b ⟶ c) (n : r ⊗ r ⟶ s) (e : r ⟶ 𝟙_ D)
    {j : c ⟶ c} {p : s ⟶ r} (hj : j = 𝟙 c) (hn : n ≫ p ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom) :
    ((tensorμ r a r b ≫ (n ⊗ₘ m)) ≫ (p ⊗ₘ j)) ≫ e ▷ c ≫ (λ_ c).hom =
      ((e ▷ a ≫ (λ_ a).hom) ⊗ₘ (e ▷ b ≫ (λ_ b).hom)) ≫ m := by
  subst hj
  have i : (𝟙 a ⊗ₘ 𝟙 b) = 𝟙 (a ⊗ b) := by simp
  have h₁ : (n ⊗ₘ m) ≫ (p ⊗ₘ 𝟙 c) ≫ e ▷ c ≫ (λ_ c).hom =
      ((e ⊗ₘ e) ⊗ₘ (𝟙 a ⊗ₘ 𝟙 b)) ≫ (λ_ (𝟙_ D)).hom ▷ (a ⊗ b) ≫ (λ_ (a ⊗ b)).hom ≫ m := by
    rw [← leftUnitor_naturality, i]
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id, hn]
  rw [Category.assoc, Category.assoc, h₁, ← tensorμ_natural_assoc,
    reassoc_of% (tensorμ_right a b)]
  simp only [tensorHom_id, tensorHom_comp_tensorHom_assoc]

end

variable {X Y : BrTensCat k} {W : Type*} [Category W] [MonoidalCategory W] {C : TensCat k}
  {G : W ⥤ Center C.carrier} [G.Monoidal] {L : X.carrier ⥤ Center C.carrier}
  {R : Y.bop.carrier ⥤ Center C.carrier} {_ : L.Braided} {_ : R.Braided}
  {hL : IsCocontinuousLinear k (L ⋙ Center.forget C.carrier)}
  {hR : IsCocontinuousLinear k (R ⋙ Center.forget C.carrier)}
  {h : ∀ x y, TensorCat.Centralize (L.obj x) (R.obj y)}

private theorem exists_left_iso :
    ∃ i : (CentralPair.centralAlg C L R hL hR h).left ≅ L, NatTrans.IsMonoidal i.hom :=
  ⟨NatIso.ofComponents
    (fun x => whiskerLeftIso (L.obj x) (Functor.Monoidal.εIso R).symm ≪≫ ρ_ (L.obj x))
    (fun f => left_nat (L.map f) (Functor.OplaxMonoidal.η R) (R.map_id _)),
  { unit := left_one (Functor.LaxMonoidal.ε L) (Functor.LaxMonoidal.ε R)
      (Functor.OplaxMonoidal.η R) (Functor.Monoidal.ε_η R) (L.map_id _) (R.map_id _)
    tensor := fun x x' => left_mul (Functor.LaxMonoidal.μ L x x')
      (Functor.LaxMonoidal.μ R (𝟙_ _) (𝟙_ _)) (Functor.OplaxMonoidal.η R) (L.map_id _)
      (counit R (by first | rfl | exact unitors_equal.symm)) }⟩

private theorem exists_right_iso :
    ∃ i : (CentralPair.centralAlg C L R hL hR h).right ≅ R, NatTrans.IsMonoidal i.hom :=
  ⟨NatIso.ofComponents
    (fun y => whiskerRightIso (Functor.Monoidal.εIso L).symm (R.obj y) ≪≫ λ_ (R.obj y))
    (fun f => right_nat (R.map f) (Functor.OplaxMonoidal.η L) (L.map_id _)),
  { unit := right_one (Functor.LaxMonoidal.ε R) (Functor.LaxMonoidal.ε L)
      (Functor.OplaxMonoidal.η L) (Functor.Monoidal.ε_η L) (R.map_id _) (L.map_id _)
    tensor := fun y y' => right_mul (Functor.LaxMonoidal.μ R y y')
      (Functor.LaxMonoidal.μ L (𝟙_ _) (𝟙_ _)) (Functor.OplaxMonoidal.η L) (R.map_id _)
      (counit L (by first | rfl | exact unitors_equal.symm)) }⟩

private theorem exists_left_comp_iso {F : W ⥤ X.carrier} [F.Monoidal]
    (H : ∃ e : F ⋙ L ≅ G, NatTrans.IsMonoidal e.hom) :
    ∃ e : F ⋙ (CentralPair.centralAlg C L R hL hR h).left ≅ G, NatTrans.IsMonoidal e.hom := by
  obtain ⟨e, he⟩ := H
  obtain ⟨i, hi⟩ : ∃ i : (CentralPair.centralAlg C L R hL hR h).left ≅ L,
    NatTrans.IsMonoidal i.hom := exists_left_iso
  exact ⟨Functor.isoWhiskerLeft F i ≪≫ e, inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft F i.hom ≫ e.hom))⟩

private theorem exists_right_comp_iso {F : W ⥤ Y.bop.carrier} [F.Monoidal]
    (H : ∃ e : F ⋙ R ≅ G, NatTrans.IsMonoidal e.hom) :
    ∃ e : F ⋙ (CentralPair.centralAlg C L R hL hR h).right ≅ G, NatTrans.IsMonoidal e.hom := by
  obtain ⟨e, he⟩ := H
  obtain ⟨i, hi⟩ : ∃ i : (CentralPair.centralAlg C L R hL hR h).right ≅ R,
    NatTrans.IsMonoidal i.hom := exists_right_iso
  exact ⟨Functor.isoWhiskerLeft F i ≪≫ e, inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft F i.hom ≫ e.hom))⟩

/-- On the objects `a ⊠ a'` the central functor of the evaluation is that of the regular central
algebra of `A`, the identity 1-morphism. -/
theorem exists_evaluation_iso (T : BrTensCat.Product A A.bop P) :
    ∃ e : T.functor ⋙ (evaluation T).left ≅ (CentralAlg.regular A).functor,
      NatTrans.IsMonoidal e.hom :=
  exists_left_comp_iso (Checks.exists_braided_of_centralAlg T
    (CentralAlg.regular A)).choose_spec.choose_spec.2

/-- On the objects `a ⊠ a'` the central functor of the coevaluation is the same. -/
theorem exists_coevaluation_iso (T : BrTensCat.Product A.bop A P) :
    ∃ e : T.functor ⋙ (coevaluation T).right ≅ (CentralAlg.regular A).functor,
      NatTrans.IsMonoidal e.hom :=
  exists_right_comp_iso (Checks.exists_braided_of_centralAlg _
    (CentralAlg.regular A)).choose_spec.choose_spec.2

private theorem isCocontinuousLinear_left {C : TensCat k} (s : CentralStructure X Y C) :
    IsCocontinuousLinear k (((Prod.sectL X.carrier (𝟙_ Y.bop.carrier)) ⋙ s.functor) ⋙
      Center.forget C.carrier) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) (s.isCocontinuousBilinear.2 (𝟙_ _))

private theorem isCocontinuousLinear_right {C : TensCat k} (s : CentralStructure X Y C) :
    IsCocontinuousLinear k (((Prod.sectR (𝟙_ X.carrier) Y.bop.carrier) ⋙ s.functor) ⋙
      Center.forget C.carrier) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) (s.isCocontinuousBilinear.1 (𝟙_ _))

private theorem exists_vect_iso {C : TensCat k}
    {F F' : (BrTensCat.vect k).bop.carrier ⥤ Center C.carrier} [m : F.Monoidal] [m' : F'.Monoidal]
    (hF : IsCocontinuousLinear k (F ⋙ Center.forget C.carrier))
    (hF' : IsCocontinuousLinear k (F' ⋙ Center.forget C.carrier)) :
    ∃ b : F ≅ F', NatTrans.IsMonoidal b.hom :=
  @BraidedDualizability.exists_monoidal_natIso_center k _ C F F' m m' hF hF'

/-- Two central structures over `X` and `Y` on a tensor category whose restrictions to `X` and to
`Y` are isomorphic are isomorphic. -/
private theorem exists_iso_of_sections {C : TensCat k} (s t : CentralStructure X Y C)
    (a : ∃ a : Prod.sectL X.carrier (𝟙_ Y.bop.carrier) ⋙ s.functor ≅
      Prod.sectL X.carrier (𝟙_ Y.bop.carrier) ⋙ t.functor, NatTrans.IsMonoidal a.hom)
    (b : ∃ b : Prod.sectR (𝟙_ X.carrier) Y.bop.carrier ⋙ s.functor ≅
      Prod.sectR (𝟙_ X.carrier) Y.bop.carrier ⋙ t.functor, NatTrans.IsMonoidal b.hom) :
    ∃ e : s.functor ≅ t.functor, NatTrans.IsMonoidal e.hom := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  exact BraidedDualizability.exists_monoidal_natIso_of_sections s.isProdBraided t.isProdBraided a b

/-- Two functors from a product to the centre of a tensor category that agree on pairs are
isomorphic. -/
private theorem exists_iso_of_restrict {A₁ A₂ Q : BrTensCat k} (T : BrTensCat.Product A₁ A₂ Q)
    {C : TensCat k} {F F' : Q.carrier ⥤ Center C.carrier} [F.Monoidal] [F'.Monoidal]
    (hF : IsCocontinuousLinear k (F ⋙ Center.forget C.carrier))
    (hF' : IsCocontinuousLinear k (F' ⋙ Center.forget C.carrier))
    {G : A₁.carrier × A₂.carrier ⥤ Center C.carrier} [G.Monoidal]
    (H : ∃ e : T.functor ⋙ F ≅ G, NatTrans.IsMonoidal e.hom)
    (H' : ∃ e : T.functor ⋙ F' ≅ G, NatTrans.IsMonoidal e.hom) :
    ∃ a : F ≅ F', NatTrans.IsMonoidal a.hom := by
  obtain ⟨e, he⟩ := H
  obtain ⟨e', he'⟩ := H'
  obtain ⟨a, ha, -⟩ := Checks.existsUnique_iso_of_restrict_iso (B := A₂.bop) T hF hF' (e ≪≫ e'.symm)
  have h₁ : Functor.whiskerLeft T.functor a.hom = e.hom ≫ e'.inv := NatTrans.ext (funext ha)
  exact ⟨a, Checks.isMonoidal_of_restrict (B := A₂.bop) T hF hF' a.hom
    (h₁ ▸ inferInstanceAs (NatTrans.IsMonoidal (e.hom ≫ e'.inv)))⟩

/-- The evaluation is determined by this: a central structure over `A ⊠ Aᵇᵒᵖ` and `Vect` on the
tensor category `A` with the same central functor on the objects `a ⊠ a'` is isomorphic to it. -/
theorem exists_iso_evaluation (T : BrTensCat.Product A A.bop P)
    (s : CentralStructure P (BrTensCat.vect k) (CentralAlg.regular A).toTensCat)
    (H : ∃ e : T.functor ⋙ Prod.sectL P.carrier (𝟙_ (BrTensCat.vect k).bop.carrier) ⋙ s.functor ≅
      (CentralAlg.regular A).functor, NatTrans.IsMonoidal e.hom) :
    ∃ e : s.functor ≅ (evaluation T).functor, NatTrans.IsMonoidal e.hom := by
  let t : CentralStructure P (BrTensCat.vect k) (CentralAlg.regular A).toTensCat :=
    { functor := (evaluation T).functor
      monoidal := (evaluation T).monoidal
      isProdBraided := (evaluation T).isProdBraided
      isCocontinuousBilinear := (evaluation T).isCocontinuousBilinear }
  exact exists_iso_of_sections s t
    (exists_iso_of_restrict T (isCocontinuousLinear_left s) (isCocontinuousLinear_left t) H
      (exists_evaluation_iso T))
    (exists_vect_iso (isCocontinuousLinear_right s) (isCocontinuousLinear_right t))

/-- The coevaluation is determined in the same way. -/
theorem exists_iso_coevaluation (T : BrTensCat.Product A.bop A P)
    (s : CentralStructure (BrTensCat.vect k) P (CentralAlg.regular A).toTensCat)
    (H : ∃ e : T.functor ⋙ Prod.sectR (𝟙_ (BrTensCat.vect k).carrier) P.bop.carrier ⋙ s.functor ≅
      (CentralAlg.regular A).functor, NatTrans.IsMonoidal e.hom) :
    ∃ e : s.functor ≅ (coevaluation T).functor, NatTrans.IsMonoidal e.hom := by
  let t : CentralStructure (BrTensCat.vect k) P (CentralAlg.regular A).toTensCat :=
    { functor := (coevaluation T).functor
      monoidal := (coevaluation T).monoidal
      isProdBraided := (coevaluation T).isProdBraided
      isCocontinuousBilinear := (coevaluation T).isCocontinuousBilinear }
  exact exists_iso_of_sections s t
    (exists_vect_iso (isCocontinuousLinear_left s) (isCocontinuousLinear_left t))
    (exists_iso_of_restrict (Links.PrTensor.bopProduct T) (isCocontinuousLinear_right s)
      (isCocontinuousLinear_right t) H (exists_coevaluation_iso T))

end Published2.BraidedDual.Test
