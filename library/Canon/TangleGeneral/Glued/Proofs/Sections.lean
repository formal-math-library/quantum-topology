import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.TangleGeneral.Glued.Proofs.Family

/-!
# Sections glued from two maps and a family over the common part

Let `L` and `R` cover a simplicial set `P`, let `T` be their common part and let `π : W ⟶ T` carry
two maps `p`, `q` to a Kan complex `E` such that `(π, p)` and `(π, q)` are trivial fibrations.
The space of glued sections consists of a map `f : L ⟶ E`, a map `g : R ⟶ E` and a section `w` of
`π` with `p w = f` and `q w = g` on `T`, all in families.  When the inclusion of a vertex `x` of
`L` into `P` is anodyne, which holds when `P` is weakly contractible, the value of `f` at `x` is a
trivial fibration from glued sections to `E`: the glued sections are the sections of the Kan
fibration of triples over `P`.

## Main definitions

* `TangleGeneral.Glued.gluedSections`: the space of glued sections.
* `TangleGeneral.Glued.evalLeft`: the value at a vertex of `L`.

## Main results

* `TangleGeneral.Glued.rlp_evalLeft`
* `TangleGeneral.Glued.isWeakEquivalence_evalLeft`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {P W E : SSet.{u}} {L R T : P.Subcomplex} (hTL : T ≤ L) (hTR : T ≤ R)
  (π : W ⟶ (T : SSet.{u})) (p q : W ⟶ E)

/-- The product in which glued sections lie: two families of maps and one of lifts. -/
abbrev gluedAmbient (L R T : P.Subcomplex) (W E : SSet.{u}) : SSet.{u} :=
  (ihom (L : SSet.{u})).obj E ⊗ ((ihom (R : SSet.{u})).obj E ⊗ (ihom (T : SSet.{u})).obj W)

/-- The families of two maps and a section of `π` with these two as its images by `p` and `q`. -/
def gluedSections : (gluedAmbient L R T W E).Subcomplex where
  obj l := {z |
    (snd _ _ ≫ snd _ _ ≫ (ihom (T : SSet.{u})).map π).app l z =
      (SSet.const (SSet.diagramVertex (𝟙 (T : SSet.{u}))) : gluedAmbient L R T W E ⟶ _).app l z ∧
    (snd _ _ ≫ snd _ _ ≫ (ihom (T : SSet.{u})).map p).app l z =
      (fst _ _ ≫ (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hTL)).app E).app l z ∧
    (snd _ _ ≫ snd _ _ ≫ (ihom (T : SSet.{u})).map q).app l z =
      (snd _ _ ≫ fst _ _ ≫ (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hTR)).app E).app l z}
  map {l l'} θ z hz := by
    have aux : ∀ {Y : SSet.{u}} (a b : gluedAmbient L R T W E ⟶ Y),
        a.app l z = b.app l z →
          a.app l' ((gluedAmbient L R T W E).map θ z) =
            b.app l' ((gluedAmbient L R T W E).map θ z) := fun a b h => by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]
    exact ⟨aux _ _ hz.1, aux _ _ hz.2.1, aux _ _ hz.2.2⟩

/-- The value of the map on `L` at a vertex. -/
def evalLeft (x : (L : SSet.{u}) _⦋0⦌) : (gluedSections hTL hTR π p q : SSet.{u}) ⟶ E :=
  (gluedSections hTL hTR π p q).ι ≫ fst _ _ ≫ SSet.evalAt E x

variable {hTL hTR π p q} {A B : SSet.{u}}

/-- A map of families of maps, evaluated at a vertex, is its uncurried map at that vertex. -/
theorem comp_evalAt {K : SSet.{u}} (g : A ⟶ (ihom K).obj E) (k : K _⦋0⦌) :
    g ≫ SSet.evalAt E k = lift (SSet.const k) (𝟙 A) ≫ uncurry g := by
  rw [SSet.evalAt, uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Maps which agree on glued sections agree after a map to them. -/
theorem comp_gluedSections_eq {Y : SSet.{u}} (φ : A ⟶ (gluedSections hTL hTR π p q : SSet.{u}))
    {a b : gluedAmbient L R T W E ⟶ Y}
    (h : ∀ l z, z ∈ (gluedSections hTL hTR π p q).obj l → a.app l z = b.app l z) :
    φ ≫ (gluedSections hTL hTR π p q).ι ≫ a = φ ≫ (gluedSections hTL hTR π p q).ι ≫ b :=
  SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => h l _ (φ.app l x).2

/-- A map to the ambient product with the three conditions lands in glued sections. -/
theorem range_le_gluedSections {g : A ⟶ gluedAmbient L R T W E}
    (h₁ : g ≫ snd _ _ ≫ snd _ _ ≫ (ihom (T : SSet.{u})).map π =
      g ≫ SSet.const (SSet.diagramVertex (𝟙 (T : SSet.{u}))))
    (h₂ : g ≫ snd _ _ ≫ snd _ _ ≫ (ihom (T : SSet.{u})).map p =
      g ≫ fst _ _ ≫ (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hTL)).app E)
    (h₃ : g ≫ snd _ _ ≫ snd _ _ ≫ (ihom (T : SSet.{u})).map q =
      g ≫ snd _ _ ≫ fst _ _ ≫ (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hTR)).app E) :
    SSet.Subcomplex.range g ≤ gluedSections hTL hTR π p q := by
  rintro l - ⟨a, rfl⟩
  have aux : ∀ {Y : SSet.{u}} {f f' : gluedAmbient L R T W E ⟶ Y},
      g ≫ f = g ≫ f' → f.app l (g.app l a) = f'.app l (g.app l a) := fun h => by
    rw [← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply]
  exact ⟨aux h₁, aux h₂, aux h₃⟩

/-- Two maps and a lift on the products with `L`, `R` and `T` give a triple over the projection. -/
theorem exists_triple_of_maps (f : (L : SSet.{u}) ⊗ A ⟶ E) (g : (R : SSet.{u}) ⊗ A ⟶ E)
    (w : (T : SSet.{u}) ⊗ A ⟶ W) (h₁ : w ≫ π = fst _ _)
    (h₂ : w ≫ p = SSet.Subcomplex.homOfLE hTL ▷ A ≫ f)
    (h₃ : w ≫ q = SSet.Subcomplex.homOfLE hTR ▷ A ≫ g) :
    ∃ t : Triple hTL hTR π p q (fst P A),
      (∀ l z h, t.left.app l ⟨z, h⟩ = f.app l (⟨z.1, h⟩, z.2)) ∧
      (∀ l z h, t.right.app l ⟨z, h⟩ = g.app l (⟨z.1, h⟩, z.2)) ∧
      ∀ l z h, t.middle.app l ⟨z, h⟩ = w.app l (⟨z.1, h⟩, z.2) := by
  let part : ∀ S : P.Subcomplex, (S.preimage (fst P A) : SSet.{u}) ⟶ (S : SSet.{u}) ⊗ A :=
    fun S => lift (S.fromPreimage (fst P A)) ((S.preimage (fst P A)).ι ≫ snd P A)
  exact ⟨{
    left := part L ≫ f
    right := part R ≫ g
    middle := part T ≫ w
    middle_π := by rw [Category.assoc, h₁, lift_fst]
    middle_p := fun l x hx =>
      ConcreteCategory.congr_hom (NatTrans.congr_app h₂ l)
        ((⟨x.1, hx⟩, x.2) : ((T : SSet.{u}) ⊗ A).obj l)
    middle_q := fun l x hx =>
      ConcreteCategory.congr_hom (NatTrans.congr_app h₃ l)
        ((⟨x.1, hx⟩, x.2) : ((T : SSet.{u}) ⊗ A).obj l) },
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The three uncurried maps of a map to glued sections form a triple over the projection. -/
theorem exists_triple (φ : A ⟶ (gluedSections hTL hTR π p q : SSet.{u})) :
    ∃ t : Triple hTL hTR π p q (fst P A),
      (∀ l z h, t.left.app l ⟨z, h⟩ = (uncurry (φ ≫ (gluedSections hTL hTR π p q).ι ≫
        fst _ _)).app l
        (⟨z.1, h⟩, z.2)) ∧
      (∀ l z h, t.right.app l ⟨z, h⟩ = (uncurry (φ ≫ (gluedSections hTL hTR π p q).ι ≫ snd _ _ ≫
        fst _ _)).app l (⟨z.1, h⟩, z.2)) ∧
      ∀ l z h, t.middle.app l ⟨z, h⟩ = (uncurry (φ ≫ (gluedSections hTL hTR π p q).ι ≫ snd _ _ ≫
        snd _ _)).app l (⟨z.1, h⟩, z.2) := by
  let φ₁ := φ ≫ (gluedSections hTL hTR π p q).ι ≫ fst _ _
  let φ₂ := φ ≫ (gluedSections hTL hTR π p q).ι ≫ snd _ _ ≫ fst _ _
  let φ₃ := φ ≫ (gluedSections hTL hTR π p q).ι ≫ snd _ _ ≫ snd _ _
  have e₁ : φ₃ ≫ (ihom (T : SSet.{u})).map π =
      SSet.const (SSet.diagramVertex (𝟙 (T : SSet.{u}))) := by
    simp only [φ₃, Category.assoc]
    rw [comp_gluedSections_eq φ fun l z hz => hz.1, SSet.comp_const, SSet.comp_const]
  have e₂ : φ₃ ≫ (ihom (T : SSet.{u})).map p =
      φ₁ ≫ (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hTL)).app E := by
    simp only [φ₁, φ₃, Category.assoc]
    exact comp_gluedSections_eq φ fun l z hz => hz.2.1
  have e₃ : φ₃ ≫ (ihom (T : SSet.{u})).map q =
      φ₂ ≫ (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hTR)).app E := by
    simp only [φ₂, φ₃, Category.assoc]
    exact comp_gluedSections_eq φ fun l z hz => hz.2.2
  have h₁ : uncurry φ₃ ≫ π = fst _ _ := by
    rw [← uncurry_natural_right, e₁, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from A),
      uncurry_natural_left, ← SSet.yonedaEquiv_symm_zero, SSet.diagramVertex,
      Equiv.symm_apply_apply, uncurry_curry, Category.comp_id, whiskerLeft_fst]
  have h₂ : uncurry φ₃ ≫ p = SSet.Subcomplex.homOfLE hTL ▷ A ≫ uncurry φ₁ := by
    rw [← uncurry_natural_right, e₂, uncurry_pre_app]
  have h₃ : uncurry φ₃ ≫ q = SSet.Subcomplex.homOfLE hTR ▷ A ≫ uncurry φ₂ := by
    rw [← uncurry_natural_right, e₃, uncurry_pre_app]
  exact exists_triple_of_maps _ _ _ h₁ h₂ h₃

/-- A triple over the projection gives a map to glued sections with the same three uncurried
maps. -/
theorem exists_hom (t : Triple hTL hTR π p q (fst P A)) :
    ∃ φ : A ⟶ (gluedSections hTL hTR π p q : SSet.{u}),
      (∀ l z, (uncurry (φ ≫ (gluedSections hTL hTR π p q).ι ≫ fst _ _)).app l z =
        t.left.app l ⟨(z.1.1, z.2), z.1.2⟩) ∧
      (∀ l z, (uncurry (φ ≫ (gluedSections hTL hTR π p q).ι ≫ snd _ _ ≫ fst _ _)).app l z =
        t.right.app l ⟨(z.1.1, z.2), z.1.2⟩) ∧
      ∀ l z, (uncurry (φ ≫ (gluedSections hTL hTR π p q).ι ≫ snd _ _ ≫ snd _ _)).app l z =
        t.middle.app l ⟨(z.1.1, z.2), z.1.2⟩ := by
  let part : ∀ S : P.Subcomplex, (S : SSet.{u}) ⊗ A ⟶ (S.preimage (fst P A) : SSet.{u}) :=
    fun S => SSet.Subcomplex.lift (S.ι ▷ A) (by rintro l - ⟨z, rfl⟩; exact z.1.2)
  let φ₁ := curry (part L ≫ t.left)
  let φ₂ := curry (part R ≫ t.right)
  let φ₃ := curry (part T ≫ t.middle)
  have e₁ : φ₃ ≫ (ihom (T : SSet.{u})).map π =
      SSet.const (SSet.diagramVertex (𝟙 (T : SSet.{u}))) := by
    refine uncurry_injective ?_
    rw [uncurry_natural_right, uncurry_curry, Category.assoc, t.middle_π,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from A),
      uncurry_natural_left, ← SSet.yonedaEquiv_symm_zero, SSet.diagramVertex,
      Equiv.symm_apply_apply, uncurry_curry, Category.comp_id, whiskerLeft_fst]
    rfl
  have e₂ : φ₃ ≫ (ihom (T : SSet.{u})).map p =
      φ₁ ≫ (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hTL)).app E := by
    refine uncurry_injective ?_
    rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app, uncurry_curry]
    exact SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => t.middle_p l _ z.1.2
  have e₃ : φ₃ ≫ (ihom (T : SSet.{u})).map q =
      φ₂ ≫ (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hTR)).app E := by
    refine uncurry_injective ?_
    rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app, uncurry_curry]
    exact SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => t.middle_q l _ z.1.2
  refine ⟨SSet.Subcomplex.lift (lift φ₁ (lift φ₂ φ₃)) ?_, ?_, ?_, ?_⟩
  · refine range_le_gluedSections ?_ ?_ ?_
    · rw [lift_snd_assoc, lift_snd_assoc, e₁, SSet.comp_const]
    · rw [lift_snd_assoc, lift_snd_assoc, lift_fst_assoc, e₂]
    · rw [lift_snd_assoc, lift_snd_assoc, lift_snd_assoc, lift_fst_assoc, e₃]
  · intro l z
    rw [← Category.assoc, SSet.Subcomplex.lift_ι, lift_fst, uncurry_curry]
    rfl
  · intro l z
    rw [← Category.assoc, SSet.Subcomplex.lift_ι, lift_snd_assoc, lift_fst, uncurry_curry]
    rfl
  · intro l z
    rw [← Category.assoc, SSet.Subcomplex.lift_ι, lift_snd_assoc, lift_snd, uncurry_curry]
    rfl

/-- **Evaluation of glued sections.** When the inclusion of the vertex `x` of `L` into `P` is
anodyne, evaluation at `x` is a trivial fibration. -/
theorem rlp_evalLeft [SSet.KanComplex E] (hcover : L ⊔ R = ⊤) (hinf : L ⊓ R ≤ T)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp (lift π p))
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp (lift π q)) (x : (L : SSet.{u}) _⦋0⦌)
    (hx : SSet.anodyneExtensions (SSet.Subcomplex.ofSimplex x.1).ι) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (evalLeft hTL hTR π p q x) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {φ e} sq => ?_⟩
  let D := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
  let S := SSet.Subcomplex.ofSimplex x.1
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := exists_triple φ
  -- the value at `x` and the part over the boundary extend to the product with the vertex
  have hS : ∀ {l} (z : (S : SSet.{u}).obj l), (L : SSet.{u}).map
      (SimplexCategory.const l.unop ⦋0⦌ 0).op x = ⟨z.1, S_le x z⟩ := fun {l} z => by
    obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 z.2
    obtain rfl : θ = SimplexCategory.const l.unop ⦋0⦌ 0 := Subsingleton.elim _ _
    exact Subtype.ext hθ
  have : Mono ((S : SSet.{u}) ◁ D.ι) := ⟨fun a b w => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using w =≫ fst _ _) ((cancel_mono D.ι).1 (by simpa using w =≫ snd _ _))⟩
  obtain ⟨t', ht', htL⟩ := exists_extension_of_le hinf hp ((S : SSet.{u}) ◁ D.ι)
    (b := S.ι ▷ Δ[n] ≫ fst P Δ[n]) rfl (fun l z => S_le x z.1) (snd _ _ ≫ e)
    (t.restrict (S.ι ▷ (D : SSet.{u})) rfl) fun l z h => by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w l) z.2).symm.trans ?_
      refine Eq.trans ?_ (ht₁ l (z.1.1, z.2) h).symm
      have := ConcreteCategory.congr_hom (NatTrans.congr_app
        (comp_evalAt (φ ≫ (gluedSections hTL hTR π p q).ι ≫ fst _ _) x) l) z.2
      exact this.trans (congrArg (fun w => (uncurry (φ ≫ (gluedSections hTL hTR π p q).ι ≫
        fst _ _)).app l (w, z.2)) (hS z.1))
  let Φ := (SSet.Subcomplex.unionProd.isPushout S D).desc t.toHom t'.toHom (by
    exact ((Triple.toHom_restrict t _ rfl).symm.trans (congrArg Triple.toHom ht'.symm)).trans
      (Triple.toHom_restrict t' _ rfl))
  have hΦ : Φ ≫ proj hTL hTR π p q = (S.unionProd D).ι ≫ fst P Δ[n] := by
    refine (SSet.Subcomplex.unionProd.isPushout S D).hom_ext ?_ ?_
    · rw [IsPushout.inl_desc_assoc, Triple.toHom_proj]
      rfl
    · rw [IsPushout.inr_desc_assoc, Triple.toHom_proj]
      rfl
  -- the fibration extends this over the product with `P`
  have := fibration_proj (hTL := hTL) (hTR := hTR) hcover hinf hp hq
  have := SSet.anodyneExtensions_unionProd_ι' S D hx _
    ((SSet.modelCategoryQuillen.fibration_iff _).1 this)
  have sq' : CommSq Φ (S.unionProd D).ι (proj hTL hTR π p q) (fst P Δ[n]) := ⟨hΦ⟩
  obtain ⟨T', hT'⟩ := exists_toHom_eq sq'.lift sq'.fac_right
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := exists_hom T'
  have hP : T'.restrict (P ◁ D.ι) rfl = t := Triple.toHom_injective
    ((Triple.toHom_restrict T' _ rfl).trans ((congrArg (P ◁ D.ι ≫ ·) hT').trans
      ((Category.assoc (SSet.Subcomplex.unionProd.ι₁ S D) _ _).trans
        ((congrArg (SSet.Subcomplex.unionProd.ι₁ S D ≫ ·) sq'.fac_left).trans
          (IsPushout.inl_desc _ _ _ _)))))
  have hX : T'.restrict (S.ι ▷ Δ[n]) rfl = t' := Triple.toHom_injective
    ((Triple.toHom_restrict T' _ rfl).trans ((congrArg (S.ι ▷ Δ[n] ≫ ·) hT').trans
      ((Category.assoc (SSet.Subcomplex.unionProd.ι₂ S D) _ _).trans
        ((congrArg (SSet.Subcomplex.unionProd.ι₂ S D ≫ ·) sq'.fac_left).trans
          (IsPushout.inr_desc _ _ _ _)))))
  refine ⟨⟨⟨ψ, ?_, ?_⟩⟩⟩
  · refine (cancel_mono (gluedSections hTL hTR π p q).ι).1 ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    all_goals simp only [Category.assoc]
    all_goals refine uncurry_injective ?_
    all_goals rw [uncurry_natural_left]
    all_goals refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_
    · exact (hψ₁ l _).trans ((congrArg (fun r => r.left.app l ⟨(z.1.1, z.2), z.1.2⟩) hP).trans
        (ht₁ l _ _))
    · exact (hψ₂ l _).trans ((congrArg (fun r => r.right.app l ⟨(z.1.1, z.2), z.1.2⟩) hP).trans
        (ht₂ l _ _))
    · exact (hψ₃ l _).trans ((congrArg (fun r => r.middle.app l ⟨(z.1.1, z.2), z.1.2⟩) hP).trans
        (ht₃ l _ _))
  · rw [evalLeft, ← Category.assoc (gluedSections hTL hTR π p q).ι, ← Category.assoc, comp_evalAt]
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_
    let z₀ : (S : SSet.{u}).obj l := ⟨P.map (SimplexCategory.const l.unop ⦋0⦌ 0).op x.1,
      S.map _ (SSet.Subcomplex.mem_ofSimplex_obj x.1)⟩
    refine (hψ₁ l _).trans ?_
    exact (congrArg (fun r => r.left.app l ⟨(z₀, z), S_le x z₀⟩) hX).trans
      (htL l (z₀, z) (S_le x z₀))
where
  S_le (x : (L : SSet.{u}) _⦋0⦌) {l} (z : (SSet.Subcomplex.ofSimplex x.1 : SSet.{u}).obj l) :
      z.1 ∈ L.obj l := (SSet.Subcomplex.ofSimplex_le_iff _ _).2 x.2 l z.2

/-- Evaluation of glued sections at a vertex with anodyne inclusion is a weak equivalence. -/
theorem isWeakEquivalence_evalLeft [SSet.KanComplex E] (hcover : L ⊔ R = ⊤) (hinf : L ⊓ R ≤ T)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp (lift π p))
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp (lift π q)) (x : (L : SSet.{u}) _⦋0⦌)
    (hx : SSet.anodyneExtensions (SSet.Subcomplex.ofSimplex x.1).ι) :
    HigherCat.IsWeakEquivalence (evalLeft hTL hTR π p q x) :=
  CobordismLow.isWeakEquivalence_of_rlp fun i _ =>
    rlp_evalLeft hcover hinf hp hq x hx i (MorphismProperty.monomorphisms.infer_property i)

end TangleGeneral.Glued
