/-
Images of 1-morphisms along the maps of a symmetric monoidal Segal space.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.UnitSections
import Canon.Lemmas.HigherCat.EndomorphismFold
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellBijection

/-!
# Sections over a fixed factor

In a symmetric monoidal fold Segal space the homotopy bicategory of `⟨0⟩` is trivial, and that of
`⟨2⟩` is the pairs of that of `⟨1⟩`. Hence over a fixed second factor the pairs have a section
given by the inclusion of the first factor followed by a 1-morphism, and on it the fold is
composition with a 1-morphism.

* `BraidedDualizability.FramedPart.imageHom`: images between marks with given images.
* `BraidedDualizability.FramedPart.exists_unique_cell_zero`: the cells at `⟨0⟩`.
* `BraidedDualizability.FramedPart.exists_section`: the section.
* `BraidedDualizability.FramedPart.exists_iso_comp_of_invertible`: the invertible endomorphisms of
  the unit move past every 1-morphism out of it.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.Reading
open BraidedDualizability.ThreeCells (markMapComp markMapId cellsMarkMap markMapComp_cellsMarkMap
  cellsMarkMap_id)

namespace BraidedDualizability.FramedPart

section MarkMaps

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h : IsMarked σ} {h' : IsMarked σ'} {h'' : IsMarked σ''}
  {a b c : MarkedBicat h} {a' b' c' : MarkedBicat h'} {a'' b'' : MarkedBicat h''}

/-- The images of the edges between two marks, as edges between given images of the marks. -/
def imageHom (F : MarkMap h h') (ha : F.obj a = a') (hb : F.obj b = b') :
    (a ⟶ b) ⥤ (a' ⟶ b') where
  obj f :=
    { edge := mapPoint F.space f.edge
      start_eq := (F.arr f).start_eq.trans (congrArg MarkedBicat.mark ha)
      end_eq := (F.arr f).end_eq.trans (congrArg MarkedBicat.mark hb) }
  map α := F.cell α
  map_id f := F.cell_id f
  map_comp α β := F.cell_comp α β

/-- Images along a composite are images of images. -/
theorem nonempty_imageHom_comp_iso {F : MarkMap h h'} {G : MarkMap h' h''} {H : MarkMap h h''}
    (e : H = markMapComp F G) (ha : F.obj a = a') (hb : F.obj b = b') (ga : G.obj a' = a'')
    (gb : G.obj b' = b'') (ea : H.obj a = a'') (eb : H.obj b = b'') :
    Nonempty (imageHom F ha hb ⋙ imageHom G ga gb ≅ imageHom H ea eb) := by
  subst e ha hb ga gb
  exact ⟨ThreeCells.homFunctorCompIso F G a b⟩

/-- Images along the identity are the edges. -/
theorem nonempty_imageHom_id_iso {H : MarkMap h h} (e : H = markMapId h) (ea : H.obj a = a)
    (eb : H.obj b = b) : Nonempty (imageHom H ea eb ≅ 𝟭 (a ⟶ b)) := by
  subst e
  exact ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun {f g} α =>
    (Category.comp_id _).trans (Eq.trans (HoPoint.arrow_injective (by
      show HoPoint.arrow ((markMapId h).cell α) = HoPoint.arrow α
      erw [IsPinned.arrow_mapCell]
      exact HoPoint.map_id_arrow_eq _)) (Category.id_comp _).symm)⟩

/-- The images of composites are the composites of the images. -/
theorem nonempty_imageHom_postcomp_iso (F : MarkMap h h') (ha : F.obj a = a') (hb : F.obj b = b')
    (hc : F.obj c = c') (κ : b ⟶ c) :
    Nonempty ((postcomposing a b c).obj κ ⋙ imageHom F ha hc ≅
      imageHom F ha hb ⋙ (postcomposing a' b' c').obj ((imageHom F hb hc).obj κ)) := by
  subst ha hb hc
  refine ⟨NatIso.ofComponents (fun f => F.pseudofunctor.mapComp f κ) fun {f g} α => ?_⟩
  have e := F.pseudofunctor.map₂_whisker_right α κ
  exact (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _)))))

/-- The image of an invertible edge is invertible. -/
theorem isInvertible_imageHom (F : MarkMap h h') (ha : F.obj a = a') (hb : F.obj b = b')
    {f : a ⟶ b} (hf : IsInvertible f) : IsInvertible ((imageHom F ha hb).obj f) := by
  subst ha hb
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨F.pseudofunctor.map g,
    ⟨(F.pseudofunctor.mapId a).symm ≪≫ F.pseudofunctor.map₂Iso η ≪≫ F.pseudofunctor.mapComp f g⟩,
    ⟨(F.pseudofunctor.mapComp g f).symm ≪≫ F.pseudofunctor.map₂Iso ε ≪≫
      F.pseudofunctor.mapId b⟩⟩

/-- Pairs of edges are the images of edges when the pairs of images are essentially surjective. -/
theorem exists_imageHom_pair_iso (F : MarkMap h h') (G : MarkMap h h'') (ha : F.obj a = a')
    (hb : F.obj b = b') (ga : G.obj a = a'') (gb : G.obj b = b'')
    (hp : ((F.homFunctor a b).prod' (G.homFunctor a b)).EssSurj) (f : a' ⟶ b') (g : a'' ⟶ b'') :
    ∃ κ : a ⟶ b, Nonempty (((imageHom F ha hb).obj κ, (imageHom G ga gb).obj κ) ≅ (f, g)) := by
  subst ha hb ga gb
  exact ⟨_, ⟨((F.homFunctor a b).prod' (G.homFunctor a b)).objObjPreimageIso (f, g)⟩⟩

/-- An edge with invertible images is invertible when the pairs of images are equivalences. -/
theorem isInvertible_of_images (F : MarkMap h h') (G : MarkMap h h'')
    (hp : ∀ a b, ((F.homFunctor a b).prod' (G.homFunctor a b)).IsEquivalence) {f : a ⟶ b}
    (hF : IsInvertible (F.mapHom f)) (hG : IsInvertible (G.mapHom f)) : IsInvertible f := by
  obtain ⟨f₁, ⟨η₁⟩, ⟨ε₁⟩⟩ := hF
  obtain ⟨f₂, ⟨η₂⟩, ⟨ε₂⟩⟩ := hG
  have := hp b a
  have := hp a a
  have := hp b b
  let P := F.pseudofunctor
  let Q := G.pseudofunctor
  let i := ((F.homFunctor b a).prod' (G.homFunctor b a)).objObjPreimageIso (f₁, f₂)
  let g := ((F.homFunctor b a).prod' (G.homFunctor b a)).objPreimage (f₁, f₂)
  let i₁ : P.map g ≅ f₁ := (CategoryTheory.Prod.fst _ _).mapIso i
  let i₂ : Q.map g ≅ f₂ := (CategoryTheory.Prod.snd _ _).mapIso i
  let l₁ : P.map (𝟙 a) ≅ P.map (f ≫ g) :=
    P.mapId a ≪≫ η₁ ≪≫ (whiskerLeftIso (P.map f) i₁).symm ≪≫ (P.mapComp f g).symm
  let l₂ : Q.map (𝟙 a) ≅ Q.map (f ≫ g) :=
    Q.mapId a ≪≫ η₂ ≪≫ (whiskerLeftIso (Q.map f) i₂).symm ≪≫ (Q.mapComp f g).symm
  let r₁ : P.map (g ≫ f) ≅ P.map (𝟙 b) :=
    P.mapComp g f ≪≫ whiskerRightIso i₁ (P.map f) ≪≫ ε₁ ≪≫ (P.mapId b).symm
  let r₂ : Q.map (g ≫ f) ≅ Q.map (𝟙 b) :=
    Q.mapComp g f ≪≫ whiskerRightIso i₂ (Q.map f) ≪≫ ε₂ ≪≫ (Q.mapId b).symm
  exact ⟨g, ⟨((F.homFunctor a a).prod' (G.homFunctor a a)).preimageIso (l₁.prod l₂)⟩,
    ⟨((F.homFunctor b b).prod' (G.homFunctor b b)).preimageIso (r₁.prod r₂)⟩⟩

/-- Images between given marks are invertible when and only when the images are. -/
theorem isInvertible_imageHom_iff (F : MarkMap h h') (ha : F.obj a = a') (hb : F.obj b = b')
    (f : a ⟶ b) : IsInvertible ((imageHom F ha hb).obj f) ↔ IsInvertible (F.mapHom f) := by
  subst ha hb
  rfl

/-- The pairs of images between given marks are an equivalence when the pairs of images are. -/
theorem isEquivalence_imageHom_pair (F : MarkMap h h') (G : MarkMap h h'') (ha : F.obj a = a')
    (hb : F.obj b = b') (ga : G.obj a = a'') (gb : G.obj b = b'')
    (hp : ((F.homFunctor a b).prod' (G.homFunctor a b)).IsEquivalence) :
    ((imageHom F ha hb).prod' (imageHom G ga gb)).IsEquivalence := by
  subst ha hb ga gb
  exact hp

end MarkMaps

/-- An insertion followed by the fold is the identity. -/
theorem insertion_comp_fold (i : Fin 2) :
    SegalGamma.insertion i ≫ TensorCat.foldMorphism = 𝟙 _ := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases i <;> fin_cases j <;> rfl

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hA : IsSymmetricMonoidal A)

/-- The homotopy bicategory of a value. -/
abbrev gammaBicat (m : SegalGamma) : Type u :=
  levelHomotopyBicat (hA.1 m).1

/-- The map of marked spaces of a map in Segal's category. -/
abbrev gammaMarkMap {m m' : SegalGamma} (φ : m ⟶ m') :=
  cellsMarkMap (hA.1 m).1 (hA.1 m').1 (A.map φ)

/-- Maps of marked spaces of composites. -/
theorem gammaMarkMap_comp {m m' m'' : SegalGamma} (φ : m ⟶ m') (ψ : m' ⟶ m'') :
    gammaMarkMap hA (φ ≫ ψ) = markMapComp (gammaMarkMap hA φ) (gammaMarkMap hA ψ) := by
  rw [gammaMarkMap, A.map_comp]
  exact (markMapComp_cellsMarkMap _ _ _ _ _).symm

/-- Maps of marked spaces of identities. -/
theorem gammaMarkMap_id (m : SegalGamma) : gammaMarkMap hA (𝟙 m) = markMapId _ := by
  rw [gammaMarkMap, A.map_id]
  exact cellsMarkMap_id _

include hA in
/-- At `⟨0⟩` there is exactly one cell between parallel 1-morphisms. -/
theorem exists_unique_cell_zero {a b : gammaBicat hA (0 : ℕ)} (f g : a ⟶ b) :
    Nonempty (f ≅ g) ∧ ∀ α β : f ⟶ g, α = β := by
  have hbij := fun f g : a ⟶ b => bijective_cell_pinnedMarkMap_family
    (hY := isSegalSpace_oneCells_row (hA.1 (0 : ℕ)).1)
    (hc := isSegalSpace_oneCells_column (hA.1 (0 : ℕ)).1)
    (fun β : Fin 0 => cellsMap 1 (A.map (SegalGamma.segalMorphism 0 β)))
    (fun _ => isSegalSpace_oneCells_row (hA.1 (1 : ℕ)).1)
    (fun _ => isSegalSpace_oneCells_column (hA.1 (1 : ℕ)).1)
    (fun b => hA.2 0 (op ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, b.unop))))
    (fun b => hA.2 0 (op ((cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, b.unop)))) f g
  have ext : ∀ {f g : a ⟶ b} (α β : f ⟶ g), α = β := fun {f g} α β =>
    (hbij f g).1 (funext fun i => i.elim0)
  exact ⟨⟨⟨((hbij f g).2 fun i => i.elim0).choose, ((hbij g f).2 fun i => i.elim0).choose,
    ext _ _, ext _ _⟩⟩, fun α β => ext α β⟩

include hA in
/-- At `⟨0⟩` any two objects are joined by an invertible 1-morphism. -/
theorem exists_invertible_zero (a b : gammaBicat hA (0 : ℕ)) :
    ∃ f : a ⟶ b, IsInvertible f := by
  refine exists_invertible_of_π₀_mark_eq
    (hrows := isSegalSpace_oneCells_row (hA.1 (0 : ℕ)).1)
    (hcols := isSegalSpace_oneCells_column (hA.1 (0 : ℕ)).1) ?_
  refine ((hA.2 0 (op ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)))).bijective_mapπ₀).1 ?_
  obtain ⟨a', ha'⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ _ (SSet.π₀.mk a.mark))
  obtain ⟨b', hb'⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ _ (SSet.π₀.mk b.mark))
  refine ha'.symm.trans (Eq.trans (congrArg SSet.π₀.mk ?_) hb')
  refine SSet.yonedaEquiv.symm.injective ?_
  exact Limits.Pi.hom_ext _ _ fun i => i.elim0

/-- **Sections over a fixed factor.** Let `i` be a section of `s` whose composite with `μ` is the
identity and whose composite with `t` is constant at `⟨0⟩`. Over a fixed image under `t` there is a
section of the images under `s`, on which the images under `μ` are composites with one
1-morphism, invertible with the fixed image. -/
theorem exists_section {m : SegalGamma} {s t μ : m ⟶ (1 : ℕ)}
    {i : @Quiver.Hom SegalGamma _ (1 : ℕ) m} {c : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ)}
    {d : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)} (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = c ≫ d)
    (hμ : i ≫ μ = 𝟙 _)
    (hpair : ∀ a b : gammaBicat hA m, (((gammaMarkMap hA s).homFunctor a b).prod'
      ((gammaMarkMap hA t).homFunctor a b)).IsEquivalence)
    {o x₁ x₂ x : gammaBicat hA (1 : ℕ)} {om y : gammaBicat hA m}
    (hio : (gammaMarkMap hA i).obj o = om) (hso : (gammaMarkMap hA s).obj om = o)
    (hto : (gammaMarkMap hA t).obj om = o) (hμo : (gammaMarkMap hA μ).obj om = o)
    (hsy : (gammaMarkMap hA s).obj y = x₁) (hty : (gammaMarkMap hA t).obj y = x₂)
    (hμy : (gammaMarkMap hA μ).obj y = x) (t₂ : o ⟶ x₂) :
    ∃ (ι : x₁ ⟶ x) (G : (o ⟶ x₁) ⥤ (om ⟶ y)), (IsInvertible t₂ → IsInvertible ι) ∧
      Nonempty (G ⋙ imageHom (gammaMarkMap hA s) hso hsy ≅ 𝟭 (o ⟶ x₁)) ∧
        Nonempty (G ⋙ imageHom (gammaMarkMap hA t) hto hty ≅ (Functor.const _).obj t₂) ∧
          Nonempty (G ⋙ imageHom (gammaMarkMap hA μ) hμo hμy ≅
            (postcomposing o x₁ x).obj ι) := by
  let I := gammaMarkMap hA i
  let y' := I.obj x₁
  have compObj : ∀ {m m' m'' : SegalGamma} (φ : m ⟶ m') (ψ : m' ⟶ m'') (z : gammaBicat hA m),
      (gammaMarkMap hA ψ).obj ((gammaMarkMap hA φ).obj z) = (gammaMarkMap hA (φ ≫ ψ)).obj z :=
    fun φ ψ z => by rw [gammaMarkMap_comp]; rfl
  have idObj : ∀ z : gammaBicat hA (1 : ℕ), (gammaMarkMap hA (𝟙 _)).obj z = z :=
    fun z => by rw [gammaMarkMap_id]; rfl
  have hsy' : (gammaMarkMap hA s).obj y' = x₁ := (compObj i s x₁).trans (by rw [hs]; exact idObj x₁)
  have hμy' : (gammaMarkMap hA μ).obj y' = x₁ :=
    (compObj i μ x₁).trans (by rw [hμ]; exact idObj x₁)
  have hit : ∀ z, (gammaMarkMap hA t).obj (I.obj z) =
      (gammaMarkMap hA d).obj ((gammaMarkMap hA c).obj z) := fun z =>
    (compObj i t z).trans (by rw [ht]; exact (compObj c d z).symm)
  have hdo : (gammaMarkMap hA d).obj ((gammaMarkMap hA c).obj o) = o :=
    (hit o).symm.trans ((congrArg _ hio).trans hto)
  -- the constant image under `t` of the included 1-morphisms
  obtain ⟨f₀, hf₀⟩ :=
    exists_invertible_zero hA ((gammaMarkMap hA c).obj o) ((gammaMarkMap hA c).obj x₁)
  let u₀ := (imageHom (gammaMarkMap hA d) hdo (hit x₁).symm).obj f₀
  obtain ⟨v₀, ⟨η⟩, ⟨ε⟩⟩ := isInvertible_imageHom (gammaMarkMap hA d) hdo (hit x₁).symm hf₀
  have hv₀ : IsInvertible v₀ := ⟨u₀, ⟨ε.symm⟩, ⟨η.symm⟩⟩
  obtain ⟨κ, ⟨e⟩⟩ : ∃ κ : y' ⟶ y, Nonempty
      (((imageHom (gammaMarkMap hA s) hsy' hsy).obj κ,
        (imageHom (gammaMarkMap hA t) rfl hty).obj κ) ≅ (𝟙 x₁, v₀ ≫ t₂)) :=
    have := hpair y' y; exists_imageHom_pair_iso _ _ hsy' hsy rfl hty inferInstance _ _
  let e₁ := (CategoryTheory.Prod.fst _ _).mapIso e
  let e₂ := (CategoryTheory.Prod.snd _ _).mapIso e
  refine ⟨(imageHom (gammaMarkMap hA μ) hμy' hμy).obj κ,
    imageHom I hio rfl ⋙ (postcomposing om y' y).obj κ, fun ht₂ => ?_, ?_, ?_, ?_⟩
  · refine isInvertible_imageHom (gammaMarkMap hA μ) hμy' hμy
      (isInvertible_of_images _ _ hpair ?_ ?_)
    · exact (isInvertible_imageHom_iff _ hsy' hsy κ).1 ((isInvertible_id x₁).of_iso e₁.symm)
    · exact (isInvertible_imageHom_iff _ rfl hty κ).1 ((hv₀.comp ht₂).of_iso e₂.symm)
  · obtain ⟨P⟩ := nonempty_imageHom_postcomp_iso (gammaMarkMap hA s) hso hsy' hsy κ
    obtain ⟨Q⟩ := nonempty_imageHom_comp_iso
      (H := gammaMarkMap hA (𝟙 (show SegalGamma from (1 : ℕ))))
      ((congrArg _ hs.symm).trans (gammaMarkMap_comp hA i s)) hio (rfl : I.obj x₁ = y') hso hsy'
      (idObj o) (idObj x₁)
    obtain ⟨E⟩ := nonempty_imageHom_id_iso (gammaMarkMap_id hA _) (idObj o) (idObj x₁)
    exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ P ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Q ≪≫ E) _ ≪≫ Functor.leftUnitor _ ≪≫
      (postcomposing o x₁ x₁).mapIso e₁ ≪≫ NatIso.ofComponents (fun f => ρ_ f)
        fun α => rightUnitor_naturality α⟩
  · obtain ⟨P⟩ := nonempty_imageHom_postcomp_iso (gammaMarkMap hA t) hto
      (rfl : (gammaMarkMap hA t).obj y' = _) hty κ
    obtain ⟨Q⟩ := nonempty_imageHom_comp_iso (H := gammaMarkMap hA (i ≫ t))
      (gammaMarkMap_comp hA i t) hio (rfl : I.obj x₁ = y') hto rfl
      ((compObj i t o).symm.trans ((congrArg _ hio).trans hto)) (compObj i t x₁).symm
    obtain ⟨Q'⟩ := nonempty_imageHom_comp_iso (H := gammaMarkMap hA (i ≫ t))
      ((congrArg _ ht).trans (gammaMarkMap_comp hA c d))
      (rfl : (gammaMarkMap hA c).obj o = _) rfl hdo (hit x₁).symm
      ((compObj i t o).symm.trans ((congrArg _ hio).trans hto)) (compObj i t x₁).symm
    have J : imageHom (gammaMarkMap hA c) rfl rfl ≅ (Functor.const (o ⟶ x₁)).obj f₀ :=
      NatIso.ofComponents (fun f => (exists_unique_cell_zero hA _ _).1.some)
        fun _ => (exists_unique_cell_zero hA _ _).2 _ _
    exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ P ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Q ≪≫ Q'.symm ≪≫
        Functor.isoWhiskerRight J _ ≪≫ Functor.constComp _ _ _) _ ≪≫ Functor.constComp _ _ _ ≪≫
      (Functor.const _).mapIso (whiskerLeftIso u₀ e₂ ≪≫ (α_ u₀ v₀ t₂).symm ≪≫
        whiskerRightIso η.symm t₂ ≪≫ λ_ t₂)⟩
  · obtain ⟨P⟩ := nonempty_imageHom_postcomp_iso (gammaMarkMap hA μ) hμo hμy' hμy κ
    obtain ⟨Q⟩ := nonempty_imageHom_comp_iso
      (H := gammaMarkMap hA (𝟙 (show SegalGamma from (1 : ℕ))))
      ((congrArg _ hμ.symm).trans (gammaMarkMap_comp hA i μ)) hio (rfl : I.obj x₁ = y') hμo hμy'
      (idObj o) (idObj x₁)
    obtain ⟨E⟩ := nonempty_imageHom_id_iso (gammaMarkMap_id hA _) (idObj o) (idObj x₁)
    exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ P ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Q ≪≫ E) _ ≪≫ Functor.leftUnitor _⟩

include hA in
/-- The two Segal maps of `⟨2⟩` are jointly an equivalence on 1-morphisms. -/
theorem isEquivalence_segalPair (a b : gammaBicat hA (2 : ℕ)) :
    (((gammaMarkMap hA (SegalGamma.segalMorphism 2 0)).homFunctor a b).prod'
      ((gammaMarkMap hA (SegalGamma.segalMorphism 2 1)).homFunctor a b)).IsEquivalence := by
  refine CobordismLow.DimensionTwo.DualPart.isEquivalence_pairFunctor _ _ _ _ _ _ _ _
    (fun a' b' => ?_) a b
  let K := op ((cellIndexFunctor 1 (n + 2)).obj (a'.unop, b'.unop))
  let T := (A.obj (1 : ℕ)).obj K
  open MonoidalCategory CartesianMonoidalCategory in
  let e : (∏ᶜ fun _ : Fin 2 => T) ≅ T ⊗ T :=
    { hom := lift (Limits.Pi.π _ 0) (Limits.Pi.π _ 1)
      inv := Limits.Pi.lift fun i => ![fst T T, snd T T] i
      hom_inv_id := Limits.Pi.hom_ext _ _ fun i => by fin_cases i <;> simp
      inv_hom_id := by ext : 1 <;> simp }
  have : IsIso e.hom := Iso.isIso_hom e
  have h := (hA.2 2 K).comp (isWeakEquivalence_of_isIso e.hom)
  open MonoidalCategory CartesianMonoidalCategory in
  have he : Limits.Pi.lift (fun β : Fin 2 => (A.map (SegalGamma.segalMorphism 2 β)).app K) ≫
      e.hom = lift ((A.map (SegalGamma.segalMorphism 2 0)).app K)
        ((A.map (SegalGamma.segalMorphism 2 1)).app K) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, Limits.Pi.lift_π]
    · rw [Category.assoc, lift_snd, lift_snd, Limits.Pi.lift_π]
  rw [he] at h
  exact h

include hA in
/-- The same with the two places exchanged. -/
theorem isEquivalence_segalPair_swap (a b : gammaBicat hA (2 : ℕ)) :
    (((gammaMarkMap hA (SegalGamma.segalMorphism 2 1)).homFunctor a b).prod'
      ((gammaMarkMap hA (SegalGamma.segalMorphism 2 0)).homFunctor a b)).IsEquivalence := by
  have := isEquivalence_segalPair hA a b
  exact inferInstanceAs ((((gammaMarkMap hA (SegalGamma.segalMorphism 2 0)).homFunctor a b).prod'
    ((gammaMarkMap hA (SegalGamma.segalMorphism 2 1)).homFunctor a b)) ⋙
      (CategoryTheory.Prod.braiding _ _).functor).IsEquivalence

variable {o : gammaBicat hA (1 : ℕ)} {o₂ : gammaBicat hA (2 : ℕ)}
  (ho : ∀ i, (gammaMarkMap hA (SegalGamma.insertion i)).obj o = o₂)

include ho in
/-- The Segal maps and the fold carry the object over the unit to the unit. -/
theorem obj_eq_of_insertion : (∀ i, (gammaMarkMap hA (SegalGamma.segalMorphism 2 i)).obj o₂ = o) ∧
    (gammaMarkMap hA TensorCat.foldMorphism).obj o₂ = o := by
  have key : ∀ (i : Fin 2) (φ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)),
      SegalGamma.insertion i ≫ φ = 𝟙 _ → (gammaMarkMap hA φ).obj o₂ = o := fun i φ e => by
    rw [← ho i]
    refine Eq.trans (?_ : _ = (gammaMarkMap hA (SegalGamma.insertion i ≫ φ)).obj o) ?_
    · rw [gammaMarkMap_comp]
      rfl
    · rw [e, gammaMarkMap_id]
      rfl
  exact ⟨fun i => key i _ (SegalGamma.insertion_comp_segalMorphism_self i),
    key 0 _ (insertion_comp_fold 0)⟩

include ho in
/-- An invertible endomorphism of the unit followed by a 1-morphism is that 1-morphism followed
by an invertible endomorphism of its target. -/
theorem exists_iso_comp_of_invertible {x : gammaBicat hA (1 : ℕ)} {j : o ⟶ o}
    (hj : IsInvertible j) (p : o ⟶ x) :
    ∃ E : x ⟶ x, IsInvertible E ∧ Nonempty (j ≫ p ≅ p ≫ E) := by
  obtain ⟨hs, hμo⟩ := obj_eq_of_insertion hA ho
  let s₀ := gammaMarkMap hA (SegalGamma.segalMorphism 2 0)
  let s₁ := gammaMarkMap hA (SegalGamma.segalMorphism 2 1)
  let μ := gammaMarkMap hA TensorCat.foldMorphism
  let y := (gammaMarkMap hA (SegalGamma.insertion 0)).obj x
  have hy : ∀ (φ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)),
      SegalGamma.insertion 0 ≫ φ = 𝟙 _ → (gammaMarkMap hA φ).obj y = x := fun φ e => by
    refine Eq.trans (?_ : _ = (gammaMarkMap hA (SegalGamma.insertion 0 ≫ φ)).obj x) ?_
    · rw [gammaMarkMap_comp]
      rfl
    · rw [e, gammaMarkMap_id]
      rfl
  have hy₀ : s₀.obj y = x := hy _ (SegalGamma.insertion_comp_segalMorphism_self 0)
  have hyμ : μ.obj y = x := hy _ (insertion_comp_fold 0)
  -- an invertible 1-morphism from the unit to the other image
  obtain ⟨u, hu⟩ : ∃ u : o ⟶ s₁.obj y, IsInvertible u := by
    obtain ⟨f₀, hf₀⟩ := exists_invertible_zero hA
      ((gammaMarkMap hA (SegalGamma.zeroHom (1 : ℕ))).obj o)
      ((gammaMarkMap hA (SegalGamma.zeroHom (1 : ℕ))).obj x)
    have e : ∀ z, (gammaMarkMap hA (SegalGamma.unitHom (1 : ℕ))).obj
        ((gammaMarkMap hA (SegalGamma.zeroHom (1 : ℕ))).obj z) =
          s₁.obj ((gammaMarkMap hA (SegalGamma.insertion 0)).obj z) := fun z => by
      refine Eq.trans (?_ : _ = (gammaMarkMap hA
        (SegalGamma.insertion 0 ≫ SegalGamma.segalMorphism 2 1)).obj z) ?_
      · rw [SegalGamma.insertion_comp_segalMorphism_of_ne (by decide), gammaMarkMap_comp]
        rfl
      · rw [gammaMarkMap_comp]
        rfl
    exact ⟨_, isInvertible_imageHom (gammaMarkMap hA (SegalGamma.unitHom (1 : ℕ)))
      ((e o).trans ((congrArg _ (ho 0)).trans (hs 1))) (e x) hf₀⟩
  -- the products of `p` with `u` and with `j ≫ u`, read in two ways
  obtain ⟨ι', G', -, ⟨α'⟩, ⟨β'⟩, ⟨γ'⟩⟩ := exists_section hA
    (SegalGamma.insertion_comp_segalMorphism_self 1)
    (SegalGamma.insertion_comp_segalMorphism_of_ne (by decide)) (insertion_comp_fold 1)
    (isEquivalence_segalPair_swap hA) (ho 1) (hs 1) (hs 0) hμo (rfl : s₁.obj y = _) hy₀ hyμ p
  have := isEquivalence_imageHom_pair s₀ s₁ (hs 0) hy₀ (hs 1) (rfl : s₁.obj y = _)
    (isEquivalence_segalPair hA o₂ y)
  have read : ∀ t₂ : o ⟶ s₁.obj y, IsInvertible t₂ → ∃ ι : x ⟶ x, IsInvertible ι ∧
      Nonempty (p ≫ ι ≅ t₂ ≫ ι') := fun t₂ ht₂ => by
    obtain ⟨ι, G, hι, ⟨α⟩, ⟨β⟩, ⟨γ⟩⟩ := exists_section hA
      (SegalGamma.insertion_comp_segalMorphism_self 0)
      (SegalGamma.insertion_comp_segalMorphism_of_ne (by decide)) (insertion_comp_fold 0)
      (isEquivalence_segalPair hA) (ho 0) (hs 0) (hs 1) hμo hy₀ (rfl : s₁.obj y = _) hyμ t₂
    let i : G.obj p ≅ G'.obj t₂ :=
      ((imageHom s₀ (hs 0) hy₀).prod' (imageHom s₁ (hs 1) (rfl : s₁.obj y = _))).preimageIso
        ((α.app p ≪≫ (β'.app t₂).symm).prod (β.app p ≪≫ (α'.app t₂).symm))
    exact ⟨ι, hι ht₂, ⟨(γ.app p).symm ≪≫ (imageHom μ hμo hyμ).mapIso i ≪≫ γ'.app t₂⟩⟩
  obtain ⟨ι, hι, ⟨a⟩⟩ := read u hu
  obtain ⟨ι₂, hι₂, ⟨a₂⟩⟩ := read (j ≫ u) (hj.comp hu)
  obtain ⟨κ, ⟨η⟩, ⟨ε⟩⟩ := hι
  have hκ : IsInvertible κ := ⟨ι, ⟨ε.symm⟩, ⟨η.symm⟩⟩
  exact ⟨ι₂ ≫ κ, hι₂.comp hκ, ⟨(ρ_ (j ≫ p)).symm ≪≫ whiskerLeftIso (j ≫ p) η ≪≫
    (α_ (j ≫ p) ι κ).symm ≪≫ whiskerRightIso (α_ j p ι ≪≫ whiskerLeftIso j a ≪≫
      (α_ j u ι').symm ≪≫ a₂.symm) κ ≪≫ α_ p ι₂ κ⟩⟩

end BraidedDualizability.FramedPart

end
