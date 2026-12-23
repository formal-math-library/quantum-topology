import Canon.CategoryTheory.Bicategory.Monoidal.Free
import Canon.CategoryTheory.Bicategory.Monoidal.Free.Sanity
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Free

/-- The generating objects `L`, `R` of a dual pair. -/
inductive DualObj : Type
  | L
  | R

/-- The generating 1-cells of a dual pair: evaluation `e : L ⊗ R → I` and coevaluation
`c : I → R ⊗ L`. -/
inductive DualHom : Type
  | ev
  | coev

/-- The binary word `L`. -/
abbrev wL : FreeMonoidalCategory DualObj := .of .L

/-- The binary word `R`. -/
abbrev wR : FreeMonoidalCategory DualObj := .of .R

/-- The source of a generating 1-cell: `s(e) = L ⊗ R`, `s(c) = I`. -/
def dualSrc : DualHom → FreeMonoidalCategory DualObj
  | .ev => .tensor wL wR
  | .coev => .unit

/-- The target of a generating 1-cell: `t(e) = I`, `t(c) = R ⊗ L`. -/
def dualTgt : DualHom → FreeMonoidalCategory DualObj
  | .ev => .unit
  | .coev => .tensor wR wL

/-- The 1-truncated generating datum `(G₀, G₁)` of a dual pair: `G₀ = {L, R}`, `G₁ = {e, c}`. -/
def dualTrunc : MonoidalGeneratingDatum₁.{0} where
  gen₀ := DualObj
  gen₁ := DualHom
  src := dualSrc
  tgt := dualTgt

/-- The identity sentence `id_L`. -/
def idL : dualTrunc.BinarySentence wL wL := .word (.id _)

/-- The identity sentence `id_R`. -/
def idR : dualTrunc.BinarySentence wR wR := .word (.id _)

/-- The one-letter sentence `e : L ⊗ R → I`. -/
def evS : dualTrunc.BinarySentence (.tensor wL wR) .unit :=
  .word (MonoidalGeneratingDatum₁.BinaryWord.gen (G := dualTrunc) DualHom.ev)

/-- The one-letter sentence `c : I → R ⊗ L`. -/
def coevS : dualTrunc.BinarySentence .unit (.tensor wR wL) :=
  .word (MonoidalGeneratingDatum₁.BinaryWord.gen (G := dualTrunc) DualHom.coev)

/-- The source of the cusp `α` (Def. 2.3): `l_L ∘ (e ⊗ id_L) ∘ a•_{L,R,L} ∘ (id_L ⊗ c) ∘ r•_L`,
a binary sentence `L → L` in the symbols of Table 3. -/
def zigzagL : dualTrunc.BinarySentence wL wL :=
  .comp (.word (.sym (.leftUnitor wL)))
    (.comp (.tensor evS idL)
      (.comp (.word (.symInv (.associator wL wR wL)))
        (.comp (.tensor idL coevS) (.word (.symInv (.rightUnitor wL))))))

/-- The source of the cusp `β` (Def. 2.3): `r_R ∘ (id_R ⊗ e) ∘ a_{R,L,R} ∘ (c ⊗ id_R) ∘ l•_R`,
a binary sentence `R → R`. -/
def zigzagR : dualTrunc.BinarySentence wR wR :=
  .comp (.word (.sym (.rightUnitor wR)))
    (.comp (.tensor idR evS)
      (.comp (.word (.sym (.associator wR wL wR)))
        (.comp (.tensor coevS idR) (.word (.symInv (.leftUnitor wR))))))

/-- The generating 2-cells of a dual pair: the cusps `α`, `β` and their formal inverses. -/
inductive DualCell : Type
  | cuspL
  | cuspR
  | cuspLInv
  | cuspRInv

/-- The binary sentences `BS(G₁)` of the dual-pair datum, with their endpoints. -/
abbrev DualSentence : Type := Σ X Y : FreeMonoidalCategory DualObj, dualTrunc.BinarySentence X Y

/-- The source of a generating 2-cell: `s(α) = zigzag_L`, `s(β) = zigzag_R`, `s(α⁻¹) = id_L`,
`s(β⁻¹) = id_R`. -/
def dualSrc₂ : DualCell → DualSentence
  | .cuspL => ⟨wL, wL, zigzagL⟩
  | .cuspR => ⟨wR, wR, zigzagR⟩
  | .cuspLInv => ⟨wL, wL, idL⟩
  | .cuspRInv => ⟨wR, wR, idR⟩

/-- The target of a generating 2-cell: `t(α) = id_L`, `t(β) = id_R`, `t(α⁻¹) = zigzag_L`,
`t(β⁻¹) = zigzag_R`. -/
def dualTgt₂ : DualCell → DualSentence
  | .cuspL => ⟨wL, wL, idL⟩
  | .cuspR => ⟨wR, wR, idR⟩
  | .cuspLInv => ⟨wL, wL, zigzagL⟩
  | .cuspRInv => ⟨wR, wR, zigzagR⟩

/-- The free generating datum `G_d` of a dual pair: `G₀ = {L, R}`, `G₁ = {e, c}`,
`G₂ = {α, β, α⁻¹, β⁻¹}` (Pstrągowski, Def. 2.9). -/
def Gd : MonoidalGeneratingDatum.{0} where
  trunc₁ := dualTrunc
  gen₂ := DualCell
  src₂ := dualSrc₂
  tgt₂ := dualTgt₂
  src_src₂ ζ := by cases ζ <;> rfl
  tgt_src₂ ζ := by cases ζ <;> rfl

/-- The two generating objects are distinct. -/
theorem dualObj_L_ne_R : DualObj.L ≠ DualObj.R := fun h => DualObj.noConfusion h

/-- The one-letter binary sentence in `G₂` of a generating 2-cell `ζ : s(ζ) ⇒ t(ζ)`. -/
def genS (ζ : DualCell) : Gd.BinarySentence (Gd.src₂ ζ) (Gd.tgt₂ ζ) :=
  .single (.word (MonoidalGeneratingDatum.BinaryWord.gen (G := Gd) ζ))

/-- The identity 2-cell sentence `id_f` of a 1-cell sentence `f`. -/
def idTwo {X Y : FreeMonoidalCategory DualObj} (f : dualTrunc.BinarySentence X Y) :
    Gd.BinarySentence ⟨X, Y, f⟩ ⟨X, Y, f⟩ :=
  .single (.word (.sym (MonoidalGeneratingDatum₁.ConstraintSymbol.id (G := dualTrunc) f)))

/-- The 2-cell of the Σ-category of hom-categories of `M₀` with value `p : Perm Bool`, between
the one 1-cell of `M₀`. -/
def cell (p : Equiv.Perm Bool) :=
  sigmaCellMk (a := FreeSanity.pt) (b := FreeSanity.pt) (f := SingleObj.star _)
    (g := SingleObj.star _) p

/-- The interpretation of `G_d` in `M₀` with `α, α⁻¹ ↦ swap`, `β, β⁻¹ ↦ 1`: a dual pair in `M₀`
(Pstrągowski, Def. 2.10; it satisfies `R_d`, `dualPairInterp_respects_dualRel`). -/
def dualPairInterp : MonoidalGeneratingDatum.Interpretation FreeSanity.M₀ Gd where
  obj _ := FreeSanity.pt
  hom _ := SingleObj.star _
  hom₂ ζ := match ζ with
    | DualCell.cuspL => cell (Equiv.swap true false)
    | DualCell.cuspR => cell 1
    | DualCell.cuspLInv => cell (Equiv.swap true false)
    | DualCell.cuspRInv => cell 1

/-- The interpretation of `G_d` in `M₀` with `α ↦ swap` and `β, α⁻¹, β⁻¹ ↦ 1`; it does not
satisfy `R_d` and separates `α ∘ α⁻¹` from `id` in `F(G_d)`. -/
def dualInterp : MonoidalGeneratingDatum.Interpretation FreeSanity.M₀ Gd where
  obj _ := FreeSanity.pt
  hom _ := SingleObj.star _
  hom₂ ζ := match ζ with
    | DualCell.cuspL => cell (Equiv.swap true false)
    | DualCell.cuspR => cell 1
    | DualCell.cuspLInv => cell 1
    | DualCell.cuspRInv => cell 1

/-- `swap ≠ 1` in `Perm Bool`. -/
theorem swap_ne_one : (Equiv.swap true false : Equiv.Perm Bool) ≠ 1 := by decide

/-- `swap * swap = 1` in `Perm Bool`. -/
theorem swap_mul_swap :
    (Equiv.swap true false : Equiv.Perm Bool) * Equiv.swap true false = 1 := by decide

/-- The object `L` of `F(G_d)`. -/
def objL : Gd.FreeBicategory := ⟨wL⟩

/-- The object `R` of `F(G_d)`. -/
def objR : Gd.FreeBicategory := ⟨wR⟩

/-- The 1-cell `id_L` of `F(G_d)`. -/
def homIdL : objL ⟶ objL := idL

/-- The 1-cell `zigzag_L : L → L` of `F(G_d)`. -/
def homZigzagL : objL ⟶ objL := zigzagL

/-- The generating 2-cell `α : zigzag_L ⇒ id_L` of `F(G_d)`. -/
def cuspL₂ : homZigzagL ⟶ homIdL :=
  MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (genS DualCell.cuspL)

/-- The generating 2-cell `α⁻¹ : id_L ⇒ zigzag_L` of `F(G_d)`. -/
def cuspLInv₂ : homIdL ⟶ homZigzagL :=
  MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (genS DualCell.cuspLInv)

/-- `F(G_d)` is not thin: `α ∘ α⁻¹ : id_L ⇒ id_L` is not the identity 2-cell (separated by
`dualInterp`, under which it has value `swap`). -/
theorem cuspL_vcomp_cuspLInv_ne_id : cuspLInv₂ ≫ cuspL₂ ≠ 𝟙 homIdL := by
  intro h
  have h' := congrArg (fun θ => dualInterp.map₂ (G := Gd) (f := idL) (g := idL) θ) h
  change (Equiv.swap true false : Equiv.Perm Bool) = 1 at h'
  exact absurd h' swap_ne_one

/-- The two objects `L`, `R` of `F(G_d)` are distinct. -/
theorem objL_ne_objR : objL ≠ objR := by
  intro h
  cases h

/-- The class of relations `R_d` on the 2-cells of `F(G_d)`: `α⁻¹ ∘ α ~ id`, `α ∘ α⁻¹ ~ id`,
`β⁻¹ ∘ β ~ id`, `β ∘ β⁻¹ ~ id`, i.e. the relations making the cusp 2-cells `α` and `β`
invertible with the stated inverses (Pstrągowski, Def. 2.9). -/
inductive DualRel : {s t : DualSentence} → Gd.FreeTwoCell s t → Gd.FreeTwoCell s t → Prop
  | cuspL_inv : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspLInv).vcomp (genS DualCell.cuspL)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo zigzagL))
  | inv_cuspL : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspL).vcomp (genS DualCell.cuspLInv)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo idL))
  | cuspR_inv : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspRInv).vcomp (genS DualCell.cuspR)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo zigzagR))
  | inv_cuspR : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspR).vcomp (genS DualCell.cuspRInv)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo idR))

/-- The presentation `(G_d, R_d)`: `F(G_d, R_d) = F(G_d)/R_d` is the free monoidal bicategory on
a dual pair `F_d` (Pstrągowski, Def. 2.9). -/
def dualPresentation : MonoidalPresentation.{0} where
  datum := Gd
  rel x y := DualRel x y

/-- In `F(G_d, R_d)` the cusp `α` is invertible: `α⁻¹ ∘ α ~ id_{zigzag_L}`. -/
theorem dualPresentation_rel_cuspL_inv :
    dualPresentation.Rel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspLInv).vcomp (genS DualCell.cuspL)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo zigzagL)) :=
  fun _ _ _ _ hκ => hκ _ _ DualRel.cuspL_inv

/-- The interpretation `dualPairInterp` satisfies the relations `R_d`: it is a dual pair in `M₀`
(Pstrągowski, Def. 2.10). -/
theorem dualPairInterp_respects_dualRel {s t : DualSentence} (x y : Gd.FreeTwoCell s t)
    (h : DualRel x y) : dualPairInterp.evalFree x = dualPairInterp.evalFree y := by
  cases h with
  | cuspL_inv => exact congrArg cell swap_mul_swap
  | inv_cuspL => exact congrArg cell swap_mul_swap
  | cuspR_inv => exact congrArg cell (one_mul (1 : Equiv.Perm Bool))
  | inv_cuspR => exact congrArg cell (one_mul (1 : Equiv.Perm Bool))

/-- The group `ℤ/2 × ℤ/2 = Perm Bool × Perm Bool` of 2-cells of the second carrier. -/
abbrev PB2 : Type := Equiv.Perm Bool × Equiv.Perm Bool

/-- `Perm Bool × Perm Bool` is commutative. -/
theorem pb2_mul_comm (a b : PB2) : a * b = b * a :=
  Prod.ext (FreeSanity.permBool_mul_comm _ _) (FreeSanity.permBool_mul_comm _ _)

/-- The double delooping of `Perm Bool × Perm Bool`: one object, one 1-cell, 2-cells `PB2`. -/
def Deloop₂ : Type := Unit

/-- Its object. -/
def pt₂ : Deloop₂ := ()

instance : Bicategory.{0, 0} Deloop₂ where
  Hom _ _ := SingleObj PB2
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact pb2_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(η, θ) ↦ ηθ` of `Deloop₂`. -/
def T₂ : Deloop₂ × Deloop₂ ⥤ᵖ Deloop₂ where
  obj _ := pt₂
  map _ := SingleObj.star _
  map₂ η := (show PB2 from η.1) * (show PB2 from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show PB2 from θ.1) * x * (show PB2 from η.2)) (pb2_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells between pseudofunctors into
`Deloop₂` with the same values on 2-cells and constraints. -/
def trivTrans₂ {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop₂)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : PB2) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : PB2) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : PB2) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `trivTrans₂`. -/
def trivEquiv₂ {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop₂)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : PB2) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : PB2) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : PB2) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := trivTrans₂ F G h₂ hI hC)
    (g := trivTrans₂ G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of `Deloop₂`. -/
def S₂ : TensorAssociator Deloop₂ :=
  ⟨T₂, trivEquiv₂ _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit and unitors of `Deloop₂`. -/
def U₂ : TensorUnit S₂ :=
  ⟨pt₂, trivEquiv₂ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv₂ _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The invertible 2-cell of `Deloop₂` with value `p`. -/
def isoOf₂ {a b : Deloop₂} {x y : a ⟶ b} (p : PB2) : x ≅ y :=
  ⟨p, (show PB2 from p⁻¹), inv_mul_cancel p, mul_inv_cancel p⟩

/-- The identity pentagonator of `Deloop₂`. -/
def pent₂ : Pentagonator S₂ := ⟨fun _ _ _ _ => isoOf₂ 1, fun _ _ _ _ => rfl⟩

/-- The identity 2-unitors of `Deloop₂`. -/
def ν₂ : TwoUnitors U₂ :=
  ⟨fun _ _ => isoOf₂ 1, fun _ _ => rfl, fun _ _ => isoOf₂ 1, fun _ _ => rfl, fun _ _ => isoOf₂ 1,
    fun _ _ => rfl⟩

/-- The monoidal bicategory `Deloop₂`: the double delooping of `ℤ/2 × ℤ/2` with identity
structure cells. -/
def M₂ : MonoidalBicategory Deloop₂ where
  toTensorAssociator := S₂
  pentagonator := pent₂
  associahedron := fun _ _ _ _ _ => rfl
  tensorUnit := U₂
  twoUnitors := ν₂
  unitPrism₂ := fun _ _ _ => rfl
  unitPrism₃ := fun _ _ _ => rfl

/-- The value in `PB2` of a 2-cell of `Deloop₂`. -/
def val₂ {a b : Deloop₂} {x y : a ⟶ b} (η : x ⟶ y) : PB2 := η

/-- The quotient homomorphism `π : Deloop₂ → Deloop`: the first coordinate on 2-cells. It is a
strict homomorphism, bijective on objects and 1-cells and surjective on 2-cells. -/
def proj₂ : StrictPseudofunctor Deloop₂ FreeSanity.Deloop where
  obj _ := FreeSanity.pt
  map _ := SingleObj.star _
  map₂ η := (val₂ η).1
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

/-- The class of relations: two parallel 2-cells of `Deloop₂` are related when their first
coordinates agree. -/
def fstRel : TwoCellRel Deloop₂ := fun θ θ' => (val₂ θ).1 = (val₂ θ').1

/-- The closure `c(R)` of `fstRel` is `fstRel` itself: each closure rule preserves equality of
first coordinates (composition and tensor are the multiplication of `PB2`, whiskering is the
identity). -/
theorem fst_eq_of_twoCellCongr {a b : Deloop₂} {f g : a ⟶ b} {θ θ' : f ⟶ g}
    (h : M₂.TwoCellCongr fstRel θ θ') : (val₂ θ).1 = (val₂ θ').1 := by
  induction h with
  | of h => exact h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => exact congrArg₂ (· * ·) ih' ih
  | whiskerLeft _ _ ih => exact ih
  | whiskerRight _ _ ih => exact ih
  | tensorLeft _ _ ih => exact congrArg (1 * ·) ih
  | tensorRight _ _ ih => exact congrArg (· * 1) ih

/-- `c(fstRel)` relates exactly the 2-cells with the same first coordinate. -/
theorem twoCellCongr_fstRel_iff {a b : Deloop₂} {f g : a ⟶ b} (θ θ' : f ⟶ g) :
    M₂.TwoCellCongr fstRel θ θ' ↔ (val₂ θ).1 = (val₂ θ').1 :=
  ⟨fst_eq_of_twoCellCongr, fun h => .of h⟩

/-- `(π × π) ⋙ ⊗ = ⊗ ⋙ π`: both sides send `(η, θ)` to `η.1 θ.1`. -/
theorem prod_proj_comp_tensor :
    (proj₂.toPseudofunctor.prod proj₂.toPseudofunctor).comp FreeSanity.M₀.tensor =
      M₂.tensor.comp proj₂.toPseudofunctor :=
  rfl

/-- The quotient `Deloop₂/fstRel`: the double delooping `M₀` of `ℤ/2`, with `π` the first
coordinate on 2-cells (Pstrągowski, Def. A.6: `π_R` bijective on objects and 1-cells, surjective
on 2-cells with kernel `c(R)`, carrying all structure cells of `M₂` to those of `M₀`). -/
def quotientDeloop : M₂.QuotientBy fstRel where
  carrier := FreeSanity.Deloop
  monoidal := FreeSanity.M₀
  proj := proj₂
  obj_bijective := ⟨fun _ _ _ => rfl, fun x => ⟨x, rfl⟩⟩
  map_bijective _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨SingleObj.star _, rfl⟩⟩
  map₂_surjective _ _ θ := ⟨(show PB2 from (θ, 1)), rfl⟩
  map₂_eq_iff θ θ' := (twoCellCongr_fstRel_iff θ θ').symm
  tensor_comp := prod_proj_comp_tensor
  unit_obj := rfl
  assocApp_map _ _ _ := HEq.rfl
  assocNat_map _ _ _ := HEq.rfl
  assocInvApp_map _ _ _ := HEq.rfl
  assocInvNat_map _ _ _ := HEq.rfl
  assocUnit_map _ _ _ := HEq.rfl
  assocCounit_map _ _ _ := HEq.rfl
  lApp_map _ := HEq.rfl
  lNat_map _ := HEq.rfl
  lInvApp_map _ := HEq.rfl
  lInvNat_map _ := HEq.rfl
  lUnit_map _ := HEq.rfl
  lCounit_map _ := HEq.rfl
  rApp_map _ := HEq.rfl
  rNat_map _ := HEq.rfl
  rInvApp_map _ := HEq.rfl
  rInvNat_map _ := HEq.rfl
  rUnit_map _ := HEq.rfl
  rCounit_map _ := HEq.rfl
  pentagonator_map _ _ _ _ := HEq.rfl
  leftApp_map _ _ := HEq.rfl
  middleApp_map _ _ := HEq.rfl
  rightApp_map _ _ := HEq.rfl

/-- The 2-cell of `Deloop₂` with value `p`, between the identity 1-cells. -/
def cell₂ (p : PB2) : (𝟙 pt₂ : pt₂ ⟶ pt₂) ⟶ 𝟙 pt₂ := p

/-- The quotient is proper: `(1, swap)` and `(1, 1)` are distinct 2-cells of `Deloop₂` with the
same image under `π`. -/
theorem cell₂_ne : cell₂ (1, Equiv.swap true false) ≠ cell₂ (1, 1) := by
  intro h
  have h' := congrArg (fun θ : PB2 => θ.2) h
  change (Equiv.swap true false : Equiv.Perm Bool) = 1 at h'
  exact absurd h' swap_ne_one

/-- `π` identifies `(1, swap)` with `(1, 1)`. -/
theorem quotientDeloop_proj_map₂_eq :
    quotientDeloop.proj.map₂ (cell₂ (1, Equiv.swap true false)) =
      quotientDeloop.proj.map₂ (cell₂ (1, 1)) :=
  rfl

/-- `π` does not identify `(swap, 1)` with `(1, 1)`: the quotient is not thin. -/
theorem quotientDeloop_proj_map₂_ne :
    quotientDeloop.proj.map₂ (cell₂ (Equiv.swap true false, 1)) ≠
      quotientDeloop.proj.map₂ (cell₂ (1, 1)) := by
  intro h
  change (Equiv.swap true false : Equiv.Perm Bool) = 1 at h
  exact absurd h swap_ne_one

end QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Free
